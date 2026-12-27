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
private def s37686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527037) (lf 8117414150532183326740) (lf 57349)) (node (lf 1581213) (lf 1134992877333479452) (lf 1581213) (lf 1581213)) (node (lf 9371810785588751483038) (lf 8486213928416270598172) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772459235) (lf 9298167921729048674362) (lf 15772459235) (lf 15772459235))) (node (node (lf 9740205152082650513412) (lf 3244303) (lf 129753378816036) (lf 9740205152082650513412)) (node (lf 1384489) (lf 864786795295408174) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 8855337961075482624028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 5460866824533992112136) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108525670547) (lf 3293509) (lf 130854501072956) (lf 117108525670547)) (node (lf 33538661720085) (lf 1080973874818842696) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 8486529181489698734110) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639781) (lf 78074720927756) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 51129237069845) (lf 3473785) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026805) (lf 6862891440528599253016) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 9298023798844391161900) (lf 68725718605853) (lf 68725718605853)) (node (lf 2007267) (lf 8559955861018387841038) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204359) (lf 140204511707326) (lf 8191291198819703324692) (lf 1204359)) (node (lf 24741763391523) (lf 1026927928028200990) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953868501719538221060) (lf 6641602571436743295004) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307766132963) (lf 9150666030031676768320) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1206988891270258692) (lf 3293467) (lf 1540156) (lf 1206988891270258692)) (node (lf 1044928033423917192) (lf 963877534721294388) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925339) (lf 9298167905236374257692) (lf 1925339) (lf 1925339)) (node (lf 136904835915977) (lf 8117233999950018412552) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 3293521) (lf 130855037943876) (lf 10671562903)) (node (lf 1098979476296204436) (lf 1026938375871692886) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134705007206597) (lf 9150395800859894513704) (lf 134705007206597) (lf 134705007206597)) (node (lf 61030076833839) (lf 7305604284502109274124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 103914386186389) (lf 756688309610414104) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 8412426949922274918424) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218653) (lf 8264952088618760306734) (lf 139103322218653) (lf 139103322218653)) (node (lf 7852433461) (lf 122055320911886) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483134469) (lf 8389599297) (lf 107762474844186) (lf 2483134469)) (node (lf 99517413531813) (lf 954870334661230632) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 9297942725255005323292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 9298239987019668127816) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1712271) (lf 3195179) (lf 129755660517446) (lf 1712271)) (node (lf 3020201997) (lf 1008913531397734458) (lf 3020201997) (lf 3020201997)) (node (lf 14966989007) (lf 8264898036627138740254) (lf 14966989007) (lf 14966989007)) (node (lf 9150666052579047833768) (lf 120955406614536) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10268893333) (lf 3162463) (lf 8781641079862801956934) (lf 10268893333)) (node (lf 8120639541) (lf 1144037459983581280) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 9150485872852442087464) (lf 118211661586583) (lf 118211661586583)) (node (lf 8855513644349823500462) (lf 120955675049996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302559) (lf 1144021517937393688) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 8486313005409049673752) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424395685918) (lf 8486340042399976734772) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 136905574121656) (lf 127552879132686) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1543577607) (lf 3326211) (lf 8117504225823265783834) (lf 1543577607)) (node (lf 2751782947) (lf 900827139401121836) (lf 2751782947) (lf 2751782947)) (node (lf 44535120453641) (lf 8264979100320919928860) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 9298240000213807661152) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 945840594210685075) (lf 3522871) (lf 130856648556636) (lf 945840594210685075)) (node (lf 1062952877763625100) (lf 1026927930309902400) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890756680) (lf 8264979101420431556638) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16846282987) (lf 8117459179931387346952) (lf 16846282987) (lf 16846282987))) (node (node (lf 50031738707987) (lf 3244397) (lf 130856648556636) (lf 50031738707987)) (node (lf 16711622809) (lf 1117024662070427760) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 9150666016837537234984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 132507192107217) (lf 8117504218126684389388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14966579343) (lf 878307490923020316) (lf 14966579343) (lf 14966579343)) (node (lf 4362592287) (lf 8486529178191163850776) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 9298239976024551850036) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846250171) (lf 6936714443421567451156) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 155655) (lf 1139548161054703804) (lf 7674728321559367811092) (lf 155655)) (node (lf 15101075609) (lf 756691608145297438) (lf 15101075609) (lf 15101075609)) (node (lf 12953559225) (lf 6420223628153316507676) (lf 12953559225) (lf 12953559225)) (node (lf 15772442787) (lf 9150620990736868098106) (lf 15772442787) (lf 15772442787))) (node (node (lf 13490004101) (lf 3227925) (lf 8117414159328276348964) (lf 13490004101)) (node (lf 10920940896786378440740) (lf 1008913530592428078) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 745551) (lf 8265096193911231774748) (lf 745551) (lf 745551)) (node (lf 66527500738601) (lf 7674476113383164837896) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136348821) (lf 3227975) (lf 108864805060676) (lf 117110136348821)) (node (lf 11363716799950764670996) (lf 1144024269602144328) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 51132995625029) (lf 9372026940224896368670) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057823917) (lf 81373255860236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 33537050976269) (lf 3219847) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 8264843990133075312664) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 8855446056262632734764) (lf 68725718556701) (lf 68725718556701)) (node (lf 1859795) (lf 7674539167076483022862) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335435) (lf 8523849849) (lf 127553281785876) (lf 1335435)) (node (lf 55528894308389) (lf 1116999920575774750) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 7822194192156302082076) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681061) (lf 9372062987713613070400) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1171471) (lf 3359007) (lf 114362363281476) (lf 1171471)) (node (lf 3959808045) (lf 1026927929504596020) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 9150611967044938924060) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 7231817306008113594376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546503) (lf 3359063) (lf 8707863109667572662340) (lf 10671546503)) (node (lf 1396149973103722518) (lf 1144031966183538774) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1098999269653364932) (lf 8412553059507934543912) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 110621361578709332299202606) (lf 8191048000041778364428) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 121508719730843) (lf 878307490654584856) (lf 121508719730843) (lf 121508719730843)) (node (lf 95507501207548606221221916) (lf 6641584554839210524696) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1135030266232520860) (lf 9150422825756193669166) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16712114357) (lf 103363622961166) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 4630814725) (lf 8121098337) (lf 120956614574106) (lf 4630814725)) (node (lf 125905424130181) (lf 1035935127954047016) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023109831) (lf 7822230220953321111580) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 9150593983432754987092) (lf 1892455) (lf 1892455))) (node (node (lf 1712265) (lf 3440943) (lf 122059750096976) (lf 1712265)) (node (lf 7315234829) (lf 1080971125435793466) (lf 7315234829) (lf 7315234829)) (node (lf 16040714439) (lf 9297915704756752678942) (lf 16040714439) (lf 16040714439)) (node (lf 7315742819) (lf 130851011411976) (lf 7315742819) (lf 7315742819))) (node (node (lf 12416393365) (lf 3539297) (lf 122059750096976) (lf 12416393365)) (node (lf 3825541145) (lf 1080989267981631588) (lf 3825541145) (lf 3825541145)) (node (lf 118211594469526) (lf 8855392010868080934952) (lf 118211594469526) (lf 118211594469526)) (node (lf 1974385) (lf 130851279847436) (lf 1974385) (lf 1974385))) (node (node (lf 52228882882575) (lf 756690508633669660) (lf 52228882882575) (lf 52228882882575)) (node (lf 103915996946589) (lf 7896044216647034552344) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025162911) (lf 8265006135112823734324) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 8707854072781503954958) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 127553684439066) (lf 4764852231)) (node (lf 6912532515) (lf 1026915282369413164) (lf 6912532515) (lf 6912532515)) (node (lf 57729259970569) (lf 9150422815860589019164) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071983720075411622) (lf 9372081019704308629600) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46730922074131) (lf 3506491) (lf 129757942218856) (lf 46730922074131)) (node (lf 7449468943) (lf 1116998270033264704) (lf 7449468943) (lf 7449468943)) (node (lf 132506252353737) (lf 9297996769550045495326) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930667) (lf 114358336749576) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 120407060603027) (lf 3309935) (lf 129757942218856) (lf 120407060603027)) (node (lf 4228341787) (lf 1144046259834699888) (lf 4228341787) (lf 4228341787)) (node (lf 14832853147) (lf 6862999537914772619308) (lf 14832853147) (lf 14832853147)) (node (lf 132507124990184) (lf 122055186694156) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 8191210140077751713934) (lf 954870333855924252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9298194924635115274264) (lf 4228243487) (lf 4228243487)) (node (lf 6510338141) (lf 8855301948771138011194) (lf 6510338141) (lf 6510338141)) (node (lf 8389615725) (lf 103364025614356) (lf 8389615725) (lf 8389615725))))) (node (node (node (node (lf 548899) (lf 2089087) (lf 8560172037099036901396) (lf 548899)) (node (lf 303139) (lf 864777999202385950) (lf 303139) (lf 303139)) (node (lf 680003) (lf 7379454319987958022172) (lf 680003) (lf 680003)) (node (lf 59930162520101) (lf 8265042170506912530496) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7379454317793297612932) (lf 3424537) (lf 114360215797796) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 1080971124630487086) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 8412679153700431380508) (lf 876635) (lf 876635)) (node (lf 62129453998121) (lf 6051171642093026263048) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230218758660702340) (lf 3244363) (lf 114362363281476) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 1026937276360065108) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045589) (lf 6641611585233067819048) (lf 64327672045589) (lf 64327672045589)) (node (lf 1080994218402152620) (lf 7674512144379207122956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10478164998020038606868) (lf 3383707) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570860077) (lf 9297861658262689251352) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 8855464070661142249516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131109) (lf 90169483231246) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597603) (lf 8523817073) (lf 8560280123490093989908) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 1144021518340046878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954873085387358340) (lf 9150359765465805717532) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307766132901) (lf 8855446071655795523656) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1216014783430647814) (lf 3195173) (lf 127556503011396) (lf 1216014783430647814)) (node (lf 7181033507) (lf 1135006071473012788) (lf 7181033507) (lf 7181033507)) (node (lf 5436465167) (lf 9150666010240467468316) (lf 5436465167) (lf 5436465167)) (node (lf 128108474212521) (lf 8191047997842755108872) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 3490135) (lf 8560226107782356140102) (lf 1253401)) (node (lf 1564839) (lf 1080987065200279648) (lf 1564839) (lf 1564839)) (node (lf 9003002017000365523092) (lf 8265006128515753967656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735759) (lf 6936714439023520940044) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12684861581) (lf 1008913529116033048) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187757) (lf 9150341748868272947224) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701911) (lf 8486529190285791756334) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443547861) (lf 8117450176030667472910) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000375941) (lf 14167666970339222224960) (lf 130852219371546) (lf 10000375941)) (node (lf 125906229436549) (lf 1135014319756378152) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 8486313007608072929308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208364209916567142438) (lf 8855446079352376918102) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 1812127763) (lf 3473717) (lf 1802332) (lf 1812127763)) (node (lf 103915460010125) (lf 1135014320964337722) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 7895990176750040891422) (lf 16040714383) (lf 16040714383)) (node (lf 8255299691) (lf 7305793433487435923464) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269787) (lf 3539301) (lf 8191345275000580702288) (lf 1269787)) (node (lf 12416622761) (lf 1135032463510175844) (lf 12416622761) (lf 12416622761)) (node (lf 6376104027) (lf 9150593959243499175976) (lf 6376104027) (lf 6376104027)) (node (lf 7584211049) (lf 7674728317161321299980) (lf 7584211049) (lf 7584211049))) (node (node (lf 10551960982613777367054) (lf 783712106397941788) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7084401006900703232156) (lf 9150422813661565763608) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610245099679) (lf 8855337974269622157364) (lf 122610245099679) (lf 122610245099679)) (node (lf 8255266875) (lf 7231817312605183361044) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 10134610055) (lf 3178765) (lf 8560280126788628873242) (lf 10134610055)) (node (lf 11745435815) (lf 1080971124496269356) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 8265006121918684200988) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498697) (lf 9298276031209849946212) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29138736029701) (lf 3375425) (lf 8560172059089269456956) (lf 29138736029701)) (node (lf 131403384938639) (lf 1144019867797536832) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898670280) (lf 8265105202209998159902) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13429788193594314408036) (lf 120955406614536) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 6862900449933387776138) (lf 3391859) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 1144050657881211000) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 9297969755648862617644) (lf 14698569883) (lf 14698569883)) (node (lf 132506990739664) (lf 8560289126291302236172) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12953313433) (lf 1026906486276390940) (lf 12953313433) (lf 12953313433)) (node (lf 12953575583) (lf 6420178592157042720796) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 9298059835337991585850) (lf 123710025212113) (lf 123710025212113)) (node (lf 8389500989) (lf 1212436) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1204357) (lf 140204578824415) (lf 8117459186528457113620) (lf 1204357)) (node (lf 15235063971) (lf 963877533244899358) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 8486258964412544385052) (lf 1859779) (lf 1859779)) (node (lf 64328745918533) (lf 8855446067257749012544) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1155085) (lf 3162395) (lf 127554355527716) (lf 1155085)) (node (lf 128104447385737) (lf 878304193998700596) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925327) (lf 8412724189696705167388) (lf 1925327) (lf 1925327)) (node (lf 128108608659625) (lf 7231790284410349322248) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2080579607) (lf 3178833) (lf 120959433146436) (lf 2080579607)) (node (lf 134702322458773) (lf 1135023663659057236) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 7084360464600666636328) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1957999) (lf 8707529812508821061644) (lf 1957999) (lf 1957999))) (node (node (lf 10537361549) (lf 702645109250031640) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311925) (lf 6862900447727854010392) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766869) (lf 9372026947921477763116) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389566549) (lf 108861181181966) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1409359877) (lf 8523751489) (lf 7231862351899992031258) (lf 1409359877)) (node (lf 125905424130211) (lf 878300894658461736) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 7822203199355556839452) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081079493) (lf 9150611991234194735176) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 7600842271574514024582) (lf 3457321) (lf 1622086) (lf 7600842271574514024582)) (node (lf 1342130966965354530) (lf 878307492936286266) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449862223) (lf 9372062967922403770396) (lf 7449862223) (lf 7449862223)) (node (lf 136904835670185) (lf 8191093033839028895752) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1261038683667218452) (lf 3195229) (lf 127556637229126) (lf 1261038683667218452)) (node (lf 1515577) (lf 1117015865977405536) (lf 1515577) (lf 1515577)) (node (lf 1540278906820018198) (lf 8265042157312772997160) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 140203773452463) (lf 107761535320076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572181645) (lf 1080971123154092056) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021037) (lf 7379508360984463310872) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 7379535397975390371892) (lf 69825364418591) (lf 69825364418591)) (node (lf 2039929) (lf 8117504219226196017166) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 107762474844186) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 837764098019508268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 9371756723147742019612) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 9298185957018279116896) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3408183) (lf 1949806) (lf 14161191059)) (node (lf 103365704188044) (lf 963877535526600768) (lf 103365704188044) (lf 103365704188044)) (node (lf 12396716473473078771784) (lf 8486313008707584557086) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235))) (node (node (lf 32437539397651) (lf 3457383) (lf 8707908152260916215888) (lf 32437539397651)) (node (lf 12953526425) (lf 1117019164512288870) (lf 12953526425) (lf 12953526425)) (node (lf 8255168603) (lf 8855464068462118993960) (lf 8255168603) (lf 8255168603)) (node (lf 62129722695761) (lf 108861046964236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14966579355) (lf 878300893853155356) (lf 14966579355) (lf 14966579355)) (node (lf 9298010295745849426076) (lf 8486511163792654336024) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161194702) (lf 8855446060660679245876) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 8117261028144852451348) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 114360215797796) (lf 13356032135)) (node (lf 11745419399) (lf 1135014320024813612) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 9371810766343270563868) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243881) (lf 9298276037806919712880) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 120958896275516) (lf 83418980732527781374738436)) (node (lf 130853629116558) (lf 1008916280780783688) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430150867) (lf 8486511167091189219358) (lf 14430150867) (lf 14430150867)) (node (lf 13429788193594314358828) (lf 130851011411976) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004373065261210) (lf 6198808653873847435288) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332555817045) (lf 9297996777246626889772) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007699) (lf 7305577264003856629774) (lf 1007699) (lf 1007699))) (node (node (lf 15101075615) (lf 1080949681804935196) (lf 15101075615) (lf 15101075615)) (node (lf 17114325179) (lf 7822131141761518780444) (lf 17114325179) (lf 17114325179)) (node (lf 123709958095056) (lf 8265105217603160948794) (lf 123709958095056) (lf 123709958095056)) (node (lf 139105067180253) (lf 129752305074196) (lf 139105067180253) (lf 139105067180253)))))) (node (node (node (node (node (lf 155653) (lf 139104664395965) (lf 8560136008302017871892) (lf 155653)) (node (lf 1843357) (lf 1135014318951071772) (lf 1843357) (lf 1843357)) (node (lf 1581121) (lf 9150296715071022415900) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 9371954898024021098554) (lf 15369789603) (lf 15369789603))) (node (node (lf 9740205152083657170950) (lf 3293455) (lf 130852890460196) (lf 9740205152083657170950)) (node (lf 22542605918217) (lf 878307492130979886) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747592) (lf 9150485866255372320796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454227529) (lf 5682227753418909384712) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117110136283283) (lf 3342661) (lf 8560280145480326545468) (lf 117110136283283)) (node (lf 11363716799950966136868) (lf 1117002668079775816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14698569875) (lf 9150611968144450551838) (lf 14698569875) (lf 14698569875)) (node (lf 130307900350637) (lf 78074720927756) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 33537051025421) (lf 3506553) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 7379400274593406222360) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 9371810775139363586092) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007251) (lf 84671925010446) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335431) (lf 140204511576254) (lf 8560226080294565445652) (lf 1335431)) (node (lf 55528088969251) (lf 1035935127282958366) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940559313576148996) (lf 6862963500321660567580) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474425541) (lf 9298239982621621616704) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 11610988677) (lf 3326235) (lf 120958896275516) (lf 11610988677)) (node (lf 1044936279962468488) (lf 1008905281906409524) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794187) (lf 9371954881531346681884) (lf 1794187) (lf 1794187)) (node (lf 136904835915945) (lf 8559955857719852957704) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429659287) (lf 3342673) (lf 8560280149878373056580) (lf 14429659287)) (node (lf 1098981675319459988) (lf 1080981571400237142) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 121510330671253) (lf 7084387486198430908456) (lf 121510330671253) (lf 121510330671253)) (node (lf 110621361578709332567834702) (lf 7674539165976971395084) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 121506572230805) (lf 774702708119928856) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 8486213926217247342616) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 8486313017503677579310) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980582645) (lf 127552879132686) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630618117) (lf 8389533793) (lf 108861986488346) (lf 4630618117)) (node (lf 95119098552453) (lf 1008898684836642856) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 6862999529118679597084) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229092) (lf 9372026963314640552008) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155209) (lf 3244331) (lf 130855172161606) (lf 1155209)) (node (lf 7315234853) (lf 1026922978950807610) (lf 7315234853) (lf 7315234853)) (node (lf 16040730831) (lf 8412471989217083588638) (lf 16040730831) (lf 16040730831)) (node (lf 9150666052578913616040) (lf 122054918258696) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 84122774184073) (lf 3318163) (lf 8707908146763358076998) (lf 84122774184073)) (node (lf 4362543145) (lf 1144037463741677664) (lf 4362543145) (lf 4362543145)) (node (lf 122609976533143) (lf 9298059825442386935848) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762365821102) (lf 122055186694156) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 17044242358287) (lf 711654512359882780) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557073053) (lf 9150395792063801491480) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025195735) (lf 8855274923874838855732) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712106168) (lf 129751902421006) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 8560226083593100328986) (lf 2617319431)) (node (lf 3154452519) (lf 954870334929666092) (lf 3154452519) (lf 3154452519)) (node (lf 57729259986953) (lf 8412553052910864777244) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071984270166999238) (lf 9372026976508780085344) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1220629) (lf 3359035) (lf 127558247841886) (lf 1220629)) (node (lf 1433647) (lf 1035935129564659776) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 8412553054010376405022) (lf 14027448521) (lf 14027448521)) (node (lf 1126030764565946594) (lf 8191246156226359771144) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 127558247841886) (lf 10404368998033204142098)) (node (lf 9150449853405299277976) (lf 1135039056821846128) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967087323) (lf 9372026945722454507560) (lf 14967087323) (lf 14967087323)) (node (lf 132507192074449) (lf 8191291194421656813580) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966841503) (lf 900805696709787676) (lf 14966841503) (lf 14966841503)) (node (lf 8523358271) (lf 9150611964845915668504) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 9372026952319524274228) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846119099) (lf 7674584206371291693076) (lf 16846119099) (lf 16846119099))))) (node (node (node (node (lf 286727) (lf 1139548161054572732) (lf 107762072190996) (lf 286727)) (node (lf 1843393) (lf 774706006654812190) (lf 1843393) (lf 1843393)) (node (lf 106115624304824) (lf 6641584557038233780252) (lf 106115624304824) (lf 106115624304824)) (node (lf 8634112179769926238370) (lf 9298194943326812946490) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11342651529) (lf 3277077) (lf 107763145932836) (lf 11342651529)) (node (lf 89464347826474012186542088) (lf 1026916381881040942) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876623) (lf 8412670146501176623132) (lf 876623) (lf 876623)) (node (lf 57731139051561) (lf 76974940848136) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 8191246189211708604484) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 963886881576763476) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995624981) (lf 9298275992726942973982) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104396091565) (lf 6936642381429482881036) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 51129237020685) (lf 3375485) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 8412417942723020161048) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861204) (lf 9150593961442522431532) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 137455329886418) (lf 8117261024846317568014) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 1597579) (lf 8523849841) (lf 129752305074196) (lf 1597579)) (node (lf 55528894341157) (lf 1134993976845107230) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 8264916049926136627228) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 9372081002112122585152) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 25840603750407) (lf 3408159) (lf 1605700) (lf 25840603750407)) (node (lf 7181033517) (lf 1035935128759353396) (lf 7181033517) (lf 7181033517)) (node (lf 5436465223) (lf 9298185919634883772444) (lf 5436465223) (lf 5436465223)) (node (lf 132506789388457) (lf 7305604282303086018568) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14429708439) (lf 3408215) (lf 114362497499206) (lf 14429708439)) (node (lf 1564857) (lf 1026943869671735392) (lf 1564857) (lf 1564857)) (node (lf 990909030104334484) (lf 8486340035802906968104) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140203907735787) (lf 8559982881516640485388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312397) (lf 900827138058944536) (lf 10537312397) (lf 10537312397)) (node (lf 95509714816837451367415836) (lf 6862945483724127797272) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1135028616763703452) (lf 8265096203806836424750) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980549861) (lf 8117414147233648443406) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10000343173) (lf 8121098305) (lf 122056126218266) (lf 10000343173)) (node (lf 99517413499013) (lf 1080971124227833896) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 7896017197248293535772) (lf 127008023044231) (lf 127008023044231)) (node (lf 61029942616135) (lf 9298167936022699835476) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 114358739894408) (lf 3375413) (lf 127557308317776) (lf 114358739894408)) (node (lf 33538124849165) (lf 1116994971498381370) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165199) (lf 7895981169550786134046) (lf 13893165199) (lf 13893165199)) (node (lf 8255283307) (lf 7231970428395444469768) (lf 8255283307) (lf 8255283307))) (node (node (lf 101715094446217) (lf 3375461) (lf 127557308317776) (lf 101715094446217)) (node (lf 8120639529) (lf 1117018061242564708) (lf 8120639529) (lf 8120639529)) (node (lf 122060220711062) (lf 9298113868637915480104) (lf 122060220711062) (lf 122060220711062)) (node (lf 62129856946281) (lf 103363488743436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52231030431759) (lf 878294296783290396) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971885) (lf 8264979098121896673304) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862863) (lf 8855301945472603127860) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523849851) (lf 6051225691885624573972) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 129752707727386) (lf 10134560903)) (node (lf 6912598055) (lf 1026927928967725100) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874249) (lf 9297996768450533867548) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8855473108646722584676) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 3277117) (lf 130857453863016) (lf 46731190509587)) (node (lf 61026049777679) (lf 1116999922857476160) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 8265042151815214858270) (lf 15101206729) (lf 15101206729)) (node (lf 68726792478821) (lf 8117504215927661133832) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 120409073885339) (lf 3342703) (lf 130857453863016) (lf 120409073885339)) (node (lf 11585104751533025091610) (lf 1135043454868357240) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070931) (lf 7084360466799689891884) (lf 14967070931) (lf 14967070931)) (node (lf 1085498367919587536) (lf 127552744914956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1302685) (lf 963877533110681628) (lf 1302685) (lf 1302685)) (node (lf 8523341855) (lf 9372026936926361485336) (lf 8523341855) (lf 8523341855)) (node (lf 6510338129) (lf 9298023806540972556346) (lf 6510338129) (lf 6510338129)) (node (lf 68727732019261) (lf 107762072190996) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 9518817198302440767492) (lf 8523833439) (lf 8707745989688981749780) (lf 9518817198302440767492)) (node (lf 319523) (lf 878307491057238046) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 7822176177757792567324) (lf 1614019) (lf 1614019)) (node (lf 59930430971973) (lf 8855337980866691924032) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1155211) (lf 3473689) (lf 8117504231320823922724) (lf 1155211)) (node (lf 128104447402121) (lf 1116999921649516590) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246157188972610) (lf 8486466129995403804700) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 66527500509225) (lf 78074452492296) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957683957892) (lf 3260747) (lf 8117504248913009967172) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 1035944475614822484) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 6862972514117985091624) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135039063399415980) (lf 81373255860236) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10478164998020038606860) (lf 3309953) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570860061) (lf 6198817661073102192664) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 8855473077860397006892) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121131093) (lf 8117306060842591354894) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 7158066364012550996100) (lf 8523817057) (lf 8707854076080038838292) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 774711504212951080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026930679425286276) (lf 9297933718055750565916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 9371954905720602493000) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1216014783430770703) (lf 3309861) (lf 129755526299716) (lf 1216014783430770703)) (node (lf 1342104577880981538) (lf 1135014320561684532) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6375989319) (lf 9298239962830412316700) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803273) (lf 90169080578056) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 31337759285257) (lf 3539287) (lf 8707800060372300988486) (lf 31337759285257)) (node (lf 1564823) (lf 1080987063388209219) (lf 1564823) (lf 1564823)) (node (lf 1098999269653250196) (lf 9150449844055423057960) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140203907735727) (lf 7674584201973245181964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14832345229) (lf 1026904287253135384) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472891) (lf 6862972505321892069400) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690001951) (lf 9150620984139798331438) (lf 53332690001951) (lf 53332690001951)) (node (lf 16443547829) (lf 8191237152325639897102) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 103364428267546) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 1144021519011135528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 8855247889082935050268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208364209366475784230) (lf 9150621006130030886998) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 10109185061857406386195) (lf 3506485) (lf 1818718) (lf 10109185061857406386195)) (node (lf 130304812884133) (lf 1144021520219095098) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125265038) (lf 6862999530218191224862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909419) (lf 7674728314962298044424) (lf 909419) (lf 909419))) (node (node (lf 17044376608787) (lf 3359079) (lf 8560280156475442823248) (lf 17044376608787)) (node (lf 12416622745) (lf 1144039659006836836) (lf 12416622745) (lf 12416622745)) (node (lf 6241869907) (lf 9298167911833444024360) (lf 6241869907) (lf 6241869907)) (node (lf 62129856913489) (lf 107761535320076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579287) (lf 783712101566103580) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697964) (lf 9297996766251510611992) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699612319) (lf 9298059832039456702516) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833147) (lf 7305604288900155785236) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 8560289133987883630618) (lf 11208351879)) (node (lf 15503532199) (lf 1116987274916986924) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035271) (lf 8855301932278463594524) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498665) (lf 9150666050922397696102) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801155093) (lf 3408193) (lf 8560181066288524214332) (lf 46732801155093)) (node (lf 131404458745999) (lf 1144021520621748288) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 9150548917749667250206) (lf 5839167571) (lf 5839167571)) (node (lf 13429734148749317144620) (lf 122054918258696) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 8043492070650799079562) (lf 3473779) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001528610971) (lf 1144052853146370172) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 7084387488397454164012) (lf 16846119067) (lf 16846119067)) (node (lf 958563) (lf 6051198666989325418510) (lf 958563) (lf 958563))) (node (node (lf 15100797081) (lf 1026927927893983260) (lf 15100797081) (lf 15100797081)) (node (lf 17114341567) (lf 6641539521041959993372) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 8265096210403906191418) (lf 15101321437) (lf 15101321437)) (node (lf 8389369917) (lf 120956211920916) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 1335429) (lf 140204578824383) (lf 8560181044298291658772) (lf 1335429)) (node (lf 15235080355) (lf 1008893187278503966) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 8855193845887406506012) (lf 1613893) (lf 1613893)) (node (lf 64328745918501) (lf 9150593972437638709312) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 147336437276676) (lf 3195163) (lf 129753378816036) (lf 147336437276676)) (node (lf 128105521160329) (lf 878307492533633076) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695883) (lf 8486511165991677591580) (lf 1695883) (lf 1695883)) (node (lf 136905372803303) (lf 7305577260705321746440) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1677910023) (lf 3211601) (lf 122058944790596) (lf 1677910023)) (node (lf 846777897163456660) (lf 1135023667417153620) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330785989) (lf 8264952085320225423400) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856929895) (lf 8781316788803793485836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12684861595) (lf 878287699444989976) (lf 12684861595) (lf 12684861595)) (node (lf 35738221912093) (lf 7379409281792660979736) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733455517) (lf 9298276000423524368428) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389566517) (lf 114358739402766) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483101701) (lf 8523620417) (lf 7305649328194964455450) (lf 2483101701)) (node (lf 99517413499043) (lf 864783496760524840) (lf 99517413499043) (lf 99517413499043)) (node (lf 47833655336967) (lf 7895990175650529263644) (lf 47833655336967) (lf 47833655336967)) (node (lf 134706081079461) (lf 8855473093253559795784) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9597722761) (lf 3506473) (lf 120959567364166) (lf 9597722761)) (node (lf 1342130966965370914) (lf 900827140340645946) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6375989263) (lf 9372080982320913285148) (lf 6375989263) (lf 6375989263)) (node (lf 9150666052579048063144) (lf 107761266884616) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10330428896601853558792) (lf 3244381) (lf 129755660517446) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 1135030260728823904) (lf 4362543157) (lf 4362543157)) (node (lf 1540282755446259734) (lf 8412616109902717845544) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 140203773255855) (lf 108861046964236) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121508719730837) (lf 1116999920173121560) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 7896017195049270280216) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186958) (lf 7822257255745224917044) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1693419988130267192) (lf 8560226076996030562318) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 8707745992987516633114) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 878304193461829676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 7084387479601361141788) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 8855473106447699329120) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3424567) (lf 122060555403356) (lf 10403111059)) (node (lf 129754989961380) (lf 1008911878976176192) (lf 129754989961380) (lf 129754989961380)) (node (lf 1513262256791076936) (lf 9150395795362336374814) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15906726115) (lf 8781532959386884407304) (lf 15906726115) (lf 15906726115))) (node (node (lf 50031738724379) (lf 3539303) (lf 122060555403356) (lf 50031738724379)) (node (lf 16711688377) (lf 1135033559263707238) (lf 16711688377) (lf 16711688377)) (node (lf 6376087579) (lf 9150611973642008690728) (lf 6376087579) (lf 6376087579)) (node (lf 7584194641) (lf 8117459182130410602508) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671546511) (lf 837755301926486044) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808193998979228) (lf 8855446045267516456984) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8265145767599913156766) (lf 9150593965840568942644) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 8559982885914686996500) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122313) (lf 3326221) (lf 1343524) (lf 1122313)) (node (lf 15503581351) (lf 1144021519279570988) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 7822320292945868685340) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500755017) (lf 9372063014101892137072) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840616371454885892) (lf 3195205) (lf 122058407919676) (lf 83418980840616371454885892)) (node (lf 130854635823246) (lf 1026930679290298440) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698586323) (lf 8855446048566051340318) (lf 14698586323) (lf 14698586323)) (node (lf 132507057873125) (lf 8191345235418162102280) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (node (lf 137451571470490) (lf 6346382606463792283672) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332555816989) (lf 8265006130714777223212) (lf 53332555816989) (lf 53332555816989)) (node (lf 811091) (lf 7674512145478718750734) (lf 811091) (lf 811091))) (node (node (lf 1286297) (lf 1080971123422527516) (lf 1286297) (lf 1286297)) (node (lf 12819226783) (lf 7895918118056491204636) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 8486511182484352008250) (lf 6913040483) (lf 6913040483)) (node (lf 139105067180221) (lf 130851816718356) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 286725) (lf 139104127525053) (lf 8781496937186935144468) (lf 286725)) (node (lf 1581209) (lf 1144000076588236828) (lf 1581209) (lf 1581209)) (node (lf 1441187619047702584) (lf 9297870667660967264284) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15772475619) (lf 8486529196882861523002) (lf 15772475619) (lf 15772475619))) (node (node (lf 9740205152083657170948) (lf 3326223) (lf 7231970443788607258660) (lf 9740205152083657170948)) (node (lf 31338833158153) (lf 900827139535339566) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 9298059818845317169180) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129454227497) (lf 76974940848136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516339658901) (lf 3162439) (lf 8781695117560772362300) (lf 99516339658901)) (node (lf 11363716799950966136852) (lf 1117002671837872200) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8043744303020015894674) (lf 9150620975343705309214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127639725) (lf 8559928838321111941132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129237069837) (lf 3539321) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 7822122132363240767512) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 8265105209906579554348) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056419) (lf 6936669404126758780942) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597575) (lf 140203706269886) (lf 120956211920916) (lf 1597575)) (node (lf 29140078370853) (lf 1080971123556745246) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 7084324429206577840156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425509) (lf 9372026958916594040896) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 11611119757) (lf 3440925) (lf 122058407919676) (lf 11611119757)) (node (lf 1044936279962452104) (lf 1008913530995081268) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925259) (lf 8486529180390187106332) (lf 1925259) (lf 1925259)) (node (lf 128108608430249) (lf 8707529810309797806088) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 3391829) (lf 8707854102468317904964) (lf 10671546515)) (node (lf 466967) (lf 1117010368419266646) (lf 466967) (lf 466967)) (node (lf 134705007206549) (lf 7379535391378320605224) (lf 134705007206549) (lf 134705007206549)) (node (lf 110620845065368920025317422) (lf 84671790792716) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 103914386186381) (lf 878300893584719896) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 9150296712871999160344) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520916) (lf 7822257252446690033710) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16712114405) (lf 129751902421006) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483200005) (lf 8389533761) (lf 114359544709146) (lf 2483200005)) (node (lf 125905692598437) (lf 1008913530189774888) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 7084360458003596869660) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003056068993060733092) (lf 9372062992111659581512) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14026907785) (lf 3309867) (lf 1704016) (lf 14026907785)) (node (lf 4094009357) (lf 1026927929907249210) (lf 4094009357) (lf 4094009357)) (node (lf 14027448463) (lf 8486258965512056012830) (lf 14027448463) (lf 14027448463)) (node (lf 1925227) (lf 127552476479496) (lf 1925227) (lf 1925227))) (node (node (lf 10268893321) (lf 3342687) (lf 8781695123058330501190) (lf 10268893321)) (node (lf 4362543129) (lf 1035953271707844708) (lf 4362543129) (lf 4362543129)) (node (lf 122060220809414) (lf 9371846801737359360040) (lf 122060220809414) (lf 122060220809414)) (node (lf 9372026984762097385646) (lf 127552744914956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 34636696870927) (lf 711654507528044572) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472877) (lf 9297969744653746339864) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862875) (lf 9150422829054728552500) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905574121656) (lf 130851414065166) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 120956614574106) (lf 4764803079)) (node (lf 6912548903) (lf 1008900883859898412) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874309) (lf 8486340029205837201436) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166999206) (lf 9298276029010826690656) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 15944596496403) (lf 3391803) (lf 129757271130206) (lf 15944596496403)) (node (lf 3154436111) (lf 1080969473014235200) (lf 3154436111) (lf 3154436111)) (node (lf 15101206735) (lf 8486340030305348829214) (lf 15101206735) (lf 15101206735)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613))) (node (node (lf 10404369013426366930962) (lf 3342701) (lf 129757271130206) (lf 10404369013426366930962)) (node (lf 1531963) (lf 1135039060579942512) (lf 1531963) (lf 1531963)) (node (lf 14832853203) (lf 9298275998224501112872) (lf 14832853203) (lf 14832853203)) (node (lf 132507057856721) (lf 8560226075896518934540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 122606218076303) (lf 900827138327379996) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9298185917435860516888) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 9298276004821570879540) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 90169885884436) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 286739) (lf 1139548160517701820) (lf 8117450179329202356244) (lf 286739)) (node (lf 1008911880251736216) (lf 810734803673841694) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 565315) (lf 6862945485923151052828) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9298239979323086733370) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 3375385) (lf 108862657576996) (lf 13490135177)) (node (lf 10920940896786378440712) (lf 1026927929101942830) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 745539) (lf 9150539909450900865052) (lf 745539) (lf 745539)) (node (lf 66528037642313) (lf 8117197971152999383048) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822122132367603810436) (lf 3162443) (lf 8560181070686570725444) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 1008922877850550356) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 8264916056523206393896) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127590573) (lf 7231790286609372577804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51131384569877) (lf 3416479) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 8486204919017992585240) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 9298167914032467279916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2007157) (lf 8559982882616152113166) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 8523849825) (lf 130851816718356) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1135014319085289502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571875973) (lf 8412490002516081475612) (lf 125907571875973) (lf 125907571875973)) (node (lf 134706081112293) (lf 8855392028460266979400) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 43433863667727) (lf 3440927) (lf 120959433146436) (lf 43433863667727)) (node (lf 3959791651) (lf 1080971125033140276) (lf 3959791651) (lf 3959791651)) (node (lf 6376005711) (lf 9150620974244193681436) (lf 6376005711) (lf 6376005711)) (node (lf 136904835899593) (lf 84671522357256) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642887) (lf 3424599) (lf 8117504250012521594950) (lf 14429642887)) (node (lf 1515687) (lf 1026943873429831776) (lf 1515687) (lf 1515687)) (node (lf 1098999269653364884) (lf 9150422822457658785832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203907735783) (lf 8707556834106585333772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12684861589) (lf 954870333587488792) (lf 12684861589) (lf 12684861589)) (node (lf 95509714830349899516968988) (lf 8264898033328603856920) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1135030266232471708) (lf 8486511175887282241582) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980549845) (lf 8560136005003482988558) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074084997) (lf 8120967233) (lf 127553684439066) (lf 11074084997)) (node (lf 125906229502117) (lf 1116999921246863400) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093634) (lf 8264952078723155656732) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13208364209916567371814) (lf 9372026969911710318676) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1204243) (lf 3391797) (lf 129756331606096) (lf 1204243)) (node (lf 59926403915789) (lf 1116999922454822970) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 8264916051025648255006) (lf 16040845519) (lf 16040845519)) (node (lf 893035) (lf 8117414143935113560072) (lf 893035) (lf 893035))) (node (node (lf 12416393353) (lf 3391845) (lf 129756331606096) (lf 12416393353)) (node (lf 8120639513) (lf 1117018065000661092) (lf 8120639513) (lf 8120639513)) (node (lf 999917328870719638) (lf 8486511172588747358248) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7584211053) (lf 8117414146134136815628) (lf 7584211053) (lf 7584211053))) (node (node (lf 10551816850382935736334) (lf 774704907143184412) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100905971869) (lf 8412553050711841521688) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 9298023803242437673012) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615707) (lf 84672327663636) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 130852219371546) (lf 11208302727)) (node (lf 6912532487) (lf 1035922481624170540) (lf 6912532487) (lf 6912532487)) (node (lf 114912455614661) (lf 9371783744745506291740) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243941) (lf 9150621013826612281444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 29139004497941) (lf 3309885) (lf 130857722298476) (lf 29139004497941)) (node (lf 61027123585039) (lf 1135012668542779456) (lf 61027123585039) (lf 61027123585039)) (node (lf 16174948553) (lf 9298059819944828796958) (lf 16174948553) (lf 16174948553)) (node (lf 62129722662957) (lf 8191291192222633558024) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 120409073901723) (lf 3482023) (lf 8560289170271767347292) (lf 120409073901723)) (node (lf 105016045559963) (lf 1135043458626453624) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 8264952087519248678956) (lf 16846151899) (lf 16846151899)) (node (lf 132507124990160) (lf 8191345237617185357836) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 15100797085) (lf 1008892087766876188) (lf 15100797085) (lf 15100797085)) (node (lf 12953575611) (lf 6198817663272125448220) (lf 12953575611) (lf 12953575611)) (node (lf 6510321745) (lf 8855337977568157040698) (lf 6510321745) (lf 6510321745)) (node (lf 8389566557) (lf 108861583835156) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 1106053) (lf 8523735135) (lf 7674737328758622568468) (lf 1106053)) (node (lf 811043) (lf 900827138461597726) (lf 811043) (lf 811043)) (node (lf 1630403) (lf 8264898035527627112476) (lf 1630403) (lf 1630403)) (node (lf 59930430971941) (lf 9150485886046581620800) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1171595) (lf 3490073) (lf 120957285662756) (lf 1171595)) (node (lf 101716168319113) (lf 1135002772938129454) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 9298122869240100470812) (lf 1695939) (lf 1695939)) (node (lf 132506789404901) (lf 7231763262812585050120) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7822230220957885309060) (lf 3293515) (lf 8191291225207982391364) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 1080980471888609364) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200348022960848916) (lf 9150368779262130241576) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1135037413930598572) (lf 8117234002149041668108) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478164998020038557708) (lf 94567328669740) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738221977645) (lf 6420178589958019465240) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890978005) (lf 9150666019036560490540) (lf 123709890978005) (lf 123709890978005)) (node (lf 8121131061) (lf 103363622961166) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 8523817025) (lf 8560289130689348747284) (lf 1089541)) (node (lf 95119098552483) (lf 878296496611885096) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276495052932) (lf 6641611578635998052380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134705812644005) (lf 8486529204579442917448) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961593105864873598982) (lf 3375401) (lf 130855037943876) (lf 9961593105864873598982)) (node (lf 1342130966160048162) (lf 1144021519816441908) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449731143) (lf 9372026939125384740892) (lf 7449731143) (lf 7449731143)) (node (lf 136905372803241) (lf 7231862342004387381256) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10330428896601853558792) (lf 3391835) (lf 120959567364166) (lf 10330428896601853558792)) (node (lf 1368215) (lf 1080987068958376032) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 9371810772940340330536) (lf 1761367) (lf 1761367)) (node (lf 131407411994799) (lf 90169349013516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14832607389) (lf 1026927927625547800) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665325) (lf 9297942723055982067736) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701855) (lf 9298194936729743179822) (lf 69825498701855) (lf 69825498701855)) (node (lf 16443416757) (lf 8560172033800502018062) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 8117414153830718210074) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 878297596391964716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 9150395794262824747036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777123) (lf 8855464099248444571744) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10134659219) (lf 3522869) (lf 1900648) (lf 10134659219)) (node (lf 130303739076749) (lf 900827140743299136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8264952079822667284510) (lf 1712209) (lf 1712209)) (node (lf 876643) (lf 107761266884616) (lf 876643) (lf 876643))) (node (node (lf 32437673631771) (lf 3408231) (lf 8781641085360360095824) (lf 32437673631771)) (node (lf 16711622837) (lf 1144039662764933220) (lf 16711622837) (lf 16711622837)) (node (lf 8255152219) (lf 9371954888128416448552) (lf 8255152219) (lf 8255152219)) (node (lf 7584211025) (lf 8191237151226128269324) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671579279) (lf 878297595318222876) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808194401697948) (lf 8265105198911463276568) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699579599) (lf 9298122882434240004148) (lf 140202699579599) (lf 140202699579599)) (node (lf 16980599019) (lf 7674539170375017906196) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 107763145932836) (lf 13355835527)) (node (lf 11745419427) (lf 1116999921515298860) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147913) (lf 9150449837458353291292) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 9372026979807314968678) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801187861) (lf 3440961) (lf 8781541995173441486908) (lf 46732801187861)) (node (lf 104465350049934) (lf 954873085252239432) (lf 104465350049934) (lf 104465350049934)) (node (lf 6107619411) (lf 9298122870339612098590) (lf 6107619411) (lf 6107619411)) (node (lf 13429788193594314407980) (lf 127552476479496) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 8043618172539944263818) (lf 3506547) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466222637210) (lf 1144052856904466556) (lf 104466222637210) (lf 104466222637210)) (node (lf 9224371956933029675162) (lf 8264979109117012951084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 958547) (lf 81373390077966) (lf 958547) (lf 958547))) (node (node (lf 1581215) (lf 1035913685531148316) (lf 1581215) (lf 1581215)) (node (lf 12819325103) (lf 6862900449926877265948) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 8412670162993851039802) (lf 15101321425) (lf 15101321425)) (node (lf 68726792364093) (lf 122055723565076) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 114359142055956) (lf 1597573)) (node (lf 124255955353763) (lf 1008913529518686238) (lf 124255955353763) (lf 124255955353763)) (node (lf 55531042054213) (lf 9150341751067296202780) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 9298167925027583557696) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 147337511018500) (lf 3244315) (lf 130852890460196) (lf 147337511018500)) (node (lf 828755251310133384) (lf 900827139937992756) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794243) (lf 8855446047466539712540) (lf 1794243) (lf 1794243)) (node (lf 132506789404873) (lf 7674512142180183867400) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838675991) (lf 3244369) (lf 127556503011396) (lf 5838675991)) (node (lf 1098981675520925860) (lf 1144030866671910996) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785941) (lf 8486313014205142695976) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826572574823) (lf 84671790792716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14832345243) (lf 711652313336627224) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311917) (lf 7895918115857467949080) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218709) (lf 9372062976718496792620) (lf 139103322218709) (lf 139103322218709)) (node (lf 7852564565) (lf 1163278) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630585349) (lf 8389599345) (lf 90170288537626) (lf 4630585349)) (node (lf 125905692565667) (lf 878307491728326696) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883271) (lf 8264925057125391384604) (lf 56630687883271) (lf 56630687883271)) (node (lf 130307497435301) (lf 9150620998433449492552) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171597) (lf 3522857) (lf 122059079008326) (lf 1171597)) (node (lf 1417261) (lf 954870335869190202) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 6641584558137745408030) (lf 7449731087) (lf 7449731087)) (node (lf 8855486620552901755048) (lf 114358336749576) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1261038683667218440) (lf 3277149) (lf 8191345269503022563398) (lf 1261038683667218440)) (node (lf 3825639465) (lf 1135030259721961539) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 8486403086197690269736) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762366017742) (lf 114358605185036) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 121508719730829) (lf 1134990678310223896) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 8264952076524132401176) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 8264979113515059462196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 136905641238713) (lf 120955809267726) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1105927) (lf 3293443) (lf 108861986488346) (lf 1105927)) (node (lf 8412526040113757855876) (lf 864785695783780396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 7379535384781250838556) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 9150621011627589025888) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 3473719) (lf 127558113624156) (lf 14161207443)) (node (lf 129753983254668) (lf 1008913531800387648) (lf 129753983254668) (lf 129753983254668)) (node (lf 1513271052884099144) (lf 9297969747952281223198) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16846266603) (lf 7674737322161552801800) (lf 16846266603) (lf 16846266603))) (node (node (lf 32437673615379) (lf 3178861) (lf 127558113624156) (lf 32437673615379)) (node (lf 12416524441) (lf 1135033563021803622) (lf 12416524441) (lf 12416524441)) (node (lf 6107586587) (lf 8855473075661373751336) (lf 6107586587) (lf 6107586587)) (node (lf 7584161873) (lf 8560181039900245147660) (lf 7584161873) (lf 7584161873))) (node (node (lf 14966579351) (lf 878304192388087836) (lf 14966579351) (lf 14966579351)) (node (lf 4362592315) (lf 9150593950447406153752) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 9298167918430513791028) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 8781343814799604269076) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 120957285662756) (lf 40134926082057)) (node (lf 15503515783) (lf 837765197531136046) (lf 15503515783) (lf 15503515783)) (node (lf 936859236700815496) (lf 7896107269240841109532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500754985) (lf 9372081028500401651824) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516071190675) (lf 3227973) (lf 127555966140476) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 1035937878545055816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 9150593953745941037086) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091627) (lf 8560280116893024223240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944730714125) (lf 3408249) (lf 15944730714125) (lf 15944730714125)) (node (lf 137451705688218) (lf 6420169582758764707864) (lf 137451705688218) (lf 137451705688218)) (node (lf 68725718605909) (lf 8855301941074556616748) (lf 68725718605909) (lf 68725718605909)) (node (lf 1666398940121808978) (lf 81373390077966) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 12953297049) (lf 1116978478823964700) (lf 12953297049) (lf 12953297049)) (node (lf 17114325167) (lf 8264852999531353325596) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 8855446063959214129210) (lf 7181492323) (lf 7181492323)) (node (lf 139105067049149) (lf 7305757411287486660628) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 548869) (lf 1139548161054703836) (lf 7305793440084505690132) (lf 548869)) (node (lf 1843353) (lf 1144021518205829148) (lf 1843353) (lf 1843353)) (node (lf 12953575613) (lf 9371657643955939688476) (lf 12953575613) (lf 12953575613)) (node (lf 15504007331) (lf 9150611983537613340730) (lf 15504007331) (lf 15504007331))) (node (node (lf 11342520455) (lf 3391763) (lf 7305757420083579682852) (lf 11342520455)) (node (lf 57727112224777) (lf 954870335063883822) (lf 57727112224777) (lf 57727112224777)) (node (lf 647235) (lf 9371846795140289593372) (lf 647235) (lf 647235)) (node (lf 66527500738633) (lf 7231754255613330292744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136316053) (lf 3211591) (lf 7674737355146901635140) (lf 117110136316053)) (node (lf 11363716797751741415444) (lf 1135017070347386952) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1744981) (lf 9298194927933650157598) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 5682263784414951669772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51131384569883) (lf 3187075) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 7895909108658213191704) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 9371909854331165917228) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056403) (lf 7305604285601620901902) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1204363) (lf 1148555359906676926) (lf 122055723565076) (lf 1204363)) (node (lf 55528357437477) (lf 1116979578335592478) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 7379472334386467536924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497681093) (lf 9298276011418640646208) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 774704907278172292) (lf 3490077) (lf 108864805060676) (lf 774704907278172292)) (node (lf 3154485283) (lf 1026919680415924276) (lf 3154485283) (lf 3154485283)) (node (lf 1053962173398139018) (lf 8855464061865049227292) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 136905372803301) (lf 84671522357256) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14429642899) (lf 3490133) (lf 8560289157077627813956) (lf 14429642899)) (node (lf 319511) (lf 1135024766928781398) (lf 319511) (lf 319511)) (node (lf 134704470204565) (lf 8264979106917989695528) (lf 134704470204565) (lf 134704470204565)) (node (lf 110621361578709332567638062) (lf 8117261023746805940236) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 121506572230797) (lf 878304192119652376) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570745373) (lf 9297870665461944008728) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008927827197329564) (lf 8412553062806469427246) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16712114389) (lf 130851414065166) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 4630683653) (lf 8389402689) (lf 1261594) (lf 4630683653)) (node (lf 125906229469349) (lf 1026927928699289640) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 7379508363183486566428) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074083391570215076) (lf 8855446078252865290324) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1712269) (lf 3326251) (lf 120960238452816) (lf 1712269)) (node (lf 7315365933) (lf 1080966174479351866) (lf 7315365933) (lf 7315365933)) (node (lf 14966972615) (lf 9150341752166807830558) (lf 14966972615) (lf 14966972615)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876937) (lf 3514795) (lf 120960238452816) (lf 10268876937)) (node (lf 8120705081) (lf 1080989264223535204) (lf 8120705081) (lf 8120705081)) (node (lf 122060220809366) (lf 8265096200508301541416) (lf 122060220809366) (lf 122060220809366)) (node (lf 9372022478413690945710) (lf 129751768203276) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52228882915343) (lf 878288799225069596) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472861) (lf 7822257240352062128152) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862871) (lf 9297996781644673400884) (lf 140202833862871) (lf 140202833862871)) (node (lf 16712007864) (lf 8560280120191559106574) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 122056126218266) (lf 2617368583)) (node (lf 3154436131) (lf 1008913530458210348) (lf 3154436131) (lf 3154436131)) (node (lf 44535120437257) (lf 8855274910680699322396) (lf 44535120437257) (lf 44535120437257)) (node (lf 1044962122311188646) (lf 9372063005305799114848) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 29138736029715) (lf 3440955) (lf 130856782774366) (lf 29138736029715)) (node (lf 4228243471) (lf 1080971125838446656) (lf 4228243471) (lf 4228243471)) (node (lf 16174948559) (lf 9150422816960100646942) (lf 16174948559) (lf 16174948559)) (node (lf 62129722712165) (lf 8781541966586139164680) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10404369013426501148690) (lf 3285391) (lf 130856782774366) (lf 10404369013426501148690)) (node (lf 4094124059) (lf 1144046256076603504) (lf 4094124059) (lf 4094124059)) (node (lf 16846135515) (lf 9372080988917983051816) (lf 16846135515) (lf 16846135515)) (node (lf 1085498367919587536) (lf 120955675049996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 122608365592719) (lf 954848892238331932) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 9150620972045170425880) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051153) (lf 8265006138411358617658) (lf 53332690051153) (lf 53332690051153)) (node (lf 2072701) (lf 8117306064141126238228) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548883) (lf 1139544861982818492) (lf 8191237155624174780436) (lf 548883)) (node (lf 1335331) (lf 837756401438113822) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 7084306414808068325404) (lf 581699) (lf 581699)) (node (lf 59930162520133) (lf 9298276008120105762874) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 13490266249) (lf 3408153) (lf 8117459195324550135844) (lf 13490266249)) (node (lf 92919941079177) (lf 1035935128356700206) (lf 92919941079177) (lf 92919941079177)) (node (lf 876611) (lf 8265105201110486532124) (lf 876611) (lf 876611)) (node (lf 66528037642281) (lf 8559919828922833928200) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822230220957885309074) (lf 3195211) (lf 8781541999571487998020) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 1026937272601968724) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 8855211866882985787432) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135039063399416036) (lf 7305577262904345001996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 51131384569869) (lf 3539325) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 9150287705672744402968) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 9371954890327439704108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389599349) (lf 90169483231246) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597587) (lf 8523849793) (lf 8191345242015231868948) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1144001176099864606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404162) (lf 8855211860285916020764) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307766132933) (lf 9150539933640156676168) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1216014782356905990) (lf 3490079) (lf 122058944790596) (lf 1216014782356905990)) (node (lf 3959808035) (lf 1116999922052169780) (lf 3959808035) (lf 3959808035)) (node (lf 7449747535) (lf 9298194926834138529820) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899561) (lf 8117261021547782684680) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7895918115861830975622) (lf 3473751) (lf 8191291226307494019142) (lf 7895918115861830975622)) (node (lf 1515671) (lf 1035951072684589152) (lf 1515671) (lf 1515671)) (node (lf 1098995421161226388) (lf 9297996775047603634216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14832345237) (lf 1008889888743620632) (lf 14832345237) (lf 14832345237)) (node (lf 106115557187765) (lf 8486258962213521129496) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 8855446057362144362542) (lf 1826911) (lf 1826911)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221568645) (lf 7584096321) (lf 129752707727386) (lf 13221568645)) (node (lf 125905692565637) (lf 1134999474403246120) (lf 125905692565637) (lf 125905692565637)) (node (lf 7896134315035445444742) (lf 8412526031313100505116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208337187768711561254) (lf 9298276022413756923988) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 1812111379) (lf 3424565) (lf 130855843250256) (lf 1812111379)) (node (lf 59927477723149) (lf 1135009370007896122) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 9371720695450234617886) (lf 14966972559) (lf 14966972559)) (node (lf 7449960547) (lf 8560136001704948105224) (lf 7449960547) (lf 7449960547))) (node (node (lf 828746454143238280) (lf 3457381) (lf 130855843250256) (lf 828746454143238280)) (node (lf 12953526453) (lf 1135032459752079460) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 8855446054063609479208) (lf 1794139) (lf 1794139)) (node (lf 62129856946257) (lf 8560136003903971360780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777399830) (lf 878296495806578716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139100905906333) (lf 8486340027006813945880) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699612375) (lf 8265042163909842763828) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615675) (lf 6936669407425293664276) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 8191345245313766752282) (lf 13355786375)) (node (lf 11342766243) (lf 1080958477897957420) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147973) (lf 7379562406379015110684) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 9150666049822886068324) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46731190542357) (lf 3350935) (lf 107764756545596) (lf 46731190542357)) (node (lf 11142328850567594819598) (lf 1135014321366990912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079633) (lf 8265096195010743402526) (lf 16175079633) (lf 16175079633)) (node (lf 68726792429613) (lf 8560226073697495678984) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001528627387) (lf 1144050654123114616) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070875) (lf 8855247897879028072492) (lf 14967070875) (lf 14967070875)) (node (lf 132507124957392) (lf 8560280119092047478796) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302681) (lf 1008913529384468508) (lf 1302681) (lf 1302681)) (node (lf 12953575599) (lf 6346391615862070296604) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 9150485882748046737466) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8389501021) (lf 114359142055956) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 1138821) (lf 8523604031) (lf 108861583835156) (lf 1138821)) (node (lf 11208532131) (lf 954870333990141982) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 8412471988117571960860) (lf 1728707) (lf 1728707)) (node (lf 57731139018789) (lf 9371846814931498893376) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 3522841) (lf 122056797306916) (lf 1269899)) (node (lf 128105521160357) (lf 1135014320159031342) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794255) (lf 9371909845535072895004) (lf 1794255) (lf 1794255)) (node (lf 136904835916005) (lf 81372987424776) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 3342667) (lf 8560226106682844512324) (lf 1237015)) (node (lf 134702859460757) (lf 1117009268907638868) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 6862999535715749363752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135039063399366828) (lf 8559955859918876213260) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10537361557) (lf 702645114081869848) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977629) (lf 6641539518842936737816) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218715) (lf 9298239971626505338924) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566565) (lf 107761669537806) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 872488965) (lf 8523751521) (lf 90170288537626) (lf 872488965)) (node (lf 99517145063587) (lf 783718703467708456) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 6862972507520915324956) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 8855464086054305038408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11745353871) (lf 3408169) (lf 114362497499206) (lf 11745353871)) (node (lf 1342130966965370924) (lf 864793392365174842) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5302181903) (lf 9298275991627431346204) (lf 5302181903) (lf 5302181903)) (node (lf 132506789159081) (lf 90169080578056) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1261021641035644936) (lf 3178845) (lf 122059079008326) (lf 1261021641035644936)) (node (lf 104465954029718) (lf 1117015862219309152) (lf 104465954029718) (lf 104465954029718)) (node (lf 1540282755446358038) (lf 7822320299542938452008) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 140203773485231) (lf 103363488743436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 103914386137229) (lf 1035935126880305176) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 6862999526919656341528) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938719) (lf 7084387492795500675124) (lf 52232909938719) (lf 52232909938719)) (node (lf 9298276040562678857908) (lf 8560181040999756775438) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 8560136011600552755226) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 878300894926897196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 9297969746852769595420) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 9150612004428334268512) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403094675) (lf 3359031) (lf 1933420) (lf 10403094675)) (node (lf 130304812884109) (lf 954870336271843392) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192783) (lf 8412526032412612132894) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007723) (lf 8191237149027105013768) (lf 1007723) (lf 1007723))) (node (node (lf 50029859676187) (lf 3424615) (lf 8560289163674697580624) (lf 50029859676187)) (node (lf 12953526441) (lf 1080990367493259366) (lf 12953526441) (lf 12953526441)) (node (lf 6241869851) (lf 8486529186987256873000) (lf 6241869851) (lf 6241869851)) (node (lf 7584194665) (lf 8560172032700990390284) (lf 7584194665) (lf 7584194665))) (node (node (lf 12819095707) (lf 810733704162213916) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401632412) (lf 8412724187497681911832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699579551) (lf 8486511179185817124916) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 84672327663636) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355901063) (lf 3260685) (lf 108862657576996) (lf 13355901063)) (node (lf 15503515811) (lf 1135001673426501676) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035269) (lf 9298023790048298139676) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454243913) (lf 9298276032309361573990) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 114361826410556) (lf 83417800140907063963435012)) (node (lf 130854635823270) (lf 963880284506996808) (lf 130854635823270) (lf 130854635823270)) (node (lf 6107586579) (lf 8412724190796216795166) (lf 6107586579) (lf 6107586579)) (node (lf 13429788191944845590572) (lf 129751499767816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 8043618171440365453450) (lf 3539315) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 137451705696443) (lf 5829873772398985314328) (lf 137451705696443) (lf 137451705696443)) (node (lf 1810525) (lf 8855274919476792344620) (lf 1810525) (lf 1810525)) (node (lf 1007715) (lf 6936642382528994508814) (lf 1007715) (lf 1007715))) (node (node (lf 1843359) (lf 1035935127148740636) (lf 1843359) (lf 1843359)) (node (lf 12819325087) (lf 7379409283991684235292) (lf 12819325087) (lf 12819325087)) (node (lf 15101305041) (lf 8486457139288823463994) (lf 15101305041) (lf 15101305041)) (node (lf 114852565098911132447113276) (lf 127553281785876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 140204511707358) (lf 8117504222524730900500) (lf 1138823)) (node (lf 1351717) (lf 1026907585788018718) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266882) (lf 9297915703657241051164) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 107598678076773038304280612) (lf 9371954901322555981888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 147337511141389) (lf 3277083) (lf 8191345250811324891172) (lf 147337511141389)) (node (lf 1044936279962468516) (lf 954870335466537012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925315) (lf 9150593952646429409308) (lf 1925315) (lf 1925315)) (node (lf 132506789404841) (lf 81372987424776) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5838725143) (lf 3260753) (lf 129755526299716) (lf 5838725143)) (node (lf 1098981675520925844) (lf 1008923977362178134) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 117112149942421) (lf 8855247895680004816936) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856897071) (lf 6936669403027247153164) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86322065875085) (lf 711652308504789016) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 8264852997332330070040) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 9372080991117006307372) (lf 123709890928797) (lf 123709890928797)) (node (lf 7852564533) (lf 120955809267726) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1409392645) (lf 8389599329) (lf 103364428267546) (lf 1409392645)) (node (lf 125906229436579) (lf 900827139132686376) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 8486285986010308657180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705543946405) (lf 9150666034429723279432) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1171593) (lf 3162411) (lf 127556637229126) (lf 1171593)) (node (lf 4094009381) (lf 1008908580441292858) (lf 4094009381) (lf 4094009381)) (node (lf 14027448519) (lf 6862945487022662680606) (lf 14027448519) (lf 14027448519)) (node (lf 9150634525732254580904) (lf 1114120) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1261038683667202056) (lf 3342685) (lf 8560280150977884684358) (lf 1261038683667202056)) (node (lf 3825639449) (lf 1135030264486920288) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 8855337967672552390696) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372026984762366017710) (lf 1146892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 1135014318682636312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557138589) (lf 8412526029114077249560) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664121374) (lf 8412553066105004310580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712106216) (lf 122055320911886) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 114359544709146) (lf 1006706695)) (node (lf 1368103) (lf 878307491996762156) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 7822257242551085383708) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 9150666047623862812768) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3506487) (lf 129757136912476) (lf 14161240211)) (node (lf 129754989961356) (lf 1026926277485690944) (lf 129754989961356) (lf 129754989961356)) (node (lf 1513271053890756686) (lf 7379535385880762466334) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040943843) (lf 108860778528776) (lf 16040943843) (lf 16040943843))) (node (node (lf 50031738740763) (lf 3195245) (lf 129757136912476) (lf 50031738740763)) (node (lf 16711622825) (lf 1117024658312331376) (lf 16711622825) (lf 16711622825)) (node (lf 8255135771) (lf 9150620980841263448104) (lf 8255135771) (lf 8255135771)) (node (lf 132507192107241) (lf 114358605185036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095695) (lf 864776899690758172) (lf 12819095695) (lf 12819095695)) (node (lf 4362592303) (lf 9298167903037351002136) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 9150620987438333214772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 90169885884436) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205143286557491204) (lf 3211535) (lf 122056797306916) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 878304193596047406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560226109437932765320) (lf 8265042150715703230492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 57731273269289) (lf 9372081032898448162936) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 99516339626131) (lf 3260741) (lf 129754989428796) (lf 99516339626131)) (node (lf 1482805) (lf 1080973871060746312) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 9298167906335885885470) (lf 14698602707) (lf 14698602707)) (node (lf 132507057873069) (lf 8560289124092278980616) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 33537051025429) (lf 3449251) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 6641530511643681980440) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 9150449846254446313516) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056437) (lf 8191020979543525720078) (lf 2056437) (lf 2056437))) (node (node (lf 15100780697) (lf 1116999920441557020) (lf 15100780697) (lf 15100780697)) (node (lf 17114325151) (lf 8412426952121298173980) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 9150593969139103825978) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527069) (lf 103364025614356) (lf 139104664527069) (lf 139104664527069)))))))
set_option maxRecDepth 524288 in
private def p37686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c00b802714362afc0aa8f1d2092062c7e6810b06260ef481b82c114c92ac620384090416128c10085a903ea081404b80170936009c46a837d075e177c92f877f02164afc9608b3b140226f455885e901da3fd2960d2a90b0e1f0c59b52bf812e024c04a8f9f1e82412486d8ff3038e05f44e152bd82aa411a506c17d02fe3cda4ceca0d133949ee04a927a90db25e443652bba4da27f295cc35b256f1acc3e3503fa07e3c740c79048a56b4ad44ed839113994ad61c983a714b14ace17a827b0e794ac64c4895ea55f0b2486b52ad86c2469a955c0951f3a0ba486c52a993da20b450252a78f4e28be35a91d8941f05541b543e387ba0f8c50788d5145d4a9691e8ae8a547156c0e38162958f213c4238ac70e162b3a950c1f70406270a47dc98911f54a7e04880caa53b058c44c8870a52f4a5c04d529b8d72479294cc4f90a914a5e210929590f623bc48152939282261c48c529181260254276808f0195233e4bf88cea51f03cc18248e39322238a53ec3dd07be29f2946c3fb05e93f460c28fd0a5171a7c1395289812e0edc8fd5287a19642fc22c90b084e709cc3335285a44a0c12479c8f3080949ee1f7927aa50718843c5523fa47e0c12940c35f242d49fe076927da4560c1293dc27105e9498635787c096df2d7c5b78837166d479e1f38155069a04648f3524186824902908c35f0f461ad43e04b318f0e202a572c3fd0e812b6e56d8b3116be21345724adba42249844248adaa4c3212c4268b30a48f1eac923524b8126492a92dc35724af0fcc20551e3a4ae478a5b3d25b109220cc5b3519f85120ca48cf88b4a3cf073c19491e71159495e92b9260a4f3063c8015277831a3c9a936c9ed107e280246ac3f924d9219643288d4a4eb1f4c40f527393be212c4fc4a0d81da2832938c3c1069e49be3d7831e91af0ca43dd88d7132225ea5b1cb63108220f45724b6396c6212c57648b992da22e2936c09724d71f7c1be526981260b7c0498029002e1c24933c25905b14996385880ca4c703d42c281551fb14986578884d1681497e92f8b4110522cea92fc83f10662dca928c09524a149763d5880aa4b72cc44188b40a4b304f44c1c8631305495e419883515b54956354925389da1dc2928c73305f1493e04b9230a49b1eec45c896d130149261a7831ea477492491d524b8e160b7a924c849106621345788a5d15ca1f4c3858808a48f1c1c404524587820f2c52e884d14c9490e1a58795044a49063dd8303247f23344be523da4762cec4208adaa47720fc4268aeca473299441f8a76a46f1e144034fcf9f9e061480052358f5e202a919c17d1ed922464bf8890a4630fb41ba492f925e25664b68958a45f1e94911832d0f8148b63d483550f8148ae9128138a4532634447496f911a04e2433c86712de1df2913c4a3036a169a912c8cd111d488e2ff8666919b263446652218fbe208a90fc86711ae0ca24a9c99112a5487609c921b8652467c4465219880a22444bf88f4a42f1e8c3e052158fa61e2a909c7b3064123c64788404a4232ba44278b36912b04bc19b486390c62252907c7df0f15293e0498029002e096412b83cb05bd290e5278a3b108e290a904c0932412483616082c31e8d482e5b58b6f105e2ba2904c093240f42041648f2ea40b211c5b55203844e0a22900c953132222d28ffc2c923fb1b3437a4929932224a217dc7d310410be617c833105f5053e091814e9a47085c13f488b92ce222a68cc4f90a5d203e2b48172901b203c3bf880c981f303c68c838b1a4547ee3ec837aa3f3048c69ac4f90a8d181e13b86070cc934ce3bf87870a5934c669a8d31106634ca8fbce1f1cc6212c73351f59c4239e44178e7aa3e706bc29185a6a3e31ec432051ef87e6208a1aec35d054525864b088fd92f223f28f6c357054647ae198840aa3d30d6c3e348c980aa10ca177c2ef065223248f3c97f11b5114620a8450a3cb0d7c3e351e396de2cdc41d8ae8854b0a948f0c3331049477e39584a709fe173c3ee85338a8e0ccc411452b8a561e0c29951dd8efe1e1c29451db824a4612152c5470f0e207a150c2a1065a0a928ecc35f0f89475e083852ea3ab0d843e351d386c21f128e8c27b239f17fc33251cd8f4a1efa8e5c12b0bae0ffc8e4c5470f0e208a8d4c463235122fe4c388bea38f1034309803d0845471630986f2a38721dc8e0c967127946fe206861d084546f6206861d0092108a8ddc4fb0f15231601d82870101217e42f88c4a3731b6425351b78846216642c88fca36b01242068423046646ce48088b3928622ca8d8c56b0f1546be3b086d90e2146b68c782b491832624460518fa31e23028d5c56f094d46a60328080a34f1e8c3e1492b8a6e1df449591a5931a25c242cc85910ea0272482c9871209468e458898910d5468619488cb233f264446b519d917e261c438519b80d202c28ccc3ff0fa6461a8cbc871232b261c43e5193828a0cda44cc9871131464644d918f931221fa8c6c963128621e28c5c6150de546262798536a30f1734411518584e60cda8c1c3f906f946061fc87df06f145fe26880b8a2fb08e41248032a2f71ce48bcc27b0cd145de8bb8e730d0a357a8bbc66d0ce635828bac2730cc91a9613986a50886199a8b9c33b04560e5418151718246151a8b7c5fb0c99090e11a824300652f0e19d83451785) (ReplayFast.packedGroup 6 0x22f647b88bc912f23dc44b488792fe221a430c8ef10c1231e47788c6914723bc451488591de221246fc98911bd21564c48854916326244584931928e24c2493c947124d229e4a388a6928725b44a74941931a25c22b0c98d0ac1034e4c680d2926b26344a648e5931a2392454c991115124564a1899291db250c476485792f2215a484c9791211236e4c388da90a7261c4294913930e25023bec9770ef924464ba877c921f25cc3be4561926a1582249c91309252436488849291bf243c24948dd922a124a46dc90d09250ca646f832891b32374194488791b60ca242dc8d90651034e44380d28027216c009485590aa004a430c8610025217642e801290af215c009485390a6004a4b0c40d08d2184c01e8960a33712dc8cd5261809e10ca5b9c50116e548be1af92608d2f1a5c917480f812e203a0bac09702e905c604b817082ef025c0bb4179812e05e28e3c469238d115620a8454889b1054226517f812a45fa05cc09501712f0e1a38bc282e7025c0b94505882e1412053c093014d45ce3cf917288a71054229444f882a113a305c4190c1510be209842e886b104c21a4433882610ca9adc41326b54a9620992a487c70f841f148c9882623229b0c5070b4d4a760be80cf253a02829afc33702920c3c085535d91f621aa9adc05b0a4218fc21a53598992129a99ac56726694b8e04a92e2a6af125c2d34969928625a29aac6230c661e2a9a9c413090610ca9a8c8150e4d4b2626785630be64b229a7c069081e21ac43f890700fe020405780b1087e04741f4826326954d3602182cd0c3a46da036c06b00d91af632486bc80db01b419b534ba5b601fc8cfc349233d1be630686f8a69313342b185f30bb54806900828892c3108c4b086f2a68f1164021934309b94d1601b934490df23bc4375345a67a4d0e48d934190e6026a99fc45f09b94cf623084dca67712243fa858ea673019496d51a586521df48d288d884bb0a5c19b425584ba006c12a4359869e0d64085533789f615d299ac5650f150a6e14d833691c30ca447b88e09137262444d5333805a0442360c6c30d8217fc3345331809a0a6412e4431882610c2997c86b10e72624439532d848a0a82995c417094d41be209805b0865259e56e8af310662baa49ec93d12ce23fa7b6c5630b4d3ca68378f6d030e3ca2837c183031e41ba971c1d525c54ca63ee88229acf1fd437a4d659aca354c4198d66a64f0fdc1bc53258f1648a420c84a692af25fc4ab532382ca003415c532189f21e2a4b8c9710ef94c7e028819f01ae044a98ec02304ad4c6e0118252915f251c4575319882611e495253178086184c8db531590321e2a989c58d12bf24e448d408592be262448d4083810a0004041530f88264c3c2d253118a42146c914530f8a42146c983530d8ec613c2444c97911114c2e0678164925b25fc496530984e20bda960c56325814c1e25392298dc21b7c3c54925a4522492982c1af0b4d4c0e01784a6a60304c408652ff903a177a97ec9c703ea278297dc7d906ed4be620c878aa5ef26244af86f4a5eb17a42c752f38a460432978c357081523ae4b388ea90f723bc43d52ef828e043249cc98912714bb62b185dea5d717cc0d985630bbe169c2d4881925d31eb440452e78826015431b8432a5cb025c971c0d7101d4b8601b92dca5bf00dc04e52dd89164b4a3dec7bd0f154b6e01b8080913f259c44f52d980de11c422852d785ea1d1a96ac21f05b94b4e967809ca5a31fd4167818f0dea463404f52cfa31a1bd2966d23d22fd4b2e32c846f08a14b260f085daa52f010c94b52c7804e0064053426f882a461419b845108a609bc24d84c7006614042a352a580b2148c218523d83b6077c19b496384ca45ba2f0c94312c517762f084970bb9488624c84a10bb5482e398872b094d2dce093854696c70fe49104af186be0a8a55bc353063d283604b8f36933b005c013817b141a267455b830d0292042a55bd23d257e2ac45b98a1102aa2bb446a8ab7159e21045654aeda4162d8c576882915e12dce4ce8a0d02f6005c01387c3062e1e9c0894b63906a21045b94ae996c62ba45b5884516bd48f695f92c7012643440c28f3e90fb01fc43e898710d14816952923d240a2cda963c4a302f64b160fb85a8a5871ac4387499da57e05ec55884a3012602549618f011e1206047a085a90b5617cc7a181c7258a025c04a87a70f860cbc195835503d20d844ce52c583ee28465088a2b1082289a961d2bf02fa3fc2960c5f30b51245e48b8492a57f025c82352bd91f6246a506c097141a411a852c043214702747f4c4db1f2b21ec47789229e6f0fdc1ba4a0d81263cdc0bd84a30b5217cc5068ab1012a07dc7ca81831e023d0c0e38a11073e28aa7cac4a30b52081c0fb85f30b562ac400b8027012a3e548528fe9038e042c2928a1114562104513903f86aa1f0a558c4a30126082c10085a915624af481f8f37a146061c0c28f36a1473d040c190a2a07f025c049903ea57b2ac4100820b14024aec954926d86b6495a558c20b094608042d48205002e009c2048ab113da2804936899713fa1f0c3d387a9021a279c4eb925f8b0603cc7f94ab19562082c25182010b5207d4102809724be4afc2c38a2b257a2b3a95fc0970126005c0138f41209205f47f9810b06260ef483e82c114b20554505525f812e)) (q (ReplayFast.packedGroup 6 0x53260cb81d926cd531e1078854a80f1c5c38887d5280d53163179362a80315bca0053bf858208449df54c390ae21d2a60c62f275552fe36e86db0a4252f628d878aa977465c9d954b984222152a5bd3931231248e4428922a96b236c48c54b1845e52c2a59c759296300eca148975295f21bc49154ad90aa034e069885aa9571b343ac8065095625d448d8919123a4ac4482886d0de6525ea4b8440a94b12aca528976a95318f49a954a3a5f605e2117c86b10d222c4482822f0cda1102a4ec211045d502e2558037293a502ca5154a792122472a51c06510d6241ca5154a580ca026c4388875120a21b4a51c4410cf24ce2a50c6cd25621bcaa4fc6f3231a0272a4ec03712ea526e7ca809ca933155c46f54978ce646a2301c4150c0617fc019845308a2131c5b95473882a51caa4ac4c708a1524e126810ea9231b643a1548f910a245a9c1c055270551de3d99476a91b035419b548b8846240448188b310de08bc0058080a913120c46454878fb20de28d1d1a3045d46ce8d9822e85df0f9417753f5896a4fd29d2d3a50845521647d8422a90717fc3c554818ada15aca30547f91c22612a3ec275043951ee36688daa8f301a425b80ae921b24244865301807a1084980807e925715542a9803d08ba10fc03f811d12554c06283930092571084211843f088214342fd892aa707035c98f9383014d51de126831ca8eb1b3446f541388f2504aa39c4c9260d0ad636682b4a85b05dca168172a8e30ba48cd546f866a0bdaa36c5a90b4e1eb43ea878aa8d71f7ca34c3f91041519e1fb8176a783011c9e0546589f214b2a31c5730ae2518631386390f15517e44f8012a8bb11c4952429b8256152a149c2930535516e25c88daa81b50340505459883a2b82a2bc2f105e60cdaa2ac51d2811514e2808548a8a3133c253544f894e05dc3f08376a89b21ac4399364a8970364a24c53d0a09511e11f8032a88b232c18140738da60ad2038c07100e60cdaa21c05b0ae615c49b78434a6d312d49b449278aba157c28b8911924e2442a20d409094d4806132920112c550fe0118258a87b487c45a828ca8371054a0d543b82860cdaa1cc079066d50de1fb8376a86b02bc8cb809aa8671ffc29285aaa8631b648d5c097235550be2d58177285b0fdc97d542b8c7a4d8aa14c287235125c61648970a84f017c03f54258086184ca11d40d013546de26491b6a84317a42c5541f8c5e2322a0ec2d500a6029aa0dc6d926b1506694a936ca82f026c4458876a82b1ea481f4979838e25e2a09c62f24c1504608587b50219503e04e940da52a108aa05c8730139502636e94078db61e2aa02c10b021a1ed418e54038fce153c2c8540183b205ca9ffc0cf02fa4a8a9fec44105c619243a053fb8fce162a9fcc2c126f71b4c108937aa7ef4cd43c586dd094d4fd636988dea7e7183421153f18826129a9f7c76f0e214fb61408080a68b1b64264875f26894f2e25d93caa7d7036428253e9805a095a08ac63d20dd043e08a8019021d4cbe96f932f25b54f9e15e809ca7cb00dc14393a326ba4b6a9f1c1d501714f86313863908524cd42d593df8e02129a9eec5710f154f6e2fd82650c9a1e749ecc955126a187a9ebc70f26571ffc3fc933526561e2a9eac1d526f94f4e02b8257005a04329e8c3f525f54f3e0c5850f252d4f3647d886d27434e8496f53cb838e02ba9e4c56d0f154f1e22d93c2932321e4438885f232a26429e2c4710c7a49829e1c61708454f062878420a77f214c9dd53bd86a20c7a9ddc87101414ee602d863d08694ede0f580b8a76b0fe43ef8826a50718b4941490f8c3e250c48753b3897a4ec617492e292b3126438848d992b223629d7c7e70b214eb6306871090c31034032845d10c2240c21053ab8db21d7c3885193829a464a9d4c543025d4e9e43d809aa74b241447c53a38c2e11a421153a18086117499c939f844e108a9cec6390e2a1eb421a5341a682241a9cdc7ad10154e664828868a72f2184481539590be0ad2993c7e3264d04a6092812900654e4e8ca80aea723075c0bb837725f61e1c3bf852f0b5546b63f386f6816b46b405a538f8f6214c2375c6eb0b214e3610882b4a7171964226538991f2155c46d51ab899a46aa9c3c7b10c854e16366821110c2245a9c1c10d0f6609341a9831ca5d713349754625843218929c0c94112a94dfe341868501014df60cb9366a6f70ba415a53798aa2245a9bbc21700654dd628f878aa6e7062c01f80a0a6e3016421a52cb832e4b2a9b7c62b0c7e1e2a9b6c50f084d4d7e02b935ea6d7155c98553698c9611029b3c0d702e54d9601b809aa6c701642918434a69b11bc952534b89924d1632c8740a67f156c4bc533d80be02ba98bc14102920cda97fc4c9089d189631286550c154b8e02f80b0a59b132c03a80b8a597035c086529d8aca159c315878aa4831f7c1fc83768013071c9518009015d477e016810aa3af17cc2b184cd0bbd46de32c8450932701d447749918162002c15a498d806e4d2a4c4c0952599261e39891de92ff010c8db4979807e4a724bbc4ab268925d6255933e92e712ac99e4971881a4c5a4b6c7952481253e206934c929b133497f49478f6a475a210c40d084110962068424884f1034213441f881a107a211c40d084511062078440887f103c21f48f7832e4b8a477c4c92595) (q (ReplayFast.packedGroup 6 0x582e10b935e8c9f17ec3275609878a2032b03c4d100ea197c2285497807a246c48c891d11f62414436949708455816257874f09bd580e101941ca607025c2b983712605553e25b954eac0311cc27885c7271557fe25784dc921f1b1c368890eabfb1b64a7c9329094d564623295832b2157ee31882d527554ff60349195120a4ff405848dd8d9a0b1c1b3849311ba227c42f8165001a5502afcc2ff06ca1f9c1ec55f7810a1bcaafac03d08ce1082af9c043084157c623c9260abdf11b4217554f920a4654034954f015e14d4ab453e588d2017c9f255ed89421bf42d555eb80ca11029b0c17b26c157a621095e7927a162aaf2c12b0a8d54163188716a74f11b421847758b1e4e9c49f45198f5a14b2177c2ef0571145628c87750a290c9619f9504827f047c8c44137827e0c9409b543980ee50e2af1c03f01363e54abd55e1801221c2aefc8150e4557763ae84e0abb7119c02f84b110e221d48ca886d016202bc040959702320fa413183492439576602a8434abaf017c25894cfa99e01faaeac06508ba01fa031c063243d574e25a843eaba300b400d8110a667015c999825aab9f493414455cd814a0b7aae5c6870f75145e2798516ab93537418355c786ee05daae2c91f09b54f9e43993e69fd33fa404d5359882a4d628d2c5fb2349570e03a84cb089d4e2e264938aab83048c2a45303a60605daadfc46709b556f600a943ea86f05dca1b8172ab77015c08895b9805a0962adbc6b7054156d60278434ab6712dcaa755b18962136aad7c1c7267956b60c4809aab570b2c05055a9a1fe187487755a78b3a1eb440355a58b9a0ffc41255a3837a029aa4ac549292a151a71ec34d0232221a6b4c39b07420e3c6db4c259ad235ac6108381184935ae6b48385071635aa69ece3d1a8219d469e4d7380be4e4c0404cdf838e0d9c66f4d69984635a41cb8d729af306d41eb4d71ab4636046b883811af1568ead18d73071a35aaad1c387073235a2ad0d5a12256119c88455a188ba1184888559f871625b2acec4392271566e0d7852300b2044aaccd2bd09b5565e233803d00fd561e021809ca20f12c4058487d8962017c43e80b09da7561c8838ed2ab2b246426f40099132465425d8008ab2721cc48d84dcab23184c2328422ab1f188499a54238086508aac6c1270065562e32f8454ab13012c02880caa20f11a42319106ab0f119422f846b1da137c61d2838b1be1318e6558c4f071a318aac2c4b109b9560e95e84dcab03011c2105571871a328269dd5711a7555fe432898e9c7b1a3c33c8e3c8cef19dc34686911abd55f60218859084155ee25584dcaaf3017c040557780ee1142abac057021525fe206897eaae7118477a496188ce2582951d1912545523602b948d021955c6ab895730d221a0c6ad5573aae235843458e6eaae31a3434986871ab138e603680909c6f0a640654d3b9a7638e471b86891c7d38e6342868f1c7134ee69f8d410d0234eaab7c871013955b636384af11b555ae0e085350b8155a60e085daaacf062ca9f9565a3861632ab1c91b11f64f02ab0c551095a237aaafc4430e8d557643a887311fa246c21084db0a0e17942d6555b89624cf2aacc0690881555e8e08592aaab20542df555390f625aa967d2cf014155460ce880eaa9f01a421f554d8ade07642ed554ba6d603ec1c68590aa9324f42c85547927a1632aa2cf9509bd4e469c88172aa8700dc02f92e3015e4b6c03f83e90232098c4c655418d9a0ae2a9fc03f0316026a365c065087d1b2601e840d0aae246c48c891d11f6237c8ca886d08421b2436580af00fe020428685091282070c0e2834904c6216aa9ed2bd084154ee0c295398086026a375c40d0086143c0c5809b10e221d443b88db11fa47043758426aa6f0994339828aaa6b094c12b86a7245954ce412881f06561dfc3e1553188b21174774552f8e5e54b613d8664aa570cd43335529823a0cfc09c888d111e24a446685370eea0c12a93c56f02e954960198275066d548e08c813c8fab1f543eb84a6aa4319bc8b7551f802a008c12d551d817e3afaa8dc47500de46daa8cc45909b5545e0d985a6aa2b010430a949eaa271034233897eaa231e543dd550f8f320d141cc928eaa1b0ff439982fa8a671dfc3c185c70a65542e3968824aa13482c41055078232541607981389c6b38d46a08d3d0cde34ea71ad5050d1219f471a55059c7a19cc71c5503895a13648e3d2930b7525868e3896111fa122c48e84dcaa0312c426e8923016153fe36c8712a9fb1f4c41154fb8eca13c297ac55125e948060e3855b291e02ba8dfc87510e623f48df9201084553e62b194f7899a129aa54c05b295153d602082cd013953ce257875309b953c6491919aa9df179c26c54ed80ca4da43a994eba94e25ca413c3ff104d53a62f6875509b1539e4ab892d29cb19343bd8536a9c7126491085d907fe2082a70c211042a084c45b54c7a98e095a900c06510d6241c03f808108820d2490054df8db21c3a495c0650aa224aaa6ec8b911a1519ea339366916f0a2445b861ea9b750bc0b945798af21082a6cc4a10e2124d60ce85690b4d22de49a88b6a9af12842d354d580a206e405354d38a4e4dd2a68c19f26cd533ea5784daa99b15a40bb5393a72621a20adc8c110e61b3416488df013e02740ad80050571532e24991c10b15) (ReplayFast.packedGroup 6 0x85410081c5094a0eac1e681ad14da1c549574a6d86a21ecc123832087570b14850421581ee08344e68b1924f6276c15489d08387115c03381eb03ee0eac4e489ed0386032410a89cd05920b0486290d720f6045414c90ab075b119486a4215857a5984b3388471401070e03381eb139207dc22b8093093602540e1824105ba0a84a7d80ca838707ac0fb80671392273422b80930936025416482c1058a032c86b907b214253ec123831523b243544f8868713f9019e07b8093002e007c04a828100ce4a7c1d681c3042923b60fb820307c6277a1d6c06705020af4b3280f705fe024c00b801f012a431406584b10122027c22b887910e623b448d958509b61d2442788430bca0eb413090a10ca70f145584261a82a2b6a10ac9cd040608040e2ca65158e29720e1c281057a115c16482c10052005c86b907b0386095a033c4a5157e115c2768067057a0b2416090d720f61c440e1c60d0c7a508c8554067957e13ac27684572cca032475f805f006e025c82384a309360284033887110ea00341308211042a465444c800910da29b49d990d300fe07040e181c50bb6553c1a4898d21722384335844312b648b43298adb040227d255fd66501923afc02f8037012e411c14084a3003e126c55f80a100ce21c400691951132002453693b321a6070486c85f50bbe13c4396876308a2435485c84632a9d2afe0148017057a0b2416090d720f6045412b90ab0c1a18c4a11846921a92a0624d89f91113080c278455f8c1a508a2aec68528450eae0f581f513bd099e540820113a1084e23991b680c7019c10980672cca028443891951132002c0068a6d00c6071417f8abf068a02844388063232a2264005800d14da071443a888902ca12242af855d0162099c443921f10b623d4446813901f608544a084050f320eaa563c847109a29dc53987af207d2afe1a2888711ea0d9c2024a6dacc6058a4cac88d02790ea6189907a80c722648ca806280cf0ea44e680a10402080c0f58a5d14ca282c1f1884701ee268c1a2899510ea599404b8a7725122964823811902ba215c02f806687530ea41de92bf05fe2ac485087e707550ea68808a6d07520b4c83d4a05a43604f21d4c3a9257e277c17f90a106ce0eac4ed88d5105e28121d4d1010142593c1d492be80cf04f4033921a87530f2443c88ed05fe128c24d90a103d6080c1b385df075223545638abeac9f599404b904710e2002486951018126440416f55a986aa0c7a08dc1eb0406177a031c11b00c544060499667077a0f2416e830b062a1f0cb274a6d814221e442f88b32cca0bfc049821f04661834536966722024fe416e83c9077a4364252870f0ebe48b4b27510194da2734b338a77077e29744208a7314da2734b338a77207e0efc52e87a9108229ca536c0a110f222cc17f82330c1a08b410f966501ee129404b80172cd6268c4e683492cd229cc3448a6d2cda44043bf87b50f5e0dec21a871514b20d9cad451018c1a087c04b8017063a0c8c195810906ea10d452c83672b5243f49d59100acdb5994050887910be4fe2536c87910be21c49bd8a6cacd30d543d4831c94db025c836860d0502005c53987910d121eec834897b2756254c83589630c3a29b482c96690d3a10cab35c21f01260b62b34c4a5012e126c361865908ae41749fec4b727f9599e1e683cb139948e61e585aa91d748e453943ab83060d9c05083ab11d621dab32c0951f3949ce93989fc80c704640319663891202bab30c09304820b62b2fc7b50212492258cc3af249d03de58c8093012a03dc0a380caacbb0b04851565b810a1bd258cc1ef1631596616082c52cb20c4c7d481c721f559667c881c7212d595e87c83132cab0b0484a5653894617dc2d34b19812a3e7409880f7028e128c0828107040e169c95f809309363cfc8688ebf030a00dc02f809b13da270c43888751632071c8ca886d0f5e434c9d9807f0bbe436422b881909e21d84403565182fa061481240f781263cfc04b80f7208d505e4028712816702cc058800b02aa0aca07bc2ff02623fc401f80cf02fa505c07b51b5842246d2b27c9fd13be2104500564d83023c9258cd64d0b0a161c58c564d93ce160c50055c1882a105cae0564b8666151a4a2c88512895926aa78918a9e353c44ba5647837a5902b22c8030f15018e068811902c501860308062ab5f12ecad7564180a65902b21c49f0e8d590616880a6ac7f52bc270562b80ca1184b1589728e530874019472380ea2484394896909221c8ab1ec06926d158ee4af858ea96b52d426c5393a72601fab1cc3f3099e2092b1bc0d726fa15c44079635a82214a4086563392162214a384e159076385298ec015263950a601d942892d7231c4b5563180de1142b17c5ff0cc5467616093f9233a4dcab16c4b100be1374b15d4af010158a62308973295e4ce29ccc06508c646a49cc9368891b1234007848f2c4a0d9c450962790be0ae2b12c367030e0592b11c0db03a605ca18dc351063558861898252ac3f01d48db561d851e085c129561b81aa050c08855df8da6577ab0cc63b0c521e2ab0bd5452a7d1ca62658921123225a448985bf0b76070429a80b908aa0b8c3248728ac2b07dc05c56138bce12b426f487d85d221f2b08c341060d583e24284bf09014b3e3fa86c7259d53a625793c1257a53a2b06c3e711c1)))) (q (q (ReplayFast.packedGroup 6 0x11dc3178432956f163425691c12b892a9e027847108612a2e143846b007658b20b6c16d264d2a068d9842294fb4f0409c4a73897602ba536c051014d29a69f9871094cb1544a2d4a5d88be4da2527c46326d1290e3ac897494770ee49e84745898e1334331473f8e8a126439f4a3381ae05c250fc41500f24dda39dc82516c60fcc1eb47378e6e1cec2534a118f3e0c124f8c5b3027d27363da8107156d26ce494898a92cb129424d809525660be2329c11d02710ade47188ca82cb05942528093002e007c04a86530e221c5415b8b4b13921e8c95687bf0d661d9494f42b780c62a9c25281650ca61c4453482b71656080c4b283a113e10ade0b28a69094a194c388883316a6235492882b692cb0d043ca8093012a13bc0fb82070406032c50f89b313e201ec08c888981da4a1409a465382ca284215bca33158505963298adf02ca2d2c51d865315be05945a58093056e222416e42b78ca62b7c0b28b4b056e22263858888856f05945a5865315be0adc444c84b168d0ade3298adf02ca2d2c15b8093012a213459584ef1c6e1dc215bc09310962d1c3858a4f05b9059604b80930052005c0139415154e25940b291a7255a0f3c1af89b313e2042c12c80ed05ba20147f98fcd030a3c220b2c65315be5054553833b02ca025c0498029002e02545a782b71392096416e88890f7e47543e3877f0f4e26cc196832b161e0df417a950f14fa23ce46688f29113024c00b801f012a1acc3b280cb0122081c4238b2a856f505425280930052005c24d80950e1e0b7412c82b3056e4a6c14c888901952596a0a84a5012600a400b82df05b20964159835f0d6a469c38746538ca625940498029002e0b64927825904162b0c97883f31399259658c834f077a2b0c20583f3041627320b2c37f02ca2b7c100924f13e22b0c1c5896482cb0594553941514862d2a0b2c38102c9290e049837f05be212c5a3870b147721045a74a3780fa0a32519c2a91515284653480630052005c12d9208941722cc42e4a09a5aa0c0a4fec2630511277e3cd830484c3018c13049cd96a62cac2518097093608040fa89f1143e177c0aa85b520cd272635a91e493470d3c4d0c7af063926761ad91a692cb018c553416587322b0c0b28b4e91db1e8c3df48eb8f9e0daa45fc3fd1049123e1ea83b587ea0df21d4c3f50e850ade4ce89f0856700a400b941523ca0962130c0930052005c16f825a82cb025c1dc91fa81ef22fc44c82b7056612440068164815b248426f406381263cfc1da80ad00c605eca0a92bf02fa060c13080f707520eac4028313090f0b04164909a87533ffc16488052055098625185a903ee082c50840f780c64afc0c1817d076a05ec3f38261091e03dc1d4874923fd03de031817b076a4afc0be8183282a02b407b8017004e259443d809d0086121c7ff92f321dd121e1e58a0b14e607dc92243a980c605ec1da92bf02fa060c13087af282a03dc1d483cb078229cc537884b14b90ea600b802710123ffc3e9810d0b3a019a130c7af00c64afc0c1817d282a0ed4056817b01ee005c0138805090e3ffc086859d04c20ea4033448fa82a03dc00b802721fe40ac1e587fd021a29ccad39244890f20143858a0b14e607dc0fa923b14c90ed603192bf030a4342056d665257e071c0318185030605f40e0817b01ee025405683b5090e595cb2844878936128c2f992c1041a177c1f1c34f0782495a1dad659204d02b6a0a9665257e071c031818302fa07040bd80f7015a59447ff83b5204d02ce2f9820c815b599403192bf0166071c0ab815302aa06140c181c102f60f8c87c8313212a0104108809d10f221c442f82b30572123c05643e3804e005c07b810d282a148c877911b076b17cc1da40b382ae054c0aa840d0086027443c887110be465405680b309160ada056c0ab015a214c15888da876b08341de83c111d50ea61a79256842b272434789fc838b0b2487f406796ce2dba031c06700c6071410a89c9040608041e482612496290a10ac4a501260904b3082dd07960f244f1808f25224b0c15041c5838a018c033966501ee28cc4e489a1040207ac51d8a0907c60d1408c82c5080a23d444881c3027907161d481eb042a018c03381c52cc90ea603180672cca278c04781c59d7e070e01b805f289a0202031c097208e23b403189cd0582268c1d496650386018c4e181c711da0ed403389c9139a3afc02f80371346115c00b8a6d13e210cc86984870a5643444f381c5083a402a243c4a3093617cc91385db055b1ed468c41c5855a54fa031c3b51d7e268c0d681b5079a080410188ed00ce025c031848720d60b240e24487894a1c545368a4280c700dcb3280630136017c01b8ff121a20ab64388899232a21d4067936b055a0aa442b84870161268e47689a3075627324d1c8ed040608044ef406381ee268c0318a5c93bf0eac0e248ed876a019c47696611392080c100966108ae277c51b8093012a098406582df0ec24aaa4efc0930936025417c80cb05be276e3b084f091db0af41da845700ce024c04a9667077a0f2450089df1392090416e82a101961d944228a80876b070c22b80f7002e007c03d8091042a59841bf83b5077a0f244ed89df132e270c1ee83450232486409e421580f603dc10a820b04064a8447689df132e273408c8345075604f41bf9218842b) (ReplayFast.packedGroup 6 0x4b3485c5709ae12151aac1c74f095e560ab91c74f095e5a42b5cc043013a21d443696b88f7b01d426881e103ce5c3c17887bcad73002c10796b8ae430d9c07b49278aae249ab8fc19d22615c761f683b325f55c6e0d785acad73015c04c897f2d724b6ab8cc45d26715b56b6a807ea67f408c8ab933f20c51b4620c821900651566368855911b55c5e3448ca6ae2b1eac323570b895e5c2aa4dd49b2af54f6e02192c2a79b246c48e93cd27b5243e0da85ac8d9f1b3c4874a818c2e2a029f3c043285e55ec306891b27ce095ab89c0d90a515c462f9856312991ef632c86250be6158c2a1853d0bbe2064399878b0c6a1ef2b87c4cf03c202e2b5cc2812d715c3605e8f3eae171b1c392570989f20432b83d3c1127a155c28781810b195c16187810ea49751d492557038bda138253ec933112e29f24c4c2f313111ef619b825d0f7a1aeab80c7f5030e163ab6fc0652dbd5bfe4a1861eadbf00f404086cb08824a5408e96dea9df12b4a7756fd83aa5542b7dc9cd063e1ebc2d656f987de102ab7bc7b10a5124ae20689051256236ab7ac02d2ae95bce36384b511b55bc636384b511bd5bbe1f98824addb12bc86c56eb8bce1364ab0891aadd314d436556e7a8ea246a91cc6cd24715b96171873e92c31d644b05557aaae23fab71c7e106f55b8622784550cb21212b43c66108a94f6e03284ab007a246c48c891d2d0e23ec482886d2bea108caf593db01015b7e8c4892f12c54e0610c860a922313d49c0451789e6244428b56dd8d8e1bd2b6dc8190fc95b6608996d7805a096ab6ac0e910a54f662fd93d90c995b4e2db88deada325044aa8962ad9f254cb5bc97b0f75052e0a596b687930f2412c556d8aae55b2a37c33328dd5b368de907aad97230415a56c981b600cab63c61d20f55b1625584ad21795b0e72d8d4f0cfa397ab60c047258503e644580f8ad7f01249e156bd8d12397ab5dc295051e0cdab5cc60d2d7106860d08176ad73095c12c831305bd5ade1879574ad6b050c06a812ead671b34161938c91bb155c0c388dcad631d643a790eaad5f1d6486a56ad87ea0bdab55c02d04a5079e0f396a985e64b3291cc7f10de9440698f819f0ad2535491c910084bb0a4412e4d23834e15a42d5465b8cb6348ab53c0d7033e0432a36c0d7034255d2898c56902e93bbea3684a69dbb3bbc22d84691db93bbe898845d1ddd5a960cf8a32ad47013416e56a188ca3bd2b4fc4651ed5511e1289446a7d300649f4569d80860614b4e91c3a3860282b4ec557030a163ab4dc4a10e255a660ea8174ad2f1c5caf68714aa8f143caa393c0ad2b13e429454198086060c1b3941901413ac62ab85511d61495e92b93c0ad27010cb48d49b09b95a3e30b8211150101ce1088072ad1b1c3c25085a4ad1712bc3a984d8ad1312d4365568789560194a4b5685895a156c46d5683a29611a47744eed9dda11a48ab5681895e40b2090c125024255d2b3fc45909b959f622c957aacf717942d3567981ae068402b831302254f762b993dcacef108495ed2bd09c159d62508714ace7246cb095671aa8a026ab37c48508a159b600e803104a559ae1858254acd3126438a56678f660c72b32c77f0f0a1912b31c12b066d59863aa962aacbf185c9b05659900a06d4960535189724d42a17c04308b250bcabd56378bca1382259c4b31231589695e9218ac030c4c12a530d824e4c32540c0491501577e0cb9636a59f0b3c96755cb897e58029dfc041277d480625d920090c300f4430473ba4ea1cea6b5c4b92bbd35a66b48d6a92f3156c4bc54a5806e5292a83c33f2a0d53b623594ecaa2b0b34a8a5383a7065762246c5572c490ace8e682b28023004424655ad808e56b2ab9c7912b9534f622f95728cef19dc69e540b88c6502a9e3c049278d4e8e01d93a2a75301dc9d453cf881a4f3a9b6c04726d9586e025961aac3b0134b0e5559896e5562b08c7952c21562e264958aaa230d04a88536b83024daa4b1c67312c5595e26781e707fa02e2b28c3bf2cbd268e1e089a2ac9f0154218562782464a62312c6df0c4948be3d2922eac43126438955c58da60ae20b3d19102cd5646232950fa85e1372a64c85310d20202a2dc415094d51362b49358a85f4af4211541990f21b4cb1353f3857a183438a53d18ad206742d4537787de0bf29b9c7830f854d862328423257a53ca9a9c95d0ded15f62be86f08b7b15442de45bfa52616fa993c85711014c3609185412c694c1ea088528a6034c5c08552f98096051c9654ae595ca1cf234cc5ff0d3245d2979c5f30b4d4b9602b9620a5ab010ca0c953ea5871d64ac852bf8bda137a959d5f326c254e294bc40d252d4aae02a80a6a543068c972526188e2498294fc56728c14a560329596a52312ac23095eaa513066c1b681d702e14a160ec856f033605ca93dc6d90e81495e94a9372a49f0d843e1524b92361362922c4c7094d48ee22c91bca44f165c2535219895a179c26d5209894e46de20b92f8a367130c98651018372035c2b4942f29a12ee607a8bb8a137067c06b93009c6f0b5438a4b6f8912136a5b3d5f712e52d4e3d387be969f4ff443445958826146c2ca9306969712bc3a784dc968f11dc595c63720dd12ce20785510966236a58cc7410e7e0ffc3709186961f18342174adf80b24d4a563c10904a92b0e2b794c8957f)) (q (ReplayFast.packedGroup 6 0x1e9c3e148a39146231c991415ba9d64a42003c8732dc2001c0ad55158eb20104166951509165a42bf9c07509961142bf8c89b02c501ce8c78072afdf06c4a0e57ed920a5562bf5c805121d5fa636c94f8afcf0cfc50257e58a5a5762bf1c62f08de10cabf0c4d501955f7e23588c4afbb11ac26e555d8086508c04e817b2ab95f6e317870ea6630b4c3189330afb30e641c38dc2afaf0e34aa05159842201148ac57d5858a54f2bccc46f2f313fa601f8fe8afa731dc1c68c5aa5930b5c053472980ea132c20a8095259211445b9865d0e515f4631693f6a31b0b34a7a918d2d095f0e23397c2af9721ccbe556a1ad423b528d6c60d235a16920d0c0d706e20682be7c01902f15f362378b2aaf970b2404f46058c0a1992be4c7b30f155f1e1ff92ccaf8b11acbcf57c388d64472be0d0a52afa1614a1157bf90e25b82bded6b90bc224844b953a5a74a1b2abddc0372e455ee6ab68918ab1f18b4ac757b788b23b52bd9c6c72f655ed61669722af671d3c5b357b1857e4e32bd7c41303762014952852326c64f84bd6c4970b555eae31e8adea67300dc189805700ca4ce403f828102625ea68ef92e4af4f4a949b18637090546d630b91b4af4b11642308ed4adf70d4cb7d57a39236247443988fb10da4d94afa80ef25295e8621b94a8af3f0b24b91568d8c1a5a3294fc565253d293e0328a4eaf3b0104bcdc2c12d215e66317842eaf2f0afcbcb579580765e52bcbc3672b895e561439398af270d2c1445791a8125d9aafbc2c30d9a18543ac95f709b156ae02095aa8c871804371877f0c855e3e342822ca6d355eca539368994f329c60d822918a54a4e52b822914d5170694985c0ab8b0844ae2565f858a0b048425159860208ca8a1c0852d0944ce8a1915908b644ca8a1c45908ca450aac1c0492cbd46f6ac191bcaf1b05f482a578b8eba5d1a598c78316613f3e7e78183031e3f62bc4c4ff0a8d5466021887311f6026c211842102f654628dac30123695e1e0bc817303360ddabc2c58520495e0e114909887ef0fdc1be5781900a06a2b22c7511ad51ff63fe9644aeff31c4650882f19455516aa2809caefb06b418983d0aef7147406c810cadb30c4cb6c4e3b8cee38fc71d867d1a7d5de643f8881232a23ec436891908464dfc26e56d980ae5b62b94c49105714aceb9485f110e223e4959573384aa4fa4b99577383ae0db4b8f56d98846108430685072db15a5e1629002aa4b108c21095198c1a141cb4b53cd9c9220f472353a189565462495d52504f20cda2afc7172d36157c2d446cf895656fc25580431236246448e887311f621b49d093cd08461084495879d0a121b3ab07c2c11ee5516eb07945b09015ca626085f12e514b8e1a4805f25c602bc13197729df717b42f58efaa5eb00b400d95d103f6044a979c563035e4bca8e1c043031e470c97a4897912e04e297ac7f325e95b7eabd84ab25225b7c38d892aaeef12842d546bd8c1a1af2bbac043013a21d447e842310e6246c4388905232a55f4b92976b2b6154f6369953cabb74b7c02195daaee704641f4921c924b249409c45938fe6164a2afc17b0abd3db62f88f6caee3035c0cb810aaedf15ac2f1576d88ea113abb5d759125d4af695e84228af715ec46d57698bca136aa42d4852e5d5d9e4028714aecb0aac46d453f8a7e176abb0c02d2ec15d8e3aa95feaaab12f42ad81c72aa95d8600d810caebf2014b4b56e58c925b92497d5592b6651e48cd826b22de24bc4f8575da82a1f0c3d28258aeb70fcc3a1553d808654f2849d2a1038251e27f1d093279e3f8abacd19b0e3e5562babcb5306c55d56143949caea70d941089540aea3119422c84671dc941860c7818320c15d3e2ba84a6ae57065cb9555cf8696573aba6cef308ba44daba5cef108ba44d2ba4d14908b244daa98d5310836568476f57478bd61362ba2d7452e8e116c76f57479dea5d16234845d2271472632c938b2aee1cf457291c8adbb1fbcb6e4493892647042c8574380de114aba0c7ab100d4e269c493c0ae7f50e42a18454ae7b17b4b83573b8bee16a2b9cc189220549e693c9030ae6f43dc0c49022a727017c9c957358aa2162ab99c3b702ed5cc6016801b02255cbe435887f2a855cb696f8eb6ae57035c9af57298ac6553ab6ec74d2db95c9e28392caa81f1834a07572589625a42a5dd4bb25bd263625e805f10e221d48ca886d015e02c44c6807eadc30b2404e56b98d8e1d3c37a56858d8e1d3c379553d897a544e174899193220272a4fd3dd02f14eeea9e84dca59f063c967498d82320fa4175898c81ef0d9c0c180f7277551b643988fb25654b2603a844e835315a40d485a8a37f0c4ca3649278c2e508a3ded0d72e1a010c86287bd20f6187416695131d7e253c232845921aa42e4a8d90d90e9e1b1ca4f47bdae1a0b2486287bd08ce54723ded70d124e3fc486280430836103492b90d1017e3afc4b09513013a55f4b9190d510e221d486c890510da13443de90d3095a5a4c8df86e721725a1403a96e1208e2dccb7e47bda1b216bc96487bd217212acb6f4927a18a5c34021840d017e3afc2339513013a21c4439891b124e434c25692192d26434437388f72d0a411a493d70d0086431405f8ebf013a21e442f846710e2544c30786192afa038c20681e11586411c49396b90d9a0ad446d82e30956) (q (ReplayFast.packedGroup 6 0x39ac73658bf8b12161c5864c979dba3b62647c3ed06ed301e6038c97191e16e46514c978b6a16cc64b4c0797fa2fec2d88c06b17b42d43a790a8b177110c2a458b98e3e4f62c5bc18b2949623e22f8975294e56caa4ec185311d282e1088a0b293960be0a3982eb16b1c1440658b38dc2129ab5cc72f2599450e8a18b4aaad31f9cb5c54cf88c23fa29ffd19511b602bc2a7956894bb01a422f8a5d0ea64ffa959c563256529f6255803d08ba01949d094cf1236246448e88fb120a21b421086cb0102142408e834914fa14dac58cae529f946a633c91a8b15f1efc8e687a30e1d62b625888f911fa4654482891d28f256cc2d984daa6d31d4c9b452078482481ac55c59d0a5528461c580ed142162a63ed881eb14f06ecbaf51b9812a13448dc58a5a0fa628e86e82871d81628629395d88b9337741c08e1c8537172414d589f8f121e142ba575586b61f12ba7c03b2ea91826018821d0f121e14304974eb13b1e243c085289cd719e46ad4d59882a627233ac6751cd635643378d5c9cd71a2433e8e6a8ceb1a3c33a86811aad627625f84a6b1375d1488e444b96e600cc225812d0a956266345978294db06dc536589786620cac14e544188265204a2058958a3e149ca035893830e0d9c606568f850e5a3a364c4dd0d925402c47c4ab008653acc31d29728464d1c4399863311d6246a3c89232741623e48d93a0a4131fe437e87ff241162360ee81e32d754b8e971807ea68300dc9a09558b1171b6426693f0b1131d0c39e827b0ccd621e0bd92aab10b0164a308432b1070164bf15881892e4f82ac2c0c308f94ffea539584a3234ffc8c895aeb0ff062c7f454c984225322b02d1432c0961f6aa7987b89424ff2c3cc5f130ef13042784d198f5a34625dcd87701de2ee2c3bcb8301e6311a8c6c61d231961d632b97fc8dd7154425d86eab0c721c4482919530c65daac39c2f322fd61c62b9857126a929b616b8a6ca74753ac0c295e0a41b55e443588fb2745480e1319202a40f0d444d04db786a20cda6c3cd8707120e8c1d08c6a9b0f361c62183a71b8d361e1c8838f18ad36161d183911b6d333e26284f089cb13942fc4ccda41a481a665cccb1b0a33342dc8d8e9997361c66585b1199d361e2d985b51b0d60ce1c1839d072a371a8facf4d1cfb389c8fa8e7d1c494e1e0279386a993103c032846129915f0e03a970eaea3013c238806f0121071616281c49c4f204471356a1906a60ca32dd7c32d410a46148865a9dbb5d4476e544d812e5132a52c46b29494e0e0cf9382a7eb103c9fa55178be6545ac2ec62930b9602e1ad980aa8cf035ca3358058f426012a25c56b28955c460f19710ad6b01acb5a58418f4e5a52a29c12b3081049e0939452a69f12dc9a7544f812e513a9f0c41327c109bea1c826e8e4712e4391549788d2525aa55c46b29552436369890d149d61be43688fd26fe108ac36c7db094d61ae92085dcb0d315a402c8523254247cc0f992caaa2f158ca8b492fa32a2414497586783825542a5bc4b100be52dcadf58658b6643eab85c74f2e155bce20796f2b0c721c443a890511fa55643368422aeeb1164bba586180861164a4d57d18c425f4249ec423127a163ac2fc0552fc5617610c865f2ff9616e45681ceb0b31374a579426a73f00f443688fd273e55e28d1c03b234655e2056c5e10159533e2558461299d615e57282f4b0ab1964a0d98538e7a2b94994449989321c3ac28c7890f0214b2bfbc2cd0e9a1b1cbfb584fa39a2d4c9b8584d88ee46cac25c523309301649d3584788e646cac22c4772549544e1649512b08755dc69a58418b9234d2c1fd415021560f682090af038e3e5a1e4c3c904ad60ee399983987fa2082c1bcf530592447ac1ace7d23ea39fe73e8e7e9c4f389c8fa8e7d3069389e41888391056389a73fc8451cfd39f642588351cf960d641888291c4539f64208e7cb06720a44198e1cb06342ac868850f1fe160be02595deb05b15a40d185a6b0571cd413d8604834315cc0d05387a4c211c40378603270d60a6aec92ab0e1a16aab6ac0392da94feeaec870f0a0e4feac13c4cd0ee21d02c12c7bd0195608e36e849900de2a9cbfd84f9089d60862b78097248b1054922581f85ae568ac0ed4bf27e16066021840d0aae6062c0dc52325e5606646d981790e253aac0ac01500f2473c219581383b25542a1fc75b257d07960f285dea6234c44a1f5387a4c24e1c55358118be2158c40281bb0b51603e0c29364814300dc05041a5834a5902a32c7a728c960361828191114e234ac05c6a70f8158460769610b0130d6c3d287c2b00f0c0ca6e828ab00b0cfc0798306ada31a9c8e655c78bf65b426b4c52b01ae052c04b91dd009a01b46b4810702860cdcb5d821704b200cc3d891b69ad314ac06b91dd282246fc29484fb2b8d316e65a8cb110663272612cc251ad2316c62183831889316e1ca838918b55ffebff8c4c9e9b3d34c028e1b1072399ac02c837109e38a27a6c84b109220c470f4f1f80ae0c4c12d4f0b9e9a3c2c0c08f1eb00717a42f59146a2934524c00c5ed22b55ffe1c483a118c15ff636d860aad975b2c43f57fba8c24982bfcc2c92a795fde3f792d2a87f104ca7c45cb809a50fc04845c58b96171425357f5809a095c1a896bb00da5b22a75c18501354c8e280812701c129ce02f8a72918f) (ReplayFast.packedGroup 6 0x1fec40091b6a84315443f79420b2ab119ca45c03d2915654e0de975eaa97033c2ab850f278223e447f889911164704aa552e98faa4ba2af2c33106560a8a49ec7130e221f9c306893ca81f010c40294170e1e0af4a0753ad8ba25792708c0f3023a0d34131832911c2487c4318985119604eca88828730090dae1f3836b039e22bc4744b6f9b9e0e54708493b8db21d84c57493791fe23f48e0891d16de162a2c6c50f081a163449b893b11b623f436293ad26d965462839516b1ff15bc0b9587b807a01940408679252161be02280cf02bd2ade2f38551156d2c3e8e0891f2431264626688f930f6553a15ac6c709620b241748991000a0004c7c82b49107141c5874725a766220c4b48881006e017c36982e9097a11a4c7f986f0e494da6037847501214d2e22f9368a407480c9a5587180b24df4c388432b29f1214b03407385d2441c9cf8072adbf119c90c89052dbd653627f85cf0ae9652ea3c8923148565263e78a0eb28f13042534167838e56bc2ad8166b28b34ccaec57f1ab5e071c2ad80cf2fe221faaa7c45911f223f4aa7891d0bca4e82ca1c50108a9650629e8454b27f13042b584a6b27b13fcb0c593bb27632e441d8c9eb27720d44268ca2b27311a49e75433894250cca2a539f88ce017c9cf8881220d55be021956eb26f01e4330845089b34c4c26c593589a2166aab7d3fd2add64ce3d6993189f614b2c97c4791655359e36682c71acd166e2cf859b0b464c3a2cac5210b2964b69d38015089d2d3e0328b4f010157762f695dcb257016421a944b1c9d64a624295c2b24f147c086592587c24684c8d5923868e1e4cc90d507244a4a3ac8fc35b118d64761f99328b2371e6c1cc8302b2331e9c9275917b00a489419259158ada1762c89c3cd2469572603e8134ab531ea4ad4558d8f221eea096c12d2b1904ee08e813a85171e7c11495c90515521e27c949487770eeca435911b15249d4389590f88d653cac86c4af0eaa4afaae2c2bf2b89642ea0e863d277252fc2d18e369ceb00640b94d638cd61c643a8881524ea390c73a867b0cfe39ec8ec8d62b213167429449178da612d448b59078d8e12f448b5905858254f2c1ad3fd10e1465e2a885e70ee905868cb8a7282bf0b0c108938502c2215c43f88c3015e057caa04d358b8634d2715ce27306a38aac7fc03d08d24ecc43f888111f621b4c7f8422acdf01d4265966ea5db133c2f981e125d9640e3069684af0719ccbc1518fa7f2463c9d9590185d25402698cd311aca20bc42088471ccd63fe3399578b1fb0994c0358fb88ce58b2c7cd18f220d63d623598f496cf1b345b358f78cf62d32c7ac0372d2163ce2eb83ff0256208c3c3854ca40723bc00a846f27161b84218843309f24d52376c467007a017c25886ed09ba54046a5962d1232098c1a49195240602bcc78c8b528830fa408c921e82c32304108947510aa0584aa04e4f8c725102724c4671a9537fe6ff8e4f0b123922c77c5cf265137fe6ff8e69106239826ffc829107a398a6f9cdff02aa33f26d5cdf3055236aa742cec11d0a062c74b58ed885214aa346c68d183a320c3488cb08d1b63b4608868d183563b6349868f190121660218859084d63ae825817d1fe9573e20b84130b5214c26b0d5cf193e358464e55cfab9e32dc4218cb0ab9f2124ae758e9985631841548c3cb1cf1f948db58e5aeee505ac71d6551e813f3e3ee91b09da701347e74c97992e3b7476953938962119c9c94e4f9cca161472758e189625b02c2cc4c708fd352e25898589a8f1ef485945839a96351c2c385831825352e6a58d530b0a307a6a3cd471829637e251849d006563762b4856501c13f3e1478fce9e5f3a147a282871e5d636e2878fd6b1b3129438a58d79e265936b268f66b1ab127c38a5669acd259d42ef569388ce5a4a507c3e7141d634e4f981650065278e4f189e5006545dec6991771951634ec698c170cde3062c69c67d0d123292b21c4952c85634622386d0b19f32243c98c9ead0f633cc659687193d633e65d8ca1106632dac66cc69196e0e4461858cb907e20b465c58c598c263146504ecd993e32643448c149d5f08643c54e8d9d5e3a340c18eccb19342840c781871e39351e6a385891aa53ca679490fab18f43ec2f590f681ef0b1407b580385d230da8a4d803229163161c88c2ab18720cc65d578d993e3284b43c82919455a0e03c84c92d0d573e41f8cb29ac320f46b0495792ae19324d9c58313661fdaa89cf2b1e9e061c7b74fcf842e095a785c49d0b4d357e6af8f0b1f9e062cbc64f0b9abe3c2a95ac2632b9d4936131979306961e4c92650718306063c8385277897a1b1ca89510398fe320c41f8c849e0f400c7a7818b2205365e6cb83a7072635da6cbcd97071e3832739c65b222e39be32d96829c775d0c22784c90c0d1b0e31886c29ac332dc4248ca09abb32046418831190d325e76e8c97221a118488b46779ac238ec33b867b0d263572735ca1f0cc92b3e0a3848494ef4ad453b8acf071e28026b0ce3b0cee39cc33f8d609c6b18347378e6a9abf357c71a8f07030e3c5271ac17f24ed357e0c48fce9ab738d46ad86710d161a1c6af4d5bb18619ec33f8d5ab187355c3498e6cb18317b487c5177995a19cc60e4c6d98c231a44198c6c9cdf1a243408a4a9cd729345b08685169919d633a91771cde))))) (q (q (q (ReplayFast.packedGroup 6 0x175426782fd14461e3c4db8cad17ce394c5d0c0ed2a51288e66c8bc11a3926de4db8bd9107e2fa24dbc78f136e20fc6808cae936f33e46a68dad18ca326a4d3c4ed328e356c3b4c9f716b22d744db8aab0726340235fc76d0ed213b435f46358e5a542c922866885c30fcc1de925b040208140fa924108160ce4196820b24da0b845e7872d0d2a473a170c70901121f4c3ed87dd07e60ef492d820124d208140fa924108160ce4196820b24da18d4b7787690eda19ac34a80c1018e651c17e82e116b2288c52489b71556087c6d1463582ea1cb490585a913ee2d645ae8393174102261f983bd24b6080410281f52482102c19c820b24da208cc1d88210b5e549c3968089179e2ebc3068709248e4b0431a89a71cba377c6568be71a0a39dc2c3878f0f360554076980c934f269c5d08393071a31425d0d0ff0fde20fc82a8cf902aa326a4d3ccaf1a0e36d46328be88f1f0e2c1c68cae8c6b2f8468e408987e60ef492d820124d208140fa924130762084411840b0672082c93680890c6a1c2492392550f1e349465f8bab1a5a345c689867b04d6269a3c7c265115e1e3c6f78bd11b5201f408c83e914091e3e132867d174236e45db8dc700fa04643c78ba9a4b21eea5d0c9a717962e6641f8bd2934f0464a88895512f603b4a208c36930703b44aad511130604e2457ccd319ce2fd45cc8ce90cfa0e9468046358e3222bc31a8cd319ce338c5fa8b9912c608a44aa88cd2c2118d631a82650e32269c7038bd11b52258c08c8ba8934f1c644d38dbf12c61e44b6749a78e322e844d34ba987d223624d3c2650e322f345d989a712c60fa4905895b0b9e238408f8bc897430994a88897b12a651044b18da6915f32fc5d58d2d1a52345c68987950cde09aca2096b68c6b19f43398e06814701249dd408987e60ef492d820124d208140fa983b10421cac3968719104616bc2058339065a0cbc105926d17422ea4051875f0e161c249608089236e482c2e78fcf115e4e045d898a48113208c920983b10421c2c96087090ebe1d8438c8ba10e5a16bc3db80890c6a2ec606182d88c6b1d7c3968719314a22bcc778634915f09945d888af22ee19f473885871cad22be1f38be302322384194895b126622bc32681cf0ef6055429b8c9081131edc3c692c104ca1c64a9384cd043e50745df85cf17622f94ade917f019601ec0448259005a4d7c6af8c4f22ee318cc034be58b96356c22681151dea41a4ad0815522052efe26685db0c6b506c94c40a387e60ef4936925b0402082c102840b067260ec41088230b5e49a40fa92410e322e845d482df05b6031c05192eb0ee258243128bbf241600c48db863532c12efe335821f04ca0f9c2d785cf1f9e2ec43c68635177e2f8c08c921f11960c1c18180ed18c52f8e5f28bd7107e2f8a5dfcbbf17db0f9c08c88e10652256c49988af0c9a073c3bd81550a6e312a5d8c26512c6256cb068119023e2eec4b1895312f62554466867304521e7c181838b2a222e3a5d4c3e717522f845f68c1d1a2a2ec41358e0497db0f9c3378bed16f2302408c826b1a552fb61c590a09753302c5d48d2117da34425f0cbe121412fb613591e697c30e2c1c68c1f248e305a5d0cba117da331c65e8cc117260e2c680883f0cde33249238cc297432f8466b8ba119fa2e946818c0301da1c24923838b1a16161c5ff89de97431e5433e8ba117fa33dc5cf838b0e12491c07690ff19fe0c143f78bff91a6229c0ca809905bd2e865d08bff248e301641f8c0497430e2c41f8d011742491c5d34d018f2a03b491f951099af336c66a8cd7248e331641f8cdc97c319cc4b1895512a623344bd8be12b1a336a5f0c79f04520c0c1c5951118052ebe410872d104616bcc1d8bcf175e34146628cd91802340434482292b3d2ebe5f08c191a3a2ebc6ab80ed142204649154be1978236cc7368be11b6231946524db387ce37ec6d98cad17ce098c702ca11023246826fdc2290d12368cacf8b8c9b470f9c08c959f187e098c695d47f2a212f066d18ddf18a22f04632c26323cd2f3ecc78dc1179e38246328d2b1bf604643ca80ed027220fc4478e0b119a1f4c923830704523812cc7d24119c90ef61a783bd0815663627486a908f5662e39e827b0e85662631e8710a87b0f7c13183432879661e36c875f0e794c9628e85252649661616390a09b070e346104d7f9afe360acc1d1b7266a46e2c72d7d123714a761698716a3e74d8c8f9935b253950ce4029432af230b4cbc85433a82e50ccc72598183c20832cbfc3132e62656a757c7fb10024ee431e851f1d5e656aaa2c4b12a8965f672f8e6110823862cbdc207012165e6553851b0a4249840378471009e128c2b386030f1565de8e68b53086965d63af94feb2e762b49e3597183826242cb7d6750b5165b628d8eefa66a3bba94fd29f2ce965ae4028768b2d31d9425f847309e1659e2b2856726aa10bc290849709424cd432b860b00461142734c91b057a5462733c17d208d387e7338e691082387a7ebd3350a3648a49f84d9f82fa062c8324d9ba04a36060c28fd69aff366c6c088291afd366e41a882f1b35360e6cf8d8310823672cb2c80531c95f462b284a3092e5f42c45d481311506de0db9640b2c715c4b0c5961869e0d5c12c595f857a5a42caed95705a66352cadc2d31e3d6566b67916eb2af) (ReplayFast.packedGroup 6 0x1f464658a088ca727b4a8483098b5234ca0e6c33f07ce04644db88cb119a22a417e8c9b2a1616bc0e882e510b504de0448409041607d41f98205078a0f0c1bf83bd135e038c08781cd14362e7c66a8cff13aa0cfc4db88d310c6194c67884f90272045c19b85470a92175403c92cd061233ac2289185026e01f46604309821e13e42a4807909da1da4c5d958923be09fa0e6c3f3040a0ef404483c3135e043c28380e304160b841e2837f07ce05541848bdf1bba2cf408c8a11114a22b44738191039a073c50784bb0aa21f44a654a11867e233c1828a110f2a3964b688e6486130b840aa83f3040a0ef404483c3135e043c071820b06fe652447388cf15462ef43cd89df06120d045658bdc9547233c17087cf07ce0fcc1de808901c60dfc204820b02320dac2d791ef2a165bbc3bf8733136e375c6d0826b1c7a1f0c6ed49b7867e277a4d7caa305c226dc0aa83f3077a02241bf83b107860f140fa88af041608145ef87cf135e0fcc90595092dde1f6c2d784a706d6175408f8bd495971e9cc058a2f17ae08a45d64aa385c226dc0aa808907620f0c0fa81751f9a0fcc1de808906fe0f0c1e282e1041607d41d889b70232055445780ed1bba2a8c3e7836b0b5e482cb7749b7936e0fcc1de808906fe0ec41e183c505c207d4457820b19de16a450d8d332a1127561f983bd01120dfc1d883c3078a0b840fa88af13a926de1f983bd01120ec41e183c505c207d40ba820b040a141c2d689b7173e33fc07789f78b123fca4ead83b0fb6260a4dbc155136e2ef45ef80f50b123f624dbc0ef1f9922be0ba820b07e60814201802f003a042c2d488af10421dfcae789b7136228744f78b3f161a03bc0aa98bf1fb126de4db89ca934f05544d349b78b520074017810b02ea2b2c4db8a169397266c97e89d9140627a419f950701e648944ef48af8b520074017810b02ea1c643968733115e272c56589f713364bf44ec89d504d60f9c08c833f2436541a565c5851fe6269607a80ef1349272e457801d005e042c4e58a2d142e573c41f87a71451272e00e802f021626dc4fb899b13b227544f4826b067e573c51187a70f62256c4ff952113e526de2d4801d005e042c0aa8fcd136e26fc2c39048936f03b45598a9f2b9e20fc3d38aae915f26c45978a1d154a27bc59f8a89023209ac1f3833f01da1e3e8d089de8c6b272c4ec822913e50ce63cf8229300d0b860fa8089078a0f0c1d8837f07e60ef4170878f067237145668ce718d2383c565833f023203b44ef88cb11a6218c09a807b115e1e143ee87db130636a417e8e090e5a542c31a994704fa1db4b8782d70195260e39996ef28a20be2457d83b104236a439682fd1c110ce63c783f3040a02241e283c307620dfc1de820b115e260c3c6877f0f4e1e94c1d88210b5a043c38c89b70672310c6e38dbd1b76161c5c0c0ef20490ce604483c307620dfc19c8b811732232c469895310c645bc13595071b492e6619f8305251e03b462f4b818cd647a219cc33f1bea369c947826b067126de3d385ad19a633845fa8ce90b0e03b4812498386b61f0a457c35b07e61f0c3c6877f0f4e20843968dc119ca37dc19f99208f1f02241d883f3040a0ef41708bd107860f14105991f17a62e045e58587176e16b40878bc701ea4092170c20505c10bf6135944085c302241d883f3077a0b841a0834d176d0b86105808906fe0ec41e183c507e60ef417e8dbd18c233841708bca8ed3023c35b95b705a6494a19cd44111950bf61bf8983173220fc6748dc705c304643ca927e81130fcc1de840b24da496c100820b040a07d419c924101121f4c17082fd0ed222bc3c78dbd18c2349c5e580ed0cfa04644aa478f8f1e260e41f8c6a8f1f1e3c5cc48af915e32fa3c7c1190f1e20fc6e3478f81da255441f867d1a5d1da66e28c691c1e0e9485042fd85c202243e987db0fba0fcc1de925b040249a410281f52482102c19c820b24da0bf43b496ef0e62129c2d48b390f1e45223b4c7dd02ea1f4c3ed87c90b5e20643b4973b018e651c017801d13fe042c6af476982ea1db43b786e50e1219ac2d48769183a300c6548c55171e099411485fb0f3e288c4a8861e8ed3260c3b48cfd1be62f744d3c11906d5260e1c9838b1bc91da687b8ba10bda05546818cdb174a342c3cf8a112afe1fda17ec2e107e6496c1de926908160cb404487dd0fb61f4c3c38201040a07d419c832f04161da4b7785af134e139c2ea84cf0eda1dbc17e87090cd6260c4db90a107260e2c5e24ba1a1ee17b482a49b796f22e2c5c88b7f04520e344b64983930626dc60283e70232292490f897b0f7654443c88c4e949309941358c0894470464b0649b7987a2ff4626826b288225eca8849839306479c4db8cd519e20e2c5d049b7998a0e2c6804983864e099413589831a21269e2ed84a7082a15223b4c7d30fb61f743bf87870e661cc440c84a726b216a4017801d0a9a042cae787690f1e45245528a1d13622a2458f8b0d07ce38423c7c761018e0b7a3b4ca51107e2912170c3f324b60ef4934840b065a02243c287dd0fb618d43e98201040a07d49208339041649b41708bcf0f1e1cc42538b5914922d1434487688f1f0fcc1de926d24b60804105820503ea102c19c926924820cb404487850fba1f6c31a8bcf05c21f4cb7785af134e1dbc3358769094e)) (q (ReplayFast.packedGroup 6 0x31445c6833f039a0a72009c2e107ca02241e18137323a173c1f985af041607d410283c506fe0ef4135813d02c62e245c88b7f13322e1c3cd811f06d2487c42d88870652232c47288ad1262277c18181d113e2084402280ab11d6057407c801286d30fcc102808907860ef45bf83410ef622220b1c1630ca626ba14ec88d2a45058e08c833f132904f65fd8b7717e60474bf340e781ce0fcc0448409026e125cc8e85cf0fba2084396813f0e3207d4c1d82910b5e0f0c1e292c10ade153c250820b05c208141bf83bd057a1d2406582d705a2609c09e843b06d20a745fd8b7718022fcc4e28bf1023a09ac19f82af2a52139c06780f1087a517c0b1429d86d219ac0ae829d0bde31446578c9b171a0cfc3cd81cd107e232c65683030d4e1ad46528229183117be335826b0bde2dfc5c3811f0ef623844ad865122de10e45c5925517051dee1a0833d171e1ad45bc45ef84d619ac2f7865317d917be08c826b055e0cfc17e8a23110e22d4465895b126622b4328864d22de074420787730ef612dc0348305060603c45058855146e241c29b843e853b30d45be8c3f18760cfc08c829d1446256c49994e4853b097c14e8a48887710ec86381811fdd10ee21d840f095617bc86f9475123625cc76045ef8956103c0c092bf123651d47fc443ba17606047f6413fa872115209ed045208612ac20790491d4e413c2f684612495039e1f981370fba208439681f501121024c1d991d0b5e0f0c1e292c10ade173c24b820b05c208141bf83bd09aa13b406380c90ec61d84226813d06121f6c457813f0876039c5c68439170d10ee6288439189504fe61f84391875039e19f81190fa204fc19f840f2a5210e421d8a232882039c6578c9b1292232c3cd85ef06061fbc9df8f46915f31f46238b832a5203cc63d91030f4e5d523edc3e70fb62dfc5be8b870fa2047c2738341111347a45c747db87ce04643ed8c3518961f44273834d23d231523edc33f02320f9c3ed8c3f1876139c12f82a314911f6e19f811907ce1f44273813f992a324c3cd813e8fa3097c13582630546306209ec13d17f62ddc6008bf317e22fdc08e826b067e0f943bbc43909cf0ca4498853a827b04f43bb8d811e323a0478784e71e2d1dde73381811e423cb47418f2b09cf1fbc2318cec827b3fcc7338f40826f04dc92889d4826f02241f983bd06fe0ec41e183c505c207d4457813d081204dc14880cb09ce2ac4c3695088e63009c00b810a85230fcc03887312c7104f616b80c70fb61db209bc13d026e0fcc1de808906fe0ec41e183c505c207d445781750416081406480c305221dbc39685a92416009c00b810b23d21f440aa85d50b0e17a45ad8a9504d61dda3e8ca27107e28aa3bbc1550baa161c5b591e7137917567ec8e671e4d0a460618089019204f409b82e103ea082c10283f3077a0dfc1e284090eee0a4229fc8a703270644733819285230f0c1d8817508120f141f983bd05221d7ca0985a9104247740878309b1ae399c6cd429180da1db4398951b0baa0c2419b829105b90c2629f8787103245242a2890f2d6a0c2229fc8230a7e1e2a3bbc66b00f61e0c3c6877f104620842d787190e5a1cc43af951b0bb65a8c2a481170eee1f44444872b069a2ea2395cb970e562f12444cde50e56336a3e8c9c90d6638e23bbc777067e22223bbc7d113060f9409f826b06820cf44cb815504ce073c3bb89571159265e5d289c91725260e5ca872b176922963e7836a8fa32fa45d1872b8f9e099e0aa836a827f0f94135921f0fa104f61f983bd01120dfc1d883c3078a0b840fa88af08120814201813d027e1dfc411898304ce265c90542678e661cc4038878d0fb61cac396833f1366032c3b0994704ce270c45289f493671ccc396807b2416099c4e189f5135f04644cac2fd132901c603880b89307275c9054653869a0d2462a89c9181504fe1f983bd01120dfc1d883c3078a0b840fa88af027a1f6c399872d041604fc90581f507e6081404483c507860dfc1de8403132e275c13389c313ea0b7419f8653043e0bf4a2247db8126482a2eac62505b904fe3af920b2eaa4aea09ec13707e60ef4044837f07620f0c1e282e103ea22bc10296ef104216bc3c3877f0f921f6c09e899717222dfc5bb99470f361db43b786e505ae596425385d5099e2e1c06594130a5204fc5c2413d87e620843ed87c90efe1e1cb7785af026e0ef4044837f07620f0c1e282e103ea22bc09e8bf318ae275cca3876d0ede1b9438482d72cb2313c25387970baa133c62580cb282604fc2948c48827f26cc09f413d87e60ef404483c306fe0ec41e282e103ea22bcb7788210f0e1dfc3ed8983135e194c09e49af8b5e0dfc61a89d1328e1db43b782d72cb2129c2ea84cf1876032ca94941301c603cc2988c3893070fcc1de808906fe0ec41e183c505c207d445792511305223e114807d31f9194e3cf879b0f2a32acc058cb6827b0fcc41087db0efe1e1cb7783bd01120dfc1d883c3078a0b840fa88af15620cfc2d7837f328e1db43b782d72cb2129c2ea84cf019601eca098653027a548c08e8bfa8ca70cfc446888f119a4a3c18280e30a622fe40e6c11907ca22a40e882e5288104de1f983bd01120dfc1d883c3078a0b840fa88af0416081409b89ed17122ff46508c4d13aa30f40e680e301e6194c64448a585fa) (q (ReplayFast.packedGroup 6 0x152c3bd9335002e1c0400e84a70e8a11241b481e91ea23d54410c5eb0eba38c23bdc4f1097e130cb1741e98e0e09243e8872b0cce19dc2a584c50ff220140268053003a00d400b80190c5218c438087ab0c1a4cd425385a70e8a141c21288f9120a1dec9ac91cf066a0cc41bb942d03d23c947b48f0319be3d2a3bdc6491ebe3a2c9488f588ccf007400b86290e021eac4108667098a013402984bf0195199e3bd84c50d06013402986290c621c0438386672c5e662c26180ca8ef7152c26287f9003a005c31e86310e021dec43284a70aca5862432d11d009a014c7b58ec5092e51b4254821f2e5e3e723bdc7d1009a005431e86310ef6114425f8e728ef7013431e863131351de63bc877b1b1e20c46c547db9d46117480d454b8c621c0438398af0e0e18c431482490fa2007400b8701244e1f6c432859d0b2e1fe433b8449803218a431884490a0a5862224c4492a56152a432c745239a19da3edc5f30bee16742d084c50fa220141288057009a014c31e86310e1a1f6c8fd8865184a39cc0fb820911123c147b88cdf1e5522264448ea3204640447c096972bb522267338bb918f5219687d90571f5a3d3c767919120051f6e00c85a10b2e2014a1644c58fa2007400b87010e0e1f6c66784c5244d1f6e31891cd0fa21fe4402868300ae01341248053003218f4383886509a2133c2658c972c5e19dc3ed859d06d222247b5902911235bf47334889990631fc4198c8690cb007400b86290e021eac410d335094d1f6e318863d009a325c24b84a900ae014c01a80190c1a586428285350fb63d7474793a51ead1f6e64b84a90fb6449c886911721e23b6480885eb0312533a3edc42311fa2474254942302f65cdcbb493568fa31eac38086310c7a005c0268629266a516a3bdc837109236723bccd951b3220cc6c4472b8c621c0438398ae8d071a0c3e98251009a007400b86290c7a18c4380870d0f56586439592750ef2153cc8e933516c6202c3bd83d08f3f014c31e8f388f1f014c7a0477b82f6115c02980350e021c34383860d0ef6508c7b38f690bd224f23bdc63d21551de62539359098611fa395cfcf327e616425346838d061f4c31486310e021eac383872b2c311a0e3e986290e021eac3bc881d0d051de6380801d002e1f4c0268053002a0becb2b9619327e032a395d275009a014c345872b0fa6005434183ff0ed361cc065472b803a005c26184a726520cc43338ae48d17005c00a84c9089e13fca0d4683a9fa007400b88211f9e53da329c7d7327917bec458432887b181c8e7825882cb059421e86830d022c0a21ecaff0d0e2d7a21dc46f27150f963e987a310110f166cf964c86d3168c9cd432787820d3cb7c432585a24aaa18dc385072e370a183ca9710822a4a035c09700d65b220f2c56f099e0792145c33f0f3e08a434583070516234c19388632b910b863c987ba855f04641f0921e853b0d243c886890f750a463cd8225060653744fe427f867e03b43cd83a524f909b613598b884d363c414441d1871a42820e6c11d064906562d09264832302dc17a41639c8a38cc4268e1682b313f427d942c827b0474c8b41378796481a07cc241063503c6277876c81cf1e94c0540ab8ac616a2030d593013d004e1f983bd01120dfc1e1820503ea04dcc8e85cf0b5e004c071806101562fec5bb952917e502ae04483c3026e64742e783f30fba20843968061040a0ef4009810f01c660ec2d7840905c20f141bf83e701562e445bf8b7d171a2e1c1b4826b023e1e3a055c0ab01ce30d4078834d118e3152078c119039a25ba073c33f136e232c0e69529187502ae62b9529192901861f98205077a02241e18013021e038c09b991d0b5e0f142e78409041607d4170837f00c202ac1f381550232099c0e787790f9e22b4448892d0a6e04e419f8dd4815764742d785cf07e60ef40558cdd2a5233d2055c3f3323a1f74410872d307616bc1de80ab01e233144638cda81571f3cc8e85af0b9e0cfc05589b707ca232c0738cf919e209ac08e921e81cf26dc432898f11a6229c3cd83f30fba2084c8e85af0b9e54a42c3883f032a1fdc67980990dca1e9c16e8fcf0c4a5d52030c3f3040a0ef404483c30026043c07181370fba60ecc8e85af0b9e082c0fa82e1078a0dfc15e80f901ce04f45cf899f172a2e9c2c383e5027e05640b189df1196234c03088a7032a0abc01b94c325bd058e1a0833d174a4a9c5c9413f91d6064445388e8827b04f417040e785c2039c09ec155026e64742b7904681cf0fcc0448409026e125cc8e85cf0fba2084396813f03ea0f0c1e292c1041608145cf8ba717462e742c3813d01ce05760618ec0827b13b40648b9b08723b82073c3f3040a07d409b991d0b9e2e743ee88210e5a2e8c00980890812125c09f983b05220f0c1e292c1077a5624065810b00da5ad4016833704fe1da45cd84392269004e0448137323a0f0c1e292c10ade039c03d80c30612004a07ccbbb172e047c39540f199aa37740aa8119114902aea948cd080270fcc09b87dd10421cb4c1d991d0b5e173c0fa82e1040a02241e283c306fe0ef40098c3516fa2fc462089d3187e30ec19f811907ce1f3c1b595292a460574078888d115224a490f81d10a7609a413693272335004e1f981370fba2084396991d0b5e07d4170820501120f0c1de80131802) (ReplayFast.packedGroup 6 0x2d324dec9bd07060e1c53c49bd94be0e4457749b39366297c1c48a9a93670e0c1c08a56935f26bc52d83a315a126be1c4838d14f1267e3fc87129333116425b804330c654e24cbc7b50a5d265620a841308f5263e0bf80472a95260e209801d082e00bc0a3963492df278455c839315dd255e26780950ada62ca4a4c28708d2483249ec1432751092e11d824b006524ce08c8134921f01bcbb649019e463c440c08f6091d71d6c3aa90ec91cb5f4c454c381073231aa452c1892b55222604b856928351e7e0ee92988f1f066c3bac1d92a4d164e2f68592898b1314a1b47458b4a04242d44701821e5c4c085468b80ae0c4c16981ad2f51194e3188f6a89c748bca9a44c581be5862254c32d063e5872124c547304215220f4c1e9003a005c254824909c618343808457098a129c3a2942300ae1a2c3298e671fe51a2e00b8701003a092427184a708ae1834a118057031606143298fcc898b12a412484e3003a005c38084a70ca618f402b81e90e8a131400e80170e02129c2a784a90d1600d43f390ad0eea17a4857474589521a2c3cf81e90f1e015c0298f130492115c02980350fce143c7a185510bd257a2345c01d002e1c044994683895a5d1a329c7d732c51636256978a8a9717a481044e58bd640ba262cd9f1fa24032254c249009a18f4318848484931c1c124858d095218c4380874511d512a62c68057009a12a426288e509ca11a422d86531d3513962c68057009a18f474c84630ca6401a262c4c509521634341804d0c5218c4380870709ca11a422d86531dc61eac44486631ac63b9a272c4c509521634341804d0c5218f431887010f561c1c32988890cc613942318ed71ac63b6a272d10b0f5622243318d63221d131625488a50b1a13142f281e900ae013402980350c7a18c43f3860d0a961a2c272846911523baa345ce8908d23d42254c8a5098a17940f48053006a18f43f384a912021a2c7a88f611ec6143c2a895e8920316343418057009a014c01a863d0c621c04383860d1e223c3474084230ca623e47878889120a293c78d48e5898a07a42fc44a9914a13142f281e900ae00d431e87e709521394345c7070492163434186290c621c0432988890cc623aa272d1132012239488a44a9914a16340f48683009a092401a86310e021c1c3068423120223e44b4890509ca23ac324890f0d1622bc44484a91dd657ac896490f8c9222942c681e90c5218c4331865322a259148aa48ebb15e19da444c4c3115d13963069423030a063c96a817b0e0e1c0431881e9098a1a0c444868b09ca22becc592230e792226444858d0d06015c38388ae9113131402b8019200a22247ee48af8ea2390c40a8ff4914b13140f484d50bf122263fd96190ae21cae0fb81728b1b13142f281e900ae013402980350c7a18c438687070fce183445788a5111216348918efd22da119c21184ad2b3116363958ed91d463bfc256858c914b22bc0f48057009a014c00c863d0c62183445248af898a015c029801d002e18f431887010fce183445788eb121e3d94499d93f09821f54b0c490f8bca17d481191170316143caab936c91d707a4318915c915f13140f4805700a600d431e86310fce1834457915c8ca7005c00a87011ab212fc32948af8bca22244579127202223962a8818b0ee922be96a902891133dbc78b8f571ee21544432c50f2bce4db22c6c55103161632262c1e900ae013402980350c7a18c410f87070c1a131444488649153062c28785510ccd21964328f451152333c27884a9097e22bc8918fc7227e1174a4248afa1624b543ed94851f0122a68a9902325aa445a444c4c503d2015c0268053006a006431e86310c1a2224452cf6b10ca229488e846725aa508c0c29279250a3f6a452d1231ede40c4233942302f650046cf48898fce2194395912322da119c256842311fa24742f584da8e571cac78b8f571ee2143c9b684670bce24da395c889224e1cac808488988ce4b5421196252069219677e8e8f1db24b54751477b88d661ec4b9472b8316465a345c0170e021a2c9ac87d72c31192e32593408ccf55249b6454b9dda4452262c6310e021c1cc5780570c7a07a4295804d049218c438386770c921dec2a5865b098a199c805872b22311d1600e80170c5218c43808745094e1f54410c56b2c311cae0268053003a00d400b80150c5218f431887010fce3b547a9818b316e465c884911b0e8a129c329c653089d199e026863d0c62196c0f4805700a6007401a87010c1a108c48188fd10f62474333872b20491f462b696188e573c4c74f980f321e636c90c902d2356409a333c50f009a18f4318865b0c1a00d421188fd123a240c43d88f9120a07a402987011ece3bc4c87929126ca56b48b0913502f6367c87c868b09924c0cb0c454b8a5610948889147203a143c262cd371c5a1a3c71741e9809a092431e86310e0e1f442a5872b0cce19dc3bd81e90893196c212ce6f222107a6314870704921f4439586670cee18c400b8701003a1eac306863d009a152c3bd9335094e1d1425484c50ff2201402b80350032112428383690d1a07a4432842511f24654444882121ee060c0c48f7b1d3a3f5402f9867015d222687d8189204d2196432882121f606248074865a1ee062480441e98ff2201438382490fa21cac33386770c521eac31e80530c62)))) (q (q (ReplayFast.packedGroup 6 0xe7c42084190826105c20a833b13be232c13f8b7f2c4e2c94297877f0f6260ec5a6830707be2f4c54b928b152a2fcc135921e84ff21045c18b870826105c2978533164a047413f46b982f6210424e85ab13ee2c5a062c79b02f62114018801d17be2fa4a0a8997018a1fb435686b30d722d2412c8b15155a292c11485891fcd1fb6335941502f62f7c5f4839f108a2e445fc898b0d361ad43538ff30fde1fb42c48a9f16262904588833b13be17ec11496ff11a1262e20a8b15160216244c5901897f305ec5ef8be917f22bd42c480c31e292fe64238845003a00943ed8091040e2fde5c8884f161a1a9c5fac41d16591f6e5c8922f0d6a07365a4841d162903164cb879b282a05ec5ef8be9073e2e4400e841517ea2a840e68bf72062400c78b87db0fde4b24062913297ef116c23484651e1e3a6c062901497eb50540bd8bdf17d20e7c4238403317e40048188bf507a92a86209841517ed265e3cd941502f62f7c5f4839f108e21142018b91082610544cb8aa12032400481883d508b607345fa8bf789d611ea5facb910832105c5ca920f0f4a2cb43098617206665747f341cd873e211c57c8a9d15ea2c248ea833b13be2aac4d588d315ee218c0e64aa182f62e4420a98bf0b12061458a8b1d178a2f6457a8fd308b63f6a4cbc79b02f62f7c5f48845082a265cc5f8589030a2c5458e869b0d662f645558b1315ea3f4c21c8b0a932f05ec5ef902493171174750479b8f36505442084030fee262c58b80ef16fe081c5c1498b8826105c3da85308fef05ec24e8413082e265a3cdc39f02f621042018b91093a10642098417082a2a842bb85a90b562f7c5048b87155e0cec3cd80ed16fe589c592852f0efe1ec4c1d8b4d060e0f7c5e98a9725162a541358bf3243e2384465898b12b62ac430e86170fee45bc3e7871928d22b325f9c11f17db07cc5144bd387be0cec11488f315612a861cf817b108e2114018801d082a2f4c5f98be917da26941b08bf517b22aac5e2924f23aa2a843d289c92eba1a6c2c4818116162c4454f8af514822c4c114843920752fd655280f516192a864d28b91082a2f1492791d50f1a1e944e4866b0d362fd407a8aa122692fd620a8b11153e2bd45208b1306765d2c114826500f6601a5f9c84108262abc07a8bf18a562c5a4d2c9a5153e03b44d64bed962a03d45564be9882614aa5e9c4130a562f4a5f3cb9515e62bbc4168adc97cb2f2c579883715cd2f8e089991902152f863d18b6a97bf127420984170b561e9c297484f97be2d944278b3e97bf21144238b34979f1eb45b54967979e259a5eec419082e460418b920e97b312740178177174e05ca5c3cb87108220d45ba4997932e16aa5ebc7ad0826105c2944bd5a50a2d8a5e9cb1d01ea2ad25e8c41908261e94353864097972f2c427883916852a8e018801d1546096a4facbd113ea2cd25e8c84f109a2d825e7cbcf168620d459c4bcf909a20ec5b84bcd948a21345264bcb96d220ec59a4bc98832105c3fe4bc7917a0a225e2c413082a1acc274847a879300c400e86a70d6a0f22555c417082a2dda550c417082a2a9455a8aab153a10e45bb8aa094ab29d452b8a3514d60d1c41a884b0f2a2e643448a7b14e20c0ca8688d114aa22e44fe4bc187fa1ccc98449638832104c112822715662d443d986468e9b254c3a68962977f1e9c2944bbd8832104c3d286468d5f106420986410c8e1abcb364bbb893a104c00e8417005e280c2d5884113fe6464a0a87a717452ee651289b916c22c545568119068225560798954976f20cc5b04bb5893a1e9cae74bb3841616a25d8c01d005e042c0898209323228aa4e9c031003a1eac4e94baf94ce212453a4bad87de5d6a5d5c20501212ea63d68112973f00745cf4ba78b9a2d8a331c419082a198a5d2ca51160e2d44c4c8ab2938738d44e14ba3821614ba5d0cba117462d0c4148b3e974720cc41f8b7497432db45b8882d1671269e50e89ef1582269c4d84b9f8402029a5cec7ad0a612e6e20c84150e5e45e25ccd293044a089c5544b97972e28243568b00972f1aa43538a929417282c5834b95972a2dd441d8b3e972b211c4178b42972750545594b8397062db44268b3e9723104c8554b8f806200743188258971b0d34ac64b8b8f5a64225c3cb71105e2db25c2cb83108220bcad28b70970721044238b3896ff26ec42089a896fb07d405c46638e5a198a5bcc32d23d509ce20c8415168a09cc5234b778b8e1512336c66d0ce6292a5b5c7d3236d2ac619d991a8ce319c4c7b8afa8ce319c45584b5b95ea19c45884b3da4b62c0e10083d895ff104c20a808f08fd2a0eb2f8f38860f0c1c5414a97952e2942565c419082600c400e95350f4a1912558c66f16092a8e9178252952b2a545ae4a97947a21045264a9596b221045714a9395aa2c144208b06949328445b48b61106a2b9a504ca0916ca2d844208ae6945728ac59c8b3f107a2cd2515ca2b16ca21245b64a2b908620fc5b04a2786ce4162508ca111072212c5b84a1b943620e44228b7494372da44178b6494232bcc4188aea941701f44df4a0994122bbc41e8aea9413212c4228b6c93eb212c59c49f1895659fc4f6c065292d275e40c961893ab27bc27589e48d23465448297588abb1a442ae49d38f5e09624e8c8f9232a51c24e2d45915ad270e5a48a470d1e) (q (ReplayFast.packedGroup 6 0x10e408f84e681e3100c11280c516ea28241e48a9517062db41a3832905c22a5c1a18a930d262e4418382a914f20f7414684050e3203c2202c8bd130a22d44a9864d0ee61eea1eec41508ce117427790b685531a4c1a3841505520a344fe846708ba087c4b18765216d0aa63498347117a26143dd8419082e1e34154920f15a103c638480f087931a543314343941209941318a9517360c1a170ca09083210549458a9505c209ac5e0830685c32db45498a09083210549458a950d560b8433d84152b820f72170cb6d1526282420c841525162a5433d86ab137e0d0c58d82e1130a0f241eed59d164d0f2620a85c731e62d8c5168a2315a10d0e35584190826105c3d891f1241e19143848ad1043e091c4de896d15650ca61128b83080628242098415331908960628b750832105c20a8225245e1e9434b83df14a2483c5ae884f16ca0d0c1328ad10cf22aac92783dd164e26fc08e921f116a0a3450586ad154108960628b9116a208944278b65055e2c6c3ce841d160e2a8494d866b0d422944a0a8b5d0686099455985fb04520a2445b874d11690abe209801d082e00bcc8c87a7118e10141aa8ba2844b03145ba829116ba2d445c88419082e0abc35a86b314a22c1c20e8b1b0f4e483c1128ad0855f03145ba829116ba48b41578b0725362acc5a88031003a294412c9782855f48b45a88b910062007422b841d16361e9c517825917490a4634d866284ff1acc5a94225b23226fc1a2807d172619cc13283810671041e3d382af2459031620c8415108e0314083822504fe27bc5ca884f22f660ec1ef8b2f0efe1f7c5968a2f1582291414883870686099433986b315f22fdcc8c89b100fa0ce455282af86aa042418f83c9064109fe11280c5020e2e44478827f055e2f145cd859f15560ff4399983b2b4a20943bf87c90fbe16bc9278a2f06520fe41f0864f14822c4c4d685391615193e20e8a47168a26d459085398686099408e8776865328fc57a8afb13562bdc55d8afd068609943cc811d09e60f748d242af84fe21145c88419082a286c58a8b49039a2aac8bd879916022c8c5ab929b09e619b42fd8a4b282a2ab41148ab11196234443389430fd2187a13fc8450806106420b8415245e1e9434b924f07be286c58a8a4b13722d5c555920f0f320d0c1328b23159213cc08e83dd070e487c19488cb12624a3c29c8aad08722e5c9164225818a041c4228b91044a0abc478864f04fe286c5e283df0b3d09fe4228b91093e125420a8aab2b4a09fc3bf87c9249e1ae4353869707be1d0235cc49515422f143508b188d4f1c643538b01147e2bd457d8af70e5a1e6427995c715f91a9e0e6872d0d7210745468a47168a26d4590867f0d4d1ae65438a41162626b45ad8b0b0d4f01f408e943c8c9f2e44917929b0b3e09fc3bf8a2f23b21f6c580459f96122d5420e8b1c855f211c20a8b95109e2a24c798b1f1392213c5ca8a4505220d0c131866b0d361a9c3598b2f165a2be45fb84393232193c4d8895b117a28da112c0c5020e211c1128b95109e2a2450e89c9148a0abc148c291165a0f7e2cf83de855f213c33586b315f22fdcc8c89b1023201f4a1e42918c1a2914018801d245a198c12c8aa52f062cba112c0c5020e0abc4e480c5020e23c415786b9057a0f7c1ce8bc517220894335869b0dde2a3452383430522505455446ef8f2e1bbc3cd841d0fed23c620984170f4e10145dd85288f3728fc542879b15f91fde5438a4116261e6e1a18263044e17ec45b4225818a0abc35c82bd020e0f7c5e28b91003a009420a91d5245a2d4c04882252e8a0e745848a3f150a2a743318343052219cc57e4225962228844da8a4715520464112991687bf48bc3538aca855f041c4228419082e27ec50d8a91144a101455583df162a2c8c08f879b169248bc3d28a4b249e483c1a1826313722b241c382af11e11e6e4228b91083a2c0494d8a4b282a0d0c1318aad0452649235cc0c5020e2e442098031003a105c012802f178a080c5dd89cf13ca167cc69841d177e27a22cfc70917a1101620984170b3e2efa1fcca21083a285a09fc419082a2bf49458a3e820f21044ff8107159a2e1c1fc87df2482066c1be41078806041c5bf81ff1705041e2018841170e041c51483e114120d1408c813f110e0e7e1cf872d0e662a541358306873f097c20c84150cd22a541358265060e2a5c1fe9308827f21040838a29068a0e1c1f088f50809041e0f68b82818b2104201801d005e05ec1cf80c501c61e6c5048b83170e2f64083810b282204345ee8acd07ba04fc51483ff0b9a542c35c413f8826105c0aa813f0aee14a2083c17b0f362e0c5c38bd901c60e7c42081f314521fdc1f08107155e0cec47989de8fef038c1cf817b003a00bc0898b1717ba162456683dd02aa04fa3cdc17b003a00bc3cd9919282a044a3cdc17b003a00bcc1f46b9952a1ae45c18b8708062824071839f1082106420b85770a4a483c56683dd0f36041c4dd8345027e05545148b8528a61ccc5928307023a09ac90e47ed90c604e23cdc0e3073e05ec00e802f155e042c19d89df1196238cca48bec8d732e1c5c184031412210420984170a5247743da853330762abc59283070676277c1ef826b1196487c08f8a2904ff0ffc8c340c58f36031435c884117d209fc3fb8aae84ff2e0c5c384031412) (ReplayFast.packedGroup 6 0xe5c454464f807a57522e3c2d732a5161e19f928e8ab3103c48b453b80de38ea183c4d5060d14e61ce8d84860720e418145318d0e2e32279c043084506561e7819486c30d840a744e98986276a273c0512d4d10e63d19754880b13fc9d643f1899264da03ec7e700f90fae22c86ce87cf00dc9a743dd806e26321e1c46b2ef10ec622c93e6873f13248e44343865e5cfa194c4ab268d0c1e37287bc86071d2473f429180825ed2145c4b90ab1097e20796f0844b0b14a0c41fd8ec6572a0f8c08d08f9064e5cc8a47147208ac51a410797ea2c32078c26304ca2a3a03ec0c5093a064c0f881fd15ba210c573825f01e216a4a0a807c81e303140f8819303fa2b744218ae707be2b845c88225245a041c35980f115ad0896062819303e207f456e884315ce097c54d822500f9097e1ef8ae117220d84c8c8ad7083a4adc56a407d9536210c573801d005e26a403e8ad70222497a03ec3df15c2104c20b87a704fe14c45178ad501c628f403e828a844b03140f8819303fa2b744218ae707be2b843cb820915e60a44571849d0b4a06d40ce99190f4e09fc8c089a9145e2b5455c833f147a19fc1c6888e83fb080c0f880c503260abc56b849d13c216ac2c4820713c22b5c00e802f135204345c041f18416064c104849d082e125420a81f106660fcc1f883ed04be101c5a18ad31462177c3d4854d156a2ca41c6986483e3064c1ad840b003a00bc0f881fd07860ef45f183c303262ed41ef820917224ae4009859e83fb0804104819307be63540fe941507b107f65cf802f05c22a8c6668a7b17aa07f20f8c193044a2e7c181849f0e2607c4666430394ce210c538422583260d6c20583c3077a2ec45da849d0b520ec4104822506fe03140fa82050f861dfc8f785af06062b043e789a6860700bc24e81771086272c5568ac9162a498c512422596d2210c5a141f1a82a2a8a0c9c1f1107e0824062830314122bcc56e81930fbe2d8ca358ba73076171c2fa872d14260c1c56c8a9507d2047c13582250652081c4d44329869a2812112c413082a01ecad0847d1525064e0f8883f018a0c0c56e81f7018a0c0c0f8883f15ba080c017849d02f203145098ab90f9e104c4f0896f141e055447388e9119e229c0c985770b122b5c19489a9044a2a6c295834101c6277a194c3e7041203145798a09073e38f2181c1f1107e1274017830302f6082c5d08a2b07e6004c0fa820514ce28740b989b1074e07f456087cf07ce65244d388e70b5e38f4b77950b0e662cbc1358a888607082c10089ee85c30fb41a783af081507c610480c515d62dc41f981f1069e0ef42058a75173e0efc4ff802f093a0ebc0bb8acd041607d459c85a91452161cc718155062617520f8caaf018a2bac0f883a5060507c60628aeb155e07c417089bb136e03b4181c20113fd0b86062820515d507f61f9926a83e30314575820916e20fcc24e802f1196238c17089bb03e207f4514817313fe65249358acc85c304c44698863018a2bac557820b093a104c00e802f03ea080451485a90216541c5f84209818a20441048ba105c220a41058aea85c308244088ba1018a082c577425f893e12741f698e6844b104c20b894684132e44018801d044a082412f82af060650541948ab30f4247a4c04866b16a210741708b068653082412f82af06061e644158225172200c400e91e9301219ac0e68b0105c34a6c350825905c10c0e58d882b16290b864088495093e1cf41708b5116ca2acc5288b5d04521c7484e42e190561f2c5568b4914962d5c19e82290bf60b84ae08b2309e6219c465894b06061fc430f42e1955a141c00e802f022226e4154c0f31fc9097e12f882b105a2cd212fcb65106e2cfa104c22525720f7c1048b51044a0d6c5c88b07083a231c58d420987be0894416825f165a505410483df15522f1457d82af16220074012802f136a044407991e90d6a0244523807d1d3d097e11292b9105a08941ad825f051a0aa44638b0c85530894a0a8209055e0d6c54f89ad0062007401289c92eba2904048822900fa3ada146caf9055e2bd212fc82d044a2e4420b8415083a2be48f4866b0d361ad457e8a3f04ca505454e833d0452097c57b85492b820a6c08b89ab142a60141f591a084bf08a419e82650f2e1f2c2798bc70bf61df2112c811018a2e445778be710560abc5738ad707be2f1457080f1883a2b52062cb9108060314408882f17ce2e1c50d8bc5055e0f7c5838b1b083a2d42062c403018a2dd41128a0916da03c45a8825f0cd619bc3318a9484bf03145ba822508062db41a380f116a21e4412f96cf0519097e0628b75044a2e0c2018b6d068e03c45a8825f15262aac5938a0909d21e44ad28a2d07c2047c46b8a0906862a5c35b876e84bf2db420b84150d0e55cc4bd898512a624a414695a5145a51ac568825f16ee2c9a12fc11f2c1a106420a825f0cd22a541358439060e14ec2d788be851b282438c87330e5a0c1c54a826b22dd03c6062822516da0d1c5c1840314122dd45c8841506522a4c1708a970d260d0c1e48a9505520c1c07883dd0e321014146807b09de3b721eec417004a125420a95a501720f7421c8b270b8e47842a643dd882a45141748fb68553100c11280c516ea28241e48a9517062db41a3832905c22a5c1a18a9307fa1ccc41295a50b5e171c5168b2707c2))) (q (ReplayFast.packedGroup 6 0x49042d382010d4e1a4c4d98a7f256a2b32353c17b082a421c87b832903663cc22a6c0f105b654343e9841d07c214fc35b86a9032659b435987490cd6115c20c841706fe1ff42a69091093a009424a84150bda17ac84f908f2e1e59f4b248f928a9b299c5528a4524862ce2078c2db0fa610741f0853f0d6e1aa40c9966d179e1d2422b87e70832105c07887fd04061794408801d005e029c0898bd90a9a1384490891510a2100c19cd18307a103c6a8682db0fa610741f0853f0d6e1aa434e85b10cd6007440692410b42029cb368ccd304a28d452b8a6b14b601ec10580f113660ce2349cbcd147919c61e795cc8c8f26947f843858c8227641c28a988c830e5c1c089dc85b716c43e983e10c82023c16d8bc9100e274c06182dc85b71f4c40489d305b50c6e18d8ae68b630f8420984150b62023c23e45b1979e16c2320c3e10c6b1054209847c8b6b104c20a81f08b630f84209841503e20a342d8802f0fa6107400e8111093e127420c802b092a064ccab932b0b6a18d44d290a11fe6061ca168fcc8b6b1c2c1e7820304021e6c3be45b1805e1f4c20e801d022214fc5c783e108ae1f9c24f84190056125499590791fbe41f42cfc50f278217b449b454d9fc63cca29fc99507c10d1e3858770820f041c1a389c4839b04fc4e281cd1072167a299c9fb13c220e450343e1a18a04fc20a82a8868f20ec2cf433d9d6e11748464267a172117475f4209832a0824524820b07f10826133819504121eac20c84130e0e191c32086ab07c20cf4406834712ce14ccb20801d004a65ecc1245338eee0f34b36433d87c2099c0ca82090f56106420987070c821aac19e813f003a009420a82070d2514c650389ff106a27821f0c267032a08243d5841908261c1c32086ab0c8e13bc4b3833d068f2034b0483c12cd9099e0ca82670a620654133833d0b3a082219ec19512ce082409f849d092a0cf42ec81f507c20d1a298cbd704110fe63b98b710dde2da219ec49d0832105c24a84150ffa07d42ef854d065e0ccc2054339867a0ce21f0c3e116861a9c51843e187c228742d88a1887c316d42dc8b1e868f1054ba480c92e99099e09f81950b3e1fa441a89c510660f820cac267032a0d1a133c195041603120cacbcf07f2099c0ca813f039a212c3f443f987f214ca20ec419082e1e9a1fcc267032a04fc5e781cd138a21241f0c20b020d099e14682668793104c20b96f6868f06545154273865a0d443604267818a0654115c20b1455065609f849f092a06541f9820500fa08ac1e4828d16ba26fc5b6867b04e62acc1a782e10d5e102c56887c9041607d4100837f26062cfc5168a0302320554507826711d217a429f4273840a01f414689bf0832105c3ca951112fa2334139920f0f622c6c920837f0b0d09ce17f801300fa29e44d78b3d24862942115c19500fa0814009813f093e09cc38a8a79137e2db45a88531083a25f458d88cd068e2acc11596110402280a1a3c01300fa29e41f9849d003a0d3cb2887b50816029c1058ccd0626573a139c195040a004c09f8b6b179e1e343d787e92e3a09cc3c88347083a1f6c3dd8a6b2a220d340798389247d0d1e54f8b1114c608ac1c4896c832b04fc33884ef018a54345b58bcf051a46643c687af07f21fa413989c5068e0f840ca871d153e2c4454387f714c61c2c3b687190e5a2c4c13599588fef23cc8b9471d827e065420e87bb3246081c3ed41958f5e1c7420e8a9f072a0e5c0ca8a628e3b1eec1ca839714d606560ca871c8f232af420e8ac48e3b27a420e89f28d270244a9846718ce20a3406246718ce204fc570841d15ae2f3c06242738cd61a4c1394671827e19c438e828d17051c76596841d161a2f3c5c1467197062134299cb6b0f5a1eac3f442a988b242e2139c66304e504fe09f8af905522b54299884d160914ce56a853310762c22299cbe101890aa609f8af90e3a14cc102867105522c02338c9ab00620074017801316d629843d687ab0f5e2bd40888afb04b62a74079822b1fc914ce38e813f15f22c24419899d16090aa65b587a310922c1209fc71d05522c1409f8b0117c22c2441c87f6855304fc580884b0fed0a363d58b6a827f0a3451f89c9160a04fc03e8b071056082c57d867115aa1e441a3883516124664a868b6b142a2a1429983e104d62bdc08f88d6851b0a3458282a90e3a20ae3d58b6b161220d43fbc20b15a90aa6154807d0eca2c1a154c2a90e3b01f458342a9851a2c1457a8afb0d12082c56a88350b3e54345b58a850f5e1c74926428d85021794018801d005e0abc1ef9415051a01f457d8a9d04b22c1c11492ad02220aa44d547e9962e2c1420e8b4c8fb726ac20e89b48f971c1c35486408f771eac3d78aa88f4f1ebc3c547a5872a296a3cdc7d30f331e8c40546478832104c38386468efb27d456e8aeb10922b9a3bbc3cf24c91a5e34b8bcb15b90d6600e802f06b11dce3b9883710622ce23b9cbb716691d96209841717151d3649491888e3b08a454e46ef906221245a146cfa1565b1c86b46b98826105c3da85288d6b010ca0646af8832105cbe4454985d23e6a2a2c32f066a0a8a095c49d082e125420a85450a9204ac2ef42738ce209cc57e868716b10316062807d15dd082603e820916e91a9e2d98b288d371284a7146978bca2f9233fc7a50d5d19be06a893c8cdb) (q (ReplayFast.packedGroup 6 0xf42134195ac2e1224ab3419392be162a0aad0af0f7a3e8209fd4cd076e06a209dc1a30ad2035ca1692c5254104de519937d0ae6323a095c6a323b1041e00e827704fa00ca079c01d265261b4411407d895601f44ba40f1897e11b4227981508990316871828720fd009601b8b4e803b2e44012801d018902e62f3989080fb529c2204031807a3922017c9192cf9007603e801d004a00bcc8f8b6c805f009400e87b9041200bc27682b70b6a29444df803107922d4414e89811172265434e8b5d04ca1ae40128a5116a21a2455982292f2500c6012820b003a1ee4104802f09da0adc528849d0b52594455980312a222e84335867d0cc62d72018c025003a127410585a92ca22acc3dc8209005e13b415b8a510696104c20a8981117211ec23e869d0d5201ec5ae8b51045254da017c0250f7208aa015c2710e810076012849d003a00bc105820504021694086807d163626fc5018b3f01de5e12012c0b9004a082427584ed07f22dac01580b9004a082427684eb0efa1eb41008f0a805702e4012820909d613b41fc87d3083a1df40158031003a2034b048807078e1a4c05387ab04b63332012c99d0f462dac01280b90832105c3fe8bd701e213b427783df020e04fa078c02f282a4ab400e8419004a105c3fe8bd7022204dc01580b9093a1a5c27581cd177a19fc16883cf02ee0c2429940258f46007401284150f7e4ab43e1835f01e21ab409f809104cd03c620a87a30f860d7ca0a92ad005620341f280b900620074012825901e616840788671027e02440c9833c81e7104c00e8417005e042c2978f0b09d613bc0e6402b817200ac27584ef04121e8c09b82af16d6655c079835506b6073438686af214103ce05c802b09d6469c104402b81e61f4c16d80f30fa6107405c849f093a10640158495005e065422b84ed0efa0fcc5e7828d2656655c97880c7040208140fa89c308160d640b98bb91abe275442489fe81e702e4079820909da0fe2079c0b90062007424a8415026e03c409f84f129f61c2c3839211087248b4cab953503261abc843845b213103c6276812a81731f9c24e8413006200740158495005e10541f0845701e202e407989670d2e484435983df04fe04dc23f922d068e096404681930d5e04443b8920932ae422487b859f1fc104de3ec82da81e70804079412b933a1a5a079c3e108261054ac280f2822704c494a40f381720f84209801d082e00bc0798f0b0f5a16d4089983f0a5d044e07980b907c203c44b38f0b0b6a1eb424f8413003a105c24a802f07f2044c929876d0d3a1d1c29783270215044e24f84190056125499540f387c2104c20a81f1017203c41f0849d08261254017841508fa260c5eb812b017e17648a48b0d13de26c407980ef02e6407480b99711ef903ce4c18308817302e41f0941501e60f2c3b285b5003a00bc089926f04060432089c0b907c2505407981370f5e03c424f8495065a0cac1a78a49068e0a6c385869d0f7a4b5c35f40f387c203c405c8203027603cc01785b5003a1d940869271149103ce01785b5003a1d9408692710f5e12740188bc5053614c408982b701e6095c19183b702ee07dc19c831b106a26ec5668a7502aa2d3218dcad3138229ec5aa815582aa03bc1138fca827702e4017820307c216d400e8765021a49c405387af01e227844d48a5f15ae03bc81f813a856f1adc57f429b8832104c3e5413b942229242098031003a105423d901d202e3c4c35b83b1285e03cc1138fe481e7294c5268835147902e610183e10b6a104c00e802f082a082c05c810b056e1f64c5589e913b227844cd87a10c820cec2c380f311a6218c31a807b126604ec4e3829b13d50ade20983e1005e007408598ab134a02e43ec87c9041603c47f7831b178a044c15b81f706710c6e20998ab134a127c24a831b14921d5455086a10e7a3fea15bc37915d62a6c55c89a90f260e2c50782b70b0d0de61c28bc306f220d455a992313810de65578acd0f420c1618282b7141d0ce65148a13106a28c218dc9a515922ab4573831b162a1e8419d83051196238c50781f7144902e61f08413082a11f410580f105b6292429880b906720f8424e801d00561254017808d02160de438580a707a248246af4379805e00741f0808d0216082c07882db0a62569c3234113963a2c5c41a8ad6817303c416d820b149214c419c83e1003a0fdc1dd80a701720fd41bc9957003a00bcad382070226191a05cc2db004a125405c837b01960dfc04791b732ae59b43d58ccd14aa297a1ddca3b0e160d1c3b6869d2c850ce624e802f0e550b6e3d191b681e30eec10583bb23320b6c2d887d3083a00bc078837f0d5e20348c085a1101d03c61dd87d305b61074078853f17b20ce229fc203077503c62d887d301e214fc335841d101243fc87b87ab07ca1d6c5a48b61155a18744b643bb8d4e007416d87d3083a00c429f83e10a9a1ac412d808f0b624284c129897014e06645cf83bb0d5f26cc55c87a515311a9e1f0854d011e0b6c2d8801d304a06c4053454d97c2153416d87d3083a16c4b3680f1003a1df434983c7014e33322a6c2db0fa610742d8966d0a9a064c84082db01e216c41f299850d272ebc538454d8832104cb8a40f185b616c429f866b0fa610741f0849d0e921adc35486b32a1a46dc5e7966d03261e34078854d101a) (ReplayFast.packedGroup 6 0x5caa423c7a5108e4342259c4b32431211e19d81ab25560af448d92b10eb61fbc8fe47cf899a1f3a41cc0bd1f3920b62b684a69057030c75d47f78fee20860618ebe8fef1fdc05e90d908c2161c7ce44bb830e12ea3fbc7f721ad203e7598e93100f01a418d47f780a206ac05382bd283a02f486c8f9d0fd741ec032831a822700f4b3e962b123a1fac43681128fd700f403284610956103cb3e950f277624741118507021a033442b47e988b2118474a47db85a658023eac45921551f3e2b686e1094d1f2e39b88208f931ef489247c3807a1184255962b04ca0f223ddd4a921d10f8636c875f07c21b021fcc0950d6d0f861f0958f07f11ee678e92a11e111e962308ebe8797024c1e547a1899a158c04986a70dc206e499294d6868f00f41a3962a8f3711648de803d082d028e22c84ab014659f43cb892f12310e160248459070a1e5e25584590092543a381c703297e57623c9c96b26a11e4640282d7303e06f401a95248f1b246c3f792f68efb02ec7ce477781ae63fc8724233895608ccad846a381ae519c35146bdabb262849ba444188fa110220bc06916961d3c48c9501232a105ca3c4441923a21b4032803d27da246c48c88fb120a108c35e84408ee71334354859e8ecb42aca0990d48e9b4ff426690d28cab1954bfe4411923a21b422c841b00ca00f49f684108b3f13348d884a68aa7139c98f8353134110fe23293c287f3201438742ed8d8e1d3c03484ab081e2d2c2cf95012dd6246c48c82ed04be4654482855328f210fc08f83f9039d092e1698eaf0e29007600e824a80d700740354737803a255a395c01d27bd1ca600e8eee8e430074974471d803a489a094c01d02511bbe00e892a825b007409646c1803a46e2225c01d08951afe00e94308b8b00742e246b9803a5fd235bc01d2fd11ace00e94468d6300749fb46af803a1cda356c01d2bf91aa600e87d48d4f0074a7c46a3803a513a350c01d23551a5e00e920a8d2700744c3467f803a45f2253c01d094d090e00e8242806700740194085adba0214c8642af803a1c543ea82ae8ba7174c0794671900a157a331c2c12b0d157e255855f057a6184abe90a52aba1d2428385e52d19157ea8c891b2cfa4e843a485e50abd195e16995048c8f23ec2794641808611643aa949a8c6b0afc9bd461f85b21c421f0c01d0ebe46e4be883e085970b2c35a461bad7e2a0447c86792fd918663ac918a8c2322ccbc791588c1f552420f45fd8aa213622dad2a3279516c63ac845f0a7d167ebdc8b4a86f30de49dd4555834e037ca6d42338602011410882c7081e246c48c88b128ea08cc482822d0aaa154c30d858bab8e5562172c4590b0e1b3416380690956103cb3e95011236246417292b128ea241437986f5238a5564ad9860f0c3245bc3f589108b0f51c44918b4a86d7071c2f5989085731b34255840f09b6246c48c88c128ea55848ca890505721554a3c95b3023e0daa2bcc459095648ec30e804913221d24a874559b0a210d22a6c4592e0d14fe26e891b2562359a29bc7f30bda58ecad840b9838e02e2299d461291114c63f1837a8a2f15442f3858e8023004446e44f78a065862277c01d26b6134404a8433086218acc9a859532d913b6c58998689771b4c2ab83671146156224fc75b0fe2596c4b9449d8076246c48c891d11f621b421184210102088cb6a449582fe5fc222dc2bf06350bae01d84ab08c2103c48d8919232a2414348919b28f24a44365962b05d61c84176811f050a237c532845a891300ec03284ab08c2103c48d8919123a4654482886d233651e494886cb010209ac1f4811f050a221c47088ad12b619342fe88df2ac2155c0e7445b910e155cc2d442792322474482886d23524a4220ec039056d10660329195120a441cb729290882f056c13584612c56352c134c34904d1105636684ab08c2103c4b996eb123629f4209c8fb0af251d2208c03d08c201ec26a891b123223ec4828423252211f435e43f9915a24b429b43f7807a12ac2309471056e21fc1ac95be87eb12ac230950f277659f44f8815b2c5617ec3ce891d04ca21b445b83490c9d0d2e01e834a87cb535429181b929264d8a1f0c2d929b10a2e145851687bf06249b243cf80ca12ac230840f12e658aca87891b05021834a6343cba54a148c0dc9363310260a21e4d50f27761e749ec42ef84220b0c36682ef2d650eee3a48990876f226c24643b1a78e4d74a14438588460de634888f886b323ec2bc93f4869712acb3e89ed09561184b3e962b2a1e4eec0ad8919123a1e7428785fb120a21b430f86cb0c9e254408e8349112d0d1e25584612cfa543c9dd815b123224743ce85fb04ca2414436861f27b25a24327894b023a1d3219ed4af24310cee3ad97028673007436c84d1012a63949eb42338d9a084495888b111821bdcbeb8232864f017c258803b2c5a352c26e950105060a1448d8919256223048ca80af02320fa442d821105861b34aa086f50de61f3c3cb86111282104442a84f728e90c6e17498f926f50b6e3c18574856f017c2588919123a465443680b1015e55e4a1382e705ca04648cf42af84ae095410c87b50f150a7600e80d700b200ca14dc19714650a361bf837b184909f60e384bb030a50d213bc6db27e26272133c4ff0a02506c735422b8f624c82104c46f03e35fcc32b8728839b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c483281130b620eec05e8f9e8f2f05fc067821106ce215c44e930a87771e5c1dd907c8f2f04fc83e861b019e0194207849d2cfa4e843a4877d11f21a4486d899121c11df601e8065081e57d421194b90b69186e067803d088262b40e395f501de4e4a2dac87f120e246cbb5967c8b63044c03d841b005e135421b85b10a5611f42d9850f0302263c63d81b1214116ce0178ff08b6300f403d841b095615e49e0850f11f2240c9dd890510de61ec8268359209d15e60178fcc8a9b00bc1ac8ff6888301a42da41138186044a0dcd0d11fe215342f390d2827f00bc8124113805e3a9c7608e970bda153205dd563243100be05d802f08ae116495290aa805f02ec01792a101ae15a40dc805103de07dc08585a9027e50b2017c0bd1f3a411c4108113005e16c405d8579088204ec85745799042044c01785b1088215e22d8c0bb29aa0af40dc84d50be64b04c0d87a10fce62f4bde90b48af3044c410907f0eb60c9a220c1131042019420fc40f08231b34900402f817a3e740898821082200bc82344118226208405d94d5057a25843cd841121a500be01e8065081e62b4ad7920108464654373802e882317cc3d090d885cb42843ad82e48227044c86b43e5a37a48ec76498ad0af23b0a09dc3e5040e47ca089c0bb0372507409d8113079641d2089c0bb022604ec20f80c30822535415e8065118a0a1c01d84ab1179107e1e590b088230f2c75d413b822602ec0dc941d29aa0af406180bd027600f486a8807129241ea09dcec51d663a4c30b82110c361e5a089c0bb298a42ac02880bb0372030c372813b02261d2422097630821044e01e811307e9104609d80bb0186024c22093a10bd643641b5c6b721a504ee05d81b9283a02f406194d5057a203c02880bb017a030cc0f813b01263a4c7648ea70d6e0dac7614359817602f40db434b9d2e42844c78ea6836f3e74255840f036e3aec2d9947105d21b4c43f95612932230483a90af20824e340cc81d9057a4b1cc7f41b7881e06dc01e834b28e21b4c43f956106b229f21a5c6e504da228a0dbce97036e27449e041b79d2e3b249e0875f132262b476140bb869602ec0618d3c8177107c05d84110b6210dc26a834b0fee1df445388a9036e2b7c30690df1d8242841638b66912f019444b97de883f104420f8fbc912f21ac458974e8fef104444b45b1883e0d2c05e8fc68823107c208834b09aa10dc3fb877d10b6229c05e81b7214212ac2d88fa48efb1fdc20f877d00a212ac0d580bd014e0af47c78e9300ca00ecbef8287117b0844a5847f7883e0d2c3fb48a7a83a0b5431e811527722b7c0478ac6883f107c8684897882242b220fc0c3083d1dde3bb904e883f225c20f84110696135421b81ab114e2b7c955860d057a22f43ac8a432942246a45ec41f21ad229e255840f2166290cca5891b03821b34a3a94990a9e5344820441f88220d2c20f80c3114e06aca0e48a7a0f61354034934b00a2024c25584370eba13745458ebb1d922b7c36c988b114e1c2445ac1ab014d229e48c891d232a4ff44369479092e50a40e094d11d86071c753441f80d210441a580510126135421b81ab018650740539099057a42c47628adf0636084430690eb0912468cc45921901890eee9e398ad00d24d2c9e386170f2e436c1dd90e08823030c208841f114e3b044f888a98eb2437a453c34b083e43722bed7052919107e44b8411111e12ac2078ec70eb2290c309891b256223ec20f86cd0afa51d244bc34b21a9223e3ae89f0882310441a58051035602f4a0e80a7057a1fdc403ce932d1e3e3a3fbc0bd1f8110461a580510356507405382bd0fee104486e8ec1007a252483e47f780d21fdc9a58ef9007a252484147f7a132201c875441183565074372871908221d24b3e891b11f61fdc9e389f11d651fde1368ec488231b6420884cd27fa229a208c6d900a206ac05382bd283a10443fb967d243241fc108861a8fef12ac48c89ed112d104636c81ab283a42642088419a432438a208c7191232122444b434b81860d2c20884611dee118422b941f2f6d0d2e41c87f7035610641a586d90ebe43444478897114f2464451c5ed2741225e8ca93fd28f2125c26681c126ce3b0c05c8ea6911f19ac3fb84110e3209b444788a68883106c25584d5086e1102447c03d14da1fdc3af86d900d206ac04984cd0f9e26449fe95f5084621a4283860d2b2e1c3c098850da46a043a1a5c419107210443fb88971dee1c64335826d243210548b2426d807a246c48c848911f64654482834b2bea108c8cd95590a1a09b220cc8390fee19ac86888a32bf6106475d87190b6716cc2f695b08b67122483a4419914629b43fb875f0db2434441c81ab012618bcbed98a1111e10642d992191de516ce36c891b123224e48ca890527fa51e4ad9849703824d9c75893fb0b663bca20cc0930fee29b436c875f2fb618bcc50888f08322464453d21921a510663fb86d90ebe5f6c028862f086a29b420c87d32735228e20890d6912f10448af488f8f9e202a208c0c30821221e372884789aa218a208c8472f4a20e486888471d7e104485544158b5e104e2f68a7c882312ac01e8069086e038c20784150e9210449d0841310d621fc4839597010251e48cd95590692099408c82e72439219e74987bd1d75218e3de8f9c90b702f47cb484fac46) (ReplayFast.packedGroup 6 0x241436b81b922b1056609c815901863b1a0acc0030d7e030c75d8eb332e63b0a09cc13902b2435c02a87190006066401786bf07760aec86e909921c6122490c413982b21c6425581392166437c13682e58bda136a09cc1590e3201a4001802f0956103c35f82e521b642b483e8ff3007a1274c5684db2bea108c09c877c85cb01ec054802f069606dc136841882b3000c0cc802f044201540618ec71d8a1b641dd815885771b640acc75f00aa18bcbed84350f5a0564296422181863b1476083591d8d06e62c5822c82bf4d6c31286371fae10d209cc92f01d221a432740038006411a089ceb30d9a0b0c30c4003907206e400181130272057c11081b325560af486992c10fce43643a797bc8443000c2d9811302be01a40dc80930956103c1109647026661bc83f42218006057c0dc86e501a2434a0afc069083d04e60dc81b302264aac15e80690186000c207815f1d921b1c5a5920112363b0c958813882bf030c0348093081e1b3490081331d85044e03485b3019e000c25584d5081e057c01c8113057662f485a84dd2c560f3c48d88550442088cbd942bb822616cc0af800309565b043cd90d8822716cc06781b900061b940899647214203440bf844121a5044e0af85b3000600e4067811320f5057e0dc80c300063aec1f28eb32c8e0b92068c1b30126034209cd569258104ce988951681a3545c26687212581028e7f58e9707623f7a001c1b90366000c006d41d21ad000e0dc800300aa0034850981f21ad003605e80c3005e0dfc006815f1ee900360dc800d0b65000e06880030186028c09c888f10b5028e05190a101a204cc06780690266030c20782bb1d7641d4a1482d110d50aee061804705763b1c2099080857706e406196590f2223e448188fd315a2414437891d0ef63b0a051c0d10266030c1bf80bd0146057e749815f1f1d028e06880a3026504fe01e8948826700bc0998feb027e3f7c15f8617112d03460dc81b3018600bc10f941d017a3b1c7fc90b31f4a00e430d83f521ca1d24a8b85072b022644475400389aa000c850813f01a20b9c0dc80c3081e201416b80bd1d263e8c7cb8f8f00ca65d47d3849d2ec5034606781b90186034476390812166084430d886132a24392068c069019e06e40d980c3081e2014c0f965905ae00d406890af20fe08449cb952481a301a4067840f279621fc8ca891901a2186c1689074827f00bc7f5813f037200bc7fc90a12cb21e44c568ff480070aec00142e79a8e3e9215dc0a306fe0aec0af85128577030c09cc0bd1d25034675d85eb2741028e0dc800d8366030c049837f001a3b1c0af9080801b0d9c0bf80cf088201a4054837f001a057c83f92c10d6e47ec17c9803210500367598ec3057e0c6c35b8ec8800700bc09f802f037204cc7f5803d0956000c7fa95170ac6141cafa93bb11f2553c34884cd1ff5000e034803d081e071c0019201296e0fd436980a280070d9c03493cb02ce21fc440800d1182242400195590e3e1c6c15d400386ce01a49e581671102000c068886d12120204a13955904ca0d2409c888d1126254c90f88b90c9a0b9c14486d52f610f3ea768416837302e4868415f80720194067840f04222174850885f06ce1e5c15f9728817306e405c84ab081e057c82384ab081e42ac19290a111ba435a0afd047283a05ec16a855721564ee431e815f0a0e246c26e874933121c5c36287e709250c960d8832482bf155c49c94990d8a057a0dcc1b9208d0ede10880450956019414394292c5608bc15f83bb214106e61e785b30956103c2ab83b7082a06e48404415818601140678557082915e63ac875321d91056255840f082606e476343b78b660f3c20a80c300aa033c1db8eb3007215e41dd848d214115e603284ab113a227c4368909123e0204948867909b90ede02a80cf09560eec850857909ba0edc48d457980aa0eec8508301008a033c108848d057e184445044158b66033c1e780b920ea011406190751d76104e14394c8879f16cc1e780c3208e104c20a8513817a3e3a20ac0cf008a155c255840f1d7e435c0329384882741ec03484ab081e61bc86b43cf81721d942d980b90696411c02a855720f601141dd90a1081e3afc0328796877706c4964434b86b242c2168c045297106e6b738a4282bf50749dc863d02f6141c9d78e36827f02f47ba40fb9fd6504c7fb40b9817203ec82486e509aa1ef47de8587095604fc023841b005e057cc1893ba82bf04fc870802f0e92106c0dc983113225602089c0690956103c0af40b981f61b94255840f022615e407d802f05a21b9426a87bd1eea02e420a8ff485a300bc099c0c31d2d044e02393c10a1e23f49dd891d0e921d3c90c811302650576a3c919b2ab256cc1f4826b023e073ca7388ac826713543de8f8320a2264482541138a1e155c9c481810dd21b9c33340fb81f6437c08980fb02ba04fc05e90491f3e0b54029803d019e0f3c3a48065081e186c86d82d121c253b4348947110fa21a447c887f02660204afa842310aa144ca7042d18db22644534415d82ba03ee089802f01f60b447fc93c111fa247445142d1a83a05ec2d9850f156e104a07dc1130696413c2ab83bb008e4f0428780cf0302263c47c88ff21fe226444591c103620b449b580fb2bf216421ddc02f01863a921a5c02f283a06c4061834a8227)) (q (ReplayFast.packedGroup 6 0x28e00180a31e7d03a6ab096728147028c07490d8827f1e9425585e730fe3fc2074c0e920f5047ebc090a081d303a43d284ab00821d54bcd40e9a15641ec02082c1013a21e486a85e1282657c4c8190d68147028c057811f01d242aa09cd767214103a683d800321aa04e41f090d7027e03a475f413fa9ea21d44368871120a21e442f82cd00821c64255846100ca4cbc365807f050a0a0c08e82ee82734344a8e80410956118409c90d729820af42f690a2827312ac2308041059a1d6cb4840e9809e11e4074411f81463e72074c4d1012a10c421985210c463f5a05ccf952431028e86a80b9014602bc855941321ae11e402784312be24c64074851b086e434c2b184cd0be64d5440c91d70f3e1762074d07b1fe253d4166897910f221c4823885f232a51e40e097532e3d02e686890d5015e028c855941321ae12ac83d94f510e6246ca1f40af80063cfa051c4d50006011e05480ca807315a49c84003800611844104003800620e2006c4d1001a13ba017c3bb03ee39d2006c15f0905000e0618437001a000c01c80a3008e069ca0e8069005e02bc07490e70eaa02e2074c1a72cb203a205cc40f20fe3fd476190af093a04fa057c047014602a400680030ad2024c26a84370b5e17ac26984a70d8a02bc27093a10eaa42d2057c0690956103c48d8919232a241405796d32b65011e051800d000600e405484d5086e011a051c0c3017200e4001800d0d7e069ca0e80690ad212ac26a8437014619ac3ae82a108fe04fc48c9195120a02bc058955903820b8c324817302ea4b1c5b1873f0e161c242d58b531ab5028e0068003034e00e42b480b90d7e1c64a0e8151005e12ac09c815d1fea42bc9d080a3023d05762f593a1215504feb3e84e10bd642ba09cc069081e246c48c9195120a02bc058955903820b8c324817302ea03345b1873f0ebe42641688ff68173003400181a7007250742b4802f09aa10dc02a92ab3052607c29090a1064602e4335875d054252245a984830e121c343468dd1074a390205cc00d0072000c0d385693052148428d8055303e02e43a486d90ad2435431797db0ff250b43c5802d0ca902e600681a70ad25074c1486bf21a600bc0068055303e148419190a10db217ac7f8907b21aa0c043af97db0b3a3762023c569034e0154c0f92ab01261c0c25380e909a500e606190d7001a000c0d3813900a6029c15e84d5008e01a401784ab086e1d6403e864901720884b6080391d7502e60d38053014e19aca448245017104e686b80470cd60a8403484d5086e1d6403e8649027204fc05cc66b0906593c5a987710ced011e86b80471d7e0034b2390a10006069c02980b9014d028e283967a808f435c051813f008e43643cd90aa827f3acc1f28eba808f10dc001800d0126011c86998ad2d9a42aa08fd0af02ba23e4ac040e9b02617cc0ec9527024e61aa05cc2bd0d9a127a051d0d7001a000c0d392ab057a01a40a885770956103c366875b2a02137448d89192562237c8ca89050dea02bcad987cd07d216dc08f84f50ac222ac0e74047b0261a9c2f981d9024e4882022c7c91f91003686880c3001a011c09f80470146003402284d501720664a0e82e6808f0034bd280a3001a011401784ab01720664a0e80e921663fe428780470eba4eea074c04501720664a0e81510146003410f802f1ff242cc76381a527820fdc90c80e8814706dc051422781ca2152110c7591d2e27c47f541b7801a5e92051c045014602e20d2c91b11f64f0420e8eba81470694051400d8186003201cc039295500360db8d3d001906de02292e708ae00320acc0bf1f5d04fe05e87e8822715442f3963b2c25011606187a5008900360898045000606640064113808a0c94051c4ab21421d6c29f4045907201140518a4312364ac409c80c3022504e65218003033200bc25594b313da3f7c83a803925560af4a5540e982ba23e2051c0a3008a03a4868813921b20bac5a5413985da420a074c0a3008a434438c907b09120cea051c0450006066405480a301864aac7598ec1057a03a40178e970006054438c85ed042208cc15c40a3808a028c0618eb2814720ac06183e4808b011409c813f29da43b40518055005e3fec1db90828147000c0cc8045027204fc03d802f014600e40ac81d931fe006496383bb057a42840db87532f2a27c483a41b7a10646d485a413f8272011403480c326963b2209cc0450006066409c813f25560af43f590d882bb4654482815c827f04e4022802f027e42cc7fc90df29d243b209fc13f21c242b483e8385007a00bc7f980690956103c24e84dd0d2221a40408227063504fe03d80a9005e12ac1a5854d036e00f428793c106f243aa09cc04500060664054822101864aac15e80e9901e3b22022c003033204e4022813f00aa4aac15e80e9210206e63ae8a8a81d3000c01786bf0776428403484ab081e06e483e8fdf20fe063401c85e72432154455b95d71236109c46f80e929e20ac442a41b980d212ac01d97df050e2a2c108822e827f06e4859813f210106e603d8003005e1afc051803902b312ac0ac907d20ea41fc4f6921882b3252454590ad215e109c90c404582b2030c763800303324aac15e80c300aa1c6401784ab081e1afc1dd8e971d663b048508ec3008a0844180818d2432154455b891b1232237c288850b1162) (q (ReplayFast.packedGroup 6 0x1f405784ab08be1d649ed832921420b3c0c78183036e107c86841b7836e42b2194c15900fa1d64057988f0a6a290c48d8a5d329612ac9ed81a502f602a41368147008e103c18991bf021e0ca4291842686530704820983d216a06149a490ac82b309b40d284ab015e01ec03e83292142063c0c1815908f2107ec34904682b31b940ac432984da051c03e8047015e12ac2078313035a46fc08781a5083e148c19487591486246c213d2b123fe51d400385812091107e372807b02b3135420f93db02b1107e85887bd1f4510760c790ee88270c4c0d6957484db011c07d992f00fa02bc7f8803f0eb60b2405784ab2d22117c86a422585925a420d2c07d034a02bcbe5891a834b290c86a40fba15603ec03e80af09564f6c164977481f742ac443807da1ae011c112829901f618c43ed90a1034a50ac03e826d2155089602380fb034a50ac26a8437044a117c9434225844a428402380fb034a50ac03e80af095609b4858875326960004162969084db02bc1628640844b011c07d81a5285602bc0d390aa834b03ec03e80af008e12ac0d281152826115c11283290ea64d2c00096910c7a045416290a1011e1f6a112c427034b03ec03e82250faa011c31882990fb602bc0d2826d215a0fde0c790a084db011c31882990fb619ac05790a1031e0b1405f97751f3d0696023863105321f6c05781a5215a428436982c5096612ec8578ac32081069605789990349089611284590825089607d80af008e09b411290ad030a063c1fb9040844b03ec02380af044a0ca686e8185031e0fdc8264225815e010c0bd80fb00fa011c255875326964d849dd800b0c1a141c220997f25f24284112904884db01f420f90b1083e02bc4cc826c81f7107403e8719015e011c26a83290c7a504c07d8489031242843b783ce8913011c08a8457015e1d54af140fb808e0ca408a845728264ee431e841b083a01f438c80af0956135407d8753269652fc000995f27dd0ca620e8329091242ac0578189034e4282244c41d00fa402c05781a707561902194c07d215602bc3aa832888f302fc7cf441d883a02bc7f8818b21a11106255845f29e6246c3a9934b00024eec2bf93f4883b1074213d41300fa435420fc0af08be4d2ca7980012685107685580af08b260c494b441388be447203ec07d0826435a20bc1a129a659e2209c1a521b2011c08a8457282602bc20984172856428420e81891fe110760578ff12bc610663ae90d4882f104c05790a1082e063c86844178826428486886d9008e4ee4283811508ae02bc55b84170e92662415e809f0e9a21c220bc0472772141c08a84572af6246c49c8592882b49e40c5973888271b64023811508ae4ee431e804d05a60e14cc4939d0e9255ec48c919528f2070412580af000614b427d84fd082605ec0b983c51b35104e05795e31fe1092e9dc85270a3e502431e824a8467063c7d5818504650fd6354880a80c31c3c38a8749057a01821e4c1ad32b60c4c0a396f484d7399c7f440ebb27631c203ed0ab21ae03ac03e866b015e069c20a8459015e157c3ff87f9008e0fd431299831f39054e0c5818520262b0c82d40eba156135407587bd08263e92075c0af00861164023807d053219ac026821f0956103c31881a500d22664bba817b057a4fa412b820f01d646544828853233651e4aac82e304d607040a9864907921d24a6c895902e649ec82840eb815e5dd44cc806900861164023840f11f22464af984f3274216142da8855058a03ac85087db1fe50fd605f8fa680fb01f485541b7815e12acabd80611232060c8ca9093208101f603e83f521ae02bc0d381b7082b0eacbba43f580fa135417381b704db02fc7d141b7815e069c850875d058a618203ec3f521660fd40d290b1216a42b43ae804708be06dc7f58069015202bc255957b311e53c403e89190a6a0b8c324919528f209b4850818f058a0182136c1c12d6a051c8df868b307a5aec40e826c836f02bc255818b2a7e3fa4af188710bca179c3a481b7215d0fd60d283f5082702bc4cc8459008e437ca4e93cf031e413c1fb8ff887eb0fd4057899908b2011c86e949d279e063c8268ff707ef42840a391be87eb0fd43ae80af133205ec021845900d2011c255840f2af653c4c30942f2776246c15382c50c1a141c42a90a132fe03ac7f943f58eba02bc4cc8459008612ac207957b29e261849dd89190afe5d921f2c1c10f710f3e402929c876f1494a2a43b18052018c129438585a65d9a1bcc2031bf90dc628e81af25dd0d669ad805b086a4e04a5e400d812a00321a5c5e72e690bbe2b993d485db155cb8042eb83360dc40ba42d18a364ee215dc0192b710ae636e882c85631b6c9c04047808e02ba136c4cd0bc612843a34047808e41ea119d0fb1eee2b0c7c2415982b23aea023c0470eba12ac22f979c845f183427941cf8bce428a0dbc4cd30f90336066955082bf464c44a40a388b212ac4388875120a21b447e95eb2e324a54af984f304ca0d242fd879d116d011e057907b000613540db804721aa028c0af81b7039e08bc16084592afa561c438887510e621b447e891b09e64344b6f8ebe845f000c3aa8f9d07c24362110cfa10d6e3e9a0e7c2c130c106de05181a505825dd20d3c4590ce1069605f8f9c82bf028c22c894f0836000c26a82e7199a5dd20aec6d90c3d) (ReplayFast.packedGroup 6 0x69604b80d70065056ec2b874082b31aa416d880a82af025ca3184a682a75764c99870e81f7306c60b86811839034eaec870f0f5a0fd203fc07f1d7902be01980a38a06038203fd0cb050e41e2032c7cb0d810186c2895d8808f0cc49118ae4801b18f48d7400380061d6c0ac8003015e118401b84ab0449000e030843709aa011c07d80030956056423080af001a034c05180652f4e4b7c26e82bd0e92457c31e989527710196255815908c202bc00680d326ca028c26d85e525be0af40bd8003008e01fc03281570c6e054c0c48e6721fe5dcc2b481a92c460974b9941578006019403f80af02b21184255800d01a6028c26d85e526ca011c02d80fb09aa10dc2418433086218ac28d81530312399c87f87fd0351054e03f902a80cb019403fc4ab02b21184057800d01a6028c96f84dd0e920af4001804727726624a5f804700064ee40ac80af001a034c96f82bd0c7a12ac23080a309ba1d2438b87ad33121b7436c84db0bca135429684f90d364522006c00301f6011c26a8437001a5e9c032800d00c2000c023942b21a10196030915e801b011c001807f0c6e00347f8806502831d5486c407f801a01fc0a081498af243a20a0c43702b202bc023800300b603ec26a962902b60a0432484830ece65dc33b916880ff000c07d8149008d00360a08153001901960578159006e019423080470006016c255840f2c5225dc26e96910502246c48e82bd04ae21b4107807e82a7011c31280610ebe434419c8f9c82931354bd04141808e000c07d84d52f42435a006c0470006018402d80fb09aa10dc868800d1f8504fe36c82d3331101860ac84610956054c0ac8461095602bc01b840f00c2055c0a040618006018402380af034a063c850824b21ad018605781a5031e06140c5817b00c2056401b800301f6011c7fd8ff91eea3f34850863d03aa0b4c09f8ff52cc20524c7f41a78bf20832030c06102b202bc0a0840f0956118401b815785921b34b7090a30af621c2030c15908c212ac030815381a6028c172406180c202bc001804702a618940d28185031e055c87f8417209d055e02380030c6e055c850415380c210dc057800301f6011c26a97ab034e06147e197ab02a6413a0d3c061086e135402380fb00065eac0ac80af294a45a2030c15908c212ac05781a700c2069402380030c6e02bc0c78ff902ae3ffa0d2c14102b1018603087490349018621b8159015e000c07d804709aa0184c5b87ba80c3011c057800302b206dc2bb846109563fe49dc86d90a0e662415e82d325be502c43b84151f02470403041b788c212ac31e8ff9034f17b4c3f41a5815e056401b8461008e000c02d84ab2c5225dcb4882810316061415e8fcd1ff23dd404b863d27721b6436084d10ae20aba0abc2d32755054e9ea82ef288613ec9b78ade80c31b64360940300c1047631e83ce81cb3ab40c28e8c80ff089c03f40d3815e01942308047043e12ac438887510e62414436891b2bd64b6c26e867907cd028e05792df26ca00dc03284610956103c48d8919123a4654482886d233651e436592db00fe098c08c83e906920aac15388df10a613d40ab80e501a5011636c84d130a61b02001d0ab015e05642308047043e12ac00193db02a6221c001c003008a056405780a310e60eacac340a388c202bc023821f095621ac483891b2e324a543bd86cb2bd604741a482652142028c14495ad0fda22ea022c0af008a069c26a82e682b303ec75f4153aeea0f9c376864682930a049f44045808a000e05480fb00065f820a0c153015d01160229119008a02bc0a0841d008a4464057814902a71184255936510e6246c1724149808a03ec76a4045828202bc0a48045060e42840c78f9e808b054c0a48141015e13540ac8045031e43fa0acc0af008e087c0ac828b0e920d1c8508f9f0312060c7f9904927aa536415e826d25bd05661fb80ae82a705240a080af01f60fdc7784149910e02bca9c80fb008e087c0a481b71de1052607d81a51d7d050685581410dca03ec05784d508b21ef44338f9f279e06941678f748283056419483eb215a05ec07d80af008e000c25581850282118401b814902a644a4c1b81ce82931184057804709560b4c99c886d123a0b920a0c0571d2a3aa404a81d527aa035c8df8497251205040a486ef00e10fae85680af03163faa194c15902f603ec057804709aa11640218329059e011416996d9120621bc99c8ec0859f02bc021845902f603ec02384ab030a0b3c15e96d9120623f4437891d267248647568ac31de50ca60ac817b015e011c26a8329008a0b4c1f5828b0e920d1c38b94d9083e3fcc7cf8e672e66588cb4c836d04b9107e3ae90dc868f116405780470c1a18c427988f912062414437987b21b90a2e03280af00861164023821f0956103c26e93bb285e056c4f889192f461e743e185fb120a0d1c14595d287d703ec0018e84865302bc07d8459279e3a5c2f680af09564e844f683ea859f55f42c290a482b342ac07d97a509aa02bc0238003252e508c283860d02b206b4cbf982484db502c051415981f6056476080af2a72011c10f81b7a94a028a0d2c459015e54e44388873123621d447e886d28465b7c94b4159815e11649e7953910e221cc48d887511fa21b4a11929701f65b7c74b40fb81f60564c97804682b343540d2815904da)))) (q (q (ReplayFast.packedGroup 6 0xabe157870e808b0114862436b80ea4f8a135c05f04f90116144826b211a09ac0228f34850700f41e14045850613bc135811b008a3ada0aec4ad09623ae41fc8e90808b09ac141811b008a05740654285a06e56bc7c7415da13200dc44480950d821adc2b38565050a1d240ae82bd06d6201494f907486d72a0c83f94610bd612b49b196711cce3f7a142c6c10aca159c142946120e90a1636c858a808b046c141826b01964264235809500ea1b042b280450e921adc84c846b006e222426486d9050a0af483f84ad0b1a17aca8793bb123659c430685072a3205ec733932b1fbe197c305958b22e25d82142d09902bb11ac01b9691095a41fa022c0950d6e132436c940f02ba1834279890310f6561c15e8713008a197c995426b82360a241b58edf04d60dac142426b8506046c1f0811b01960254264826b08ae0a0c36c960726561b0499a97f32b86046c2c285910e1d161631c865a84d7046c065828311120dac08d80950d821adc2b385651d8616142568ebb28c24d8c74b85eb04d51616141811b06d6222404a86b71d8612b475380410db23b1430b94232a1e060c3a4940f21410f861f080ca86d73cfc141836b09df0f8408d80ca86d70dac14484ef08d644e2277c36b0512161425690bf09de16ba2c2c36b0506046c0658289012a1adc85e436b82360dac0654581a09a56bc7d1436b8992025414186d907c20dac2c084572c0e5fccae1846b08ce1b042b285670b2216149eb45918e5e10149664581895a16042c882c10b5f00ec3ae96908b230b0436085650ace0f8401d86d92d221d242c2858b8e1e20140ae4585a8c242c22c0c2c1095a17ac852436b850602541b545099f2a603a141c28320f5136e25685bf09b50a0e868811b0196046c75f85090aa2179c25684791e7e01042c0828321a91606256807509921964b0f998708aa115c4088535238e136a284c11b1d7e17b423c8f3f0b021614be182e30a1243522c3c5d708a9161623c8f3f0b02161417191630a13587c22b85088b0b046c966934503ee07ac0ea82a1018a41cc0c28c148b03046c75f85ed050e11ac79f866b08f2132408d82a10b020b8c284c0410a11160603a97c3276e4f8cb0a8c15030a412a284c21105824b7c851850910f115fe29a85ba8a13122c9ca433d83960722089c7f302250a1608d8e8a850711acb2e422380be0cf20e5c1c70bce52da0e4c467081a00ec02f85e7243252dc48d891d093a07240e588fb10da57d421195790a120a14141822329590cf6bef846b067915ee40083d4823702fc08d4579895a543a21fc049087d158602581a48abf00a430444f5865e501221fc4652c4a10fa08dc0c30235092e125857509fe5a0a26cd0c723864322119d1532386455a0d4cfbb22ae418c0e3933e823743147ce84790466546c08d84d9035213d436c880521aa153602184b108ca1d7428693f32a1d13d688e96592116446c3ae82c109e906a60d48f5289b311e411988892a36046c26c81a921aa0eac28641a9ad3e3dac258875d09ba246c47d81a889b32a0c79c84d90d6e5c441ba82d914b2289c87744d9a1622a0c88d875d09ea421426c903889eb01042f59544859707749d4423384663cfc23c811b059613d2289d04d21c6142e0c295e12a750b2ea8d82cb21a2435483d84650c2e508c22cc185208d0b2ea8d82cb08b24574232983131c655f222cd0d508ca4f3c7f842cb8336012c0a395df2ee24be406b941103ae074c18696952d060cda119cf3f08f2046c119850b0a26546c7e0845908ca3e4c7c58fab0c2e060c165445988b2546c7e08465124e3e42289c11b08f23cfc7d7850baa3642ac28596552b0e21d447e915d008610fc83e450b8962435483d84650582185cbe044d98306136221bc2c11f1d08ce23c8f3f09ea142ca8d8fbd1f82119421b80e325f2141caf988fd123a4a5c90c8232886f119421b93cf2c1d10de92b8f73086e3dda288c18f2ce1142ea8d850b2caa4574286c04308ca1d74b92450ba1aa11949e78ff125f2141cabe82c120f513d608d90aa89df0b0483b44d9896217ac004959489770b6438b411ba826046c23c847100de132455392d932f24bfc1f888890a36506c25596592ff61fe436c82d929fe1cb43f28a0d06ea475cb2544b38bd644da08dc11b08f112ae8fc9751053e127e19785468927179c2a893132c25046e9308aa708e201bc97f8627099208ac27c83f1009e504c69981472ea20a7c19783510a8e17bca40881902361cc2244c289225511e614490b888831b649f8988b088111862f485512a8d0d2e48d89390695117e2a8818d09b103de8548f3d01ee411221bc18f086d03de02180f688b3063c0c28f8481bb01b406e8032888315ac21a85190e1d00e60ce8038886f185c35a442785a659aa20ec6a92469105e38b94d929450fde41a8cb487eb01340a392f9032e577c0eb8d6887d7061c79143e9a73614321a4c7cf25064eaa1a3c3230f6a1ffc2d5433985ae505a194c497323a1d0a157c2af26e10c1e31882ef85a6104c0168f1e85cb075414d42db81ae065ca0242cf83c62532157c6a929a50aae3e7859e854f4904a48428b8db24e741fa87148513000c8624225acca0892136d47d31bd092e2ba86090a0600ca113c13f27364ee2112d89f0aea1e0c32241cf81b2035c2ba41b7b13e129a0d4d6bf1e69) (q (ReplayFast.packedGroup 6 0x1549ce94612fc907260e4915d0b1642b401d89491f79072601d804500ba1afc0058a6d0236072432d8223050e1d74b168f97007609e630b8588844742c47fb973d2099072608d80450016017436c8093099a129c2b587cf05ae01d4b37865f0f162004389872f259a17442dd405d808a002c16b8a6d02360a240e48efb00ba3b847718e9b0aa2088c77294c1275665d4768860d0fce2192111c43f03a23b4202ec11b008a002c0e481d10126506c040805c839311e4022800b0392074602a83ba83930114049941b0102046c0e4841f314602f4856803b08ce16ba0e4c0450016024ca0d808114da02f40e490af1f2e088c85841c988ce00ec2f681d10eba3e8c0e481cb21c5074695e96770c2e143c7fb412986964862005c2892172046c0058ebe8227024ca0d84c90db24d143af82788107024ca0d808189921b643af865930a5017602e8ec080f349041d4837680bb3aec762843f1d85002e18e80450126506c041858b00f2153c264811b0db2044c02a985f311617bcaec828b08ae1104c2881d12d06087400598a5050e42842da85371f45002eb4182bd08ae024ca0d856b0076132436c800b0b020bd402e85dd0e8e04a422380e131bd01763a484c90e5a115402e808110da2474270826d8bda43420e8c4c9088a110c2e7932304da1d1a005c74900761794270891b123a22c443680812af2002c0a9822c82270c7402280930106162ca0d854f023607443af82a1022614ac32d8485306234da2c0c1e3103a177218ec0450126506c2c580790ad61f3c264811b0db2089418e946130be1af4150865f0b1a5ff438580230436613cac585cf0b861d1c17a83ef1a620a1c86a431d82360114049941b0a9e020c2c581d10ebe044c11282bd0e9216c4caa86170076119cb168f8d1f5a0a84298848504970d9c692422580a222d20e8c0830b1601e402280932836153c264811b0db21644150865b090a044cc578d411a7e107c2f688311a7217146a24113b14a0a1c82690a10b66061c7d184670a6d01e608d8045044a617c03c87490496044c04180930992506c0ac82a10a6217e48a481d0822716d408941d19aa6349c0e885750efe651419187091a3634341d190a083a31e0c19181d11a35092e03c8045044a617cc2791490bf2024c264941b010605643a4811b054201542c5824b0042017418e858108d658fcbef4581854216dc2fd98a4863b0154c4f80930fba03cc2ba94d30d7a0cac3c18709063a4aac0fd8110849713240ac824b0fba1604270845707e2114497f86090895160648c91950b020a1c2db45818b6e160406245b79aaa354c4148d5082a742841808f7480f30114041858b044a01542db86d90126506c26481530c72617c2df807902b6111c305d9312c9d16de26486d9008a617c049941b0106627c2c582af0c72132402a989f012616fc03c815b088e593ca6987dd0d5216da2dfc4c904961f74354998b0b6f1d0c17a832b07de1f142fc91f4844b162c04180450126506c264811b0b6e1d243af8159044a59d42df98a5050e17ee82690a1030e044a2dfc2bd007616c423399552c5a185c7d145bb890a4bfa2dbc58b01060114049941b09921b640ac870f044a16469a282798cb203d413c815a8497132412544f58e5e59ba089d8a5018a044c85040f589921964cc384550fba6532041c11b01ea1d7c1508749008a024ca0d85710ade00ec2c8858b033e13bc38587090452576446485b508ae45242fc852d09c2354c3da891d1a3621b41d280832af203b47bb44ef83324aaa114c7092bb245242fc852d0f6a029460a8c99045231320cfc09328361b640cf938309de149c38493dd09ea197c01197fc8b6b0a1c2c244f580aa15c42b9856f0d7a073cac5917109ea09222c8c0f50ebe0114049941b0236162c3a485910b6342c45458f968b231d242b781510076119c2c898a30b5f58b47cf459188ce00ec2c48617039116262f692bc89df01440cf80a681eb011428b86d90126506c2b885730ade054408d84ef01ea183494182a10b1616443d587b30f621c4c98f82bd0b5e16cc2d8846b215a12146a185891a6d16462c580450126506c07a93dd0bfe024ca0d856f09921b642b8815b0aa70cd42a3968281eb011428b84ef09921b64049941b0ade054408d870f29b20af42c5858d27ba1eb43d7855330aa0a842c885b30b621d746a48d1f01ea3faa2d8d0f12246063480845918b5e185c2c2d0dd214206347fb451789921b64049815701a513be26486d9008a024ca0d85710ae615bc0a8854f023613bc388969b0c1a4a0c3d587e727ba17fc3a082e3329e145c2c285af273e3e7a277c6d9008a024ca0d85710ade054408d82bd0b16164430684ef265a16c432f93dd0f661ec498f85af014a16cc60590a106023faa2d9c287216116becaa82870b5d16c6264815b066a0924b4145afb2aa0724c5245918b16011426486d90126506c2b7811b0e1e16349ee87af30aa054415080a5194e1d7420f90b10eba07267d181c921c51636264865f0c16086c0ad458b817a011228bc6d902ae15c49ee92830bfe1d04171858b0962017c058887f110224e443697df224e145c891458b9f623ed47d9846b161e145a2c2c03b08ce108c47f91c10fce183c28b85070a1e154c81a89491efd13be316862107f34f74a0d43e1857a4a7a1e1c88920bd) (ReplayFast.packedGroup 6 0x1d0a181c14b00160c3c065830189921b6400580d301aa0cdca2b86610e81034e04a8057143e48f4069402b8a8a00ac151414b8016015c180814b06060d9c02b84c92bca0d220a5c00b0606002c264812f02960c0487b805730ba08a4bb887312aea043c14d802101b2086c1ba92f102861eb4354878a8297002c02b8259060608a4b7a412fa78a052cb5d806f00ae04ba0a5c05704b200b410b810b029650ea1a4c2552b7a096415e9731090a141c10d8d3b1eca445c739957c8603132436c800b00ae0c0c180831d06920d9e0a39575005a0964047836687475be41f9949086cf051c087806f0db24bfc1a5c19f0e1d0d261958331054656f43b440f589920c7440e80f4863b0ffc1fd87428603002c180830389921b6402b985d27724984157870f0a3e00a439882ff04b2662c1ae43018016132402b82292ee255d40878021005a035406c82592d76086c978830101964b34242845125fe1ce40cf80828603132410d83008057461401543018992002cc2e80cb03ea07dc05b81e129220bfc6b08f290bd665f4c64841e85ff1eb490a414391ca3154622884118ad04be06a930d0286048409742db85b63d840c68f1085b7063c0c4901e853741841f58f6084532b3c11442859ec217a47b14283a7ba05ca13cc22b019d092eb4a812e843761040674215842a27e201ac21b006a1194765423183d24974354802904a508b66c38c331b06308a114c3f1262d089624281c884433c5c7b88f6f08c23d5a10dc0351d9d07266408c6f1096320a0dec20104063d34718419f8f5a5a520aecf4d23ee397c41a8e1881f7057407d4187a1f617ac0bfcc9d02cf327c4188ca282bb0574347971682bb32c43428ca882373184615838318e1044e87d85eb01d503d6264873d0886178a069c057143e0cdca1c930d089e5ad424240cf890a113a02ec05d1ae214e46e683891bd5020e7138e2b1cfa0c0c41e8e288103311c1d18c8480bb100cc198d70808b598ca1c92fe806b119c23590f08017002c244804501261b64264803500ba1d7c32c998715ca1ab202ec045006a024ca0d85670db2513402e8a6d05ae06f4402976700ff01fc1be807f06560fb490983da80ff0f641eb834f2425017601a86d9008a0204a2683cb001643dc02e80350db20114049941b289a14c400590f70016011401a811b00fe0a840d98c0d06ce0f0a040c00b0236011401a86d9289a024ca0d853121ee01fc1508485084a092c822405d9fde05fc8224035808a00d4049941b00ba03d403a811280bb024ca0d856f010500d608d800b1dd2002c83c8045006a002c2c583bb00aa00ec86590a912923e6a01ac00b20f2033c022805d00aa162c01a800b023601fc15080932836132429880d30f9e15ac13c80450076002c87b81c9057a0204abc886b116200ec108815d0459034e0228093283600d408d805d0b16033c005807f01a6183431c816708ae182a0b3c03b21ee3e6cabc886b11620844118815d86023fba069d945266e5762040c0a50101033e022805d00aa162c01a800b023601fc1508093019e09e402280930f9e506c11285310db2132415e803b001643dcc4580d30d7a06ac385865f01025ff4abc820f0046086c435958b1162173c116874705fe19b417a83ef181d033e01a811b001601fc1508045001643dc0d585f9229230548638187208902067dc98931f11017608d800b21ee01fc85480812196185c15f948a806b002c08d807f054200d402284ef0126506c2b885730ade002c87b94610a2e067caec870b045245242fc852d1aa61ed41d28d1a806b002c2c5811b00fe00d402e90a9010311a4865405da15200ec7cd957910d623ec863803b278225248114035808a0664049941b0ae615bc005811b00fe0a8436c8051044a073c02e870b006a0a6c09b924106ee0cac16d820723aa34c201ac4c90ade07bc0eb941105b64ca49ee832d0cbe4b5a005c479008a024c00586b728360204022800b0db2024c35b811b0442426406782d72b465d9c3ae803500aa18340ae846b20fe15e483a415d82ba564475a40cf82360884759804501261b64005944d0b16088484c86b7214241fc7c79037095a0a1402f83670506059c83a80cf07963f7a110c11b1d7e046c022800b01261b64a2686b70e320c7416b95a306725d9c02a87490c1a02f432d90d5050e00ec1a489492a1e12b4110431d8b16435402280930db2002ca2686b7069611ac143803b21420c741a4434b808a024ca0d86d9001613242b285670d6e0154a3084350a42166c2ca8599266a1c3c32f97fd0046562c8b884050a8e1a4c106832f2df21d1a1a4cf97307a12c46b9431d850e185c15f99548447200438a41d18fc60dda0e4c09300aa5184145400b801641ea0cfc19f0a2d017606b85710ae606ac02884c900f25a940f7930709cd002e022809302360a2436c800b14da0b5c02e84cd0d7e1f3c253856b069207240e88ee11d363aac2f68533192e5c1c76841d18392011400582d700ba0d2435f811b05120a840e8822284f3115c2f74223992e11fc85d8a6d017a06c411182870eba2a2c6088f7903023e1a0e4c1c902363bc408d804500160b5c02e8349063a07241dd80350cb63b143ae82791da90726005805d063a011416b81c906931b6404984cd094e15ac1a4431d808a1b6404984cd094e15ac3e782d714da))) (q (ReplayFast.packedGroup 6 0x110422283931cca1a2472c44459c0633842dc8df88883349c1c98d64887f43dc87e8fa91e961534877434ba29207d40a1829b89921cb48e584548217002406980f703ee042a10bc2c51e8a3ce42328f3c8243085c87e410b80de002c9e2831900ae61742fc81030a521e2c082c10d004e1f3a081c4c90a7a15ac22a872d0bc5034e07b800b00ae1324065809500ea034c9dc828b02060072069c0cb00ea025400580f7061e002402b84c9020a042c0818a1f1312034a085c00901ee042cb3a93d50db2002c03a922d061e0c643a4805730ba132408680cf27a6035406c85352bca47b46db94570f160dd410683f12f861f940e084571022046cc6383eb05366334426883f18ed046e1a5811b06ce0484794434ba1ee43ec090c4e1095a1702085c075012a002c18784c9003a035406c9457019e5f0c2a3410580ea132427a96148203452408040f7821603dc08283330016015c09081472ee201bc00484c9011e08040f582032c624bfc397872d080214c41bd85df0f0e151a085c00b00ae04840a397710db21cc40049575005a096c9ac85310e160af408780f7020a02fc03793c50992023cb1892ff0e5e1cb4c20810b04165a1c1b383a5069617b47b391190a1a3ef21a5d0a10696109623290ad031e3d4a1a5cdf11b9d085e23290ee833f632cc618cb6822755c4626410b8802078ca29811281ef041400580570242051cbb886d900de4f14004825504b20244add8b5323ba1c2c016802908ae141c1bd810b26b205ec10081eb040613ec2ba881d08020b8c097810101ee17b47b39297223104be87b98c1028504160058121278a00240978105052a5aec205961b00de132404781eb040658c497f866f0e5a61040cf81bc820b04bc0a3805704b256ec5a9820103d6080c10b8363020a19bc19b427f8ada5b6a090c1210016015c00484c90196025403a93b70e5e0d2c26480cb00ea4edc397800b30ba1c2c13f93b92cdd0fae2f598008787132439698ef08a90e669d485f884ff1324065820104064edc39787332fe659bc13f94d30e6e06f21cac4c90e5a161a1a5c28b2cdd048609083c30242002c02b8009060609642a291ed0196132403a86c1259a1cbc1788455262e043c69a820c8607015c01682172601048609081df01950486005812100ae002418183750696096c12c870b23da272400581210606132406581f7012a078407981138286044c1b385eb1e510d2e016960a8607015c04b80d7143e5caa157d3dd26b106f68a481439c3e5a84732882f1c35044e0a1811321ed04169e2825523ba4524385837701fb040485040f58eba4312004c00b01fa132436c800900de0c74c398ae506564f1407a805730ba051c1d181970406041418c80ff02120d24048922d08861604031801d29b24fac3c5881b229210947a68d4f2d7a3952082c0fd00de1b6400593c5020a023c97f834b01fa01bc082808f25fe03d436c84c90012080c0cb832b0746051c00593c500ae04445b9881d0e860b8c3e381bd1e9a0abc220846521550abe0b18e31106638fa0dec1bd049710fc8a541bd837a452c2f6915c820b03d407e806f0db21324004820306560e8c0a3800b15ca4f1402b80912b76110c8ee858100f242848a483690201002607e806f001603d436c805700120c3c07f81050692024405f81eb049601bc264815b0886057a125c063143d0026181800b01fa051c07a8201001219bcb5d805704b256ec10b9757066d00260058057099203f405f814700de4f14004828f011e0bd497f949116e604448ee8822801303d4005805701fa02fc0cb814700de4f140bd809104aa56ec22b82bd0a0e4314125809f252e21c4857904100123e5a125cf69156e3d02080c1010b923802080c10107320e346f341019b7a0e1c6e440fd89921b641f5800b01ea132436c82af01fa0c6418780ff287200ac91684c9001661740658095276e033c00e94570a821c5c2a1878b090a1f4c69d91491ce606f207ec00b055e132436c805704520e540808af101fa56ea080c00b00ae03d40cb8375055e08a418184610202092a1cac32d042e00ac12c424b8016132406582010406025403a93b700660b8cb378739049608d41ca424bacde1ce403a836328ae092c3d68082872b110485084451e9a0e546e583891bd111162228d6f1aee0e046be44618016015c07a8197055e08a408895bb2666008415e86d9099200ac1ab83750016617406593b7019e0b8c230873d0d4a110432d90a1088a37446f683811c25118639c966e888b1d7420f904d1e8a42c43f985ed2d390feecc582f50e850e561ca83831b850c0e0f580f484673d94119911682975f646f083811c1903f657895bd043503d626486d9001661740a5831906060c7407a80d901fa1e2c40d874307de0fec106444181ee43da21fc3ad21610fee01382ab0bf103d6005814b09921b641fd806f278a0c0c187831900ae0d240a38091021a14a427d80f507460c740d34425a1ba3d1485885131f450fee18186d909920fae18e83c3ad52032a181c00b02960c3c18c84c90db2617418180d501b20cdc3c59683331620645b943038296002c02b84c9061e0abc1818147287202fc18c810d23ba5a54b41815f26be0bd40ee882329210e96a89907121f90d9e14d90f68693090438842af89921b64c2e93b9055e1c3c28f82ff12ca) (q (ReplayFast.packedGroup 6 0xea417892fb01b615146db80f9082e0064b6b40f9812e1b6407c824281b7132404b841d0016002426486d9012e1f9cc2e825505760af4a4f81790d7e1aa43d1854f30a6089c06784431a7639cc8a4809f21f900d600980090992002c06d80350e1648440b493c5009a0a54047926f2c62096c396802d00521aa49cd816d2e3a082c0fa81711abe0884636822507125ffc62a883318b1089687b8121318231fa0b6c6d9002600d4385800b01b605a40268009052a49bc12d802926b201bc04792ff099205b40ac85d10b8608320b6c0350026002c06d8169052a023c14786bf02da069a110cb7b185a30c46108c2717de30a408c83410d0e25520b4c4c9019647b404a83870d8208340f081d502b100d606d80130992002c01a8295011e05a40c8c3a3081505a60058009052a49bc9e2816921420b6c0c88425033f105478b818d1edd06460c8858482d3002c02684c92c6201bc36c871100164bfc940800902d24c8c939824282d3002c11a92ff012e1afc22540358026036c94080090992002c36c80cb2bca15148f6807525f6067c6af8169331200ac1a88c25006a08920cfd5e525f647b4b4c81d50ade069a04fc2330442027c43b88732382246c2c7841f09c106463ae8dd1072e384a01ac03521ed05a604a84610485036e00984c90016036c3858255246a1aa400b802904ad036e00988ed0012002c00980db009a042c6af93c500de024422b80fb022741a4814915d21fa263c88e410b8992025c20e809709921b6415d942d143e1aa403c8171063a174c0c8874281fb39cc0e440db8196025400984c90d521e6404a84c90d521b64004800b30ba0ea497d801d1abe03ec06d82270909036e04a84c90d521b649ac8d5f001601d408a92ff09fe15d42e78e731ab900760ea969902e215c43eb87a70575004e00484c90016042ca6f8013037e08040f58203003a0a5404796310e5e1cb406d96690f8e06f200ec009037e05ec3a4806f001601349e2809108ae0074ad487c70f7e0954195877f057a0ddc14d86bf02010076004852b037e002c040801d2cea4fa40bc92412cd206f200ec0970db2007407cc16926b1020604b985d0db21edc15740138216002c00480132b52020407e806f009a03e411b808f31b24bfc991803281fb00246af800b278a14acc1890d5191632343448c128103002400995a929be1d24085806f00164f142648081041607d41a7924905c2102c3c1952706660fcc2a3844f08ae4524bc690a105b6434c86898311fe212b422f40d381a642841ce8cb7106a32ea069cc7918ee20a463a40818012004cad494df0216020410680d3028607648a440818db21a842fc4013821601bc005800901fa357c040820b0026023c92d923125fe4c8c0898243025708b48504113a5522802009c0810416002407e8d5f0016537c36c825524d2004c9ac91e90a6231b40cf81131d9a43f2040c00901fa357c085800b29be132403793c509120a54047828f2c624bfc397872d2646136410683992d7610041bd877f02562bb412190a11afe085c04044d983ee3cdc02280f703c6631cbbf44899abe002c026874900de09540488259057a115c014941b0a6203dc14dd0f73182138448d8873013e3d2a07ec0fd021505be14d8df11b720e4c6e9416d83ae011206dc09700de090ca0d816f01b61004b5d40fd812e002c9e2800930ba506c35f852b22924f742fc87b723d208340b680fc87df132450f8179248201e43a1837305e90a9e264817302ee287c94682a68213046c08443a989920c74b54411ba4820ea41ba410b8012002c26480cb00ea537c1c3810b27722d4c08d81bf04024edc35f87330379046e005810b2772537c06584c90db202549f884fb30ba0024699878b0f6a2d4c02d828b070e0e340fa91ed0026323c15d81711abe5a1a085c0cb29be01d426483ef0912042c08d4489869e07d4b7c92cc82370024ad480cb29be0e1c0058075041a07040f081df03aa076c6af8f3709121364411811b0efe4ef226cc19f2efd046e3a480750992204439697f308aa45dc22b853502360fac8654489812a0074230c0a30d810fbe06594df00ea132408583ee88830fac85490c7050a4f3c2a543ef8196537c1c38009071a0e460fa84f525990e3610681d51abe3cdc084438780ea025426486d92c2a1cbcbf98455090a17e42e193f0863365f418c8e65109638721c1c4d921510c664228843107a386a14dcc8518ba0e346234109a14203de4728c4318ae0e1c6224009801603dc00489cd028e4ee424283f1262e051c044c0cb03de5aa2004c0f70992002491a80630d51002600480f7245a002c18c805730ba022407f8109032e08040f5820327720904037829b31b200cc11b809108ae0e0ca2593152cd10e0e8a481430e921324408872d2482115429a83ef08820e4470e83831c010e461c8839d1bcd11066c68d8b108235ea1f7d0f721f6540c2a8855b20a90a6e031801c848313240658075021713d49db408981121b6438a40d380de0a6a044c10b0016002406984c900de03dc187831930ba1b6411d8561048202241de85df02064f221decf3703c6077413f83370f1614f4b41408981120e54106424181a601bc005805701ee0904048823b0ac2002408584c9017e4f1491686d922920d2c10683bd07e60fbc9188747088610fcbc68f29074a) (ReplayFast.packedGroup 6 0x115c05786d909922eb431d985d05ea0aac194941a815f085408940a380de013401984f728350076044807900de002c004863b30ba007418f832f0216018c04fc6b30146506a046c63b30ba042a00ec08900f201bc005804d001218ecc2e801d0e121c1c08581bf2da20234129809f0052081ca0d812b0a623092046c4c9009a5b44c2e863b02161c1c0378239011e58c497f872d2646023204fc7070e12002c31d985d0db20d8c129810100520ef408187cf2c3102365768032803b022426480790016002431d985d0db200740fd91d30116023410381ef07e2027c072823123260a0cb4d894d023602ba04fc63b30ba1c340858d5f1ac1007603c80bf0112002c004863b30ba0444005863d099201bc36c810501ea03fc14a808f0cfe58c497f809f0a0200745b993232c3215bc1b9817481ff002c02684c90db20394118969b054e03fa082c00b0c76617426486d90e1a042c07fcd5f021103d629580971abe60c44f3409f80de013404892ff047204b4b5d4089813e01e4037800b009a002431e84c90db20224126830f040a091c11f8091034a03d4383820105c2102cb7c80bf041607d41f98747088616048a4843f318a3ca4665838f088903d6264830f0321022604f807900160134004863b0c7a0804044409f813e01e40058009245a01bc026823f034a0c3c07a80ff0e0e002c037804d0c7618f4c2e86d9028e04041de81032c3214a408241018bf20d2c10640f5813e01e4005800900de013411f80f501ff03fc08040f58012002c03c809f0992013407a863d24ba1aa48ee802725dd0406031803281eb0934a7f409f813e01e400580090c76617436c80f502021c1c08582032da204ac02e92410a62478c9ac412ba40a03f4097410181ea027c00580090992065c1018101046249749178adb0d51040626480090db2046c02e90f7239a630418c40f5813e132403c806f0016013400486d9047a1c3438481a5023607ac10180af04fe18ecc2e84c90db20aac251812b2c3102be08090a0813f002403c800b009a18ec31e8089828e1c0203cc00b001218ecc2e80790112042c0df8d5f013e4924073800b30ba18ec08587070e12032c10581f500ea1b04032987307860dd411698c72f19027e0448009001618ec04f831f047e094419780cb012a01d405786c0813f022400480790e0e032c04f83870719022600480790112002c31e824081130024005863d0992032c03a86c100ca022406c80d50a8e033a044c0cb00ea025402b86b331be55d4044830280f301e410080f4825714f42ed40f58012002cc2e80f50c7601e4088c10b037d03d60658075012a01e4004800b01ea03fc35940f58db213240658079032e046c07a8075012a07ec004811100ba4282088c00b00ae132436c863b0c7a617439587730d52073c13c811081eb01e4100807900166174004863b09921b6408581bf049e093411e8245019607ec04a8075276e0ea401982f101aa0cdcc57836281cb0064b55402babca0d5c015407981ca002c004863d0196025403a814f00f204ac07a86b28257053c005800901ca032c03c8d5f0db2132408d80950c766174095872b0ee6056203cc09509921b6431d985d27ba0754b4c872b2c4605cc9208079003200b40b495a92492020a0b4c25306be0d5c041414f8db2032c1d4800b001218ec31e8057060208a4187870081cb002cc2e80090c7618f4085824f047a032c04a80750066039407ad3230b75039606586d909920024360800b047a025412780750066140cc2e863b0c7a042c03285750fba1d0c05b873d33160ea408d870d049a091418082290afa086c1b1820b214203940b784431ac20d9c79483a507d6111407a83931cc103966b08367074a11ac23280e51d0d048e4148e628217025c1fc40d3845a49041ba83ed01a635fa07ec06f09921cb4349845481f30b6c87b40818e16107412a407980f21f7c1b9998b066d01160b9817505c20aea00ec31d23b5004e1f88044801300240058013003a027c04580810e1609541a9926e8103004c004801d013e01bc04692ff23aa081c26496310e5a1cbc1f8800b278a07ec10281ef029a464c29584010102357c298978d129a4522040c1230db2020418f87830491027e0fd84c900161b640658089040a081c0f78075259a1cbc39997f308aa12141b0814f27720d4c8fc8d330d424e6c1bb8d5f01ee04ba00ec009002607ec00594df003a4f14026808b011a042c6af92ad01f6081412581c8803b537c2648009002607ec005985d0196022410281ef012a4bec96682f106ba00748ea8d5f01f6027c24286a9044d027e08a80fc806b067c78340138012132400586d900261f9c01a817b037e08041018097013e1c2c35f93590d52153c0b5991306d209549dc80f9011e42848a480db042e2dba07cc7490992032c1b5872f2fe6115c85080f9088205a486390a92a8e3fba0b4c4e1123624e42c783ab1e8103e606d83eb07060a1206dcd751ada0e046bd409f801200d40df8097040607ac100801300161b6406d804d00de02fc04f80f9052a5364937825b005a0fba04fc06f001601349e28009037e025c2648091083a002422b800b037e025c0bd87e70db2095415d82bd07de1afc2a7816b2292428404f80f506f238641c08dd881b7132436c8009006a07ac0df817b0026002c065836b00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2c16a80648027002c015808b00121b6416a84c900ee1ffc9ad870f090a0234a1c801301965ae4228408d8f060cbc18885472b7a113a03bc00b05aa0024c2e80768117002c00486d930ba132438a932b00f3025406d4077a66a019636080ca8057002c31d800930ba4cd407a4009801600ac00482d300f24f14c2e83c900ca14ac03b8123013e022c264881d03c602343c5853d2edd023636c87fb06de09fa045c2d31da613240379193066e07742a193a9089e023c9f44065801600240158079009a0b4c264985d0116023420396bb00ca096c051802d0336074cb118283100259d2032c06f009a08dc031812d00c9028e046808b001600ac03c800905a64f141e48ed3080e45242fc96bb022e030c10f852b232608041848b891912645c626408d8bf2023204fc31510021eda046c00b30ba002401580790116027c1e491490119027e16980970336027c18a823727ba1ae41b681d702e9027e0cd804d05a6096c1ed83d1005a20041b6828303a65aea046c08d0116002c03c802b013e023c11b806f009a132436c963125fe4c8c01983490e5a478a04fc02b001600241698079009a1324037808b011a096c014985d011e58c497f809f10021fec133878a813f1c5c3968142811b4794045c00b0056013403780bf00120b4c06180791da64f1410f842704aa1f6c9f4922d0bf24524295808b080e49c41d783bf025e0bd4b3a817703ea057c2218309182a633c64f9177256a30f2045c00b005601e400487db009a45242fc82d304ae00a412a922d062a030cc2e86d90e221c5408580fd079a0c240754079801600ac31d800902561f0403c808b080e027c36c8205011a5aec9ac81dd004e4ea204fc4c9278a1b64102808d0d164d64295820b03ea009ca2489d70bbd022e00593c50116027c14784c900de02fc36c808d26b2009c05187fb0e0e586429e810902be17341fd40a38db201bc0469359004e091c16994ff07b60f4c0ff81ed2752040c090409f85a61b640469359004e00a4972852b289258643fd881915d9022e00582d330ba18ec02684c90db2027c123828f01161c1c080808d07a65864167920f322a150c19b408b80160134c2e863b02160b4c04f8239048e1b6438987fb0146009c25182cf06fa0f44045808f03d64ea4137409f85a61b6404683b126b101e600580090c7600ac09587c100f217e400584c9017e101c073870705a6027c12380ff01fa235459e40ff80160b4c8a48239048e132420380bf01ce1c1c581813d16762cdc4148b40813f101c00584c900de02fc16980c330ba18ec08586d9040a1a2c8a4820103ea039c38380ff075e018c04f833505ea0c24c7440ff809a04bc264806f017e587407283d902be0bd45b1955e81cf0b4c36c80ff0e2501e62fc80e700f104f6a0d87e30145039e383800b00120b4c01591490c7604ac3e080e701fa050a097c06f07e2464c04840798016002416986d90e261fecb0c80090db2002c16987130ff600ac8a4863b099204ac3e0806f017e030cc2e810b0c1a4f1456d815d2836028c4088b630a9e13fc11f977d07a2113c0bd845700f104ae8e68123852a0c2c204814d06c50486b0c836f2d75046e20c90c482271a2c06741119cbe048c73040cf8a5660c49e68e4a80cb023c227402b801200ac03286d900160b4c38a87fb100261743c5856b01e90196015800b0012033c0324109863a20742f14101899214f42b585db26b2176400f8394819f5fbc005406580ca032a046c56b0fa101de91691e504a900ae00580092fde01dc005800905a6132436c802b0e2a1fec1e091ef011a0952015c00b001201dc169985d09921b6431e863b02021fec0f48707078247bc01582530e7a1e2c011802904ce033a080c00b0c7a002403b82d329fe0e44065408d86ae023203bc5f900ed01e603c90a9307a136c8574079a8463d04a1195471e1101de03c807681eb1b649ac86c101b7024c065407980160024169985d0db2025ca0d85710ae64f74b0c822280ef002c00482d30db201e438a88010ff6036c07a941b0aea13fc27d93b9090a4bfc00a951f00ee4c7418595e504dd03d600b802923c6095caf294fc80f3002c004863d00f21fec38380f52c32506c27f9929020104167288e471bb204f45ed4101801607a41dd80ca81ff53f41fd40798016002416994ff01ce506c31d80ff00f206f491687c107a60cac3f1837c81ff002cbf780ca81eb0acc56d40e7802e00a4271920481b748b48ec825481a7034c4808e670a96407a069c5ed0bd6175491984e4811b57942a282a3230a09c43a34089a2920c6200ece631cc220bc70c40098012030c00e4081b06236aa00ec00b0db20024049941d0332007431d863d017a617415590c51f3a3afc82390ab21a2072c86940798e665f1c994401d8012024ca0d800b00a60b54a0e84c90db238dc388828b0d52020410092352bca4794a8f92fb0786580c242844902c6428400e88331c2900765b780da801302240058079009a002431d863d30ba1b6400e9249011a1c2438380e70402042c05f82051abe034c04782530052506c298822d087d034e005985d0c76013408587070e1201bc31e92ff01224c8c11c80d313c602be09090f6811b007400580090c765d54044800b001201e400e86d909922eb410280bf011a357c100806f009a18f45bc92f10122) (ReplayFast.packedGroup 6 0x15a426240e79c2638fc41a8e42819f082c0fa820102ea0d9c62d8167109220dc65c408d862655d408784fd2c3101b68a485f902b9004e65883f718e5002e005950505aa0484004800b0c62541416a82bd0932032c009806b80da000c035406da14e3cec7cc953d218501ae8548f3d219e54f47cd401388ea01bc487804d05320244361814d26e645c2005c00b002606cca0e40138016004c31e93b90a364d6ca04870e8027002c009808b008b12842b385652c321c3a009c00b00d60024009808315d2207c3c3877f0f0a1ac4269800901066444c54870f047a093c3068825065651dc19891cf057a207c3c393b507fe5c7c1998ae9019601bc01982a501c2114c0d78457214200d406e810b0ca625fc88b4035829603aa009c013239a03d4065401380120234065400b8016004c100941c8027002c067806b00125bbc10580cb03ea08048f480130c7a0454387808f0942011407e401380125bbcb4380fd026e00d407c800301fe027c073400b819e01ac004806d283a580c06182d532221c4c0cc80130e2e1b741bd863d0c7611fc005810082171d4486740dd8eba1d54875406d819e002403688253152207c195877f0fba1f0400484d315d2129a036c0830196033c03691cd01e9033e0358009019e507416a99110e2608040cc87172dc618ec041800b80164282067c06b01ba032c00493c523d25bbc8a48201041607d407e8137019d03f6b4383671e520e942f5875d0221037600480cb011a042a069c1d106ea028e04b84a6811b473424c91e5245a013403782590c0e1efc3e384550f06127a044c825103e0cac3bf87c080db2d4c9dc406b82265fbc16987170c7618f4004806b282e06d4bbb9911094a50245a9847b0106101c06580dd011901aebf780cb0112101c102806d2d7601ac03ec0d5082501ae044840705a65fbc08980cb00da5aec0268717047201ac123863b2eaa18f420380092dde1c5c10083d906fa1e1c9c7820b00f901b6044840905a65fbc08980cb080e01b438b804d0c7a03f203ec6e51ac2028c0698dff00fa431a044c2d300121c5c31d816f06561f04041873b040602220b7c009104a05e2089d7ef05a61c5c31d969b0226505c0da9777094a502436e85a909fa05bc204840703f25e1ca1c837d0d660f620b7c3db0d6601bc065411385a61c5c31d86290c7a5884004816f094a50240c097550812101ca1c8177040a082c8a48112830300240b798a902f30b4c38b863b0f7e020a0bbd175328619fa0b7c2d30e25042e8a485f90631028e051810b1cce406207fc0ff225a17a4897416d892e614a0a4d6b1029105ae1608fde805f066401741698aca155209bc197026d05961aa8272825b12d40964163927600220afc6e104fd056604b829c829f18a4158413d837650ca097c6e5199904b6207890c825711bccb3412388e2608a090d4130195045ea0a91a7052e0952085c0a3030a399c7e940098512002485c41098f0a48d2046c2050119040e3c08785101504060b1815d1e9a20ec70940ff8bda17ac89e40fd88f62eaa06ec04d052a08e406e96ba81eb48b423d91e523aa172a015c0db057600aa075ce2318e60e4c6f440e7a16e3cec85396c508ca429206dc2bb2ae9028e7ad8f0f03023c8204fc079214102360268e3901220d3c98d4079858a3cea02ec5030f1500ae0b88d5e8027115c08a8c96801748b4baa805c8013002c004801309921964cc387d30ebe1b64572863130ba00ac1a1825d0d7650543d195bd32821e2a015c75f09921b6432c84ec802700243af86d9001618c438740098db213240158013001201e43fc87ff001661743c5853d0ac61adc01394490b3a040408485db2d060acc8c981dd311a0cdc0fa806306c501e6004800b00561adc014802700264f14444985d0db25964b88837504fe158c2f985a525825c4402681fb03d60b2c9a496bb014608ac12c402b8992004c005800930ba1b6401580790ffe1fe499593350f1600a4037804d0402081410585a72ef613e4938844f011e0964386825280f300240158079011708045d940798db20024005856700261594b0c8715057a02fc06180788057004c004808d0ffe002cc2e87f90f16022c01480270056013404f87070e16096c12b835106e249ba04fc013001202343ff800b30ba1fe43c5802b011622242518029004e025402686d90566027c56d85a10b3a081c086850501b6023c0b280931fee3d14733927281b701bc02684c904b202449378443065a056a04fc0090016004c02682b3214222248fd87ff0946009c04a806f09921b643868adb0b4216741038c25021a141412384a90122110c0ad408d81161b64046870f013e002c159801309922bb4396808f2c61028e2d287450559027e045800b00260234014804d00c60962046c00b0c76022c01587bf011a1c24574408d801618ec3df800911120234902820314ee4282046d18115d9022e0058013099202fc00486d930ba4cac9ac85670aca586438a82bd1c6e01e69e2806480ef17ac7b48fbf223614348b140659e7e3e7486290ab0a1a4352015c00b0012617436c82d3070a2014a0b863b266a506cb688d7916c62bb2009c009002601e435b401380260024015800b0666022c16a80770f060232009c00b0056022c16a800930ba004c2a280650aca4cd4046c54726b61214ae180ca80cb)) (q (ReplayFast.packedGroup 6 0x19ec54881f0fba129a01dc4cb00ea205425685eb123200ec391891305c61924966956b08a901260048140805b434c01690c48077132c03a87550bd612e440a892112321c8c4b489130c924d4422a84910afd00b6016951d0092023c3aa85eb09722054016800900f600ec85584670d06246c49088fb12d2108c30680671cc6390c23e807509961c8cb0a864905c6115439385350922540a033d8a924ea1c3a024c0492e1a00b2024c049005a023c05f8815097217ac3aa8ebf006e137cb38891b124221cc48a809d21420e9c1cd8850809341ec0248043011e1d542f582d300ce20140da865732ca141c1d6967680cf012404782d300861d542f584b9102a0024b38817b015d012683a808f0eaa2054016800905a600bc0da83cf282e6444cb286290c761b7465a813d0f163fac27e8890805f023c3aa85eb102a00242fc80911cc6100c93a9533063100b601690c900ce01dc01690a91f36002c2069079009201f4061802f1d7a428402f8f9b0972152415f82110da618d405a88c30382071c42b80cd208901f620690c70aa23e6c25c80c31d7a017c2a480b10da6523a03bc02d001641e479e8f9b00ce6414854406780fa00b6869800b00ce00b401780c30366021c40a8755095a17ac00490a100fe3e5c7c78e93081a119c341891b118223ecafa85070da65e5cae294b51f060d942a7807722025c7c1a381532b4a378a03fc00b00ce00b4043802f2142030c3aa84ad0bd6137c48c9195011a4ec4759406583ee5542017c1b3100a0b5c53683392d361c5c36e85a9005e01fa016c087005a01947cb408d8da60ba43c98634805b002c0338087011a1d5425685eb09be246c460802d0c6a4282016c8150eaa17ac00482d7322200b2046d07d20ea103406d408780ce002c004808d018617ac85a8fa721063b24a5b81c1038e021c9509050811b019c0058009216a3e9c84180c30119019e00580670012459c857907f1f4264147a140919cc65bbc70c406780ce3cfa03bce6324ea4f42033c0910012436440a8755095a17ac03b80671f2d01de3aa807680cb1d5420680651f3d036e3aa8064815f1cec0164091801641ea047c00921b10236870833d1d91021e25685eb081a119c02f95bf093a3fea040c16125bd01f6004914e80ef1b4c17493f912d61c9a035d5af128a5552033c4df123621cc33140658da603a201cc05f05d2441a016c5f91cc5004e004808315d2032c41298a9103e0cc4195870f0f0e1f748e7829f27e2134c238975122e25d0a005c0132fde002ca0e800903662cc410082d52c0649d406787a3280e18c48e6402b9cc633ec2dc8e508047008c6178d6f071635da011c02307420e3c6e1402398ce0e2462940138196013400580230ff21ffc00981af2856051cbbd802b0532586401c94068057008c00981af019601340a3977b2856002c3ff87f900125864a0382bd00ca4da40354029800612ca009c00b00462014065804d001249d4014801305320a54047808724de00acb8e820b040207d4978913100ce0ccc03e824331ba038427e85a68057002408a808d100a033c07385a103ee02bc015802d00730af4032402b81d60402009c0230052002c3ff880501960024009863128261b0c35d847500560af4035402b89521c4436d86688027008c014800b0ffe20143fc80cb009a002493a80132e3a082c10081f516f249c4898843d029e1e2c168808d00561de43868675214200e403b81a91ec900e664e8dfd07163762009c009001649d40118029019e020400982bd0046002c2ce93b900c9004e0049275019e16842ce93b9011a004c40293e9007247ec04840cf9e9a0574067884d107639ea067c15d1e9a38944198e208103008c014800b100a002493a863d01d602042d0808d00260234048d0a100ca0e6c1c78de8811b037408590ca8103002c011870d00522014004927500fb1de4015c3ab1e7d00a60058805019656a40148299250100a6065804d001600240158631022e09643828029043203f49eb402b8ffe1efa011c0cb00160024046971d041608040fa8205004628cc015807d01020a6404783e92e3a49d43c287d722ea033c06e80f507d6327472f8e5b0cf60e92040cb79001200ac02680810c624da435d80db021219a2040d14916f25c7400492750102036c91a87850fae1994067867501ba0e9464e408180121c348e787790756046cb61865280fb0814345807d080e5aea015c439060e044a011c08d040a07d4100820b00165c74065821f24e2008c598802b05324bc40478333022a2e748a4854702360412015d271133a002493a9149010200ac0bf4081a4e2002493a870d24ba1de407287d702e2033c6af97ff030d008e046800b24e2082cb8e800905f2032c93a82d308124cc490b87790046023c08a91490a560202011c00b011a082c169927101964cc4102804d04aa094c31e802301224524c7698310236391a046c0cb0012002c93a80ff028e023403681138f46202c8d387bf282a0a5c318941323ba56ea046c1ad011904063868247184902363fd808d05dd03fe004800b24ea01b4065804d001600243d180ff0c620a6408b82d3316a56a440582590fae00a425380fd81fa134a07fc8ed001500b6a6c825b184a00b40b991fa81fb4ab49b440f9833605d207ace3f1c86082c4198e3081d720143fc91fb033a) (q (ReplayFast.packedGroup 6 0x4b042d6808f0b5102b6056876c822701bcb189743290e4d5a056c2d3100a65ba047c49723f2243a025c147009601bc02784750d3e58c4ba184c7261a2dcca43810c80e35a0c5b98a1e809f012c0a3936880471dc4004876e8017008c23c807101864f1455392610c72189c027851b218a002cb2c82d90246267c3c5404f809e01c60118009005a02fc03880c32cb242848558f3f01174364043d7d51f3901f686c907b320a3e72038c0c31e7e43140118009028242ac0118009017e01c4862826d21a23e7486c84b10da6585cc0c8ff107ea411a038cf3f218a008c00481412156008c862826d017e002483d90d11f3a4364ac184b121aa585c0898ff0809f11e401192610012021c0a381172ea2131c047400b8016434a011d0d7018601f4038804f015a64bc9ad997708f265e49308aa70c56146c862875b004606d43fe85a90116081c0449751241e09146bc4023a1421fc4553851b24c218aca2e804f325e65dc9ad8129101216742d182ff0fb2033c10292712ea209140114129954e146c930862b32f2013cc97997726b639e404580831c460b7c907884d1b2e04a2056c0ad0fde4342056d0c51e7e02fc136875b1f3a12c405691fe80fb030c79f8071218a11e483d92610c1a1d6c166807d270e546ca7a88790bc25a1486c40718186435c8558f3f0f7a43147ce800300e242e4bfc80ec826b000c83d90b9231a03b2094ccb304063982008c011208d048609082b521b1048607480bf0e323e747f890ab31c203b208ec409080e0cda08dc40d2a76155c43d9906823346b421a4117828e045a043c04f282611c4553926100de18e429684f9010e126c2274117a82611c455392612ea24f14037851f0c4e45d42299495066a12aa089d0d1008659c422c8147009660bc97c977103ae074c283829327764da422b81651c7104461ea83d705a60c82085cec7219a179c25682e721660cf40e584672b7e00f4840904f1236575c02988fb02624f04afa97271ff1040eb0281030925024604881099f3a3fc424a9046820b486448d92b11272179c2a8858f025205ec28392ab2bb20af437c4103857a621a080c46b21a903fe208904681fb179c83d95f721a903e615490aa81eb4dfc37b40ef8fc60f52076d0d52a364362075c46f2f9a07c2074c0032171039e3a592ce81cb115c32497f281b70b741eb40cd807a63ea05ac29926d10296309885880cf1134abb80668123513436f84c90ad2024cb23935b28e63f5c0b4408f8d324b62046d467109d021e03784fd09f214ec019407f83ae0db407c407d85ba29ba038c4b127b5019e5b99708809311bc32c84c9308610ea017cd33045500ae2a3832f0666076c009d46f00e1002e01680130056002c00492750092000c01788150406082c1038cb51c4a2fac2fc8805298a1ffc2ce93b92f32393419180ef1bc60e5c7fe402f800600b4009802b00160024017859d2f32430a015c0490012004c93a802a806b04acbcc84cb303900ae00485eb1cc6205486c401db1061464bcc400b802600b4005801d00561c3410192aa8057015421a859d0bf100760058009002649d4024802d0836007440a820b0406081c0fb8e25196a2fac68483450232023c2fc401d8016000c0048013005a0074015859d154e430a015c5f90015007600581f700060024009802d019602542fc87ff0b3a165c3df93b90542430c96684cb0e3a1cac875982b0ce9002e00485eb009201fc40a88171026000c0099275005a007403387ff006a02fc00587bf019e3f1410081f5040a268c64e802b19f62f6c6ec8b73038e03b4aa8959b1fb900d647680351cbe033c31391ed1caa353c34490ea80cf00242f58049002649d4001807f1026205400e8817020600d403d80bf001623b472f80cf040207d41028b7926ee268c64e8cfb17b619946d78dd901da04641a68e5b05fa223409a403591da397c06781f5040a2de48f68cfb17b619946a78119069a396c33e826511b2194200ec8010f7e0dfc72f80cf078e0f041d981f5040a32746ec8dfd19f62f6c076833f0f2a0c12009c02d00265f6c004807d0c5e012400e85f9297e4ee4aec9777036a12ea00ec0032fb61b142f58009166600740888e6301d220541ad97db0942022c8a088c72f31004e00485eb0092021c40a807f000602d4009802d001200d404685f8806b022441293b531525bbcc88832b0e1e029404e80352141004e01680090bf202340448825276a62a4b77881f06620cac3878ae90fba473c04e863d0406019c2d58013053e00d426584290cee43ca043c009005a17ac02480b5010e024404980552c0617e40d980c332ee082c1508089104a4ed4c54881f00ce0f2c198870f0efe5eb419191cf085200d433b91048123002401685eb009202d404380030122022441293b531525bbc195870f15d2027431e8067040600d400984cb21e902d605a802d023a01242f58009010e06d40488089104a4ed4c5496ef06561c3c57483d52f5e484a05ac0490bd600242fc80879cc201fc043882923d2397a057c6390e1d027631e9666812300b40048b53239a62bc3e387bf32ee56d424c842f065e0cb43c180150906151c302845480ff398cb77927500fd023e2bb859d1c9a03bc4928514811b2d4cc5782032eed02261058082810f007403fc089063101f6c5492752fb501de01e84672a1d) (ReplayFast.packedGroup 6 0x1b9426a876b0bda5ac42bb810121aa43642fc968b00762ccc48c956d2095008e26a80110dca1dac26580750aee07549f180230ade2b0c86a806d21421e3c17580292d5a0cb413d946b0f8e079433a9741011101b60378f091ff6012e01b80e680470754265807527c61354372876b2d6215dc2f687ef004620340cd946f017e54b43c09236804717e473040118022008c7a390ed21d203b482740238aee008c080804b009b435486c990f123621cc02783c51f9a603c784404b899602542bb84d5026a64ac09b8e4f0a0e12842a7804b0fce09b406e819309c1012e3b7870e8053579498440238052132c04a857709aa040402590d5004651bc0a393230a8e1e0c3c3878909f213fc1da952d27724fc4bf982a100da01340bd804f10e6246c90c990f21cd01b637e872b11da19d2026d46f009a0cb419886ef0f8a10b407e404da8de0bdc08e832b0221008e26a85770052012c06e90d5099601d404a92cd276e2df4b0a81db03be013422a806d27e2627c332832d013a209c2ba8783004502763bf87fb0fc60442036c6dd0c0a209c1be832d00da04441eb83d50f521bfc041404d8aee1354202854727e21e1c27c882706fa4ee4150806d07ae160c15e8f2f009a0312036c6fd11da01b2025c4cb00ea02540258059035a132c03a8095259a2df40ed81ef03be04f491e807f08aa041c06c809d27e2073c3bf87dd00471f14011806c813b1b74a04837d062e15ea03fc05916e6649c2a34029b19242842bb810100fe0374014407fa142132c03a809500b201fc96693b716fa58540f78f37027a48f404e93f1080a115408381cf0efe1aa43ee87c52d0d027636e86db01ee534c04e937080ff132c03a8095009751bc02593f1313e54b4bc484548097016436e86db3056534c22a93b916e651f4019401182a207540088f47029243b4874990f123621cc9b2953f02f63fe401d87768023132c03a93e30aee1354008856f15866084c1584550a7a03e486a804b21424a1403f8019261210d4a3280fd8ede19d2025c06f1ff61d4c025406f831a013c43990d91236643a025cf092d0201ba008c57700960374008404b899601d49f181d5033651bc02580bf2a5a474413d96ad02e200642ac40bf899601d422a806b96e6151c2b88172809f4d9479f4011802211ac265807527c64284014804b85ca056413a96ac8053434c25685e700523c2401b8510802343ac871803b2c25003e0078f9d2fc2012c05f806b057a12c407e96af0022013c07e4011864a004485040fd89aa021600490d680d702fc95584d50012435c080875b03624284258853e80c31d6c027c101064e41ea025d7e109de02fc15e84d50012435c02598210eb60404362878d0675012e26a800921ae12c43ad804b064a4284030804f21c5018685087f502020412025c4d50012435c3ad810100960c9c83f404b8962040426a800901fa435a007cf9d2fc215dc007804b00c211bcbe688c92c9e183431186330a0e01ac2638085057a436486b9685022e2572042d2ab040607ac0d58d330a5a08ac2b585da80d701ac82890ed21ce56bc43f8939284101ae02f806b02464392035c5e700d6413c3a7810280c302d40a490d90202048426e404b801e017cbf0857709de0184025846f2f9a021487290e7024702b483f40859192183415e90d90bce017cb02831b2101012e15e804b010901860cc8ac330421dd43f086e30c020182042d0e5010a439a025c149057a048c235804b21da1fbc0824123a1d60214874400fafc20154c2f83bb2142048c0a2800f00964362007c00f21d50516828804b2099048ebf0805507764284c2f84ef05aa048c02581b92105048e09190ea816b12c405a413d80b25f8c196832f028a04f20a5c2c92f75051e2658075012a570c22a846f2a5a60ac0db40f7984a1c1407b414580b22dcc2a380330f12147c10e830f2ba103e631c80f8827b11543328605036d034e1bb87e101a504de15c992b04ee534a09ac51f289504a69ee937c8247017c025845b2131048648c8117a32a00e207cd40902ad03b6284990e818712b42f385bc817f11bc46486232c9e024c21d80490f9e08aa007c557095e1b4c01c887f1136237c007848c815b0b0c18d408b8d8e1d3c968407d8fea4cec26b92dc80df0b14c7a404f88d61d6429f404d895a63d2025d3b31246643a014c18d29de00a448d850710e64ee479f95ab20f500a62f385fc801711e405680292826546c014800b0ed6012cba88145009a1a54930404d88e201bcba19487154d012e3559260805302fc85580c31e7e013c02580ad001200a4026807c8053022c027804b2cb22014862800b00121d2407c8043022600a473484e080973cfc056804f218a002c13680090e92010c86c80e9095e59c40bd804b306243440ca8ff0811f155c0c295652a75013e79f8f9d218a02b4074951b21b2435c8c6907b0532013c090408b9e7e023c004808b2141023e862808f1e7e002c3a4804301da3e940e2972481db010c3a482c92e4a3e72047d0c5001602b433580ed1e7e03e486b808f026903b686290a1015a19ac00587491e7e03e486b90d100864b3c0764113ae4a5a4405ac4af1f4d02b6011800a809b0134005951b016a11d40478145040e07ec08986950159023e23a8299009a02d4103814503f6044c34a804f01865bec12a82df0e16)))) (q (q (ReplayFast.packedGroup 6 0x119c827904b2586012a024c05f083601ac23381cb00924392039cfa101763dd2037c00f007201bc26a87bd09623e72037c4d50f7a00f4233841b1f3a435c03798310eb64eea037c05f08ce2b0c82380498eb61b2201ac4d50f7a43647ce803521ad00e601184d50012003c05e80b51f3a135400490d9081a012401c86d320f621fca4c941d0332411a035c4d5096212b40aa40239e7e4344037800f007a119c20d806b214201cc011891b10e623ecc0784210846411c28398312cf21b3a039c00f00de13548a4841b001200b4036874901d256fc86990d90076032a037cf3f04da003c86884d500de12c4b76800910c501be23393cf2b7e246c7f888731586603c823406d895e12b4873406b831e54e405c90d280c30334134803080ab014484d404ba4320cf415b404980be01ca01ac05f08ce1d3cc80402b8aa204b2014c18520b9003e75f90ab001e02f40244013850e41ea007c0130092003c07484d50012435c4c984d1012a3cfc014810105921d6c9ad803725be5a4443c848b0bc21bcc306804b0942159c99a865f06b100a679f8993025e4b7c43c88730bc2246c014875b0056040426e402b891612b4379907f0c2a438a014c0950ac65f0c35792ec8027003c014801326b6000c79d90c3006e12bc01590c1022a18f416884572f22027c3aa9690805700dc001802b2f8a42fa015c0371656115cbcf40138092003c01480132f9a0404015803500a9004e265807526b6016c04a942b27720b44a5f86b127e21b44c6e832f066604940094055a1da0524872803b2bfd00d6be684cb00ea4d6c04a85632f864fc4c1584550a7a502486b402b80525f340808f3f02964362014c00f009203a40158029006a436486b84cb012a12bc79f90d50ea663d4bee891b10e64d940bd8055100a42840c4816a80ab0f84c0e85aa806b132c0148095254a4d8c86b81af27c100ae0148095006a435a014c0032172015401481010eb601ac03095ff007600ac30a907e80c33d24a8a908280571d6caff914300760074166907e80530154104801b02564d3401582e321b23cfc83d802929e900ae265836b259a076c0fb81eb0056169a02ac4cb012a158cbe193f100aa0404c15806080d743ac7a282912131018615086e509aa1dac0a4812f05ba190c6878d931b223cbc33980372e4643aa02ad7c308de5fcc32e82f707fa4bb2024d7e1001e3e7426a80550012435c00190b90092591c850805500c204ec04890d280c3024c0994049800642e402a804900c101567ce8003217202d403780552c8e428403681010eb61b3426e891b0fe24ac416386f480ab0154037807d00d6435a03ec10100be1d6cc8090d880df0154bf190d72f9a017c86c80ad20f501b6c8590d680d70eec85090d9009f017c22d907a809323bc2378015003e10c49888048801f003c868404dad9602c2025c03705925b8497088730fce246cb1b930e805701d404a851b01c2151c019842b2b8500a643c887312d2246cb8580e51695004694f85a8801f3afc07490ab001e02f4008899302021354004802b0052435402595dc805301d4b8782e303c2264c26a800909960254561804d0052562c22a952f0e6a1ce42ee85e3041615b4c27859f29a6020c3d59370809b040485098c9009a246c79f9365038a21c402796af2e42413a027d36510ee470401b84dd00fa435a014c0752e1e150ca2b82f103ce4c5c2658095035a0474cc080290b861b7c9ac404d90e66324027402b8022264c080802b09aa0024011804b923621cc79f80372a7e5b847fc402b8022264c08084d50012132c03a80950aee016402582f305e24c5c05b804d0046246c01581ad00d603545b99457023a562c014406b80b200cc209855e809b15dc26a937d032e0b94bb881d1075e069a025c0111326040426a8009099601d404a836b259a4edc5be81db03de01fcb41958b247a00a4015891b0047008c90c875b21c900a6186810f0a3e149ca6994730d5203ba00ecf4900763d0a008c01108de570c29a97f30c9201d42bb80bd003a00a402690d900965c3c1718f3f0612435c9b295532e15012e86c857700d60b8c025892100da25a41e2970b1ff101ae96681c10096246c48c88731226013c06198eb1e8501360088029017a11bcbf9865d2b86132c03a809500b201340d6806b2e1e150c29e811d08de5f3421993550d525ab406d406b80b203aa026c029003a15dc05e846f2fe6192403a98c900d65c3c171806d04da23ac026406d92362484439896926ca3d24b858f4680d700ac48d804a80576324850887312724d947a18f1d1e8e179c1764029803a15dc05e846f2fe61974ae184cb00ea620cbcc90d90a0e34cc27c852d0a321ed4014802b2e1e150c08e848f02f6013c439891b321900a685098c90b2624fc43d804e803b15dc05e846f2fe61974ae184cb00ea07549f1801d00d642840cd80292d5a1e3a035d0d91e7e022c86b404dadda137a025c8eb0047584c869401d88de0754c3884cb00ea4f8c05e95c32fc65e643178115003234cc27c9465003a008c0cd9285005351bc0354023899601d49f181d509aa12ec136983b004663fc10181e48047151c2fc832f2df2050a008c0bd0aee0044011806d0202012c02680752e1e5ac43f7833b12364ac436680290dea1bc415e812f0c1a5802025d0a11e7e436402590d480db) (q (ReplayFast.packedGroup 6 0x62c05c808f0a9e028c83340bd817a4342057c0c30046024c00484c30db202bc8699191208d008e04980231e7d0316ab793fd057a23e411780768187024c00480bf81923afa05ec5510173143c9e780b92acd023e04792970173179422b8074815b03d48ff4093a156435c7f88083012600f4052d0d508d225c2049c0a5007a024c04180ad016717d4c2340ada172117495980aba79e4342052c083007a026403d982481273fc4869803d0dd643447f88031010600f4049919121a5024e2fb8093015624d428390d505920292055ce67209a11a4a1240938cd6611c8d990472172115c2b4894f28da0f9a041c00b1d7d01f62fa987680e3002403986d9315e2afcbed8017008f00242fa85f7098601cc36c93f10d5201c403e8047012610ba023c009098601cc36c862f008d01f6039807d0db20024261865f010657bc049c43300b2024a041c63927ba518499b84ff325901c62758008802b11b43878093274e005422784ff28c21f740414047915e011c0794023818e002200fc009098617d403998770db2128c011801f0a3a01c439883e305fe02cc2eb958a80e300242fa8073040a2b6a019c0090db2130c253807300ae6174019823b23764bd202ec7f90ffe201403a800901921204039805d260a02b428e961880bb1594a41807c808b01cc00486d90e1e06bcb8d973b0a4a128c03e8045015500ce253807102b6111c02e8032815b002426180730db20b6403b80ad0c8a056c3c48552808b01cc00486d9098601142534007896e103c02f82c925be1b34003887127fe241cb74402f8bea133404b8ac303b215bcaa687cf059e5e1c05c8019005e049a05dc4b7081e236c36293fc8173130c2fb806e816f1b3416487ef0eae4b4a05ad47b2f7d01be04b8935015e1b7c0374067b08e013610980150cb211cc26182070406019a00ec5f7003a068402640b1a9a66122048c4f3057a0242057c0970ad2129a011c0230e79029e004807508da00b403286d9098601cc9b185230c4e4cd405385a4812713ec04940ad8f5602ae2ff8644814f22bc02394fc813f11cc1cf409d915e208c03e83312445025602c84bf08da6124219851f01f1024e28c80af0a5902463068076803b130c00e40539eda3464029408d8c2a0b0cba7404d8ad2025c992982c805b016455f4005898200b2000c4bd05d249dc164800500020132045d767076e629a017c46d274e00bc2194087a6de41ba035cb4700d6015203fc5f709e101f6250816c801b0034004407980e604fa030c061330d01de8d7800880eb13a400440738ec20022037c5211fad01b60cb808c80d72d1c02d846d01e24e9c837853d0c7e14b2020c0412fed019631c852726e1002e064800a80c3130c0044055897e11b4837805b01e24e9c31584f90a8e0cd4332957680a717c405540038006417a028c0032299013e001914e8097000c86440498006424201ec0310077031c79f4039ac6658f2017d851005d00d6001914680634314001c00309aa002a016c56f094d008e22185d8803b15a40d186a2801f1b34a3d935280073afc007841b000600b403584d50f7a008c01e8467003a06cc86b875b258601dc26e861d123624649589195006a017c0668031267a54041318268806b3e3c0299647014e428415e9238805b008c2b184d5001e000c3de802d099a007404981b32a2e034496084a70a0e200c91495f509f223e49a491950382556c7ce402d801e000c01a401d89aa003c001982480370f74a9c40038046007401d800f0072119c01e84d5001201b420d802d0e924eec28380770c1a171c85084dd124225a43b78093000606cca0e95ed0092012c3fc87ff0e160c8c05392c700360144146804f2ffa61d432490bd1ad6430a028c0651269013e10593572655012e0d9941d0b8e428426a80091a460424873804f1f4101260d98467007a1354004806d0e924eec283805129aa1c2c2d697ad040e04340108b7301d2115434e844e807702f400ec0390046003c00e84d5001201b4233841b081a00ec01687490ede13743358919232a01247848f0100be033499e9107093a098c030404988ce1d2426e891d10da24648ca891b10e601dc306803d2776141c26a80092a72044c0bd82bd2bda5d9c85082c12b5a550c7ba403b89aa002403684670836038c01687490ede13743358919232a00ec7a18f012b5e0f9499e403b88ce137448e886d1232465448d887300ee183401e93bb0a0e135400481132a720af4c5390a10582060c01d8935254217940e081f3296e4b2c02b84368077550c7c1401d81d2135400490d909aa002401c806d0046003c01e846700921d54bb193bb00ee00ec48d801d0a0e18347fa88732b0e54e4ad682bd02f65d7c850404989aa002401c806d0046003c01e8467083606bc47b802d0eaa5d8c9dd80770076246c00e85070c1a412c43995392b0e57b40c182bd027100e601c800f00461354004803d08ce545c05e8507016a05049dd403989aa002486c8023001e00e4b2c90a1010e3cfa01cc4af004659648508003001e135497680391e7601e43aa96928073133c04a82b9001260e4be14023a1a201bc011800f007a119c20d84d500721ef4035804b0eb64b0c26e80771236247430e88fb10da012415b80728093119c423805f00aa0122025c00f0836135408590e48093012420d806b007a) (ReplayFast.packedGroup 6 0x4342011d065006e017c01140258036005c008802d003e1b6403984c3006e017c020857704fa015cc4f8045311241743ee8463004a4cdc14393b900750116251802d098601cc23680b100ea1aa43ee81630111010600d80170012434200fc0170022006c03986d90986025c25385710ae600fc00f988500ee115c15e8091007900fe0028ff0801300242fb80a68043463c84b401b801e435a002c005006100660008050802b013c008c00f0109001e8c78048800b00140008061000b00448688015003207642fa80830022001c03e90d7012e15bc26085df0d2e0014a7d86fb28d60084be78432802b020ca9f8871232a0064008800701c6435c00a93b321b1005604b84c3002e01d403986d90416011c03893f10e1e5f6c2b980150139006600d80190022038c86b904721a2003c2ab953f21b221c4b7990b900d6010483d401b8032004400b90d7208e42ac868811b21b1006600d801910e24654049808280670a84346401b8022001c04185f5098201d4a7d8021022a006a010d0ab21a264e486a401ba0f643448ce90d880330044a9f90d08023001c04185f700360084019803f00320704029887f10e60114008906a808b020c0108007003600cc01f80190382014c43f88730bee0114bc083df2141011601990d6807f17dc261801700ea01bc83540198066008400d80070032411a008ce6701420af401f953920a641640da8805002100fead688a520b2045481e40198bee038c9e8819d126a5c7caa887ad276a1f6400c80df16e614bc219803f28c2459201fc7d9180e062401f97810772332c0438486807f518487f4033804217dc0038083007e038c007804527a224d43d696e110e2465402981c12aa2037c2979551003210cc06f85f727a25c7c3ec89350f5a01ec3c586230065014e99e8a73097a459a022c01b208d008600d800701c6411c26085f70ac6025c9e8819d126a5534c0980532c461eb428d92990032008439486030865006e01f817d0136020c4389195276601840418007232221c48ca93b302a217dc00d916500ea017200dd87921b201cc86b4007808a001c23b801b22d2003c000916a800f001c00d8017223e0004890404589d6001c00d808300b6435c007803f21a243640c5804480bb01748b3405b8cd6006c02d817b1cce062449a93d10ad2435c850800f2ee665ac17d8b53019e07d41d9817480b7006c02d90d700c3003c86c405da32241b202dc01b08ae020c02d846d0c96000489d405b800e006c026c001223d011604d8871120a293c855803d88da42e2003c01b08ae020c20d8007007a17dc022872512e243b2022c41b000e436401e90d508ae11cc86b90b9129e0f9c12f854f28d900f622b80aa8037006c01e801721b100f600d845708da11dc04190d5007a42e400990d9008701cc26186d9004900f685c90d900e6130c36c8079001a4ff415e887101420624850401b88ae006c236847721aa00e485c401b88ae010c335808321564f3c86885f7007a463c00d4043810642ac39290d4807b399c0c4811e8077425c13e903c8047434c13e9046801f010c00b86e5004600f404c8ccd00620324366803b10f222cc42f938d1d7e0b8c04690d508ee61343b185f50bee480c86990d1001e42e2021c02320f500eea7a972c804700f4011800b002e00c45a38ebf006e435405b90d08047005c005805b007a1b9416486cd0062130c5a385f700665c442b18ebf00be00dc96f887910ea178443681190a36435401187e7258206d4069815f26224dbc1304033a1aa3afc01b805f05924b7c43c887110ea17848ca886d00461f9c9e8809280471b34056400f8fde17a42a884b7081e1b3400788832995007e36c8156802f42ac003c05d0076005c0038023158601a40398067010a018436c85f500ea115c0b1801f21aa4f9402190d1208e41eca75818510ea4a5c0e1942310da141c140855d0d121834a1380fb16be1c3c09887cf322656ea00fc1af25e64b0400f86b68047001c0338085002e03240348033008a00ec026804300ae01fc2348023232a024e86995af208d01fe7798ead0a163bc202bcef522c641a4135915c809b005c0038069032e00ec02b805d27ca013483d405d80ce02fc0424057802e001c033808500d2011486a403b80ce00ec042404d812e506c2b8857301ae01cc36c805730ba58649ee870f0f5e2ea2022c04d32d100ce00384c900d201cc36c8067010a005c06380a9035e17dc04f807f08ae3cfca0780450ff21ffc02e8077057a55f4283965300660b62030c65900c101a603390d680c307f40304067800e00c400b80c9007a3afc05280b300cd007626193fd08ae61da003d0ab2172002c003803d1d7e435c22e8092800f42e4034800b007a007401884c3208e028c75f90d308ba17d4003401da17242ac01e801d0062435c057809380e6024a00ed0b9003a42aa057c45d017d007601e801d008612dc20780171586434c86885510169007600b803109860072047c885011d028e20680fe8127002426186d901890246c1a92de811f10349bc4017a156005c7f8402390e223e404892de802f024c04786bf0186017c206800900e6008c04c8e672a7221c443a886d00fa115c9e781c328464a5c140860d2daa083c86880770db21a9cb2c801700c6499a047cff10126002426186d9004602bc05e915b0a1e))) (q (ReplayFast.packedGroup 4 0x1cc00b800b000600542608013001a42e415e80908013436400a81c3008600a2003c5f53099000e75f800329760022001c0030012006c00480110006006401f803700be12f40028007009a6114952984b08ae00048b480252275001e001800900220134004800300321c642438b4700aa00048af9169005644ea001c011007e02640548003215600b40654003802242ac0048003000e008401b805f097a001400f845708da008c84c908d004b293c9cc890b10de22149714023a31e002200fc009007e4a94001801f0012463c01b805f0076425200fc0590866189c952800700ca1c6404a81290382014c43f918f212a42342a893f4800700fc03280592856045400f804b0006120c04b80d7143e01b49ee98d1029d007e08a800921aa115c01c803c802300248698011003e4342001c037006a4e8c001401f897a1b4c04793b2803700048b24011a1a600440e081c7007e4a848234011800a3fc4004871900a621fc0408011214223ec15e8031255e17dcbf58507011618340e64011afaa002675f90d9006e001400b8011003601cc00f8023204e419c016800922c6456c0c294eb0aae21c40128075022a058c1018032804b0044261801708ae11b405d9136804700147f8801f00361b6400884c3002e00dc01293f1004e018cacd80232746) (q (ReplayFast.packedGroup 2 0x411a000c083000e21fc439800b00060004002803f30220eaca9e80a102f63db429190aa800f4ecc0024001a1ae0004002c00b1d7e001c868800b0006436400b800530363fc2003d0d9001e435c01b90d9002a002c0018017005e17d400380730db201d422b846d0012003489c9069003a605a006d0d90db2) (ReplayFast.packedGroup 1 0x1018200c2000cf9d0002031c01840019e7e00c40418037000200149d9887f10e600fc00194eb21a1000e00580031586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37686 : (runProg 6 (evenMask 217) (s37686,get4 s37686 0) p37686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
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
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h80 h85 h88 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u89 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u59 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u123 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u64 := (R (R (R (R (R Z7672 u24 24) u44 44) u88 88) u108 108) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3202,Z7242,(R u1 Z3 1)⟩,⟨(R u80 (R u72 Z817 72) 80),Z4182,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1603,Z5068,Z1603,Z1603⟩,⟨(R u121 Z2519 121),Z5691,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z164 u8 8),Z3385,(R (R Z7509 u24 24) u88 88),(R Z164 u8 8)⟩,⟨Z989,Z4378,Z989,Z989⟩,⟨(R Z1868 u108 108),Z5153,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2658,Z6714,Z2658,Z2658⟩⟩,⟨⟨Z492,Z3639,(R (R Z7716 u44 44) u108 108),Z492⟩,⟨Z1324,Z4576,Z1324,Z1324⟩,⟨(R u121 Z2106 121),Z5298,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2784,(R (R Z6889 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z678,Z3862,Z678,Z678⟩,⟨Z1501,Z4909,Z1501,Z1501⟩,⟨Z2339,Z5462,Z2339,Z2339⟩,⟨(R u121 Z2932 121),Z7049,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3259 u123 123) u128 128),Z7267,(R u65 Z25 65)⟩,⟨Z884,Z4232,Z884,Z884⟩,⟨(R Z1734 u38 38),Z5089,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2568,Z5747,Z2568,Z2568⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3447,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1038 u88 88),Z4440,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1901 101),Z5176,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2681,Z6758,Z2681,Z2681⟩⟩,⟨⟨(R u91 Z544 91),Z3694,(R (R Z7752 u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R Z1357 u89 89),Z4628,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2160,Z5349,Z2160,Z2160⟩,⟨Z2819,Z6923,Z2819,Z2819⟩⟩,⟨⟨Z703,Z4058,Z703,Z703⟩,⟨Z1517,Z4931,Z1517,Z1517⟩,⟨Z2371,Z5514,Z2371,Z2371⟩,⟨(R u57 Z2956 57),(R (R Z7113 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3277 64),(R (R Z7333 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z920,Z4280,Z920,Z920⟩,⟨Z1788,Z5113,Z1788,Z1788⟩,⟨Z2588,Z5784,Z2588,Z2588⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3519,(R (R Z7657 u24 24) u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u21 Z1101 21),Z4488,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1986 101),Z5201,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2698,(R (R Z6823 u24 24) u88 88),Z2698,Z2698⟩⟩,⟨⟨(R u80 Z592 80),Z3750,Z7785,(R u80 Z592 80)⟩,⟨(R u27 Z1398 27),Z4670,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2211,Z5379,Z2211,Z2211⟩,⟨Z2855,(R (R Z6976 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,⟨Z1539,Z4986,Z1539,Z1539⟩,⟨Z2407,Z5593,Z2407,Z2407⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7154 u44 44) u108 108),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3327,Z7371,(R u1 Z90 1)⟩,⟨(R u27 Z938 27),Z4332,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1825,Z5131,Z1825,Z1825⟩,⟨Z2639,Z5848,Z2639,Z2639⟩⟩,⟨⟨(R Z455 u89 89),Z3579,(R (R Z7676 u24 24) u88 88),(R Z455 u89 89)⟩,⟨(R Z1147 u88 88),Z4532,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5251,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u101 Z2740 101),Z6850,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z637,Z3813,(R (R Z7821 u44 44) u108 108),Z637⟩,⟨(R u91 Z1430 91),Z4712,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2299,Z5412,Z2299,Z2299⟩,⟨Z2888,Z7010,Z2888,Z2888⟩⟩,⟨⟨(R u80 Z759 80),Z4148,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1559 27),Z5042,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z5648,Z2433,Z2433⟩,⟨(R u121 Z3149 121),Z7204,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3206 u128 128),Z7249,(R u1 Z9 1)⟩,⟨(R u80 Z822 80),Z4190,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1644 80),Z5074,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2532 121),Z5699,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 Z180 72),Z3415,Z7516,(R u72 Z180 72)⟩,⟨(R Z1011 u24 24),Z4396,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1879 37),Z5158,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2662,Z6723,Z2662,Z2662⟩⟩,⟨⟨Z504,Z3645,(R (R Z7734 u44 44) u108 108),Z504⟩,⟨(R Z1332 u25 25),Z4588,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2122,Z5309,Z2122,Z2122⟩,⟨Z2792,(R (R Z6905 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z688,Z3868,Z688,Z688⟩,⟨Z1505,Z4914,Z1505,Z1505⟩,⟨Z2348,Z5490,Z2348,Z2348⟩,⟨(R u121 Z2942 121),Z7060,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3265 64),(R (R Z7274 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z898,Z4244,Z898,Z898⟩,⟨Z1752,Z5093,Z1752,Z1752⟩,⟨Z2574,Z5751,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3460,(R (R Z7644 u24 24) u88 88),Z300⟩,⟨(R u21 Z1044 21),Z4448,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1958,Z5180,Z1958,Z1958⟩,⟨Z2685,Z6769,Z2685,Z2685⟩⟩,⟨⟨(R u91 Z555 91),Z3716,Z7760,(R u91 Z555 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4648,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2164 u108 108),Z5357,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2831,Z6927,Z2831,Z2831⟩⟩,⟨⟨Z707,Z4080,Z707,Z707⟩,⟨Z1521,Z4939,Z1521,Z1521⟩,⟨(R Z2379 u102 102),Z5529,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2976 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3281 64),(R (R Z7337 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z925,Z4296,Z925,Z925⟩,⟨Z1808,Z5118,Z1808,Z1808⟩,⟨Z2594,Z5799,Z2594,Z2594⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3539,(R (R Z7662 u24 24) u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u21 Z1105 21),Z4500,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1996 101),Z5206,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u37 Z2706 37),(R (R Z6827 u24 24) u88 88),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u80 Z603 80),Z3764,(R (R Z7798 u44 44) u108 108),(R u80 Z603 80)⟩,⟨(R u27 Z1402 27),Z4680,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5386,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2859,(R (R Z6980 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z742,Z4126,Z742,Z742⟩,⟨Z1543,Z4994,Z1543,Z1543⟩,⟨Z2415,Z5601,Z2415,Z2415⟩,⟨Z3105,Z7160,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R (R Z7379 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u27 Z951 27),Z4346,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1834,Z5135,Z1834,Z1834⟩,⟨(R Z2646 u123 123),Z5852,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z463,Z3595,(R (R Z7682 u24 24) u88 88),Z463⟩,⟨(R u21 Z1164 21),Z4542,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2054,Z5256,Z2054,Z2054⟩,⟨Z2755,(R (R Z6856 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨Z651,Z3824,(R (R Z7827 u44 44) u108 108),Z651⟩,⟨(R u21 Z1461 21),Z4720,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2311 101),Z5431,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z7017 u44 44) u108 108),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z776,Z4156,Z776,Z776⟩,⟨(R u27 Z1570 27),Z5049,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u64 Z2438 64),Z5659,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u64 Z3160 64),(R (R Z7227 u24 24) u88 88),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3211,Z7253,(R u1 Z17 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4210,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5078,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2548,Z5710,Z2548,Z2548⟩⟩,⟨⟨Z191,Z3434,(R (R Z7539 u44 44) u108 108),Z191⟩,⟨Z1019,Z4408,Z1019,Z1019⟩,⟨(R u37 Z1885 37),Z5166,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2666,Z6734,Z2666,Z2666⟩⟩,⟨⟨Z509,Z3665,(R (R Z7741 u44 44) u108 108),Z509⟩,⟨Z1348,Z4600,Z1348,Z1348⟩,⟨Z2136,Z5327,Z2136,Z2136⟩,⟨(R Z2802 u102 102),Z6909,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z694 u16 16),Z3881,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1509,Z4919,Z1509,Z1509⟩,⟨(R Z2354 u38 38),Z5495,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z7088 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3269 64),Z7279,(R u65 Z33 65)⟩,⟨Z907,Z4252,Z907,Z907⟩,⟨(R Z1760 u102 102),Z5099,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2580,Z5770,Z2580,Z2580⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3489,(R (R Z7648 u24 24) u88 88),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1055 21),Z4462,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1962 37),Z5187,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2689,Z6774,Z2689,Z2689⟩⟩,⟨⟨Z565,Z3722,Z7772,Z565⟩,⟨(R u91 Z1387 91),Z4658,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2168,Z5366,Z2168,Z2168⟩,⟨Z2840,Z6948,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z711 80),Z4096,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1528,Z4949,Z1528,Z1528⟩,⟨Z2388,Z5572,Z2388,Z2388⟩,⟨(R u121 Z2980 121),Z7131,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3288 64),(R (R Z7341 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z929,Z4308,Z929,Z929⟩,⟨Z1814,Z5122,Z1814,Z1814⟩,⟨(R Z2619 u59 59),Z5819,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R u1 Z417 1),Z3568,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u1 Z417 1)⟩,⟨Z1138,Z4508,Z1138,Z1138⟩,⟨(R u101 Z2000 101),Z5227,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u37 Z2714 37),Z6839,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z618,Z3783,Z7803,Z618⟩,⟨(R u91 Z1422 91),Z4688,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2278 37),Z5400,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u64 Z2864 64),Z6993,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4134,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1547,Z4999,Z1547,Z1547⟩,⟨Z2421,Z5613,Z2421,Z2421⟩,⟨(R u57 Z3123 57),Z7178,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3372,Z7384,(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4356,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1848,Z5141,Z1848,Z1848⟩,⟨Z2650,Z5860,Z2650,Z2650⟩⟩,⟨⟨Z473,Z3614,Z7693,Z473⟩,⟨Z1193,Z4550,Z1193,Z1193⟩,⟨(R Z2058 u102 102),Z5285,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R Z2774 u38 38),(R (R Z6863 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z665,Z3835,Z665,Z665⟩,⟨Z1483,Z4728,Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z5441,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z2911 u88 88) u128 128),Z7027,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z809 80),Z4166,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1585 91),Z5059,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2463,Z5670,Z2463,Z2463⟩,⟨(R u64 Z3173 64),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3251,Z7259,(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z4224,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5083,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2558,Z5734,Z2558,Z2558⟩⟩,⟨⟨Z247,Z3441,(R (R Z7548 u44 44) u108 108),Z247⟩,⟨Z1031,Z4424,Z1031,Z1031⟩,⟨(R u101 Z1896 101),Z5172,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2677,Z6754,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z518 27),Z3689,(R (R Z7748 u44 44) u108 108),(R u27 Z518 27)⟩,⟨Z1353,Z4614,Z1353,Z1353⟩,⟨(R Z2143 u44 44),Z5341,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2806,Z6914,Z2806,Z2806⟩⟩,⟨⟨(R u80 Z699 80),Z4051,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1513,Z4925,Z1513,Z1513⟩,⟨Z2361,Z5505,Z2361,Z2361⟩,⟨(R u57 Z2952 57),(R (R Z7109 u24 24) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3273 64),Z7310,(R u1 Z37 1)⟩,⟨Z913,Z4264,Z913,Z913⟩,⟨Z1773,Z5106,Z1773,Z1773⟩,⟨Z2584,Z5776,Z2584,Z2584⟩⟩,⟨⟨Z352,Z3512,(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),Z352⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4472,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5191,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2693,Z6801,Z2693,Z2693⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3743,(R (R Z7778 u44 44) u108 108),(R (R Z588 u16 16) u44 44)⟩,⟨Z1394,Z4664,Z1394,Z1394⟩,⟨(R (R Z2194 u44 44) u59 59),Z5375,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2850,(R (R Z6972 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z715,Z4108,Z715,Z715⟩,⟨Z1535,Z4981,Z1535,Z1535⟩,⟨Z2401,Z5588,Z2401,Z2401⟩,⟨Z3052,Z7146,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,(R (R Z7355 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z933,Z4322,Z933,Z933⟩,⟨Z1819,Z5126,Z1819,Z1819⟩,⟨Z2626,Z5841,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3574,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u65 Z441 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4524,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2032 u38 38),Z5242,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u101 Z2729 101),Z6844,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z624,Z3789,Z7812,Z624⟩,⟨(R u91 Z1426 91),Z4700,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2290 37),Z5404,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2871,(R (R Z7002 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z754 80),Z4140,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1551,Z5037,Z1551,Z1551⟩,⟨Z2429,Z5634,Z2429,Z2429⟩,⟨(R u121 Z3138 121),Z7182,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R (R Z7504 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u91 Z979 91),Z4364,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1860,Z5147,Z1860,Z1860⟩,⟨Z2654,Z5869,Z2654,Z2654⟩⟩,⟨⟨Z481,Z3632,(R (R Z7712 u44 44) u108 108),Z481⟩,⟨(R (R Z1197 u85 85) u88 88),Z4564,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5293,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2779 u38 38),(R (R Z6867 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z670,Z3854,Z670,Z670⟩,⟨(R Z1496 u89 89),Z4905,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2330,Z5452,Z2330,Z2330⟩,⟨(R u57 Z2924 57),Z7044,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u80 Z813 80),Z4174,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1592 91),Z5064,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5680,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3192,(R (R Z7235 u24 24) u88 88),Z3192,Z3192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3203,Z7244,(R u1 Z5 1)⟩,⟨(R u80 (R u72 Z818 72) 80),Z4184,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1606,Z5070,Z1606,Z1606⟩,⟨(R u121 Z2523 121),Z5692,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z166 u8 8),Z3388,(R (R Z7510 u24 24) u88 88),(R Z166 u8 8)⟩,⟨Z992,Z4380,Z992,Z992⟩,⟨(R Z1869 u108 108),Z5154,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2659,Z6715,Z2659,Z2659⟩⟩,⟨⟨Z495,Z3641,Z7719,Z495⟩,⟨(R Z1329 u25 25),Z4578,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u121 Z2109 121),Z5300,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2786,(R (R Z6894 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨Z679,Z3863,Z679,Z679⟩,⟨Z1502,Z4911,Z1502,Z1502⟩,⟨Z2341,Z5463,Z2341,Z2341⟩,⟨(R u121 Z2933 121),(R (R Z7056 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3260 u123 123) u128 128),Z7268,(R u65 Z26 65)⟩,⟨Z887,Z4236,Z887,Z887⟩,⟨(R Z1735 u38 38),Z5090,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2570,Z5748,Z2570,Z2570⟩⟩,⟨⟨(R u72 Z285 72),Z3449,(R (R Z7637 u24 24) u88 88),(R u72 Z285 72)⟩,⟨(R Z1040 u88 88),Z4442,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1902 101),Z5177,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2682,Z6760,Z2682,Z2682⟩⟩,⟨⟨(R u91 Z548 91),Z3696,Z7755,(R u91 Z548 91)⟩,⟨(R Z1358 u89 89),Z4636,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2161,Z5352,Z2161,Z2161⟩,⟨Z2827,Z6924,Z2827,Z2827⟩⟩,⟨⟨Z704,Z4062,Z704,Z704⟩,⟨Z1518,Z4932,Z1518,Z1518⟩,⟨Z2374,Z5516,Z2374,Z2374⟩,⟨(R u121 Z2973 121),(R (R Z7114 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3278 64),(R (R Z7334 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z921,Z4286,Z921,Z921⟩,⟨Z1799,Z5115,Z1799,Z1799⟩,⟨Z2589,Z5785,Z2589,Z2589⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3521,(R (R Z7658 u24 24) u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u21 Z1102 21),Z4490,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1987 101),Z5202,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2699,(R (R Z6824 u24 24) u88 88),Z2699,Z2699⟩⟩,⟨⟨Z593,Z3756,Z7791,Z593⟩,⟨(R u27 Z1399 27),Z4672,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2214,Z5380,Z2214,Z2214⟩,⟨Z2856,(R (R Z6977 u24 24) u88 88),Z2856,Z2856⟩⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,⟨Z1540,Z4988,Z1540,Z1540⟩,⟨Z2409,Z5594,Z2409,Z2409⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R Z7155 u44 44) u108 108),(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,Z7373,(R u1 Z91 1)⟩,⟨(R u27 Z941 27),Z4336,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1828,Z5132,Z1828,Z1828⟩,⟨(R Z2641 u123 123),Z5849,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z459,Z3589,(R (R Z7678 u24 24) u88 88),Z459⟩,⟨Z1148,Z4536,Z1148,Z1148⟩,⟨(R u72 Z2044 72),Z5252,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R Z2748 u85 85),Z6851,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z640 u5 5),Z3816,(R (R Z7823 u44 44) u108 108),(R Z640 u5 5)⟩,⟨Z1446,Z4714,Z1446,Z1446⟩,⟨(R u101 Z2304 101),Z5414,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2891,Z7011,Z2891,Z2891⟩⟩,⟨⟨(R u80 Z760 80),Z4150,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1560 27),Z5044,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z5649,Z2434,Z2434⟩,⟨(R u121 Z3150 121),Z7207,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3207 u128 128),(R (R Z7250 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u80 (R u72 Z823 72) 80),Z4194,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5075,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2537,Z5700,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z184 72),Z3417,(R (R Z7524 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z1013,Z4398,Z1013,Z1013⟩,⟨(R u37 Z1880 37),Z5159,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2663,(R (R Z6724 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z506,Z3651,Z7736,Z506⟩,⟨Z1344,Z4592,Z1344,Z1344⟩,⟨Z2124,Z5310,Z2124,Z2124⟩,⟨Z2794,Z6906,Z2794,Z2794⟩⟩,⟨⟨Z689,Z3873,Z689,Z689⟩,⟨Z1506,Z4915,Z1506,Z1506⟩,⟨(R Z2350 u38 38),Z5491,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7062,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3266 64),(R (R Z7275 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z901,Z4246,Z901,Z901⟩,⟨Z1753,Z5095,Z1753,Z1753⟩,⟨Z2577,Z5752,Z2577,Z2577⟩⟩,⟨⟨Z317,Z3462,(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),Z317⟩,⟨(R u21 Z1046 21),Z4452,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1959 37),Z5181,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2686,Z6770,Z2686,Z2686⟩⟩,⟨⟨(R u91 Z557 91),Z3718,(R (R Z7769 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z4650,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2165 u108 108),Z5358,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2834,Z6928,Z2834,Z2834⟩⟩,⟨⟨(R u80 Z708 80),Z4084,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1525,Z4940,Z1525,Z1525⟩,⟨(R Z2380 u102 102),Z5552,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2977 121),Z7122,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3282 64),(R (R Z7338 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z926,Z4300,Z926,Z926⟩,⟨Z1811,Z5119,Z1811,Z1811⟩,⟨Z2600,Z5800,Z2600,Z2600⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3563,(R (R Z7663 u24 24) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1112,Z4502,Z1112,Z1112⟩,⟨(R u101 Z1997 101),Z5214,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2708 37),Z6829,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z605,Z3775,(R (R Z7799 u44 44) u108 108),Z605⟩,⟨(R u27 Z1403 27),Z4682,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5388,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2860,(R (R Z6985 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z744,Z4128,Z744,Z744⟩,⟨Z1544,Z4995,Z1544,Z1544⟩,⟨Z2416,Z5604,Z2416,Z2416⟩,⟨(R u57 Z3106 57),Z7174,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R (R Z7380 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),Z4348,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1837,Z5136,Z1837,Z1837⟩,⟨Z2647,Z5853,Z2647,Z2647⟩⟩,⟨⟨Z466,Z3602,(R (R Z7683 u24 24) u88 88),Z466⟩,⟨Z1167,Z4544,Z1167,Z1167⟩,⟨(R u72 Z2055 72),Z5270,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2758,Z6857,Z2758,Z2758⟩⟩,⟨⟨Z654,Z3825,(R (R Z7828 u44 44) u108 108),Z654⟩,⟨(R Z1470 u25 25),Z4722,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2313 101),Z5432,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z2908 u88 88),(R (R Z7018 u44 44) u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4160,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1572 27),Z5053,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u64 Z2443 64),Z5661,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3167,(R (R Z7228 u24 24) u88 88),Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3214 64),Z7254,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4212,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5079,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2553,Z5713,Z2553,Z2553⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3436,Z7540,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1025,Z4412,Z1025,Z1025⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5167,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2667,(R (R Z6736 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z510,Z3666,Z7742,Z510⟩,⟨Z1350,Z4604,Z1350,Z1350⟩,⟨Z2137,Z5328,Z2137,Z2137⟩,⟨(R Z2803 u102 102),(R (R Z6910 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z695 u16 16),Z3891,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1510,Z4921,Z1510,Z1510⟩,⟨(R Z2355 u38 38),Z5499,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2949 57),Z7089,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3270 64),Z7280,(R u65 Z34 65)⟩,⟨Z908,Z4254,Z908,Z908⟩,⟨(R Z1761 u102 102),Z5100,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2581,Z5773,Z2581,Z2581⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3495,(R (R Z7649 u24 24) u88 88),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4464,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z5188,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2690,(R (R Z6794 u24 24) u88 88),Z2690,Z2690⟩⟩,⟨⟨Z579,Z3724,Z7773,Z579⟩,⟨(R u91 Z1388 91),Z4659,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2169 u108 108),Z5370,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2841,Z6951,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z712 80),Z4098,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1530,Z4967,Z1530,Z1530⟩,⟨Z2389,Z5578,Z2389,Z2389⟩,⟨(R u121 Z2981 121),Z7132,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R (R Z7346 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z930,Z4312,Z930,Z930⟩,⟨Z1815,Z5123,Z1815,Z1815⟩,⟨(R Z2620 u59 59),Z5829,(R Z2620 u59 59),(R Z2620 u59 59)⟩⟩,⟨⟨(R Z429 u25 25),Z3569,(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R Z429 u25 25)⟩,⟨Z1139,Z4512,Z1139,Z1139⟩,⟨Z2009,Z5235,Z2009,Z2009⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6840,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z619,Z3784,Z7804,Z619⟩,⟨(R u91 Z1423 91),Z4690,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2281 37),Z5401,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2865,(R (R Z6994 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u80 Z751 80),Z4135,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1548,Z5000,Z1548,Z1548⟩,⟨Z2424,Z5615,Z2424,Z2424⟩,⟨(R u121 Z3132 121),Z7179,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,Z7388,(R u65 Z126 65)⟩,⟨(R u91 Z971 91),Z4358,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1850,Z5144,Z1850,Z1850⟩,⟨Z2651,Z5863,Z2651,Z2651⟩⟩,⟨⟨Z475,Z3615,Z7701,Z475⟩,⟨Z1194,Z4552,Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z5289,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2776 u38 38),(R (R Z6864 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z666,Z3839,Z666,Z666⟩,⟨Z1489,Z4730,Z1489,Z1489⟩,⟨(R u101 Z2322 101),Z5443,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2916 57),Z7039,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 Z810 80),Z4168,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1586 91),Z5060,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u80 Z2465 80),Z5673,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R u64 Z3174 64),(R (R Z7232 u24 24) u88 88),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3252,Z7261,(R u65 Z22 65)⟩,⟨(R u65 Z872 65),Z4226,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1712,Z5084,Z1712,Z1712⟩,⟨Z2559,Z5735,Z2559,Z2559⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3443,(R (R Z7549 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1035,Z4428,Z1035,Z1035⟩,⟨(R u101 Z1897 101),Z5173,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2678,Z6755,Z2678,Z2678⟩⟩,⟨⟨(R u27 Z520 27),Z3690,(R (R Z7749 u44 44) u108 108),(R u27 Z520 27)⟩,⟨(R Z1354 u89 89),Z4616,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2148,Z5345,Z2148,Z2148⟩,⟨Z2807,Z6915,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z700 80),Z4052,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1514,Z4927,Z1514,Z1514⟩,⟨Z2362,Z5506,Z2362,Z2362⟩,⟨(R u57 Z2953 57),(R (R Z7110 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3274 64),Z7311,(R u1 Z38 1)⟩,⟨Z914,Z4270,Z914,Z914⟩,⟨Z1774,Z5107,Z1774,Z1774⟩,⟨Z2585,Z5779,Z2585,Z2585⟩⟩,⟨⟨(R u72 Z380 72),Z3514,(R (R Z7654 u24 24) u88 88),(R u72 Z380 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4476,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z5192,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2695,(R (R Z6819 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R Z589 u44 44),Z3745,(R (R Z7779 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u27 Z1395 27),Z4666,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5376,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2852,(R (R Z6973 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z716,Z4112,Z716,Z716⟩,⟨Z1536,Z4983,Z1536,Z1536⟩,⟨Z2403,Z5589,Z2403,Z2403⟩,⟨(R (R Z3076 u44 44) u59 59),Z7148,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,Z7359,(R u65 Z71 65)⟩,⟨Z934,Z4324,Z934,Z934⟩,⟨Z1821,Z5127,Z1821,Z1821⟩,⟨Z2627,Z5843,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z443 65),Z3575,(R (R Z7673 u24 24) u88 88),(R u65 Z443 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4526,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5244,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u101 Z2732 101),Z6846,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z628,Z3792,(R (R Z7818 u44 44) u108 108),Z628⟩,⟨(R u91 Z1427 91),Z4702,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2291 37),Z5405,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z2873 64),Z7003,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4142,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1552,Z5038,Z1552,Z1552⟩,⟨Z2430,Z5635,Z2430,Z2430⟩,⟨(R u121 Z3142 121),Z7184,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z141,Z3380,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z141⟩,⟨(R u91 Z980 91),Z4368,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1865 u108 108),Z5148,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2655,Z5870,Z2655,Z2655⟩⟩,⟨⟨Z484,Z3633,(R (R Z7713 u44 44) u108 108),Z484⟩,⟨(R (R Z1198 u85 85) u88 88),Z4568,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5294,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2780,Z6869,Z2780,Z2780⟩⟩,⟨⟨Z671,Z3858,Z671,Z671⟩,⟨(R (R Z1498 u85 85) u89 89),Z4906,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2333,Z5457,Z2333,Z2333⟩,⟨(R u57 Z2926 57),Z7045,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4176,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1596 91),Z5065,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),Z5688,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3193,(R (R Z7236 u24 24) u88 88),Z3193,Z3193⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3204,Z7246,(R u1 Z6 1)⟩,⟨(R u80 (R u72 Z820 72) 80),Z4186,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5071,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u121 Z2525 121),Z5693,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z167 u8 8),Z3390,Z7512,(R Z167 u8 8)⟩,⟨Z1003,Z4384,Z1003,Z1003⟩,⟨(R Z1870 u108 108),Z5155,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2660,(R (R Z6719 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z497,Z3642,Z7728,Z497⟩,⟨(R Z1330 u25 25),Z4580,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2112,Z5304,Z2112,Z2112⟩,⟨Z2788,Z6897,Z2788,Z2788⟩⟩,⟨⟨Z680,Z3864,Z680,Z680⟩,⟨Z1503,Z4912,Z1503,Z1503⟩,⟨Z2342,Z5481,Z2342,Z2342⟩,⟨(R u121 Z2939 121),Z7057,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3262 u123 123) u128 128),(R (R Z7272 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z894,Z4240,Z894,Z894⟩,⟨Z1736,Z5091,Z1736,Z1736⟩,⟨Z2571,Z5749,Z2571,Z2571⟩⟩,⟨⟨(R u72 Z287 72),Z3454,(R (R Z7638 u24 24) u88 88),(R u72 Z287 72)⟩,⟨(R Z1041 u88 88),Z4444,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1903 101),Z5178,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2683,Z6761,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z550 91),Z3708,Z7756,(R u91 Z550 91)⟩,⟨(R u27 Z1365 27),Z4640,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2162,Z5353,Z2162,Z2162⟩,⟨Z2829,(R (R Z6925 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z705,Z4072,Z705,Z705⟩,⟨Z1519,Z4934,Z1519,Z1519⟩,⟨(R Z2376 u102 102),Z5523,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2974 121),(R (R Z7115 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3279 64),(R (R Z7335 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z922,Z4288,Z922,Z922⟩,⟨Z1800,Z5116,Z1800,Z1800⟩,⟨Z2591,Z5787,Z2591,Z2591⟩⟩,⟨⟨(R u72 Z392 72),Z3524,(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u72 Z392 72)⟩,⟨(R u21 Z1103 21),Z4492,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1988 101),Z5203,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2700,(R (R Z6825 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u80 Z596 80),Z3757,Z7792,(R u80 Z596 80)⟩,⟨(R u27 Z1400 27),Z4676,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5381,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2857,(R (R Z6978 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z738,Z4123,Z738,Z738⟩,⟨Z1541,Z4989,Z1541,Z1541⟩,⟨Z2411,Z5595,Z2411,Z2411⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7156 u44 44) u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R (R Z7377 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),Z4342,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1830,Z5133,Z1830,Z1830⟩,⟨(R Z2642 u123 123),Z5850,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z460,Z3591,(R (R Z7679 u24 24) u88 88),Z460⟩,⟨(R u21 Z1160 21),Z4538,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u72 Z2046 72),Z5253,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2753,Z6852,Z2753,Z2753⟩⟩,⟨⟨(R Z643 u5 5),Z3817,(R (R Z7824 u44 44) u108 108),(R Z643 u5 5)⟩,⟨Z1447,Z4716,Z1447,Z1447⟩,⟨(R u101 Z2307 101),Z5415,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2897,Z7012,Z2897,Z2897⟩⟩,⟨⟨Z765,Z4152,Z765,Z765⟩,⟨(R u27 Z1564 27),Z5045,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z5650,Z2435,Z2435⟩,⟨Z3155,(R (R Z7208 u44 44) u108 108),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3208 u128 128),Z7251,(R u1 Z15 1)⟩,⟨(R u80 Z826 80),Z4202,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5076,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2541,Z5703,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z185 72),Z3432,(R (R Z7532 u44 44) u108 108),(R u72 Z185 72)⟩,⟨(R Z1014 u24 24),Z4400,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1882 37),Z5162,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2664,Z6725,Z2664,Z2664⟩⟩,⟨⟨Z507,Z3661,Z7737,Z507⟩,⟨Z1345,Z4596,Z1345,Z1345⟩,⟨Z2134,Z5320,Z2134,Z2134⟩,⟨Z2797,Z6907,Z2797,Z2797⟩⟩,⟨⟨Z690,Z3875,Z690,Z690⟩,⟨Z1507,Z4916,Z1507,Z1507⟩,⟨(R Z2351 u38 38),Z5492,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2946,Z7064,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3267 64),(R (R Z7276 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z904,Z4248,Z904,Z904⟩,⟨Z1754,Z5096,Z1754,Z1754⟩,⟨Z2578,Z5757,Z2578,Z2578⟩⟩,⟨⟨Z320,Z3463,(R (R Z7646 u24 24) u88 88),Z320⟩,⟨(R u21 Z1047 21),Z4456,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1960 37),Z5184,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2687,(R (R Z6772 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z558 91),Z3719,Z7770,(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z4652,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2166 u108 108),Z5360,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2837,Z6929,Z2837,Z2837⟩⟩,⟨⟨(R u80 Z709 80),Z4088,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1526,Z4945,Z1526,Z1526⟩,⟨(R Z2381 u102 102),Z5567,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2978 121),Z7124,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3283 64),(R (R Z7339 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z927,Z4304,Z927,Z927⟩,⟨Z1812,Z5120,Z1812,Z1812⟩,⟨(R Z2616 u59 59),Z5813,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z406,Z3564,(R (R Z7664 u24 24) u88 88),Z406⟩,⟨Z1114,Z4504,Z1114,Z1114⟩,⟨(R u101 Z1998 101),Z5215,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6833,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u80 Z608 80),Z3776,(R (R Z7800 u44 44) u108 108),(R u80 Z608 80)⟩,⟨(R u27 Z1404 27),Z4684,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2222 u123 123),Z5398,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u64 Z2861 64),Z6986,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4130,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1545,Z4996,Z1545,Z1545⟩,⟨Z2418,Z5606,Z2418,Z2418⟩,⟨(R u57 Z3111 57),(R (R Z7176 u24 24) u88 88),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R (R Z7381 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u27 Z956 27),Z4350,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1845,Z5137,Z1845,Z1845⟩,⟨Z2648,Z5854,Z2648,Z2648⟩⟩,⟨⟨Z471,Z3603,(R (R Z7685 u24 24) u88 88),Z471⟩,⟨Z1168,Z4546,Z1168,Z1168⟩,⟨(R u72 Z2056 72),Z5275,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2766,Z6858,Z2766,Z2766⟩⟩,⟨⟨Z660,Z3830,Z7833,Z660⟩,⟨Z1476,Z4724,Z1476,Z1476⟩,⟨(R u101 Z2316 101),Z5436,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z2909 u88 88) u128 128),Z7022,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4162,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1580 91),Z5057,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u64 Z2449 64),Z5668,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3170 64),(R (R Z7229 u24 24) u88 88),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3219 64),Z7257,(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4216,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5081,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2554,Z5714,Z2554,Z2554⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3437,(R (R Z7546 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1029,Z4414,Z1029,Z1029⟩,⟨(R u101 Z1894 101),Z5170,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2674,Z6738,Z2674,Z2674⟩⟩,⟨⟨Z511,Z3668,Z7743,Z511⟩,⟨Z1351,Z4608,Z1351,Z1351⟩,⟨(R Z2139 u44 44),Z5337,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R Z2804 u102 102),Z6911,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z697 u16 16),Z3915,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1511,Z4923,Z1511,Z1511⟩,⟨Z2356,Z5503,Z2356,Z2356⟩,⟨(R u57 Z2950 57),(R (R Z7107 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3271 64),Z7283,Z35⟩,⟨Z910,Z4256,Z910,Z910⟩,⟨(R Z1763 u102 102),Z5102,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2582,Z5774,Z2582,Z2582⟩⟩,⟨⟨(R Z326 u5 5),Z3508,(R (R Z7650 u24 24) u88 88),(R Z326 u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4468,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z5189,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2691,Z6796,Z2691,Z2691⟩⟩,⟨⟨(R Z586 u16 16),Z3735,(R (R Z7776 u44 44) u108 108),(R Z586 u16 16)⟩,⟨(R u91 Z1390 91),Z4660,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z5372,Z2170,Z2170⟩,⟨Z2845,(R (R Z6952 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u80 Z713 80),Z4100,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1531,Z4977,Z1531,Z1531⟩,⟨Z2392,Z5579,Z2392,Z2392⟩,⟨(R u121 Z2982 121),Z7133,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,Z7347,(R u65 Z68 65)⟩,⟨Z931,Z4316,Z931,Z931⟩,⟨Z1817,Z5124,Z1817,Z1817⟩,⟨Z2621,Z5839,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z434 65),Z3570,(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u65 Z434 65)⟩,⟨Z1140,Z4516,Z1140,Z1140⟩,⟨Z2011,Z5240,Z2011,Z2011⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6841 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z621,Z3786,Z7806,Z621⟩,⟨(R u91 Z1424 91),Z4692,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2284 37),Z5402,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u64 Z2867 64),Z6996,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u80 Z752 80),Z4136,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1549,Z5029,Z1549,Z1549⟩,⟨Z2425,Z5630,Z2425,Z2425⟩,⟨(R u121 Z3136 121),Z7180,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R (R Z7502 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u91 Z973 91),Z4360,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1854,Z5145,Z1854,Z1854⟩,⟨Z2652,Z5865,Z2652,Z2652⟩⟩,⟨⟨Z478,Z3616,Z7703,Z478⟩,⟨(R (R Z1195 u85 85) u88 88),Z4556,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u57 Z2076 57),Z5290,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2777 u38 38),(R (R Z6865 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z668,Z3840,Z668,Z668⟩,⟨(R (R Z1494 u85 85) u89 89),Z4732,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2325,Z5447,Z2325,Z2325⟩,⟨(R u57 Z2917 57),(R (R Z7041 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4170,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1590 91),Z5061,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u80 Z2470 80),Z5674,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3178,(R (R Z7233 u24 24) u88 88),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R (R Z7265 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R (R Z878 u85 85) u89 89),Z4228,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1726,Z5085,Z1726,Z1726⟩,⟨Z2560,Z5736,Z2560,Z2560⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3445,(R (R Z7550 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1036 u88 88),Z4432,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1898 101),Z5174,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2679,Z6756,Z2679,Z2679⟩⟩,⟨⟨(R u27 Z522 27),Z3691,(R (R Z7750 u44 44) u108 108),(R u27 Z522 27)⟩,⟨(R Z1355 u89 89),Z4620,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2150,Z5347,Z2150,Z2150⟩,⟨Z2811,(R (R Z6920 u24 24) u88 88),Z2811,Z2811⟩⟩,⟨⟨(R u80 Z701 80),Z4054,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1515,Z4929,Z1515,Z1515⟩,⟨Z2367,Z5507,Z2367,Z2367⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3275 64),(R (R Z7313 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z916,Z4272,Z916,Z916⟩,⟨Z1785,Z5108,Z1785,Z1785⟩,⟨Z2586,Z5780,Z2586,Z2586⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3515,(R (R Z7655 u24 24) u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1095,Z4480,Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z5195,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2696,(R (R Z6821 u24 24) u88 88),Z2696,Z2696⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3746,Z7782,(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1396 27),Z4667,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2207,Z5377,Z2207,Z2207⟩,⟨Z2853,(R (R Z6974 u24 24) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z717,Z4114,Z717,Z717⟩,⟨Z1537,Z4984,Z1537,Z1537⟩,⟨Z2404,Z5591,Z2404,Z2404⟩,⟨Z3093,(R (R Z7152 u44 44) u108 108),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z88,Z3325,(R (R Z7363 u44 44) u108 108),Z88⟩,⟨Z935,Z4326,Z935,Z935⟩,⟨Z1822,Z5128,Z1822,Z1822⟩,⟨Z2630,Z5844,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z447 65),Z3577,(R (R Z7674 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4528,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5245,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u101 Z2734 101),Z6848,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z630,Z3810,(R (R Z7819 u44 44) u108 108),Z630⟩,⟨(R u91 Z1428 91),Z4704,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2294 37),Z5408,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u64 Z2876 64),Z7005,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4144,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1554 27),Z5039,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z5636,Z2431,Z2431⟩,⟨(R u121 Z3143 121),Z7186,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z161,Z3382,(R (R Z7506 u24 24) u88 88),Z161⟩,⟨(R u91 Z982 91),Z4374,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1866 u108 108),Z5149,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2656,Z5871,Z2656,Z2656⟩⟩,⟨⟨Z488,Z3635,(R (R Z7714 u44 44) u108 108),Z488⟩,⟨(R Z1199 u88 88),Z4572,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2100 121),Z5295,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2781,Z6870,Z2781,Z2781⟩⟩,⟨⟨Z676,Z3859,Z676,Z676⟩,⟨(R (R Z1499 u85 85) u89 89),Z4907,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2335,Z5460,Z2335,Z2335⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7046 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u80 Z815 80),Z4178,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1597 91),Z5066,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2499 57),Z5689,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3194,Z7239,Z3194,Z3194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3205 u128 128),Z7248,(R u1 Z7 1)⟩,⟨(R u80 (R u72 Z821 72) 80),Z4188,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u80 Z1635 80),Z5072,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2529 121),Z5695,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z173 72),Z3403,Z7513,(R u72 Z173 72)⟩,⟨Z1005,Z4388,Z1005,Z1005⟩,⟨(R u37 Z1878 37),Z5156,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2661,Z6721,Z2661,Z2661⟩⟩,⟨⟨Z501,Z3644,Z7733,Z501⟩,⟨(R Z1331 u25 25),Z4584,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2117,Z5305,Z2117,Z2117⟩,⟨Z2790,Z6901,Z2790,Z2790⟩⟩,⟨⟨Z681,Z3866,Z681,Z681⟩,⟨Z1504,Z4913,Z1504,Z1504⟩,⟨Z2345,Z5487,Z2345,Z2345⟩,⟨(R u121 Z2940 121),Z7059,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3263 u123 123),(R (R Z7273 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z896,Z4242,Z896,Z896⟩,⟨(R Z1737 u38 38),Z5092,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2573,Z5750,Z2573,Z2573⟩⟩,⟨⟨(R Z298 u102 102),Z3456,(R (R Z7643 u24 24) u88 88),(R Z298 u102 102)⟩,⟨(R u21 Z1043 21),Z4446,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5179,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2684,(R (R Z6767 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨(R u91 Z554 91),Z3713,Z7759,(R u91 Z554 91)⟩,⟨(R u27 Z1374 27),Z4644,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2163,Z5356,Z2163,Z2163⟩,⟨Z2830,Z6926,Z2830,Z2830⟩⟩,⟨⟨Z706,Z4076,Z706,Z706⟩,⟨Z1520,Z4935,Z1520,Z1520⟩,⟨(R Z2377 u102 102),Z5526,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2975 121),(R (R Z7116 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3280 64),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u1 Z44 1)⟩,⟨Z924,Z4292,Z924,Z924⟩,⟨Z1801,Z5117,Z1801,Z1801⟩,⟨Z2592,Z5798,Z2592,Z2592⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3525,(R (R Z7661 u24 24) u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u21 Z1104 21),Z4498,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1995 101),Z5205,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2703 37),(R (R Z6826 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u80 Z602 80),Z3763,(R (R Z7797 u44 44) u108 108),(R u80 Z602 80)⟩,⟨(R u27 Z1401 27),Z4678,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5383,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2858,(R (R Z6979 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z739,Z4124,Z739,Z739⟩,⟨Z1542,Z4993,Z1542,Z1542⟩,⟨Z2414,Z5596,Z2414,Z2414⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z7159,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,(R (R Z7378 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u27 Z947 27),Z4344,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1831,Z5134,Z1831,Z1831⟩,⟨(R Z2644 u123 123),Z5851,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z462,Z3593,(R (R Z7680 u24 24) u88 88),Z462⟩,⟨(R u21 Z1162 21),Z4540,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u72 Z2047 72),Z5255,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2754,Z6854,Z2754,Z2754⟩⟩,⟨⟨(R Z644 u5 5),Z3823,(R (R Z7825 u44 44) u108 108),(R Z644 u5 5)⟩,⟨(R u21 Z1455 21),Z4718,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2310 101),Z5417,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2906 u128 128),(R (R Z7016 u44 44) u108 108),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,⟨(R u27 Z1565 27),Z5048,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2437,Z5656,Z2437,Z2437⟩,⟨Z3158,Z7209,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3210 u128 128),Z7252,(R u1 Z16 1)⟩,⟨Z830,Z4206,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5077,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2547,Z5705,Z2547,Z2547⟩⟩,⟨⟨(R u72 Z186 72),Z3433,Z7533,(R u72 Z186 72)⟩,⟨Z1018,Z4404,Z1018,Z1018⟩,⟨(R u37 Z1883 37),Z5165,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2665,Z6727,Z2665,Z2665⟩⟩,⟨⟨Z508,Z3663,Z7739,Z508⟩,⟨Z1347,Z4598,Z1347,Z1347⟩,⟨Z2135,Z5323,Z2135,Z2135⟩,⟨(R Z2800 u102 102),Z6908,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z691,Z3879,Z691,Z691⟩,⟨Z1508,Z4918,Z1508,Z1508⟩,⟨(R Z2353 u38 38),Z5493,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2947 57),(R (R Z7083 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3268 64),Z7278,(R u65 Z32 65)⟩,⟨Z906,Z4250,Z906,Z906⟩,⟨(R Z1759 u102 102),Z5098,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2579,Z5758,Z2579,Z2579⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3465,(R (R Z7647 u24 24) u88 88),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1053 21),Z4460,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1961 37),Z5185,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2688,Z6773,Z2688,Z2688⟩⟩,⟨⟨Z560,Z3721,Z7771,Z560⟩,⟨(R u91 Z1381 91),Z4656,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2167 u108 108),Z5361,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2839,(R (R Z6947 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u80 Z710 80),Z4094,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1527,Z4947,Z1527,Z1527⟩,⟨Z2382,Z5568,Z2382,Z2382⟩,⟨(R u121 Z2979 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3284 64),(R (R Z7340 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z928,Z4306,Z928,Z928⟩,⟨Z1813,Z5121,Z1813,Z1813⟩,⟨(R Z2618 u59 59),Z5814,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u1 Z411 1),Z3566,(R (R Z7665 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1115,Z4506,Z1115,Z1115⟩,⟨(R u101 Z1999 101),Z5221,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 Z2712 37),Z6835,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z615 u108 108),Z3780,(R (R Z7801 u44 44) u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),Z4686,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,Z5399,Z2276,Z2276⟩,⟨Z2862,Z6988,Z2862,Z2862⟩⟩,⟨⟨(R Z747 u16 16),Z4132,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1546,Z4997,Z1546,Z1546⟩,⟨Z2420,Z5610,Z2420,Z2420⟩,⟨(R u57 Z3112 57),Z7177,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,Z7383,(R u65 Z118 65)⟩,⟨(R u91 Z964 91),Z4354,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1847,Z5138,Z1847,Z1847⟩,⟨Z2649,Z5857,Z2649,Z2649⟩⟩,⟨⟨Z472,Z3613,(R (R Z7690 u44 44) u108 108),Z472⟩,⟨(R Z1173 u24 24),Z4548,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u72 Z2057 72),Z5278,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2771,Z6859,Z2771,Z2771⟩⟩,⟨⟨Z663,Z3833,Z663,Z663⟩,⟨Z1477,Z4726,Z1477,Z1477⟩,⟨(R u101 Z2317 101),Z5439,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z2910 u88 88) u128 128),Z7023,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4164,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1584 91),Z5058,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5669,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 Z3172 64),(R (R Z7230 u24 24) u88 88),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3221 64),(R (R Z7258 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z859 65),Z4220,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5082,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2557,Z5716,Z2557,Z2557⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3439,(R (R Z7547 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1030,Z4416,Z1030,Z1030⟩,⟨(R u101 Z1895 101),Z5171,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2675,(R (R Z6752 u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨Z512,Z3670,Z7744,Z512⟩,⟨Z1352,Z4612,Z1352,Z1352⟩,⟨(R Z2140 u44 44),Z5340,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2805 u102 102),Z6913,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u80 Z698 80),Z4050,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1512,Z4924,Z1512,Z1512⟩,⟨Z2358,Z5504,Z2358,Z2358⟩,⟨(R u57 Z2951 57),(R (R Z7108 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3272 64),(R (R Z7308 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z911,Z4258,Z911,Z911⟩,⟨Z1765,Z5103,Z1765,Z1765⟩,⟨Z2583,Z5775,Z2583,Z2583⟩⟩,⟨⟨(R u72 Z334 72),Z3509,(R (R Z7652 u24 24) u88 88),(R u72 Z334 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4470,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1971 37),Z5190,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2692,(R (R Z6799 u44 44) u108 108),Z2692,Z2692⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3742,(R (R Z7777 u44 44) u108 108),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4662,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5373,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2847,(R (R Z6971 u24 24) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z714,Z4104,Z714,Z714⟩,⟨Z1533,Z4979,Z1533,Z1533⟩,⟨Z2395,Z5587,Z2395,Z2395⟩,⟨Z2998,Z7141,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,Z7349,(R u65 Z69 65)⟩,⟨Z932,Z4320,Z932,Z932⟩,⟨Z1818,Z5125,Z1818,Z1818⟩,⟨Z2623,Z5840,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z437 65),Z3572,(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u65 Z437 65)⟩,⟨Z1141,Z4520,Z1141,Z1141⟩,⟨Z2019,Z5241,Z2019,Z2019⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6843,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z622,Z3787,Z7808,Z622⟩,⟨(R u91 Z1425 91),Z4696,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2285 37),Z5403,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u64 Z2870 64),Z6997,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R u80 Z753 80),Z4138,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1550,Z5036,Z1550,Z1550⟩,⟨Z2427,Z5633,Z2427,Z2427⟩,⟨(R u121 Z3137 121),(R (R Z7181 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3376,(R (R Z7503 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u91 Z977 91),Z4362,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1856,Z5146,Z1856,Z1856⟩,⟨Z2653,Z5866,Z2653,Z2653⟩⟩,⟨⟨Z480,Z3620,(R (R Z7705 u44 44) u108 108),Z480⟩,⟨(R (R Z1196 u85 85) u88 88),Z4560,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u57 Z2083 57),Z5292,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2778 u38 38),(R (R Z6866 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z669,Z3841,Z669,Z669⟩,⟨(R (R Z1495 u85 85) u89 89),Z4904,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2329,Z5450,Z2329,Z2329⟩,⟨(R u57 Z2923 57),Z7042,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4172,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u91 Z1591 91),Z5063,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u80 Z2476 80),Z5675,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3183,(R (R Z7234 u24 24) u88 88),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3258 u123 123) u128 128),Z7266,(R u65 Z24 65)⟩,⟨Z883,Z4230,Z883,Z883⟩,⟨(R Z1733 u38 38),Z5086,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2563,Z5737,Z2563,Z2563⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3446,Z7552,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1037 u88 88),Z4436,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1899 101),Z5175,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2680,(R (R Z6757 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u27 Z531 27),Z3692,(R (R Z7751 u44 44) u108 108),(R u27 Z531 27)⟩,⟨(R Z1356 u89 89),Z4624,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2152,Z5348,Z2152,Z2152⟩,⟨Z2813,Z6921,Z2813,Z2813⟩⟩,⟨⟨Z702,Z4055,Z702,Z702⟩,⟨Z1516,Z4930,Z1516,Z1516⟩,⟨Z2368,Z5508,Z2368,Z2368⟩,⟨(R u57 Z2955 57),(R (R Z7112 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3276 64),(R (R Z7332 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z918,Z4276,Z918,Z918⟩,⟨Z1787,Z5110,Z1787,Z1787⟩,⟨Z2587,Z5783,Z2587,Z2587⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3517,(R (R Z7656 u24 24) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u21 Z1100 21),Z4486,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1985 101),Z5196,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2697,(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3749,Z7783,(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1397 27),Z4668,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2209,Z5378,Z2209,Z2209⟩,⟨Z2854,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z722,Z4116,Z722,Z722⟩,⟨Z1538,Z4985,Z1538,Z1538⟩,⟨Z2406,Z5592,Z2406,Z2406⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R Z7153 u44 44) u108 108),(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,(R (R Z7370 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z936,Z4328,Z936,Z936⟩,⟨Z1824,Z5129,Z1824,Z1824⟩,⟨Z2632,Z5847,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3578,(R (R Z7675 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4530,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5248,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z6849 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z634,Z3811,(R (R Z7820 u44 44) u108 108),Z634⟩,⟨(R u91 Z1429 91),Z4710,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2296 37),Z5409,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2886,(R (R Z7009 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u80 Z758 80),Z4146,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1558 27),Z5040,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z5644,Z2432,Z2432⟩,⟨(R u121 Z3144 121),(R (R Z7203 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3384,(R (R Z7507 u24 24) u88 88),(R Z163 u8 8)⟩,⟨Z985,Z4376,Z985,Z985⟩,⟨Z1867,Z5150,Z1867,Z1867⟩,⟨Z2657,Z5872,Z2657,Z2657⟩⟩,⟨⟨Z491,Z3637,(R (R Z7715 u44 44) u108 108),Z491⟩,⟨Z1307,Z4574,Z1307,Z1307⟩,⟨(R u121 Z2102 121),Z5296,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2783,Z6874,Z2783,Z2783⟩⟩,⟨⟨Z677,Z3861,Z677,Z677⟩,⟨Z1500,Z4908,Z1500,Z1500⟩,⟨Z2336,Z5461,Z2336,Z2336⟩,⟨(R u121 Z2931 121),Z7048,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4180,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1598 91),Z5067,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z5690,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3201,(R (R Z7241 u44 44) u108 108),Z3201,Z3201⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37686 ok37686)
