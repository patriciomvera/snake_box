import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s17283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 990873288056143880) (lf 57349) (lf 57349)) (node (lf 11585104751533025091634) (lf 891820483057057840) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 13429788191944845590572) (lf 1035935127954047016)) (node (node (lf 83417800140907063963435012) (lf 9932275726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115624304824) (lf 13872528070710259515448) (lf 1135043458626453624)) (node (node (lf 122058542669978) (lf 120956211920916) (lf 122058542669978) (lf 122058542669978)) (lf 134705007206549) (lf 17249067201) (lf 1026913080728682536)) (node (node (lf 12752117926) (lf 9445723842328297963546) (lf 12752117926) (lf 12752117926)) (lf 139652943790238) (lf 3227975) (lf 103366105989128))) (node (node (node (lf 1335443) (lf 11006148616) (lf 1335443) (lf 1335443)) (node (lf 68723570860077) (lf 8781532987974186729532) (lf 68723570860077) (lf 68723570860077)) (lf 16040943847) (lf 1116999921649516590)) (node (node (lf 10671562903) (lf 846766893925957646) (lf 10671562903) (lf 10671562903)) (lf 125358554259650) (lf 2072701) (lf 711654509474201628)) (node (node (lf 2617548835) (lf 9445615752638705991700) (lf 2617548835) (lf 2617548835)) (lf 136353804877976) (lf 3211535) (lf 7084387488397454164012)) (node (node (lf 417827) (lf 1071946878650023972) (lf 417827) (lf 417827)) (lf 59930162274341) (lf 3162463) (lf 103366105989134))) (node (node (node (lf 13221798021) (lf 15838576648) (lf 13221798021) (lf 13221798021)) (node (lf 139100906021021) (lf 8707854103567829532742) (lf 139100906021021) (lf 139100906021021)) (lf 2023603) (lf 954870336271843392)) (node (node (lf 981871590655615122) (lf 120952453464078) (lf 981871590655615122) (lf 981871590655615122)) (lf 745551) (lf 9445872513900345131228) (lf 9298023790048298139676)) (node (node (lf 6641602578041397330052) (lf 738675004505620506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16846119067) (lf 3244321) (lf 1116988373153153070)) (node (node (lf 9002857884217955877012) (lf 12616958000) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 131407143526599) (lf 3375481) (lf 1062947929356861476))) (node (node (node (lf 1417373) (lf 1071964470836232200) (lf 1417373) (lf 1417373)) (lf 8523341871) (lf 16712114357) (lf 1035944475614822484)) (node (node (lf 12684861595) (lf 693635709696950292) (lf 12684861595) (lf 12684861595)) (lf 14698586323) (lf 70927023841401) (lf 8412490009113151242280)) (node (node (lf 101166412513444) (lf 999883785980215322) (lf 101166412513444) (lf 101166412513444)) (lf 138553297944732) (lf 3359035) (lf 138546787385416)) (node (node (lf 2023575) (lf 129755526299716) (lf 2023575) (lf 2023575)) (lf 6778593321) (lf 107212584845336) (lf 1112518865231642718)))) (node (node (node (node (lf 286727) (lf 1153002877057400840) (lf 286727) (lf 286727)) (node (lf 9224227824150620029082) (lf 1071964470836232240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139104127639725) (lf 878300894926897196)) (node (node (lf 99516071190675) (lf 990873288056143886) (lf 99516071190675) (lf 99516071190675)) (lf 140750441906360) (lf 8523849851) (lf 7084252369413516525592)) (node (node (lf 6509813789) (lf 140747421515796) (lf 6509813789) (lf 6509813789)) (lf 12618104422856248672278) (lf 17249018049) (lf 1134999473396383784)) (node (node (lf 130854635823270) (lf 11006246948) (lf 130854635823270) (lf 130854635823270)) (lf 6510338141) (lf 3195211) (lf 135804450734088))) (node (node (node (lf 1089541) (lf 891802890870751240) (lf 1089541) (lf 1089541)) (node (lf 68723839311925) (lf 8117459212916736180292) (lf 68723839311925) (lf 68723839311925)) (lf 17114718383) (lf 954870335466537012)) (node (node (lf 14429708439) (lf 1062939679260966926) (lf 14429708439) (lf 14429708439)) (lf 98530627489893313900199942) (lf 70926889361469) (lf 756690504137375772)) (node (node (lf 55528357437477) (lf 9445624759837960749076) (lf 55528357437477) (lf 55528357437477)) (lf 6376104027) (lf 3326223) (lf 9298023798844391161900)) (node (node (lf 1466515) (lf 8117450188125295378468) (lf 1466515) (lf 1466515)) (lf 134706081079493) (lf 3309929) (lf 135805524606990))) (node (node (node (lf 4764852231) (lf 108856349163528) (lf 4764852231) (lf 4764852231)) (node (lf 139101174472877) (lf 8781713137456840015942) (lf 139101174472877) (lf 139101174472877)) (lf 1859795) (lf 1116999922857476160)) (node (node (lf 1286173) (lf 891820483057057806) (lf 1286173) (lf 1286173)) (lf 12175328519692063621130) (lf 9335178535360133824700) (lf 7084306415907579953182)) (node (node (lf 8412526040113556504708) (lf 8781388854094412939290) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68725987057749) (lf 3227941) (lf 9150620984139798331438)) (node (node (lf 1564857) (lf 14898937904) (lf 1564857) (lf 1564857)) (lf 1108016365720846502) (lf 3539321) (lf 15839158380))) (node (node (node (lf 9961593105863866925062) (lf 1153030364848504840) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 17114341567) (lf 16443547861) (lf 125357412614240)) (node (node (lf 14832345237) (lf 8707556838504631844884) (lf 14832345237) (lf 14832345237)) (lf 51132995510293) (lf 70927023808577) (lf 783718698971414568)) (node (node (lf 12349415588) (lf 7305793443383040573466) (lf 12349415588) (lf 12349415588)) (lf 69825498701915) (lf 3350935) (lf 1144031961552781398)) (node (node (lf 8120705081) (lf 130855172161606) (lf 8120705081) (lf 8120705081)) (lf 1925227) (lf 107212853477404) (lf 1112519965682810988)))) (node (node (node (node (lf 548883) (lf 846761396367736840) (lf 548883) (lf 548883)) (node (lf 35738222026805) (lf 1071965570347876400) (lf 35738222026805) (lf 35738222026805)) (lf 1135037413930598572) (lf 1026927928967725100)) (node (node (lf 117110136316053) (lf 1153002877057400846) (lf 117110136316053) (lf 117110136316053)) (lf 1630403) (lf 16980599003) (lf 9150341748868272947224)) (node (node (lf 4362313753) (lf 999880487445331988) (lf 4362313753) (lf 4362313753)) (lf 14967038151) (lf 3383707) (lf 9150620980841263448104)) (node (node (lf 35737416605737) (lf 122056797306916) (lf 35737416605737) (lf 35737416605737)) (lf 15772459235) (lf 3359063) (lf 130853897093128))) (node (node (node (lf 2483200005) (lf 1071946878649925640) (lf 2483200005) (lf 2483200005)) (node (lf 33538661785629) (lf 8191345268403510935620) (lf 33538661785629) (lf 33538661785629)) (lf 2105583) (lf 1116999922052169780)) (node (node (lf 10268893333) (lf 13288128526) (lf 10268893333) (lf 10268893333)) (lf 126458200121538) (lf 139105067180221) (lf 6862963500321660567580)) (node (node (lf 88255274414894044227608610) (lf 9445723839029763080212) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 14967087323) (lf 3277077) (lf 9298185928430976794668)) (node (node (lf 103915996881045) (lf 9445615761434799013924) (lf 103915996881045) (lf 103915996881045)) (lf 1099008066820260036) (lf 3260781) (lf 990890334245060628))) (node (node (node (lf 9740061028098481635332) (lf 130849266073608) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 139100905971869) (lf 8781650099156684619868) (lf 139100905971869) (lf 139100905971869)) (lf 8389599349) (lf 117660831105096)) (node (node (lf 33537051025429) (lf 1153029265336860686) (lf 33537051025429) (lf 33537051025429)) (lf 15705260226) (lf 115457138711704186634747998) (lf 8412490003615593103390)) (node (node (lf 15503515811) (lf 108861986488346) (lf 15503515811) (lf 15503515811)) (lf 12839366271999406669852) (lf 3211569) (lf 9298023806540972556346)) (node (node (lf 1564851) (lf 107764756545596) (lf 1564851) (lf 1564851)) (lf 8121016421) (lf 3416479) (lf 135804584968240))) (node (node (node (lf 5570256915) (lf 1153042459476590600) (lf 5570256915) (lf 5570256915)) (lf 17114325151) (lf 1040503) (lf 139651063988320)) (node (node (lf 1302559) (lf 738671705970737172) (lf 1302559) (lf 1302559)) (lf 121510330785989) (lf 70926889394241) (lf 9150368779262130241576)) (node (node (lf 59927477755949) (lf 9445615755937240875034) (lf 59927477755949) (lf 59927477755949)) (lf 69825364451359) (lf 3178821) (lf 1144052852273938528)) (node (node (lf 12416622761) (lf 130856648556636) (lf 12416622761) (lf 12416622761)) (lf 16040943843) (lf 878307491057238046) (lf 3221340168)))) (node (node (node (node (lf 1597573) (lf 999883785980035080) (lf 1597573) (lf 1597573)) (node (lf 33539064504365) (lf 1071978764487606320) (lf 33539064504365) (lf 33539064504365)) (lf 13503584176538450182222) (lf 1144021519279570988)) (node (node (lf 7822230220957885309074) (lf 882790193923571726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11953940565910847266882) (lf 17114816699) (lf 6198817663272125448220)) (node (node (lf 1297089471254331416) (lf 8117414150532183326740) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 16711868569) (lf 3260681) (lf 9150368781461153497132)) (node (node (lf 1369129474381430824) (lf 891802890870849572) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1876069) (lf 3244381) (lf 98417296834574))) (node (node (node (lf 1351813) (lf 13153894408) (lf 1351813) (lf 1351813)) (node (lf 103916399665309) (lf 8781650085962545086532) (lf 103916399665309) (lf 103916399665309)) (lf 2056437) (lf 107214866546746)) (node (node (lf 85232590831888008332066826) (lf 15972810766) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4899528773) (lf 139104664527069) (lf 6862999529118679597084)) (node (node (lf 99517413531813) (lf 8781713109969049321492) (lf 99517413531813) (lf 99517413531813)) (lf 14967070931) (lf 3277083) (lf 864786792409727022)) (node (node (lf 6936804533563976614036) (lf 8707863092075386617892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9003074083391570215076) (lf 3285391) (lf 98417296932900))) (node (node (node (lf 9740205152083657170950) (lf 891820483057057800) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 9298023808193998979228) (lf 9445795937305731367006) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8389566517) (lf 136352529055816)) (node (node (lf 6241624093) (lf 1153030364848504846) (lf 6241624093) (lf 6241624093)) (lf 6375989263) (lf 9445881521099734106334) (lf 1026907583170740254)) (node (node (lf 26940786647049) (lf 140747824168986) (lf 26940786647049) (lf 26940786647049)) (lf 139103053766813) (lf 3375413) (lf 1035933474257371200)) (node (node (lf 1564823) (lf 140750105870396) (lf 1564823) (lf 1564823)) (lf 8121016361) (lf 3408255) (lf 1071964475467087940))) (node (node (node (lf 14161240211) (lf 1153051255569743880) (lf 14161240211) (lf 14161240211)) (lf 8657575997) (lf 2089207) (lf 1144039662764933220)) (node (node (lf 52228882915343) (lf 8781388850795878055956) (lf 52228882915343) (lf 52228882915343)) (lf 14832803989) (lf 141304359002361) (lf 8412553059507934543912)) (node (node (lf 15906349229) (lf 9445624763136495632410) (lf 15906349229) (lf 15906349229)) (lf 140202699612375) (lf 3293509) (lf 135800692178952)) (node (node (lf 12953526425) (lf 140752387571806) (lf 12953526425) (lf 12953526425)) (lf 68726792429613) (lf 878307491728326696) (lf 9932275720))))) (node (node (node (node (node (lf 155653) (lf 999880487445102600) (lf 155653) (lf 155653)) (node (lf 138001394393243) (lf 990899676335603760) (lf 138001394393243) (lf 138001394393243)) (lf 1639378441399468076) (lf 1116999921246863400)) (node (node (lf 83418980732527781374738436) (lf 81367081844750) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1153027620231151800) (lf 16712114361) (lf 1144050657881211000)) (node (node (lf 122058542669974) (lf 122055723565076) (lf 122058542669974) (lf 122058542669974)) (lf 9003002017000365523092) (lf 17249050873) (lf 1035920280117641256)) (node (node (lf 130854635823270) (lf 8707863086577828479002) (lf 130854635823270) (lf 130854635823270)) (lf 139652943757470) (lf 3293511) (lf 135802302988296))) (node (node (node (lf 1597587) (lf 90163174998024) (lf 1597587) (lf 1597587)) (node (lf 68723570860061) (lf 9445615774628938547260) (lf 68723570860061) (lf 68723570860061)) (lf 17114718443) (lf 1135014320159031342)) (node (node (lf 14429659287) (lf 882795691481792526) (lf 14429659287) (lf 14429659287)) (lf 116561454579844) (lf 70926889607261) (lf 8412426952121298173980)) (node (node (lf 15235063971) (lf 8117459186528457113620) (lf 15235063971) (lf 15235063971)) (lf 16644751512) (lf 3244303) (lf 9297996777246626889772)) (node (node (lf 1482931) (lf 7231970443788607258660) (lf 1482931) (lf 1482931)) (lf 130307497681093) (lf 3277151) (lf 135802302988302))) (node (node (node (lf 1105927) (lf 15972810760) (lf 1105927) (lf 1105927)) (node (lf 106115557138605) (lf 8781641079862801956934) (lf 106115557138605) (lf 106115557138605)) (lf 2056419) (lf 107215269396544)) (node (node (lf 981886983952629915) (lf 122052099309582) (lf 981886983952629915) (lf 981886983952629915)) (lf 876623) (lf 9445872513900345131196) (lf 1026906483659112476)) (node (node (lf 8412526040113757855906) (lf 7231862351899992031258) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1810525) (lf 3277089) (lf 963865984212058158)) (node (node (lf 466967) (lf 13153894448) (lf 466967) (lf 466967)) (lf 127008828350631) (lf 3408249) (lf 1071955128611618852))) (node (node (node (lf 11544002692) (lf 1153029265336860680) (lf 11544002692) (lf 11544002692)) (lf 8523341855) (lf 16980549861) (lf 1117009268907638868)) (node (node (lf 14832345243) (lf 6936669407425293664276) (lf 14832345243) (lf 14832345243)) (lf 14430134419) (lf 70927023841377) (lf 6641611585233067819048)) (node (node (lf 101166412513444) (lf 1062934181702926362) (lf 101166412513444) (lf 101166412513444)) (lf 1135028616763703452) (lf 3391803) (lf 1035953265466703944)) (node (node (lf 9076653869361316282518) (lf 130855037943876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8120770601) (lf 1135014318682636312) (lf 1153043562411065438)))) (node (node (node (node (lf 548871) (lf 738675003700232200) (lf 548871) (lf 548871)) (node (lf 1126003273486450842) (lf 990900775847247920) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16980484325) (lf 878307491996762156)) (node (node (lf 99516339658901) (lf 999880487445102606) (lf 99516339658901) (lf 99516339658901)) (lf 565315) (lf 8523833403) (lf 702645111196188696)) (node (node (lf 4362330137) (lf 882786895388868628) (lf 4362330137) (lf 4362330137)) (lf 14967038163) (lf 1157564759124410560) (lf 8486529186987256873000)) (node (node (lf 26941189365801) (lf 107763145932836) (lf 26941189365801) (lf 26941189365801)) (lf 8657838175) (lf 3244363) (lf 122057803939848))) (node (node (node (lf 1409359877) (lf 990882084149297160) (lf 1409359877) (lf 1409359877)) (node (lf 35738221912093) (lf 8707755023276515573828) (lf 35738221912093) (lf 35738221912093)) (lf 1144045712696983726) (lf 107214464090164)) (node (node (lf 1253401) (lf 393230) (lf 1253401) (lf 1253401)) (lf 98531217785703672605851654) (lf 68726792364093) (lf 756690505747988508)) (node (node (lf 55528894308389) (lf 8191345242015231868948) (lf 55528894308389) (lf 55528894308389)) (lf 8255152219) (lf 3178773) (lf 9371810775139363586092)) (node (node (lf 33538661720085) (lf 8191237164420267802660) (lf 33538661720085) (lf 33538661720085)) (lf 134706081079461) (lf 3178861) (lf 130853897093134))) (node (node (node (lf 13355901063) (lf 120952453464072) (lf 13355901063) (lf 13355901063)) (node (lf 139101174472861) (lf 9445795924111591833670) (lf 139101174472861) (lf 139101174472861)) (lf 1859763) (lf 1135014321366990912)) (node (node (lf 1946378261) (lf 990899676335603726) (lf 1946378261) (lf 1946378261)) (lf 1794243) (lf 9445872510601273245884) (lf 8412471989217083588638)) (node (node (lf 8412526040113757855876) (lf 9445471640749164757018) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 53332555767837) (lf 3260709) (lf 7084387492795500675124)) (node (node (lf 1515687) (lf 15838576688) (lf 1515687) (lf 1515687)) (lf 1108012517094375590) (lf 3187075) (lf 15973376110))) (node (node (node (lf 9961593105864873598986) (lf 999920069864292360) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12819325087) (lf 16443547829) (lf 126456924258400)) (node (node (lf 121508719730837) (lf 8781343814799604269076) (lf 121508719730837) (lf 121508719730837)) (lf 14832804051) (lf 70927023611969) (lf 783718700582027304)) (node (node (lf 1417261) (lf 8117450182627737239578) (lf 1417261) (lf 1417261)) (lf 69825498701911) (lf 3440961) (lf 1135033558256894048)) (node (node (lf 8120639529) (lf 140750776959046) (lf 8120639529) (lf 8120639529)) (lf 7449976939) (lf 1116999920441557020) (lf 81365202747400)))) (node (node (node (node (lf 1106053) (lf 882790193923571720) (lf 1106053) (lf 1106053)) (node (lf 35738222026797) (lf 999920069864292400) (lf 35738222026797) (lf 35738222026797)) (lf 1957999) (lf 1035935128222482476)) (node (node (lf 117110136348821) (lf 738675003700232206) (lf 117110136348821) (lf 117110136348821)) (lf 1728707) (lf 16980598971) (lf 783709904489005080)) (node (node (lf 6510092317) (lf 1062930883168043028) (lf 6510092317) (lf 6510092317)) (lf 9076798001593970114710) (lf 3178761) (lf 7084333445201925619756)) (node (node (lf 11215908654132681343016) (lf 130852890460196) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15772475619) (lf 3424599) (lf 140749501890568))) (node (node (node (lf 4630683653) (lf 1153011673150554120) (lf 4630683653) (lf 4630683653)) (node (lf 68723570810925) (lf 8707854102468317904964) (lf 68723570810925) (lf 68723570810925)) (lf 2105581) (lf 1135014320561684532)) (node (node (lf 12416393365) (lf 14764703758) (lf 12416393365) (lf 12416393365)) (lf 117661100425350) (lf 139105067049149) (lf 7084324429206577840156)) (node (node (lf 88255274378863047984037892) (lf 8707863083279293595668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14832853203) (lf 3162395) (lf 9298276000423524368428)) (node (node (lf 134702859460773) (lf 8707755005684329529380) (lf 134702859460773) (lf 134702859460773)) (lf 1099008066820260004) (lf 3309933) (lf 98416625844250))) (node (node (node (lf 9740205143286557491204) (lf 882808885621522440) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 139100905906333) (lf 8781713149551467921500) (lf 139100905906333) (lf 139100905906333)) (lf 8121131093) (lf 13087014984)) (node (node (lf 51129237069845) (lf 990900775847247886) (lf 51129237069845) (lf 51129237069845)) (lf 7449731143) (lf 115457138711704186634747966) (lf 783713203023888414)) (node (node (lf 15503581351) (lf 120956614574106) (lf 15503581351) (lf 15503581351)) (lf 12839492374438441861148) (lf 3244337) (lf 105559559307328)) (node (node (lf 1466535) (lf 108864268189756) (lf 1466535) (lf 1466535)) (lf 6913040457) (lf 3539325) (lf 1112496872717058108))) (node (node (node (lf 10403094675) (lf 1062971565098647560) (lf 10403094675) (lf 10403094675)) (lf 1581121) (lf 974951) (lf 1035953271707844708)) (node (node (lf 2080595983) (lf 7231862348601457147924) (lf 2080595983) (lf 2080595983)) (lf 121510330785941) (lf 70926620958785) (lf 7084360464600666636328)) (node (node (lf 59927477723173) (lf 8117459189826991996954) (lf 59927477723173) (lf 59927477723173)) (lf 69825364418591) (lf 3195205) (lf 9150621013826612281444)) (node (node (lf 12416622745) (lf 140752253354076) (lf 12416622745) (lf 12416622745)) (lf 16846282987) (lf 107212987498526) (lf 107756703039496)))) (node (node (node (node (lf 1204359) (lf 1062934181702746120) (lf 1204359) (lf 1204359)) (node (lf 33539064504349) (lf 1071986461069115440) (lf 33539064504349) (lf 33539064504349)) (lf 13503516619794991923246) (lf 878307492130979886)) (node (node (lf 7822230220957683957892) (lf 1062934181702746126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11953868501719538221060) (lf 16846250171) (lf 6346391615862070296604)) (node (node (lf 1297089473536049180) (lf 8781496937186935144468) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 16711852185) (lf 3293449) (lf 6862999537914772619308)) (node (node (lf 1369129474381414440) (lf 990882084149395492) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 7315693637) (lf 3277149) (lf 1466382))) (node (node (node (lf 1613957) (lf 13288128520) (lf 1613957) (lf 1613957)) (node (lf 139100906021045) (lf 9445732872617296904260) (lf 139100906021045) (lf 139100906021045)) (lf 2007267) (lf 107214866743354)) (node (node (lf 85232590957989897477251082) (lf 17180917774) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 40136939708425) (lf 139104664527037) (lf 7084360458003596869660)) (node (node (lf 125905692598437) (lf 9445795896623801139220) (lf 125905692598437) (lf 125905692598437)) (lf 16846151899) (lf 3326235) (lf 95663954657326)) (node (node (lf 9002857885867424759972) (lf 8781650068370359042084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1099008066820014244) (lf 3309935) (lf 882803944261713956))) (node (node (node (lf 9740205152083657170948) (lf 990899676335603720) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4362592315) (lf 9445804944504986124382) (lf 4362592315) (lf 4362592315)) (lf 16980582645) (lf 138551552344136)) (node (node (lf 10537361557) (lf 1153042459476590606) (lf 10537361557) (lf 10537361557)) (lf 7449731087) (lf 9445881521099734106302) (lf 1144001175227203614)) (node (node (lf 3288670245) (lf 882790193923751962) (lf 3288670245) (lf 3288670245)) (lf 139103053717661) (lf 3391797) (lf 1116998268757999680)) (node (node (lf 2023615) (lf 108864805060676) (lf 2023615) (lf 2023615)) (lf 6912811049) (lf 3441023) (lf 1153030368271532102))) (node (node (node (lf 7748434236364146507923) (lf 1153052355081388040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362543153) (lf 2023655) (lf 1117019164512288870)) (node (node (lf 122608365592731) (lf 9445471637450629873684) (lf 122608365592731) (lf 122608365592731)) (lf 16443416773) (lf 17249067261) (lf 8412580081105698816040)) (node (node (lf 129754989961380) (lf 8191345245313766752282) (lf 129754989961380) (lf 129754989961380)) (lf 140202699579551) (lf 3342661) (lf 1466376)) (node (node (lf 16711688377) (lf 130857722298476) (lf 16711688377) (lf 16711688377)) (lf 1639378441399517284) (lf 107213658587176) (lf 81367081844744))))) (node (node (node (node (node (lf 286725) (lf 1062930883167813640) (lf 286725) (lf 286725)) (node (lf 855787295844221082) (lf 999906875724562480) (lf 855787295844221082) (lf 855787295844221082)) (lf 15906726117) (lf 1135014319756378152)) (node (node (lf 83418980840616371656237074) (lf 882786895388639246) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 140750441922748) (lf 17249018041) (lf 1144052856904466556)) (node (node (lf 2080612377) (lf 129752305074196) (lf 2080612377) (lf 2080612377)) (lf 1761367) (lf 141304224751809) (lf 1116985074618269736)) (node (node (lf 15973343398) (lf 8781650062872800903194) (lf 15973343398) (lf 15973343398)) (lf 1144036915530088606) (lf 3342663) (lf 107764152565768))) (node (node (node (lf 1597603) (lf 846766893925957640) (lf 1597603) (lf 1597603)) (node (lf 35738221977645) (lf 8117459208518689669180) (lf 35738221977645) (lf 35738221977645)) (lf 17114718439) (lf 878307492533633076)) (node (node (lf 14429642899) (lf 990882084149297166) (lf 14429642899) (lf 14429642899)) (lf 125357547602052) (lf 70926889492573) (lf 6420223628153316507676)) (node (node (lf 1351717) (lf 8707754996888236507156) (lf 1351717) (lf 1351717)) (lf 16644735128) (lf 3260687) (lf 864785691287486508)) (node (node (lf 1532083) (lf 7305757420083579682852) (lf 1532083) (lf 1532083)) (lf 130307497681061) (lf 3318163) (lf 107764152565774))) (node (node (node (lf 1006706695) (lf 17180917768) (lf 1006706695) (lf 1006706695)) (node (lf 106115557138589) (lf 9445723866517553774662) (lf 106115557138589) (lf 106115557138589)) (lf 2056403) (lf 1026927930309902400)) (node (node (lf 981886983818403986) (lf 129749620228110) (lf 981886983818403986) (lf 981886983818403986)) (lf 647179) (lf 9445872513900345000124) (lf 1134992876326617116)) (node (node (lf 8412490009117514285188) (lf 8191093043734633545754) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68725987057755) (lf 3326241) (lf 8486529190285791756334)) (node (node (lf 93696104730989123072213014) (lf 13288128560) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 131407143297191) (lf 3424633) (lf 1466416))) (node (node (node (lf 9961448981879698046982) (lf 990900775847247880) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 12953575599) (lf 16980549845) (lf 1135023667417153620)) (node (node (lf 121508719730843) (lf 7231817312605183361044) (lf 121508719730843) (lf 121508719730843)) (lf 8043744303020015894674) (lf 70927023841345) (lf 6862972514117985091624)) (node (node (lf 11342758052) (lf 1071941381091885082) (lf 11342758052) (lf 11342758052)) (lf 138553297895580) (lf 3440955) (lf 1117018059967332424)) (node (node (lf 4362543157) (lf 140750642741316) (lf 4362543157) (lf 4362543157)) (lf 1621351947657871400) (lf 878307490923020316) (lf 1153057309192093790)))) (node (node (node (node (lf 155659) (lf 10334978056) (lf 155659) (lf 155659)) (node (lf 1126004372998078618) (lf 999907975236206640) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906676909) (lf 107213927022636)) (node (node (lf 117108525703317) (lf 1062930883167813646) (lf 117108525703317) (lf 117108525703317)) (lf 581699) (lf 17114833147) (lf 756688306724732952)) (node (node (lf 6509813785) (lf 891794094777827348) (lf 6509813785) (lf 6509813785)) (lf 14430134471) (lf 3318163) (lf 9150611973642008690728)) (node (node (lf 35737416622125) (lf 108862657576996) (lf 35737416622125) (lf 35737416622125)) (lf 8657838173) (lf 3260747) (lf 135804584968200))) (node (node (node (lf 2483101701) (lf 999889283538255880) (lf 2483101701) (lf 2483101701)) (node (lf 68723839311917) (lf 8781541999571487998020) (lf 68723839311917) (lf 68723839311917)) (lf 17248936173) (lf 1026927929504596020)) (node (node (lf 1677910025) (lf 12616957966) (lf 1677910025) (lf 1677910025)) (lf 98531217821735768159698950) (lf 114852675792889672658288700) (lf 8412471988117571960860)) (node (node (lf 55528894341157) (lf 8707854076080038838292) (lf 55528894341157) (lf 55528894341157)) (lf 6241869851) (lf 3195157) (lf 8412670155297269645356)) (node (node (lf 93091568025198314593337380) (lf 8707745998485074772004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 130307497435301) (lf 3195245) (lf 135799618535444))) (node (node (node (lf 13356032135) (lf 122052099309576) (lf 13356032135) (lf 13356032135)) (node (lf 103915996946589) (lf 9445804931310846591046) (lf 103915996946589) (lf 103915996946589)) (lf 1728691) (lf 1144021520621748288)) (node (node (lf 4093878299) (lf 999906875724562446) (lf 4093878299) (lf 4093878299)) (lf 1925315) (lf 2089087) (lf 6420241643651337650206)) (node (node (lf 11745435815) (lf 10335158298) (lf 11745435815) (lf 11745435815)) (lf 68725718556701) (lf 3309861) (lf 9297996781644673400884)) (node (node (lf 1515671) (lf 15972810800) (lf 1515671) (lf 1515671)) (lf 1108016365720617126) (lf 3219847) (lf 107764152565808))) (node (node (node (lf 1204243) (lf 1062970465587003400) (lf 1204243) (lf 1204243)) (lf 17114325179) (lf 16443416757) (lf 136352529055840)) (node (node (lf 14832607389) (lf 9445426601454356086804) (lf 14832607389) (lf 14832607389)) (lf 14295916741) (lf 70926889590881) (lf 8412499016312405999656)) (node (node (lf 33538393350181) (lf 8707745992987516633114) (lf 33538393350181) (lf 33538393350181)) (lf 69825498701855) (lf 3522881) (lf 1135043453861691488)) (node (node (lf 8120639513) (lf 122060555403356) (lf 8120639513) (lf 8120639513)) (lf 15906726115) (lf 1135014318951071772) (lf 84664140283912)))) (node (node (node (node (lf 1204357) (lf 891797393312530440) (lf 1204357) (lf 1204357)) (node (lf 35738222026781) (lf 1062970465587003440) (lf 35738222026781) (lf 35738222026781)) (lf 69826438324271) (lf 1116999921515298860)) (node (node (lf 6641530511650192507012) (lf 10334978062) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1859779) (lf 17114816747) (lf 864774697781821464)) (node (node (lf 6510092313) (lf 1071938082557001748) (lf 6510092313) (lf 6510092313)) (lf 16711868629) (lf 3211529) (lf 783720897994670124)) (node (node (lf 1369121227842879528) (lf 140748495257636) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 15504007331) (lf 3178845) (lf 98416222961678))) (node (node (node (lf 4630814725) (lf 393224) (lf 4630814725) (lf 4630814725)) (node (lf 106115557187757) (lf 8781641078763290329156) (lf 106115557187757) (lf 106115557187757)) (lf 17181819116) (lf 1144021519816441908)) (node (node (lf 101165338640532) (lf 14898937870) (lf 101165338640532) (lf 101165338640532)) (lf 126457193447558) (lf 141304224653533) (lf 7084333436405832597532)) (node (node (lf 88255274414894044227608580) (lf 8781650059574266019860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 16846135515) (lf 3195163) (lf 9372062976718496792620)) (node (node (lf 134702859460757) (lf 8707854084876131860516) (lf 134702859460757) (lf 134702859460757)) (lf 1062975421309026468) (lf 3342701) (lf 135800021188634))) (node (node (node (lf 9740205152082650513412) (lf 891816085010481160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9298023808194401697964) (lf 9445795936206219739228) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8121131061) (lf 125357412614216)) (node (node (lf 4093878293) (lf 999907975236206606) (lf 4093878293) (lf 4093878293)) (lf 5302181903) (lf 115457138711704186634616894) (lf 864777996316704798)) (node (node (lf 8486285992611741450374) (lf 129752707727386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12839492372788973043740) (lf 3309873) (lf 963875879816708160)) (node (node (lf 1466519) (lf 122058407919676) (lf 1466519) (lf 1466519)) (lf 6913040425) (lf 3359103) (lf 1071960077420576828))) (node (node (node (lf 14161191059) (lf 1153043558988234760) (lf 14161191059) (lf 14161191059)) (lf 4362592305) (lf 974935) (lf 1117018065000661092)) (node (node (lf 6375596059) (lf 8117306064141126238228) (lf 6375596059) (lf 6375596059)) (lf 14832804037) (lf 14167680482238421270592) (lf 8412526037910170271784)) (node (node (lf 12684992677) (lf 8707755000186771390490) (lf 12684992677) (lf 12684992677)) (lf 105784551419033653416149022) (lf 3227973) (lf 12012601352)) (node (node (lf 16711622837) (lf 129757271130206) (lf 16711622837) (lf 16711622837)) (lf 1126030764565946594) (lf 86867861594142) (lf 140746078404616)))) (node (node (node (node (lf 1335431) (lf 1071941381091704840) (lf 1335431) (lf 1335431)) (node (lf 68723570860085) (lf 7305793462074738245692) (lf 68723570860085) (lf 68723570860085)) (lf 13503584176538449985582) (lf 107214061240366)) (node (node (lf 7822230220957885309060) (lf 11006148622) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11953940559313576148996) (lf 16846119099) (lf 6420178592157042720796)) (node (node (lf 1297089473536049176) (lf 8117450179329202356244) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 16644751572) (lf 3326217) (lf 7084360466799689891884)) (node (node (lf 434227) (lf 999889283538354212) (lf 434227) (lf 434227)) (lf 7315693605) (lf 3293533) (lf 2023438))) (node (node (node (lf 11074183301) (lf 14764703752) (lf 11074183301) (lf 11074183301)) (node (lf 103916399599773) (lf 8781713136357328388164) (lf 103916399599773) (lf 103916399599773)) (lf 2007219) (lf 1144021520219095098)) (node (node (lf 102815008792731) (lf 107756703318030) (lf 102815008792731) (lf 102815008792731)) (lf 4899528713) (lf 139104664395965) (lf 7084387479601361141788)) (node (node (lf 125906229469349) (lf 9445804903823055896596) (lf 125906229469349) (lf 125906229469349)) (lf 14967070875) (lf 3178785) (lf 1026916379263565870)) (node (node (lf 9002857885867424759956) (lf 9445795905419894161444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892455) (lf 3342703) (lf 1112496871106445348))) (node (node (node (lf 122891) (lf 999906875724562440) (lf 122891) (lf 122891)) (node (lf 8523358271) (lf 9445804952201567518828) (lf 8523358271) (lf 8523358271)) (lf 16712114405) (lf 139651063988296)) (node (node (lf 103914386186389) (lf 1062971565098647566) (lf 103914386186389) (lf 103914386186389)) (lf 5839167571) (lf 9445881521099733975230) (lf 7084324435803647606824)) (node (node (lf 2751766537) (lf 891797393312710682) (lf 2751766537) (lf 2751766537)) (lf 138553297944788) (lf 3522869) (lf 1135012667535917120)) (node (node (lf 1368215) (lf 120959433146436) (lf 1368215) (lf 1368215)) (lf 8121000009) (lf 3539327) (lf 1153057307581481030))) (node (node (node (lf 29139004497941) (lf 693635708220506126) (lf 29139004497941) (lf 29139004497941)) (lf 8657575985) (lf 2023639) (lf 1135033563021803622)) (node (node (lf 104464276209814) (lf 9932505108) (lf 104464276209814) (lf 104464276209814)) (lf 14295802005) (lf 141304359002305) (lf 9298023796645367906344)) (node (node (lf 34637904994319) (lf 8707854079378573721626) (lf 34637904994319) (lf 34637904994319)) (lf 139652943790294) (lf 3162439) (lf 2023432)) (node (node (lf 12416524441) (lf 140753461313646) (lf 12416524441) (lf 12416524441)) (lf 1639370194860933164) (lf 107213658783784) (lf 846758097832804360))))) (node (node (node (node (node (lf 155655) (lf 1071938082556772360) (lf 155655) (lf 155655)) (node (lf 1126004373065261234) (lf 1062957271447273520) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16980484331) (lf 1144021519011135528)) (node (node (lf 83418980840616371656237060) (lf 891794094777597966) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 140750441922744) (lf 1153058410315284664) (lf 6420169582758764707864)) (node (node (lf 4362330141) (lf 130851816718356) (lf 4362330141) (lf 4362330141)) (lf 12618104422856248672326) (lf 17249050817) (lf 1026913080728879144)) (node (node (lf 15973466287) (lf 9445732849527552720922) (lf 15973466287) (lf 15973466287)) (lf 70925010329693) (lf 3162443) (lf 120958292295688))) (node (node (node (lf 873787397950718084) (lf 882795691481792520) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35738221977629) (lf 8781541995173441486908) (lf 35738221977629) (lf 35738221977629)) (lf 16040911023) (lf 107214463893556)) (node (node (lf 10671546503) (lf 999889283538255886) (lf 10671546503) (lf 10671546503)) (lf 1630279) (lf 70926889492541) (lf 7084306414808068325404)) (node (node (lf 29140078370853) (lf 8781541973183208931348) (lf 29140078370853) (lf 29140078370853)) (lf 1794139) (lf 3293455) (lf 9150449846254446313516)) (node (node (lf 1466531) (lf 8781496945983028166692) (lf 1466531) (lf 1466531)) (lf 125909316706469) (lf 3342687) (lf 129754385448974))) (node (node (node (lf 4764803079) (lf 107756703318024) (lf 4764803079) (lf 4764803079)) (node (lf 106115557073053) (lf 8781650087062056714310) (lf 106115557073053) (lf 106115557073053)) (lf 2056371) (lf 1035935129564659776)) (node (node (lf 981886983952621714) (lf 882808885621522446) (lf 981886983952621714) (lf 981886983952621714)) (lf 876635) (lf 9445872513899808129212) (lf 1144000075715575836)) (node (node (lf 8412526037914533249156) (lf 8707601877799440515098) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68725718605909) (lf 3195173) (lf 9150611976940543574062)) (node (node (lf 1515699) (lf 14764703792) (lf 1515699) (lf 1515699)) (lf 1108016365720846534) (lf 3449251) (lf 12617932860))) (node (node (node (lf 9961593097067773902854) (lf 1062958370958917640) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12953575583) (lf 16980549813) (lf 1144030866671910996)) (node (node (lf 12684861589) (lf 8191048004439824875540) (lf 12684861589) (lf 12684861589)) (lf 1744981) (lf 70927023808609) (lf 7084333443002902364200)) (node (node (lf 12349415590) (lf 8781496940485470027802) (lf 12349415590) (lf 12349415590)) (lf 1826911) (lf 3522875) (lf 1117019159478976584)) (node (node (lf 8120639541) (lf 129755660517446) (lf 8120639541) (lf 8120639541)) (lf 1621361843396739112) (lf 107212853280796) (lf 1071986465699643500)))) (node (node (node (node (lf 286739) (lf 84665616777224) (lf 286739) (lf 286739)) (node (lf 1548349) (lf 1062958370958917680) (lf 1548349) (lf 1548349)) (lf 16980484269) (lf 107213927219244)) (node (node (lf 99516071190661) (lf 1071938082556772366) (lf 99516071190661) (lf 99516071190661)) (lf 1614019) (lf 16980599019) (lf 8486258962213521129496)) (node (node (lf 6510092319) (lf 990873288056373268) (lf 6510092319) (lf 6510092319)) (lf 14430134423) (lf 3547567) (lf 9371972902526925963304)) (node (node (lf 35737416622121) (lf 120957285662756) (lf 35737416622121) (lf 35737416622121)) (lf 15504023779) (lf 3342667) (lf 129754385448968))) (node (node (node (lf 4630585349) (lf 1062939679260966920) (lf 4630585349) (lf 4630585349)) (node (lf 68723839311901) (lf 9445624786226239815748) (lf 68723839311901) (lf 68723839311901)) (lf 1958125) (lf 1035935128759353396)) (node (node (lf 1677893641) (lf 13153894414) (lf 1677893641) (lf 1677893641)) (lf 127008023044231) (lf 139105067180253) (lf 6641602571436743295004)) (node (node (lf 88253503491431971867082756) (lf 8781641052375011262484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6376087579) (lf 3227925) (lf 1026915279752134700)) (node (node (lf 93091568025198314593337364) (lf 8781532974780047196196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 134705543946405) (lf 3244397) (lf 1112492471986126868))) (node (node (node (lf 108862792450183) (lf 129749620228104) (lf 108862792450183) (lf 108862792450183)) (node (lf 139100905971885) (lf 8707863122861712195676) (lf 139100905971885) (lf 139100905971885)) (lf 9224480056518695862450) (lf 116561319460936)) (node (node (lf 6241361947) (lf 1062957271447273486) (lf 6241361947) (lf 6241361947)) (lf 1925339) (lf 70927023726687) (lf 774706003769131038)) (node (node (lf 15503532199) (lf 107762474844186) (lf 15503532199) (lf 15503532199)) (lf 12839492374438441861204) (lf 3178801) (lf 9298023803242437673012)) (node (node (lf 2023609) (lf 17180917808) (lf 2023609) (lf 2023609)) (lf 9076870067985174806694) (lf 3391869) (lf 135804450734128))) (node (node (node (lf 1812111379) (lf 1071977664975962120) (lf 1812111379) (lf 1812111379)) (lf 12819226783) (lf 991351) (lf 138551552344160)) (node (node (lf 990895282651873428) (lf 90169885884436) (lf 990895282651873428) (lf 990895282651873428)) (lf 14295916693) (lf 70926889590849) (lf 8486285992607378423848)) (node (node (lf 59926672416805) (lf 8781532969282489057306) (lf 59926672416805) (lf 59926672416805)) (lf 69825364451415) (lf 3547567) (lf 1144050653250650208)) (node (node (lf 12953526453) (lf 129757136912476) (lf 12953526453) (lf 12953526453)) (lf 16846266603) (lf 1144021518205829148) (lf 114696)))) (node (node (node (node (lf 1335429) (lf 990876586591076360) (lf 1335429) (lf 1335429)) (node (lf 68723839311931) (lf 1062971565098647600) (lf 68723839311931) (lf 68723839311931)) (lf 69826438291503) (lf 1135014320024813612)) (node (node (lf 7822122132367603810436) (lf 84665616777230) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 55531042054213) (lf 17114816731) (lf 1143997876692320280)) (node (node (lf 1297071879068287000) (lf 7231970434992514236436) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 14430150809) (lf 3227913) (lf 8486285994806401679404)) (node (node (lf 1369129474381430828) (lf 882795691481890852) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8634112179769926238370) (lf 3195229) (lf 135799618306062))) (node (node (node (lf 1220741) (lf 12616957960) (lf 1220741) (lf 1220741)) (node (lf 103916399665325) (lf 9445723865418042146884) (lf 103916399665325) (lf 103916399665325)) (lf 2023669) (lf 878307492936286266)) (node (node (lf 1269787) (lf 15838576654) (lf 1269787) (lf 1269787)) (lf 1035945575395639430) (lf 141304224522429) (lf 783712103512260636)) (node (node (lf 99517413499043) (lf 9445732846229017837588) (lf 99517413499043) (lf 99517413499043)) (lf 14832853147) (lf 3244315) (lf 9372080991117006307372)) (node (node (lf 134702322458773) (lf 8781641061171104284708) (lf 134702322458773) (lf 134702322458773)) (lf 1099004218327990436) (lf 3162479) (lf 12013830180))) (node (node (node (lf 79791760605869319544422404) (lf 990895278289027080) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9298023808194401697948) (lf 8781713150650979549278) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8389566549) (lf 126456924258376)) (node (node (lf 6241361941) (lf 1062958370958917646) (lf 6241361941) (lf 6241361941)) (lf 7449862223) (lf 115457101795695841518534718) (lf 86867861635102)) (node (node (lf 1384489) (lf 130852219371546) (lf 1384489) (lf 1384489)) (lf 12839492374438441811996) (lf 3326257) (lf 1026926274868412480)) (node (node (lf 1564839) (lf 129754989428796) (lf 1564839) (lf 1564839)) (lf 8121016393) (lf 3383707) (lf 1112519962461585468))) (node (node (node (lf 14161207443) (lf 1071986461069115400) (lf 14161207443) (lf 14161207443)) (lf 4362575921) (lf 2040055) (lf 1135032463510175844)) (node (node (lf 6375596047) (lf 8707601874500905631764) (lf 6375596047) (lf 6375596047)) (lf 16443482325) (lf 14167680482238152835136) (lf 7084387486198430908456)) (node (node (lf 15906218149) (lf 8781541976481743814682) (lf 15906218149) (lf 15906218149)) (lf 105785658228184424664121374) (lf 3260741) (lf 98417296834568)) (node (node (lf 12953526441) (lf 130856782774366) (lf 12953526441) (lf 12953526441)) (lf 1941613) (lf 878296496611885096) (lf 738671705165299720)))) (node (node (node (node (lf 1597575) (lf 1153006175592333320) (lf 1597575) (lf 1597575)) (node (lf 33539064438813) (lf 8117450201319434911804) (lf 33539064438813) (lf 33539064438813)) (lf 13503584176538181550126) (lf 95663954616366)) (node (node (lf 5838725143) (lf 90163174998030) (lf 5838725143) (lf 5838725143)) (lf 11953940565910645915652) (lf 9372081034554964132026) (lf 7084261378811794538524)) (node (node (lf 1297089473536032792) (lf 8781532965983954173972) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 14363033752) (lf 3162383) (lf 9297969755648862617644)) (node (node (lf 483379) (lf 1062939679261065252) (lf 483379) (lf 483379)) (lf 6778560549) (lf 3342685) (lf 16576282638))) (node (node (node (lf 13221666949) (lf 14898937864) (lf 13221666949) (lf 13221666949)) (node (lf 139100906021037) (lf 9445804930211334963268) (lf 139100906021037) (lf 139100906021037)) (lf 2056439) (lf 107215269199936)) (node (node (lf 837756402579759250) (lf 108856349163534) (lf 837756402579759250) (lf 837756402579759250)) (lf 4899512329) (lf 139104127525053) (lf 864776896805077020)) (node (node (lf 125906229502117) (lf 90170288537626) (lf 125906229502117) (lf 125906229502117)) (lf 14698569883) (lf 3211553) (lf 1035923578652524590)) (node (node (lf 9002839869819446395028) (lf 9445804912619148918820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7449927751) (lf 3252619) (lf 1112510065246175268))) (node (node (node (lf 221195) (lf 1062957271447273480) (lf 221195) (lf 221195)) (lf 8523341883) (lf 16712114389) (lf 116561319559252)) (node (node (lf 121506572230805) (lf 1153051255569743886) (lf 121506572230805) (lf 121506572230805)) (lf 14430150867) (lf 2105473) (lf 774711499716657192)) (node (node (lf 3288670217) (lf 990876586591256602) (lf 3288670217) (lf 3288670217)) (lf 121510666338460) (lf 3359031) (lf 1144019866924875840)) (node (node (lf 2023591) (lf 122058944790596) (lf 2023591) (lf 2023591)) (lf 8120999977) (lf 3309953) (lf 1062971569863491678))) (node (node (node (lf 46732801187861) (lf 738671705165299726) (lf 46732801187861) (lf 46732801187861)) (lf 96718788228421268288241712) (lf 2039929) (lf 1144040762276560998)) (node (node (lf 122056462254230) (lf 107762072190996) (lf 122056462254230) (lf 122056462254230)) (lf 16443416725) (lf 17249067257) (lf 92365419773992)) (node (node (lf 61026184060943) (lf 8781641055673546145818) (lf 61026184060943) (lf 61026184060943)) (lf 122610177982622) (lf 3211591) (lf 12012879880)) (node (node (lf 16711622825) (lf 882808885621522480) (lf 16711622825) (lf 16711622825)) (lf 1639378441399517228) (lf 1026927928699289640) (lf 882786895388639240))))))
set_option maxRecDepth 524288 in
private def p17283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bf61c783c895730b4c55c453985b62bf2164c53905912cee0af82bf00aa2c5c14d4b3987de0fb459bc2ed05f6113a59ac32906a12cbe1cf82b9165d2cce2be857096630e7c15f829c965f0a741df85710afa0aaa596c46509892c7e2ba8b1e96432c845954b1380662c4a58fc033163d2cae03780d301712ca65348066964f14e42928066964b01bc05c4b23894a100a590c5c715b12c7e1cd8ad8963b11a41d94b1b86220ac258cc59506a12c4e1fe8a8115b12bf60228a748bbb0ca42c745678ace1772573c3a7075e113a56cc2e9053d2ae61df82aa95070aac20d85bb0b05298603980c094bf011403345df82fe29aa2e8c0f908ea173e0038066883b0fac0bf841c8b530a2c2d445cd81962b9a2e5c47d14c116fe15f8a828903036457e447580be2ae214dc28b05350a7e145829e85330a2c14c429d85160a72183c475060d0b7623a82dc88df11bc24044d588e21352268c47109a1135e23884d689a711c426942ad851a0ab205dc05f01750aae14682aa8173017c05c406b80ba01aa0d6c19d0359019602e806480cf017403342a9851a0aa22b7c25b14bd15a60d28ad88acf15bc2b3453b8ad214ea294c5690a5116262e685888a8f17342a345b78ba2173a2b1c5d10ac516962d285de8b0316fc2c045878b96161a2d0c5cb0b6d16362e585a085931634164458b8b160b222c4c5890591161e2c382c8955b0a2c15f839b005e2c4a535c2d500ba29aa53ec47b155905a623d816894c70afc53e42b185220ac226cc47909b108360d2820c8417069410544db88f2136a172c29305c901ee0d4807a837b068c0de43cb88f60f2a2afc47b14c50f3e23d83ce878f11ec1e343c988f60f221e6c47b07990ade14882b685670a441594397852a0e5a150c28f05410a9614782a4862711f418944418882157a53fc503154116e61478a7e8b4716e42d14b178ae61452585c335161516ee2d285ba962b133c20e42a3851e0bd41514b13853a2c4654083fc8a3b15a428e4b0f88c6130a586c28f05ea0104151414b89560d4a0a1c14b002e050a585c333089d14ce29985cb0a7a046a29ac5cd0a692c260fb828095270d4c08f85979526165a583c28f054501660af8058960b0a3c02082a49447287c2528a229607190c32684e70c91166e2cd85b90aed2c0624b81ba95ff12ac1ff4afd858212a457dc38d06a508260d2820895f30e343ae4af7889e2b7c14a82d095eb150c08b4af38a66020c2e5852a95e309dc0cb45578ad2155a577c2df089d2bb60af805095d7057c5384acd959a1b02574c03701b601cc04d452d8a2a016e2e6852c80b3016c000805895a70114569452f8b7e14ba2e3c5330b9615c22c9c5c70b25081e0d2820695cf02bc1628ae5822e2b8e29985cb0a7915162b4854495c30b4456fc3f307e2113a537c277023516b653785ac95bb008c1684adb8156025a56cc493040d2b5e1688ab7852a113a162c2c505822ada2a1c5b90a852b562e6859695a7057c02a4ad181b20d4a567c073098d2b360308728870b11f423c8384959711f423c837c8abf074c22583c8890b11e4242855e8b5316a414e45398b7214e20c0c18108552b262428322958f06a40d38026958b056409745558b4a15522d9c01500c513762d285b288470b3c1bf420588460b420ddc47909b904de0d28237037a06ec102803d026e01cc01341ff83fe059a561c1a3011607cc0de4ac1834a2b0228fc51f0b96144a2c7c58f05912b0613582048a2f16fc28b4abf8a422af62e685ac957709a428082869313049c4c445d7839a072407e45d58bae175255cc32f01f202e255bc06f01712ad629085738b9a15ca559c2f906bd2ac60ee80fc955f16042df85228ac3175c2b04aad829e0f2a379c4770de52aae188837e955307f405a4aa785d6113a552c267050d2a8e0a68180954311dc0ff86f2953f075c0e48166890f11dc0ff84868abb11dc243450f8a1e15720d7c19d035d2a7623c848d09b115ae2b585c58b8e171254dc463098907060d181c0953310a40c24a97891a130a2e1c47904d2136a288c5110b85076613880fc82030be404d40ff81fe07640804a9585720afc41d4a938b9a14fa548c46308160ec4547c44309812a3623384c48adb143c2b6455b88ee11742ad81cb090d2a2e23b846103ea121a2afc1cb0392136c22183c88ab70e3c1e545118ba2156a0e2c5110abe0712379c45b090d1a9e0d284790932113a2c8c1a3037506fe0d181be8403281c2528a02833f067c10041878bae16420c2c18503ae061a298c0830aee132e2dc8530898f0cdc06041b9834606e21ddc4cb0872131a1dac6a70de6086c37b4395834a124c105415188f605441ca83c885130ed421d83ba850b0a240e48284951311a41d84a8783fa059a542c31105652a0e53e839b0b5315e41f2850d8a1a16a2540c5af0aeb16fc2ba4a7f80760a9215ac291056905a60a783cc82cb05940e5816894e30af45384a7d85160e6c017829c94f70e6c1fe4a798b72166a53bc02d02ba01522a6c5a50a9929d60bf806894e70cf41684a71808e0152034c05d00d107e60fc82868afb172c2be4a6f8b9a1452536c0af023129ae024806894d3172c28f4a678a2629962e585328a9314d42e6852088af16fc2a443098692115c25642dd85ba0c22531c153079d298618980a30649297e0f2821104fd) (ReplayFast.packedGroup 6 0x5bc5bb4c4386620d725d4c0d717512e9e0248ba6858b032c16240898112009a620c04516b130fe1688ab785262ada61ec2bf18792b4e15f8ad2987b057c5ba8a629877011415f8b5096ab03a4039833716aa2f6a5cec0cb173930e60bb8410986f002409942e185c22c1a1bfc2d906fd0a8e01d82a286eb03dc16c838906520dd261ac2d900cd2ef601b806296eb2ef42bd4b6186522dd22b3c2bd1571134e07b8b608917097c245819f0ace134a619c073017d11b6236809116e530c6245819e985f0be40de4c2d863602520d7c459035d115622a81ac8b23119c2c84c0588aa30122e9c4e50a1f122426a4065819e0192256c48904ba156428785d50ba613541c484ac985712dc1b04c2983e211ac09e81be984f07d40de4c2583ea11842c84c238a2e0142610c4cd060a0df2296c45d090d0dd629683748b4f14a42d34c1f80d62f340cb4c1d81da173260dc0e300c512f625e844e983300ac0578aec982f14e40bf8c12822f03440798277015e045a391c2d90e4530560af819898272f340ca45cd8072304a08bc5cd022e2d7c52f4c1382ea018a536c0d714d930460ee8160837307cc0dc4c0f86223002561c46115852ca65948052803b00740a882b485570b4c1554c0d871603dc26786da97130e3c1e3452d8b4e14a4033405780ae14b404040bb865a03cc05d4a71808e0af45c48a7080cb03cc08d853f0a7a14d4534806b00ca0b0400380b8981703645374c09836205025d6c3ab074a113a56ec0f70e3516361a0820315b90aa616a82a88afb0cb406780b8829703641c4832902950dfe194858d14d20e245ac80f700862eb2154c57d14d201241548067060a0dfa155c0470555301e21d83028aeb112421d838f054a0c0a16ec5750531027e04f82dc89a312242684c0583ce11ba5aec04b16b92f8e0718be2980707740b34c0186620df25ffc31106392ff614882d097f7051c0bd4add95ba03125b3c01316cd2cc601a8b308e4703e452f472181d60262359c45308dd1ac635888a3073622a2358c39f073a233a118c0ed00c5087e1158231043e1d2a357c6b10e3a1abc10886b28e3b1ac410a821b0e391c6e0228b2900a904060d181a902011ac6358871b044e1c8238fcbfb0e521c7c108872297f72fec390821d0e392fee10b82290e351e663cc80450eed2fe625b83648ba3299453482d90ba12c5e58b8a7097ef01140324bf586d60b725f9c15f02b620ba5f8c049008a21225f7c04500a92cee0178b3a96930e6c1ce87ba8a932d2423ac54908e90dfe078837e8b9f173c05c4b7d81962df25c1c17f17052fb653c835697d7133c1bb42a980920aa2595c32d16550d562cd835496b714ec2cf4569815e032c03780830a5629a45328b5a898f004c00d833701c60314263806306c209ac11f856889232a2c0a04153884e054c1e440c3867a030a247c48f09220b423b3c26109a51d96009801d02911d8e24484d28e0b094456147038ec61c1438183d10e011d8e3b283df07b21d8a3b2c76707aa1d925f4c01305692f0e02e80f9065e2f0c0334be786620b425f2c3e50a1a160a5cac35f06ca0c9c25085870b560ffa211c42306fa09c426d4a61972a29825f1c33706bd2f86167835e97bf00dc074806296a300ac5a84bdd867a2f6e06d8a6096532ca4289434f94f20d3a5ecc44907e92f5e079806697ab12d41ae4bd3957a0ff25e8c32d0b112f3e0ca806b179b29a42a74bcb8aaa066a5e4c2d901ee01aa570c29115c12f1e19e8102978b16bc2da851708ae155c099819b001204440284bc38a52163a5e0c02f05aa0aec52f8ab5053904fe235813e977f03d434e4207840e126c1684209892608225dec51d00a92eee0038050971b0cec19c8b8c853f00d41d0829e9773012416a8066976f14845dac57314c52ece1988bb181d22aca5d7c1dd020504fe09f8590975b0dd418282b2975705fc0354b53818a2d4c0604a8585222a1253ac2db14e92ea61748b3d0b362cd25d3c17f14d6148c2c08ab8974b12941c6835697470e4c15b4b9f8aee15ec265851d173e020a5cbc033008e0aec5cb4ba186c20d7c232848f089d2e7e0038052973b01bc5b5426d893209b426d4b9b857e2e660228033172f2d4458b8b3c972b09ac0624b3d80662cf25c9c04d07920ac25c8c0f707122d825c7c341067e2e361d183a9089d2e2e023802b057a2d445c4c513170f15f455c4b85966a2d64294859e970703cc16d806b1703106c5bfc5bb0a4d2d6e0228b5a96fb00ac0228b510a2a144c29a8a6916b52dee16a8b7981e6297a5bbc3a116730fac1fe4ad786620d7c1b082f705d612bc5a28ad685c32ce41704b7585ae161a5b9c1f303792cd61c48b3496e3037c5b7c07301892db616880c50936081a5b5c0f5065e02e25b4cb4505a12c9e19680f3164e02e25b3c01d028d2d9656f8a7296c702cc05881e296c32d6408cc11916bf150c2924b5d809a078a5acc2d916b12d6e07982c500cd2d6607b806696af0c2c1724b5586c603145a9c26b0ad12d460578052969f0aac5578066969b0e1c1a74b4b82ee00e40314b4985b203e40354b47812a11b404b4b4587de0fb42274b439616113c1f782d096830a3c1684b2f85a62cba59fc5390a3e01421d6c3ad160902765578a6a8133027400a809885c30a3c1528b0705a20e8c1d482e10676113a59ec2e90535)) (q (ReplayFast.packedGroup 6 0x1dce14783b08e2302fc07e470b811602d2381c70305d70bac1e983e107ba1c42175c2eb07ae0f6c38642eb8e160f8c3b940bf85d602fa044c08f011105360a68cc483fb07f46088aa888530aa428941838852060a667c33d05720aa2666c2bb19190dd60228374965303dc5944ccb8866275a61fc0f71755300624a84d883b312d41b2413586620c445428aab1802012c0ec4131805a0142002c135000a04c261ecc3d1336057c4154c3d82b605744254bdb81ee03d444a4bbd81ce2ef20b0c1d7039205825c6c04516d300bc61e4561851e2e345b44207867a2f6c5b780fb0d76081a257c4af080e12e461f425f8ac2097a664c33d1555330e189832299830afc1774c3185ee310a5dec17917792cc65988bee985f053466141f183ea30ba0f1c1a303e2078a59ec13918491d2e11982210e951d360578b3c8427084c11682250e992e8614783a316852c462748cc095e70ae45884a6180562bca20ec2db08391abe0fd86ae867f01cc530425f84be30c203cc33f00f1015e015805691430b3c5d047a3808a2cea35cca690d711e8645087a30f422b9a350c0f30d410156016815900a9331e0b78132874f09f44ec42fd874e2cda01fc03f05f92eae16d8baa96830afc5be4af595ea149202cc2bf00b1162619b82f506ba0a842318b0d1682102c65c434787360fac1458abd0ae616241a38c8e88370efc1f582d3083531ce6398144951f118c54783b8998b09bc0c44cc384de2c52660c4e109ce1d72609cc1300d12e4606b8b9087270a44071833700f20b442638ba107260ad217ec2fd160d32fe026830c997b0cdc06f835e99770e641504cb987220eca0cbc17f032d32de19e8bfc846305e41184c858026013457e82a48d7b0fac57f46bb81c2173235cc0f317711abe284855c843f1abc10f86bd0d72084c35d46bd844a086435e42e385722e9a052c38d190901ee17180a500f530d60228c34996b14d405c4cb383a6071c0b38cb2996305746584cb3834e068c01c817702811dde0ad87769963056c3bf479b8f9605fc3cd469d834a068c65886ba8d2b05b43e3468980c21a72082c689021a041435f46898d2a04243444bcd979a2bc2627c28f00762b1a063c1a50352031a5e3c1d103aa06940d480bf178e313a5ecc0e317b132c6360821d0d7903960728bd8995f05e40314cad80de2c82653c33d01c2313a5ecc337189d025e04b81f301352e1e06c8ca6879311145ec430d87260f2203cc30d00f12c465888a7b00022e1c2d5416982d22e240a881449897312c2c14b5785ce3122172c4a516ad01e603c82e498a30c2c2114567808e159a5f2c2bb073e0efc0ae8be518a1037603980dc99570cb40678472995300b40ae8a709667011c6238b3314c50aae1df82bd02ba0e745f282aa994f12ac1ab4ca588ce07021fac39107ea10e41d946098c1204ac3084081806203540d58080868f0d1c14c4acf87362b3a3f4c2c706ed1f9e3f387e903c5312e2dd8418897b12dc62544b3896612f2362c6bf0d8a13943634ca388760fd25a8c04516a10bae5e380c485cb0bac1724ca186622aaa5fcc2f917f1327e19b8ab2861f0c3c1724ab5853a2ad45ac4b2985b22ca22bec0f30af92fae16d832f01f22faa64ec1a3034e050264dc2e718852d5e1c68b569933175426a4c97814202d264ac2bf057221a2588c3eb07362c42649c4a507fd32465458146991f0fac1fd4b29808a2ca2010c021002e026a646c3310551322e5ae8a8499130fac5564afb86ba2a9e17b8aa688e7129457d447188e211cc20c4bf981d62fe253dc3eb14f5321e0af8a70990b09f408f4c83871609f408e40c7866e031a640c46307712b761968adc98ff0d94173829e962f00bc531815f162d2d6e63f8b5b165531fe19682e901a60d4263ec47d08f20e0a63dc1710956100a5dac47706451006540840096c30fac5b04b9f976a1452572c0f515ca2e7259ec0d501050bbe01780af167a0ba406b8b9e80eb0bbc03a4bed894e100a5abcb3d05d2035c5f685768937126c105407580ea2d5a598c5150ae62cc263cc123072d31de1de82b498eb05ac5ef44f584fa133c27a43ff87d60ffa5b7c0db16dd31c61f58c7098e709340a34c71806a0e840b78b1098df068c0d381468b8f171c5ce4c6d8736100a635c1a3034e10f422583b1028d037606e80c495e305c45784c6986f6142a633c0cd14dd2bfe0b88afe964b032c5924c65823e165c1ab4c6398b6100a5aac2f9183a2d52630c27d0716046a58cc3290712035c1748b1898bf0cc4076835e807b05d401e4af3815e2e74065806f15e5317626e84008593017c19782c91739316e0cd8c59957a154262bc3a102de0ff262ac267050130ce06d8c32829703641c4814b0b2e29ba629c36106ca0bdc5854b71866e2dc2628c047188d313e0d481a50189313625f8c4b81ca0cdc1b04bc3859e1042597c019004a050258ac47d0152078a16bc2d7162912b627184ac964f0b645e14b21819e2c9a56ec03316411c7616c8adc843f087c38e4ad9806a2cba0cec02d033902ee06780ba8ad300ac2b445d380662b6222ac1e708a9097612e85d296af0ce45ab4b1196220a72624c03b160d1c162338704988f0ae455c4c458142040a604c38717d511ae23583b0959f15c414e403d807a3022562c03b00c5068606f8ace833b06840ce8ac496ef) (ReplayFast.packedGroup 6 0x8c45de89cf0e520a4464a842f0c1a1cac0c68191005e1cfc448851f12511cce4e7827713b1147e28f8a6a8be31ca41488c950c7d088e39482910e66088c35d84bb183a1d02111c7330e6e273c39a873d0596008c4ec81710c1601841118b530c9612ac1b089f284471ccc39b873d0e6a273c4ec81710c1601842f282cb04460eec06680d5156623b2111c7330e6e1cf439a89cf13b205c430580610bca088c56085f10212190a3a0c9eb108a242415d873e8e6f0a142e68175048a2cbc0fb8a9f050d07ce0fb81f28e6b1ccc14887290e6a1cf439b82850c7d1cde39482910e6d1cf639482910e66273c39e827713b21cde25d8c1d0e6d1cf639989cf0e520a4439e89d90d7612ec60e874110d2207c43887f5101201bc16a804916411d061488b1712522364522897905d215a239fc2ef13022df446d473d84ee273a39bc8790e6a295446f8b9912751cd652582bb10f11cce394828f0512273c0b287350e6617fa39ac15f02b620ca399c39b0e65060623d81db03be11e40c04733873e26f2395c8690fea2e9c43d444b82be112a394c28f13c91c9e28b8aea8c6f118c1d842238bca18dc111864a8e47057415f8b308e332d7c53747178a5a124238ac2e90f451c361698a8289f3123422d84f909851be60fb8aba8993124c264458b88ba0ec2282c62309de188216ec2dd0b1509ae22884ed08dd08f628283b2817b02f41064209817a09ac10441f5847a07d2357c45d0d5d0de61988360856f2d7415b42c388be0eca0ddc2690a021c3412482470df205e40ba82690a020a1c0fd81f90376136c21c8497092a1c520ddc2690a0207e414381cd03ee07ec0dd8379084a081414782890e0506ee28082c30376111424a8bfd19850de61bc83228e2b0b440118019064a0254472408f811e2474065896a8e1f1714602470d8a020a1237cc1ef04860a0a2d3c5d718a90dde2d383768603037c64f42f385e60c0457b46f58a7205fc16d8b808a3f147c5f746e5938605fc4f146e38dca1b8a378c47d17690cd619a848f06c5161e53483eb0b0e002c53a46ef877e312c2b346ed88fa11ec15846e98ede1dc4277875e839307340e481028dcb1b9439484e10e4d1b9627484e50e651b8e39b872b09de1cd225dc0e70b9912c625884bb156d1b6e16383fa8d3b0ca42528b4c83730e2c5f5408b811606e234ac33d018116fe0b789c08b1f05bc0ac8c1688eb11d439140f98e4603e4197806f091732d4290433986720b4217ec5b905fa3122226c15f182d0f1616c817f099e107a178c2f117410ad602683c50569112e0228bef0a3e29d21a7c329164612941c3834f0b6110d65578566876707ec2ae42c384d22c020d6c459045206b212ac251151909062308c2683eb02f456041bf88c207d40df42098482082210ec2e71975069e0ae871c834b0fac16d858e834729a4391416396ae15a205fc1d3038e059c635404182c6068c05f816b03a6071c0b380410f6d068e0b18cb30f6d058e0b180bf0d2a1f120b1c1c7034e10cc0e880bf02d606940d1828704aa102c0d3842f0882071c0e9812502c610f4219855d0e05069e3e480bf02de1f12020c44b087a069c0d18141028601041d841a9899e0e2c36d40bf8f8a1be40e981d1017e062421e81c70352087416187a6843b06a437c81d303a202fc0c4843d038e075410e815f008a086c3f382c38866157434e421d83521be40e981d1017e062421e81c70f221e3c0bf84330aba16fa0d4c6f9017e0fdc21a848b03a607440c4844b088e10f422681a503460ecc0928c6f00720e641d886f5193a313c0ba804305861dd43d0815f0dde1ba437186e507ae087410881a90de10b0e3bd815f05850ece05f87770e1a0ecc1ce87c30f32086a1d9c0bf07ee10f422583b30eee1e6c376470d87ee10f422583b30f561dd41f58aad0b721e9237cc0bf08811bd63cd87c48d3b1f143cd85bf8b7e1a7438a8741081a0f4439e469d87a60f5c38c840d0e8d16fe39f87170e9210341ee87448917071c0e98166843705fc16d8c128353142428186fc817f10bc3e481c703a6059c209844b087a07440d281a30862157414380bf03521ddc1d987030b7210945a486fb0dea1be4108848a8353071c0e8828703a6059c223843d034e06940d18039028201840ba84c303521e4c4ec815f04ee0ed20d4c1a5034609f43e384a70d3a1d4410d874e817f071c0e88287087a15740e98167088e069c0ea81a5034606a44e785bf007205040308175017e270426187b3019a09e434e45bf8efe071c0e98167089610f41d987b90e0616e465883bd0b7e1f32161cc13032a0b0c5e9855089171c34383870f09ce122a65cc3d70ce91dde0af877698df00e4637456187521582472c293051e0d84181426584ca2aec21584348d43101465c40dd867a0372132c265050d06ee13481ba8bcf0124623452b94d214aa1e6c0cf0d41023e06780d711c902260448cc5011e090c122806285030a04519436d938e05bc4c74281873a26a20f9c161050d02260f9808903ae0a02157c36d04c6143a09fc5e7004d02263858cc5011e0a140f98063027e022421882850a12059c1e6870281130a1423681f305221424218831d02ce007438182af011133464e880d913b933160f980b48e1707cc3854c1185960d7a04fc373013d288e6088a2313ad304625484a71465))) (q (q (ReplayFast.packedGroup 6 0x18f2140c1e507320a042af86228503079409681f305021abc1ea83e1048a195a140c12d03e613c409385fd048f0b2c28241e5825a049c0a981f3048e0a0414181e485030a3c144867709de19d2123c295051e091c640866909e619d2123c295052611dc141866909d6091c33c41e58cee13c4334412d82a60a3c096828903660a5414886450502192c21e85f914fa29fc0f28646887b06cc32282810c96054c14789e1008204b4093824b052a0a4c2488253087a12cc09487bc892304b40d982810c96190c2f48625025612422f4c1b302a607cc2338c250986192424685e589ce1932140c153051e27840d983f90c1607c6030824a825b092c012812d003207c463981b30c8a049c0a982cb051e278421e814904a60a043248505890e117c1ae443d84a2093432583f90c1507c60d9812d0c8a054c147843d0c9627841fc860b03e21924140813907be17e2140c645052a009400c8291028e29f414041f1887a04b409382cb004a00641ae845f03e2121c0a3443d825a06cc32181b30c8a009400c843d0c922a84648443d836607cc273864d048a0a061e88646825b049c0a98295051e18dc0a9828f05960a54544835c824f092c0d98153051e009400c81270502192c1dd825104a617940d982810c96054c1dd82530c160944312828f151e04b432242818366054c0f9828f087a0a243228281094a278221ec43d03e606cc1128648887b0a3c0a982950b1607cc0a9828f144606cc01280190c8a31cc0ab822307a618fa093c12703e6054c14789e1094a2772093c24b02a60a3c0128019024e10f41dd825104a614142f2ca91029114160a983bb04a607cc282861509e6183a282c28f092227840b789c289230a3c4c5443d824e06421dcc153052a0a3c0128019028a11ac0a041918a0a07ca093c24b024e064421e83b9049a30921dcc43d0922054c14183b88abf0a541488a7d0cb60f4c33e44918c66054c1418677051e181409589a903e60e343374283852a0a3c141443d82a60a54147858b004a0064545814707730a541488a7d04cb1cfc33e4191804a00640c8843d151605220c8c24b02a60a54147826503220a0e22e83b884cb309407381be8323049c33b8617025a18ca093c24b02a60eec22d8127032219a4128862b04a2094c012801908b606440a4828f025a29fc31a85f6825b0a3c096898a83230a543b9412788b6054c26080250776094c128848d03e60a3c00c84eb0be2186453f84910c0e06440938996849706cc0a981f30bca092c13285eb0bd213c427585ed0bde116c24684c084cb06cc2f2826503e5092e0d985e503e6092c2f5826589e617a2125c1b30bca08c40a981f3052a0a4c23b85e909d617bc123c041096613e2122c29505220a0a0d9c28502a60b3414a82910abe091c1258245036629f40fb82648367054c0d98b2f0c12188c34085f707f217fa340c28f0c6b04a44c546238c0a196c1f086768c130a3c4f041b3852a0a3c012801905120ec40d981408abf157c00c80628abf07cc124855f00460b2c11a80c50492090c0f9801906c2023c04a809b063607e413484e0811f0a3c047455f8bd217b40dd84e30bdd13862af86090ce21384337460989ce13b4342455f8d021a0c271866c884f0a5414884270abd04a63048127025218b22adc6af0d0a13ac33741d783ae141634084f30cdd12c637288ae850f09e413e89fe844b13b432141d789de13c43364153852a0a443948153044a103c205828703ae0f7c1ee83cb8cae29f42fd4287852a0a3c0128019052219ec33a8615078e29f42138603028a1884094818b132d0a0e21283c684470a5414882230c8d075e205804103e60a54148867308f60f1c1e584250962072c0eb8679050613a4322422582a61ca40f98295052208942ad83c707961094282828707be19dc2708678850f075c0e581f30d021a0c27282870c91141614882950e52054c112855b078e109c20683cb084a07cc14786230a0a1cd4371462383ae072c143455b8cf60f8c32b422582a61ca40f982250cf618d433e860109c207dc55d867e844b0a541488225078d104614a82910ce629f42ff4225852a0a4453e84250c061814270860682a70a541488225078e29f41e58153084a156c0e581d70de6104414385f90c8a0f8431f441195160064012814703e60a3c20887450cee188c0c78997025618ca3a2c1f30d5f13c42728670882318142728606844b2a2c23b80410e520a3c01280190c5e1044207840b1542116c25881450c26180411e8127044a191a208c72903e619f4208867f09c619aa208c7290cfa0b343a286470d5e06ec208474583e613c4335474188f2123455b41e58c920f4432241ad83ca06b239fc67707a6196a2aec55d197219522aec3d30ab9089611289a28e7b1cdc302860309da17f239bc3d907b6196239ac18b13851ca621787168c371ca430645058a0a186a399c28f052228241df8a008e570a3c1488a1d077e288238bc28f0522276c1df89e2876f0a5414780250032124422e83b68abb0f4432c443d804a006438b41c7838e10f42ae46358c6a19f2394c61507ae184a31ac67b09de191a2f8c62b09d618d228fc17113b108c61658360844729f42fc41f38e520a4411182310be2273c2178c950e6e07cc14885fb02be1caa118c223046205e439942318032018c39980e10446) (ReplayFast.packedGroup 6 0x193c1008113027d02460f484eb004a006400f80230d66044c2e0813f021e17cc104825f0c71023e329865d011219640f484eb00820b2c1498291011e024432786b30b82061c04987050c4e084431c8209070217cc2e5809f0ca1024e10782cb004a006400f8023027e0d7c113822b042a189c306863908ce103c2644091841e009400c801f00460804236813f044e189a047c295004a0064149801f00460c9423286f1089e124c31c8211042a189c049813e811313ac0f980250032007c01185030cb60224107822d045e08a410b860d027e189c31c8ac30bc204340fa85f2811313ac0f985030cb602242ec85b709120c24327811506361782044c25d02a60d9c1b585f303da194203fc07f011209a427e81f900821d04232845b0649022603f86530cba141c0f984e70282196203fc65b011e140432d808f00fe17ec04880890cad0246048865b011e142432e86530ca20dac32d8489011e137c32c81eb084e09ac30e85c104c23262048c65b0cba122404784df0ca6024432b85090cb207ac213826b0c3a170413085d509aa054c1b381ed0be5024632d808f0113142439b407f8cb61974244808f09be194c0ab81f70082142403f865908a2024404485c10baa072c0a9861d185e17ca044cc0503ca189c2f080a30111024632c8451011e137c328836b029a176c2e2859304d630140f281c30aba189c2f08bf518520244327414d8912023c26f81cb0476134430e85f30826053211dc26306e6143a0fdc201180a11bc22986288127024c0fd423188b61d02100c08d040108962838284840311940fdc28f05260d6c18141f184ce028438841ef88aa144435941cd839a300a0f6c293052202a418941e583da11ba0ebc55d0822195c1ee867a8397105c3b341c781d60a4c14880a918d20c4a075c0eb011e192a0dfc25b042e09fa0ddc02b0e9904e6199813883670b3c211419185260ce20c1c22d0e95054e27182ae8283116c11e408f8942023a09cc44518a1049e0658ae4811f05040f9808f09c21be4093842502a61cf433d412783e6023c270814104d22aec0e5818303de04e437c829505220f3c093815389da17f41ec866a827305040f9808f03761382093c1270c41034e1eb8600811f050404783b301a607ec03e845f157604e20a0c08f01d619340a080d3048a191432383d301d618fa0a0c0eb0c9208940f9413b881a04ec144408f83e6133404784e0824f185431880250032180c0a0818b1311023e069815301a607cc271866903e6138c04781270586197a093c1f309c6049c03e408f899a023c0f940eb81d6064406980eb02a7196c33b807d052e199422f84870c4504f61ed86728273197433c82970ccd03ae09c81f309e2156c09e81530cd2034e06980ea82a717f412283d50cd504f60f984f100fa14b4243866908be197c093c2970ca503ae29683b681a71034094407f852a0a441e5407d83e606cc03e807f011f156c326864b09c6190a03fc13d011e11dc07580c902a60a540128019052601fc02084b300c629fc0948bfa80ff023c22d807f01d603240a982cd051e0eec260858d01a623fa03fc13d011e03ac0648019004601fa03ec08f1516023c07580c90032008c03e807f985a026a03ec1b300fe01f4312864b011e03ac064815303e60a5414782930462288c12b86a708be19041a6812680ff023c22d81c70e8101f604780eb01920b2c03e831b06c606fc07580c9003204f4011808f00fa0c6c04d86330cca01fc11d407d80fa03ac0648231037f07cc0a9828f04fa080203ec0eb019204f400c8023012a178c319807d047504f6545808e825706fc2e68240811f07cc0f281d703ca03ac047812b03e5023e0f281f1027a023a0f8c13903cb06cc0f98649048e06cc32481e500821d04231864507be0f44111413d81d6032400c8023027a07c20f2c1f3036607945814247844a192a09ec153027a03ac01180c90596031400c8247049e018a123c28f129e0a3c06689d083e3026c17c80eb01920064011809b08ca06cc0a981f3098212340f285e50c85023e0f98295051e0a4c04784650606079423c848d00822a9a047c0eb0192054c1658019004607c41dd8063047e031404740d3851e2774069894e84770a3c47f41f181d60324608413d88ce124c11d84c282570324165828f0032008c0f2866d08f212340208ab708ca119c1af809b0cc618c41a5812780fe2472075c153051e07cc09380eb052a0ec4231828081d704ac0758025003207c40a4413983ae07ca096c295051e11aa095c1f3049604b409580eb051e0ee412682868257054c14781f3024e092c096825113c203ac09e8139032213bc33a83f90c2904a614a828f0b15049e093812d03e60a3c1434127824e092c0758153052a0a3c01280190b1631ca093c12b048e049a075c127049604a41298c2501d606fa129c129025a092c0a981f303ae09460f9825108ce2a5c0f241298252094c0f9828183ae04b2129c1f3025a04a409381e508f20a541478293008212cc14341e583ca19c4274866c83cb13cc2758682825304b40a981f30502116c094812b09f2121c2fe84eb0c0d04ae23b8127052a0a4c0e384b282530a0422d824b024e07941cc812d02a607cc147812b088e1eec2618253025104ae22d8477052a0a3c14984b3156e13e424985f10256268c108863b09d6)) (q (ReplayFast.packedGroup 6 0xc36557853884a3086c0ca800904a215420e5cbd503ea072c08243098d121b32140c9c10502273a115c33704550996488809f12c109462a3826481d70ba4075422b81c60d820d8ca6904a100f60ba803d01ce06c4091822b02850c0e1e4810485ef05fc4fd42d397860d7215bcb690736057c0218c770b5108a628b8058831f0cdc06f818e83db0e7c4a340fd96fa25d203cc07901f9077609b81ef07e22a9c5f140a3807608a42dc86ed014501e6071833700f20c4465b84c715962e8c45040fd86220cc40f68ca1181e04142eb8271056e03f40ee830c85a3058c4bf42cd805a00ac47a42cb805a00ac47c40a395ce0ebc05142c38dda08be1d48b45045d0abe54285b916360a760268afc835b0cf40d6410d96ee2afc5d540eb80de00cc19680cf01d6174c56e810d0a610a561cd8289052a0184351429585120e6c36842938e26018435a42918d7a05fc2da855715e10a3e1d0829f051e15e41638c5c851f0d5414f428381b20e24141428782b60e74631428381ee1c6461f4281894e12a450a40f9866603e213fc17f13d109e61ce8b2284d703c45ad402785660074013426995c629b20e9c2bf0e3504f616c832f019a08e4633402387d6008a027c1d503a6013c09e42678196152212fc28b04be30fa128c251083a0dc45d5426582b60e746634263815e049a0a5c0f7029509860798c6684bf14a40d2425d85b62de212dcc0109b2125c082425388b60862118c32b0461092616986ee814311f405042258492089210bc3a5042d094602e8586849b0104257424b89be288a0d2c05d0349091e21d84430989077e0e781df02cd08665458487028501ee3a9818d0e75009e03d802684271ba4588876d09ca1d6a0c1c2130e3e060c3a782190ea1084e13982130e3d09160578045172108f60ad89ce847703cc1e680610d9d08e629f853d0a6a29a42e74233871a03cc5ad40eb8ba6166c0754231871a128c1a941e384fa0e3408d41cd839a2a7c0f1422f971e0412116c02f16ea0a720f1c1e3029108ae544802084530bb4583422787b213da111c2a9043b144c57541f587de07d210bc3ed18f1085623f83e68423122c5dc420b86660d72104c17113a1081e0718337189a0d8420485b316a502360af808c840b007c0b888248403009448241fb87e22a9a0fcc16f02da275a0fbc0db169507d619d810483e71aec4e041ef86760fcc08241bf837e08745c341bf89561b6c0df41ed83c2076c07e838483d70ab4610841883d31ae42d541e78a6a2e720f2c14d139e09e44e041d783c2076c07e8c7c83970fb455341c7897230c20e1c4bf01da0de20dfc4ab15a106b606d818f80e60cfc0964187815e2ca20a9c5df02fe2f320a6c277074d017e02f8bd08033006419a41418032081a09fc019168504f600c8ac682770064247413780322f9a096c01916d904a600c8b64821f0064539410780320812082c01905a1009e00c802681f32eb45e1408b8382309404582f7064903ae174835081a709bc558818881a3127410540c181a203e205ec02d0e45029e082810f0216041c34540a386822b82050c46915dd027e0748bdf066e024600c8073006e2dbc060833f0206072405080a7168e04dc04a408787d61bd2042c08700060212047c24f0e4102360ad883081130acc64282b080fb057c0ae899c803f05cc2df4019803e01f42188717051e007c03e843300320a541488431078e027c0ab81d70512049409d861b151204b404484df0cfa19ec317866103ce08cc0f74019852a0a4400f807d08620f1c2198509012204a4047801907c204f200cc01f00fa1424048808f086604a414789e10862023405e80a307a61ccc00c85ff041e05c459e86108147007c03e8503059a0b2c2848091008211dc04680bd08c22adc24f80d3086604a414a829108620f1c14789e10c0219cc1fc8613046e2cf200cc01f00fa140c16682cb0a120244020847708c22adc24f843100321cac11c823700c5023600f807d0a1210cc0948091011e028c06982290119034e00f807d086604a42818295052210c41e38264817b007c03e85090122023c2198129052a0a4421883c70c5a0f4c31740a384460f4c322408d803e01f4218871708b2007c03e850901220a541488431078e023c2198129011a0a3c4f0866b044619cc256839d0359027e04f80a307c61cdc33d40a381a6180a04fc01f00fa137c14885fb0cb21cdc1ef86570caa109c1228b890c3a1974209842d04c20224096865b0c4e1d8c38785da812703b4615408d8cf20f4c33f4089852a0a3c31b407f84920a12012c0e1195d007e1488a95003d008e14f8a8118ad007e329807f0c7e0234044865909e607cc04984fb0cb618fc32c81e909e6009400c801f0046044c087813f0be609c413585c90ada06fc31c84990179024e31f86530112196427981f303d2009400c801f0046142c089810f022a04fc2f985e10e0a082431381fb0c7215ac2b740898c7e0244044865c81230104048408d808201fc047808d012313fc11880ea811b01fc047863f0ca6196427981f309f6024c04f80250032007c0118113021e04fc2f9808d01422aa42fd818f0121027e31f8653021e17cc0e3831c8127194c049863e81232a6430e408f8c7e194c32e84eb03e6022432c850b011e0244049c1150bc10246329865d004a006400f80230122) (ReplayFast.packedGroup 6 0xe6c0f780c5006e039c04d816701e62f0405e899882cf02f44a040bf817a266a03ac1ef018e03140d68037176612ec05f843103f207a4172807506220acc58d86ed056a10941e08383089e175c17f81b702ce2ffc22e8b6685cb00bc15f895501e6057c38d82d513cd07e65c681e98502271c0dac3bb050a273c0f28af8835b031c5d982e50512059406281ad109e206c436882f019e0e7c0ad86ad01ce01840fc86e0835b031c172828903de2ecc03a839b035a20d410281b516361bb4218804107820eec22782ff02f620f4396872f06921cc20dac835018e2ecc06282e5051206b40f4883c835b031c06281651766039c41a81ad1079026e03a831105662c6c376804100360f0422782ff036a026a0d6c39b101a033c36186ad071a056c2188832818b00dc03a80db00e60cf408781ad00c62f1c0628acb15be08dc17f8ae885cb2ecc0a084bb108220d441e83b103d320dc41d839b18f607a440640df885e037c17982e513e90bce1d7828e85d731042918517005e011415f8a770e3a2fcc4cf428f805e0afc38e815f139508960178ad31429088e15f822c83bf0a2c2ee40df885e037c420883503be0bcc41e41df818e12ec41e882103be10c442241df894a09f414340df818e0be4074836517be089421880df01fe088c41a883f01e6077c422422381fe2064407881f01ee077e1c5827d0da9061e052815f1846150207ec38906ed031e21780c701fa23fa09ec2bd0445031e09e80c701fa0c8c0c3802b008a02bc0ef828f140225a4514815f01e62cac5338050851f02bc15e8b5116fa10c428c895b12d625c42a180d70149077e4ed833d03bb0af40d1c42916a1061e1988acb03ba253c2b48b7d05ce317c15e8a1d022e2802063c0fd11fe03f44ef813d01fa031c21882450345031e09e80fd018e10c462085210a6a061c5ce829b12e1061e5ce895a818f00ac063810303f608ac1f8847b08ee077c31b82eb030d068e5018a31053628da07ec1a3120a0edc0d1813d005e0c8c15f80fd043b0afc1e4828f04390f265cc8a40851f1c545a88b7d051e144a10eca0f172e285207ec331159607741e480fd191a08721e4cb7d12c50ede0d183b712090ee60af8912876f068c09e83a90fbe1f8415f8b7d1732260c0fd8a4e8767293c50a829b14a9068e0d183b3027a0c8c1db8b8d12190ede15f8b8d14c60e6c2b88bc1055203cc19e88e086472a140258b1b07821bb418881ef008210942108383196e06442eb844f016a0c7c22f8322876704f414ac2bf0529068e0d18903027a0ebe5db8c4085cb2e344e441a1871a06820d1c13d03460b9466089ec85cb068c09e8245171a271a0d1c13d171a068a14dc0af01ee31045af8c8280d30aec16a802f008a2f8c11582e709420a6c2bc85710af61374534851d00d22fbc0c58c6c834704f417283af0f5a2444486834d03450ebe1d48a0d0fa20d345a08960875300bc1d3c2bf030d0b96020813d05ca1eb448881fb0347298c0d188e085cb0aec14acb9f16a1080e15d802f030d04f641c813d108107ee0818be307e607ea09ec13d1076080c0198295057210c441e82e510890a561d382b905290e9e09e883b074e080e10187fa874f00cc02482b9074d084603780cb01e608421d3c83f07362ad214acc8d159d0a3e667897c84d70e2c36b423d81ee318209ec839027a08f4417828902ca10c44278bf3073e21e4383838d071621b40838872847b1fe41cd813d047a10c4135829502de20f417480d701d62c4c1d9828f07d21294087881e852b0ebc425426b905620cc06b82e9075108f621881070dda0d34144839b01fe09ac0b2839b051208f4426881902de03cc0658294847b03dc36586d9071608f2135c82d106603dc1c586d8820f303c1988106827b04f441c8431076e201443c838d074e21cc1888b1b08421094087838304d6206a1dbc83507621fe41d9c3a7107d0ec6218831116361084212810f0706203407880e510890ebe3fd89cf01ae0ba45d28b1f0b3104f609e8b1b084204dc41e413d907a10c43768c1d069a20d441f8837108a203407b838b02790ea62e9859b17490e9e1bf8b188347068c2b84279971a2082068c49b01a204120eac1d10b5a01520e8c16f04f1063e25283fa82070cdc08240df81be063a063c1d503a2040c06342d185a221ba1c9c0f301ee261219fc0f706fe14f460542f3907e052c41b424382b61b2a11ac0f301cb033c655859703c5037e19b80e501be2b2c1c941f181b601cc1218235012a07c461940978136025c2c84203971a1fe20d0c27d094a3192096c96102c6244206fc33701be01cc0d08b71067e04b4081820303c20bca1c9c1ef05e70cdc1798cbc870b0fd4152437384fa01920d8c5a103610dc65198af1143d0dae2b3897486c7159c520436195ce2c1208cc11914bd0d7e0c8856080bf017c2908bd686ab05c4226417387420a7c0b9840083630b6c0d8428782de0a1a048c0db012107765ec81dc86a70e2c27a434d97b20e4a16ec28b05b90d2e09d84c086730614352419384ee05b40c94309805a01140ac8b3e8527083c07980cd0612169c149433587d605c4556432b805e0afc225431b82e22bc462c8a7a8533058c4ae421b87362af42b9821b191d09460bf85df16fe106a10dc2990942326a000c15b02de0944000821a84a3056c0bf816f04a1)))) (q (q (q (ReplayFast.packedGroup 6 0x1f44ab816704fa0e341b3807d065a033c079824f03c6019429f817d15aa14d411880bb0172067c03885650ac6164c2ec830709ae1da43aa824b0b85059e014812d008a01f45268a5d055e2c6c0f48a3f08760e3c05e8b3b137e0b9c0bb82190639042e087833d0366092c1be402987ee04b4022807d068600a455e819502ce25dc0878b6907d228b457f803b054a312408583910d762c720b3c12d00fa0d0c0b34195805214d4096804500fa0cb40798b25032a0abc5b489e2832b249c5b4803f145900a6096804500fa148401480f317ee06545b48a2d007e058c4834195825a011403e82af16d212c2014c521025a01f41a1802917ee06540b3c2af008201340b3419580fa09fa014c12d008a01f4078815f16d200a413f82af199225ba085c9670faa013451340298aa21454096804500fa06645788195021605ac02880290056018c483803f01ce2882127c38d01b20cb407982610a7e08e456a8480832705640c9424b8676125408241ed857207b4623423d80760b82026c33d062233240f4837d01f60132112c2251502298a11dc38d06e508d61c6827d0e7108be21a8538845b0af4047409d813a159a112c39b191d002e116800b05b60894116c32d07d60b6c02f81a5000e14ec2be422580222c820f5c3bf03d5088e4a08ad912b907b61a3857e809b110c02681ec844300fc480404d950a0134376831115560df413884db19162d8c5644211923e063c497420983ea1bc42274201865230220fccba7109d07b6542801316360c44376844103d2322c2ba848517fd07a65c982b283ab0e4459b41d1847a2d7c5ac41c7838e2d120dbc5230a2e2bb209bcb1b150a32fc09b41ad80fa278a0c7c33105ea2c341508c4308c61a84082418180fa27a20bdc07d1399059e5c6896e825b01f4421412980fa21da08ec4a90eb903f60ac802d0a2e115c61b805481cb1af413b8c5a81bf0b6407b80fd1881031e06b80af034101f603e807501be0d0c01f8431085e0104191803b189216e40f782ed05f6130406381d715be2cdc57381050aea0c9c62482e7023a04a4072886712ea15a449240e592a203cc07289ea8253243414c8848823b0b5408e811f12aa03cc06782110472078c49d411f9226213c0b18962823b01240b2811d023e03cc10880e51211047e406893f12b20af40ea411d939e0e3425287610ed60f6c38440df80ea01f4020803f06460a8c62482ed05f6031c06f8101924625cc0b1886481bf01d403e8c4905f60bb402080c703ae01f403a804118920bb417d80c7054600fc56f8105064e254c1088900818f0cf45658128818b0e6404d407d80ea10c401f807d018a0324151803b189216e456282e7073205ac06380d7019e036447388ed11c60d3c65788e8818f037c063890102c626040b1829b12bd037e40080cb102d031603e8075086200fc0628c4905ce037c080812d023210bc08e893302c6260a08ec1a1015e08d44734119930e058c49b4101900621d44268819071a09f407985331655037e03a84310201031603e8075086200fc15180c510d6031e4bd81631255031606380c51262058c4c040c790e2212c40b823d0ba214f203ec075007e162403e80c713da035c48140c780fa03245e38075086200fc06380d701b200ec62485b9158a0b9c176839902d6037c10089d70f5e08ba06fc0df1882148456a869d1211037e1a78808818f01f40648bc700ea1624218803f189216e417680c701be10bc1d9892c81bf1e2406f40c780ea0324562816b0b720e6407b8431007e20f462085210a4a2af42a180c703ca046449880d513b104661c5811d015e2fb448c40c78d7601d401f890100ea00fc1668c410a46145c02280af187a014203ec431018e046403a8c4905da16e42c48431007e059c0bd804500fa29643f187e5045d01f662482fb05da00fc1c6842f0fbe1f8450b893315be09f401580af020a047c1a0854106c201f4611417b8f161e34117887282cf01d42dc839918920b9c4fc83f700ea0e342528ba50b3a167c26e8545107e059c4ea828503ca0eec08f8acd015e05c4488416781c22b140b58b22823301d4080cc4905ce03dc59a8b850b2a167c022804906fe151443481e317e1031e03a858913da01d4218803f018d037e117886c818f20f44f980c5988214942a180f705b20e2c11e8119015e243a059c5170449026e23982c7031d023e16a8049169d01d6217807513c2023c03a809b016502fe37080610d59026e0638bb301363344104843107760a140f28acd04962792059c075011e026c0638bb3138206dc501409b83de031c062803701ce12ec04d89c31072253c4c589db02be03cc01680b185aa0af438d408f80ea278404789c30412277c41c89d1188209dc0af809f9796149a047c09f01fe031c01b80e700c605ac25d808f13ba277c1c4823b129d023e17c8bf902022acc5f0836505120ccc0c0808f049e12cc05880b300420e5c37983c106260c7204fc9e1018e027c4e189dd13be031c25d8839131631042908abd086207444f24075885e037c0638bb3035a031403a8165017e057c5c6816713ae09dc0bd80d108620a141dd86f70dba088437e416782be07bc062802f008a00dc073809b057e2fbc2898a69045a07b45bd89e6817f011405f899f073e057411140bf9766059c4e080bf036f12ac21881b482cf) (ReplayFast.packedGroup 6 0x94441d401580ca20fa009c0150026017c4e7838d00060b6c00b832d019e03cc0058239109e29b44894017929a00541a1805f00d6004c00d89cf071a000c16d807d021e0cf408580e106222fc4038838101e2019c292854300e6005c139811b01ae23f2039c34b0276328a00bc07d00be01ac08583430026006c0708071139e0e3400b821280e30dec13680c2802f01ac03e805f02160c445f883430026006c0708015139e0e3400182db063204ac053825904ae019c0b5826d0a421b1455e80d71926244a00ac34300be01ac009801b139e0e3403e803701ce018c00a894d02162f7403980dd03e20dec11f823704260c6404a40158296004e035805f139e0e3403e834303ea004c5de89c103ca0a14254875d165a131454d824708b61d5c5ff875b078e0f443ac4013802601ac02f89cf071a0d0c00a89c103ca0a1407784a9021e101c3ae4015802601ac0fa87c501c2075c00a85b900e20d7a00ac01301c223f402f89cf00060b6c00a8233195a0114423401592b62e6c407401380be00540bc8ac5002500564e7838d1382079414280d90d7d004e03e818500d62d2c0b281f500be1f1404b80150026005c0468695150a043c19e810b01f60fb42028acb06160f1c2278155162a120c3814097939e0e340318caf050a103c4e081e5023902360358013006e2a144e18bf100be273c0018223046623f2041c0af0105017e03289c9011a025c219805f007e02ec01f8003016e002c08f40bb906a000c1df8b8b045a244c07880ba80bf0124146800305b6281c42383eb05562e2c02f8997121605044ad4097811a1f14001807d068610cc063800b138a013404b408d811a02f421980df0297000c00589ca81bf000c16d807d068601740a580df1069052e3e28a0f009a258a06fc2bf07d608941cd8349068a0b7205ec00305b60174024843303da0a9c0018343109e0ae410e80bd077e023c489899f01e605044b1408d811a10cc4e540c7940e0abc507408d80ca272404685290a3a000c00587c500060b6c03e8343106a297c0788c7d01762534087833d009a2f741c0890d049601c461d8a008177253419e8381099a0fac124408d80060fac3e282db00fa0d0c2da857b0b7a16142cf806b011a02ec19e804d17e2031c0f58848818f000c03e856706861f14026810f07ee298c500803b037e07cc1c240bb901e159c531895d012f0abc4ad408d8016000a035c9c900cb000c16d807d06ce0ca41c480f7017601ac294808d034a187c03285f4811b025c04689ca812f023404b8433139d02ee001808d06520b6c02e8835048a037c62088fd082a14a401f81df1385025e04683290006133c06f8834811b01f40c2800305060b6c07b8bab0a4a168c100808d13b214a40bf838906520d9c369861f01fe072455281a501c21aec39c86b702221a4c64b8c45177a058443c89bd02b21baa046c3290712000c07b8bab0a520a0c0bf836700fa0614369861f01fe06942198ccb0d7605945f986ea80cb09bc5d7818880370a040da400382f604b40af800300ca006c096807d057a02340178b8d017a02c438e8a57137607dc1c9408d8006019401f812d00fa28e41c480f718821c74292802d0a8626bc60584bb1441000e032803f003604b403e815f000602344b7833d028204f401689ae811b04b400d815f000601f4017813d067a255a038c03b054a07546244065803604b4032804505aa32b403e8957003604b415e806500e201f44fb833d03450196038801b025a01f449a815f057a000c475810f067a0fa409e82a9059601942d586bb12722bfc48d400385aa01140798b21000602c2038c12d048a01f44834065805e0b2c1d6891e805302943938540803704b4022807d00520194038808d003624d406b80af0056061a00dc12d00520194038808d0036011403e824506ea074449c8927060a032406c891b0566004c657408d80fa296c122893c80e3006c032802900fa023452d8a4d00e20e2419f408d803602ec063801b00ca00a403e8285011a025c52b408d806e04b4022807d1882074429280d9019e150c4b380730119025e13e803700fa275406c84a9049e261406d80731696025c36040c7807e00a4096804500fa0b9c0638b3b1471031e173803f003604b4022807d071203dc62085250a86302c05d8b3b144102ee03e8bbd13f501c652e8bbd13b1006e032807d030201c405d837f00361654173869d13f902ee014807d13ed006e01b812d008a01f41ba837f060a14f4159801b13fa023607b81d11906032456d4071805204b403e807105ce312404682e9120d01c60c08065005204b403e8071048a0dfc49e85950d3901c649a80c714b50196014812d008a01f4032818100e22da40468089060a0dd44fb408d80fa247c1228a3880e304b4022807d007e01c4046814b01732da451c408d96d22882038c03f00fa12ec4fb83f70512059403e808d07121c1c4f1839d04f10196014812d00fa01945238a49071203dc1228c41124e14945de85431816289a032c12d00fa10cc52b8389048a0cfc49c8ccb007e12ec1758a3c805304b4022807d005201940c08433055e2c6c51e83bd02be00bc59d82bf17de0b9c28d8bff0a1a0852032c07d00ca042c18889e880cb00a403e8065062229345248977049e0cb406780f3144e078c5de853f0472249c29a82c480cb)) (q (ReplayFast.packedGroup 6 0x1f400e80258006271a00ec01d1882149c2aa804b002a002c001817f0612004c0c980af004a2ef448040258866276200ec04b002a002c001801d02b205fc1848539015e149c2aa8433033209f403281e4803b012c00e800b024a000c01a8c3d02ca280c012839f057e2a1458d829d0e0100d60018a12804b32a4505401d802a002c001803b003a009418480ab015e31241528469074600fc176892b0f620822012c015000601043e7823d14250076022800b024a000c61e8c410a46145c09880af0441005600189ef001604941518015009e278409a80ff003a009443980f702ca0a241cf8242804b0054027813513ea002c00e81590546278401a82d901ee074a00ec015009e04d415189e10016049442782eb142d005642089e705460092009cc3f02fe0052005c00b007200740bb8b4b196610bc0098c1d17be306c219828500ea017c038806b00ce01da038c0730f05019e0098067169501b609c819080bf05dc659801300ea3074217803917be306c1d68b4b00e201b4046806b00bd01de553820b00ed02363eb832b0fa501de5538bad05a501d621f84450872110c09f406d802630740bb8cb308660a1401c8bdf085e306c5a5807300d601b401c8177085e004c5a58c1d17be306c6598433050a01cc0358aa700ea03e41ae40759966004c01c8177085e2d2c60e8bdf183610cc142807300d62a9c25c807504822dcc19240759966004c01c8177085e2d2c60e8bdf183610cc142807300d62a9c1ac84b9089e01d403b830e80eb05dc21980750816094a03ac01302ee2d2c60e8bdf0072306c2178cb308660a14039806b154e0c94554840b028501ce23e81e1039e076c21b843f08ee06f405a820d06420d6c0c14071938201c43d687b503ae03043e8407180d6017c036c445087204fa035c21702460e940b483c3039a051202fcaa700be0b4c033c3590499017e1d58b0b08160d72009c003138e0eb4001806710b6017c0bf842f05c62194219806b10e2004c435406b83ea2d2c0bb8311150a07a40d983a5187209543b2406780be05fc1d680030a72149c2aa815f0656066413e8433146d01965de893080bf10bc025c00313e1007600e800300fa012c3e28a15109e283c5868079140e0a3c50b404b80be012c4eb405f80fa000c60e84bb0d7621b4529892d12fa09740b18523016628ca025c00313de012c4aa801d041e01f40718b55066e08ac5f18b5305ce01b40278867124a29240dd852b0a71013e376834c8097000c4f7807d05ee02dc03e818504ee012c63a82928097210408b8904803b0a9c001807d003a294c4368a15061a0d8a00ecb0d004a217c15c801c804b01f415e80251436281c1df802f011e29c45c580f301ee0ee45d98264804b0af40128ba714790096017815f08962bac058851301ee333452b401d83f204a200ac5250b46149c2dd82db099e0e2c07b87e905ad004e13e84cf17920e2c29385550b7616940cc82270789002e005800300261f044da807d17660cc40c7882f11ee26b403c89b30576068a009c00300fa004c4cd87bf136e20ac19589a9055e0092009c07d17660cc40c781c3020a081c00989a1106223e44d381171291004e4108013132e23cc4d181171285004e15f832b11e22df44a0400b801620bc00589b9000626d415182eb1359002e00582a30006263a005c003001601d44db899b13520cac415400b80ea264c005882d13560cac4ce400b80ea002c4c5801304560c0462684b5153a23c447d814d050a133c1c5875e80270054009832b1015005647880e905f22f7c2078364802730fc29285a30372004c19587f6802703a417c81d91329002e0058997104e30fc14d8521136214d425a8b9d0456250a005c03300160e9c4118779105230fc1a6852103ce202a005c0f704062ee441185210a4e14d42d28b9d101608ac25084b506a620ca001c0030026019400a85df0a4616040058567107d002e0098003002a177c29185810a4e16ec02482a7001605fc16d807d003a159c1df85e7055a107c18284cd02160e0c0eb80d30bae0094552823510c5009601d804f0479005600584330096000c009800b02fe019400a85390656057c2938555033209f40a68a3b177a00ec0128118802b0054025c01d009620ec001801302fe01f4188810b108a08ec406404b803a000c009800b02fe0b6c03e80450a720cac0af85270aaa066413e814d177a012c18882af02162484656897080971f743ed823d145d0076219800b8006004c0bf800b003a210429c85270aaa012c4eb82771829012e00188410a72148c2c085670006210429c85230b0201f41a1832b089a01040b5804b00be03840268ac51455017e1b582af12d9012e42080030656011416d807d195a278401f82af12490076005806513e9005e01b80db0122018a005c01300ca000c148800b002e011429c858f0a46145c00e89d50096251425d8c1911cd012e00180130522019400b801d13aa163c35d8990803b000c04383bd0b1e0a4458d801d0096274c35d898c809708bc001401d800614e429185810ace000c04383bd1636002c4a840178006004c005829100fa0d0c00a801710220944000881510160c445428b1b003a00e40ba85cd097607a4025838f029215d4385831e802f000c148807d0686005c3c0804d0037094442a4017800601f41a18ca7009a) (ReplayFast.packedGroup 6 0x2812009c02500160074024817b0026009419882a3003a2ecc48581dd108d00763e28025176601f41518079121a28044248017852a002a009c2b91572086c2bf400180fa000c00e89f10002005c022800b16d2005c00085390a4e1554005858f02fe0074009803f07ee000c4d484bb06e100760098001002e2f7c0b5844d003900d65c6800a803b004c01f8001002e01140058b690359005e009803f138603dc0008c350a4215cc531800a8003000400982d9001601f402e803f002e03a45ef82f902d6214442383eb05162e5200bc0010006212a000c013007e03dc001801710b6004c00e817f00160b641fb8bdf02d62f3c03a800102ae214c01e8826803b01f44304017802e04b4005828b00260b6402e83eb003a008e0748bdf05f205ac5ca401d8016000c12f832f102d005e0098367001601f40018301002e0c9c437825f10b5004e00580350026007425e802300aa0a8c032884710a6013c033c15310b1019601a82a3004601944e140558046004c01a801d097a015403e82a3141221840368a20804700d400e805500fa013c011806710a2080c5084067806a0074011804f138a019c0058035003a004c25e802313820fac039822b094208944114067806a00740058039183605ac5794023806a007402780130456128425e800b00d6008c034807102d6019c1024023806a004c00e8be305ce002c011822b094212f4038816b02e2306c01c89a480db09dc06a808a80d7002c02fc07d171a210a00ec01d006a0a8c005807d01ee017c0328813103a0434036880b183a2042032c0550056011405781b71881017e00e8035054601544ad83a9101d007601a82a300aa0b64005807d003a017c428884707d601aa02fc05500ca05fc02f4065825a007602a806f019611d2009c00b011a0fac03b828b006a015416c807d01ee0b24047817f002630fc00e825f0a4e043460e83270b76252c20e804f030a0192047c08f139e0e2c04684cf01ee00d41b3807d012208ac54e81a90d8e07245528c970ebe044434b4091939e002c03b82d900aa02341f5828b059203dc1b3807d01fe203c0d4820309b2300424b8bfd12b9023e046803501da0242046c077011a273c1c5807d006a01544288045015e080c2698a110196013c4b2408d80aa01f4421829b13f901de0468035054601dc0478c1d01230a141b3800b00fa079400e89cf1382133c253838b0ebe2a743ae401d81ee0b64005801d0026147a047c9b10026265a046c035054601dc005808d0b1e004c431408d806a0a8c4e1401d829a007203bc03500aa0a8c03e8a0910c20a6c51f404b80160e84145805d172a0b9c1fe8a81053d00d603b8055000600d450183a9109500d60258055187e148c28b8035008a3062045c0f7015e2bd4620407780fa000c03b89f0809701f4025407780ee03dc02a82d90116011401580af1882148c28b80510006057c4e3408b8006002c425885702e201d203bc055000600d4022802b015e31040b185230a2e01440458055005602bc0228c410a46145c03b805081171aec0af895e80ef000c61e407584ee0072036c00b04ee01b2039cbe304560b9c250817280e3002c1ff81b10b5501ae14582c880cb0d9c005807d07ee0dbc1b487430da602a4181831280bf01bc133405580ca015402f8b0d00e6242a02fc05500ca002c03e88f1122a0fac151890b05160e8402f405580d6019402a8c4104ee09f4290857300e209dc1518075183a0cac48b40758016163c195807480e3002c03e891b127a0a8c60e80ed096e247c63f88f880d701f4403806500262024151805504ee019400587ff0ffa01c412f405580aa0192033c0391835015603e8055183a2c34033806b120d019e033890a80d701ac039c00b075e1fea035c07300ab0a8c47788ff001601f4035891502de0152035c00b07420a2c1f5806b00bf1fec07b805e80d7002c0b7806a80cf0b64005807d123e245c0b8806680eb0a8c479407380723074035800b00fa05ac0b88c1b1236238c197825e80e30c9c049406d82e201ae00581970362153a033c0f700390196001890080bf01145e08b27121a013c4704055900e056404f8c40803b05fc60f40158662075c0e5806c8017005400e806b00aa1f1402f807d001610cc032802d00da019c5048a19057e069a033c015003a01f402a87c500d610cc036800b024a019c3768071020a01cc25f840f06b20e5414289c117be329410f4073802a007402a87c500fa01ac219806d00ce1bb4038810500ca002c092816500e6314c1b2843b05f201d40bc828503ca270406881c102ba0ed203acbc300c60e3c5f4407381da03a4030808b050a2704068818280e30b3c1f683ef080e2bea036c33103ae01b40e3810480cf019400a80550866273c00e806b00be01f4005825b00ce03fc606406b840e040a033ca0517ca2832032c83500ab01540968015008210cc0bf8055003a002c0ad8065019221143be801315ae20fa032c00b024a00540b2843300aa01f400e806501da038c14281e50dce034c40680f30d910196005812502ca01f419c4055803a00540058125008a056402a8a7502fe0c2429384330aaa05940cc811103ca045407686aa80ab017c03e8055057e278a02ac00b02b200b4022807d003a015438e851313ee1f2c03c8c8d13d1017e151801d803a00d6001883c803b))) (q (q (ReplayFast.packedGroup 6 0x4e01e8013003f00fc04e401380de0274009803b08260384020806b00da16e40448b070746028404282df03ea000c161806501e202c2009cc87005601aa008c06f002205e40b5801f007a027c0ac8277073e0afc009401f813a10342dc401182ee023a006c03d07ee00340928011005a009c00f402d873216e4000402782b200b40b78bc51671007e008800d02de006c0ac80e5005a007c092816507d60fdc0138c490b720b9c1cc8b390b5616bc2d885b50b42145c22b8a790aae0674002813303360024090827b04ea014408a80ad06ae0d440d782c10ab211c40e2402780020a2405f401f80220034092816502de006c1f583f701ae007c0008289162601cc0ac80be803f003400d80d7002205bc62485b905ce0e6459c85af0a2e14bc01e800b806205640578bbb00150046006812500360fdc20980d1002202bc0b2839d0556057402a801f00762c1c04482af062e019c1c4868c803f01c41448094802302dc008803f00e1004605b8037001a034400880e70122018a008c01f19110036037803d00220184006809c8023003403b808f0976006c00880730152010c02440118976173401c801b0686104c0138087016603c402f80d3009a0c4458d81e902a20f0c008838f18e607fc5ff40278976006c0138cc10171009e00d802700870e6c0754027897600e42098b3316d2025c021802680ef1aec047400d803601dc05e808f00361aec2e684bb019203cc5ab8b350b2a1664532800d0a5e2dac054800b017103ce032803d0826034c157806c81a70af407940bd8826034404986bb097602ac05b80f1171602f4033407780ee01ba05ec2af00a901de01e801b013e057c07b401b8006006c07480ed01c600f4151841300de02f40598077010e09dc5c58263009a04dc02f40bd807a006c076806f00c30cd404f401b807a0a8c00d83eb00c201c40498aad007205ac03140618546027400d82a3007a0184048c16b19110186031803901220afc07d401b803604941fb82a3051205941ce83eb00c201cc0688c5702de056c2da87070aae03e405f4061824a0fdc151828902ca0e740ae806100e2025615f870080c30a8c0b78c890139006e0928165073a0fdc209883d01a630f4155816f012a322400d8c490b72018401f8089163a02f418a8317071e02bc34883d70d1d03ee0478c7102b605bc1ce806100e616e41cc815b02de00f4030c16501fa1b7c03085530dfe1aa407cc113033503de0b880e481e70fac20983bf01e62ae438685830a1a03dc07c83990b7212c207cc3bf07d603cc3868ab90b0614342bf8abd07ca062c59c40f7877e2bcc1cd818b07c903ce023803c80231124603400d802200345b0408588d20bc203cc10700f102060d580d5006205b40ac80af000e021409784cb001214640284007815e152c2a684cb0a360204003813081e30e245ce80f504d1000600086b081c300043ce40df80021ea206ec00111ad036e00088ce81b3000446240d380022302068c0010fe1033e000879e818f000444840c380022232060c0010f2902f600088888177000444540b9800221f205bc001110502d600087968167000444c40b180022252055c001112d02a600087ec814f0004449409f800222b204ec001115d025e0008886812b000446940938002227a048c0011145023e000889c811b000443f408b8002226a043c0011109020e000888e80fb000445c40778002231a03ac00111a101ce00087f280e3000445e406f800222aa036c001116101ae000888080d3000446a40678002230a032c0011169017e00088cc80bb000446e4055800222fa026c0011191012e00088d8809300043f54045800222ea01ec0010fdd00d600088a8804b000445240238002237a00ec001116d006e00088ca802f00044534013833603f42a9400b8056020a001c8b30003004c005801b171a006c0058013000601f400b800110de21ac3c383eb003a219458d804d077a2e0c40b401d85c6004a00dc01700260004005807d0006006c437885b10d60abc12888648037005c009800100fa000c00d8a51146a0abc01f8a43125e00ac09e833d05a1006e00b80130016000c226836d0026002c04383bd02fe005c0008003013a006c5188b1b1451006e009800b010e0ef41aa817f013a006c35d8017000600fc0808017000201f400182af13d9006e00b80010006275458d8a24802f005c00580250026008c04383bd16360a8c00e801b02fe00d404e8a1c806b002c01280130046163c151801b183a262a011c2a3003620e200ec01d0036009400b8013001601f4151878500f2019a00ec013004a0d54005401b804a007400b800b002600941f582db0036008c0b7858f16ee012c2d580e301da29a409a85df10a9006e0058013171a307400b800b00fa004c012878100f2006a011c0231041009600b83311766004c03e8003004a0a8c10887d910c201e4015813d14590096005805f0025008e01a8012802f000403e89f7002e004c000800b05b60fac151802313aa03b460e882d10ba05bc02540238546005c000885d003b004c0bf831b0015005e00980010016005c4ea83550026002c000804500fa0a8c05c4017800201f44fb8c1d00260004005858f1321004e0058013000200940bd82a3140a0a2c1f582db00ba005c0118910802f0004009884d0002004c01282a3002e) (ReplayFast.packedGroup 5 0x1ab438381130df5002e01e8007000a12ec144800102ca057c36586ad02121c1a003c0070006002c0208009086210bc0078011016a030c06380b7094a09f414381ef05fa0232008c00b001e002400881ef0862273c21780d9019e035c01e80af005601040098055008e0af4029851505fa2b5455e802d0135004e00583230011004606b803d015e00ac01e800b001210bc2188011004602942a0851715d60c8c06e4011801e0024218804503420294173853f05422b5455e80c4801f00f40358cc10139002e005809d001e004400980bb00d22e5c01e401380d601b415c8ba8801f00242178011001210c401e800f057e0bbc15f802f016e0adc061400f8022002c02f808700e2036c03a8329070e09f406b80af094a2a4a005c0650022002401e8041001e10c40028c4905ce004c01180c301b2035c0578a61014a022c29f85410146016c28b800b0069004e2188007000a31242dc84690696004c0b28b1d07820ac418b80170126057400a401782be00561c487090d1a129405780c68027312417380a300d62984058400f801e025c21880d7015e012c0028c4901ba0b9c0d080548023001c001400f800e000c004806f086200f403580450056035c0578028800f0a8c04e8007001e0014061400f807a003c05d80c1016a0034041843103f6031c07f80150171001e002809d001e0d0c01e80af0022013c009807d0036001c06c808b173a08a429b40138862004c07f80670156273c00ac2bf01ea09aa008c03d0082003c0088013019e036403381fb14c6171c0554013815e010402c85150a6a15cc531805d01be2e740fd808a802300f403e80330686006c06e8c8701b1003e007818f0139003e01e800f000a00740178a630af61474575806e801f010403c806c801301f4002800d0039001e002800d00b90016217807d0826004c01e8185002a009c0028009000e02340078cc10049003e04684bf01da0de4626801701fe029c0658bbe801300140138011007a004c037806b006202bc25f80ed06f2019400480b101fe2f6c0658127031a1a6a004cc4d0061001e01e806f02b20014013801508260614009806b015e00c407680070196313405840078d0e07f43524005804e005401e801300de027c017806b011e02bc06a815902da06ac0038081000a04bc14b8009001e015a013c011007a004c013806e802b004401e801300de0054013cbdf177a104c0c2802700060afc2198285008a1c941c6807a80732a7c5844015807a004c00a8c1d0061005601e806f00d600e40588cb31696104c077809f04ee098c00a80648073004c01e8b4b01c600c615f800305de01aa013c4330299)) (q (ReplayFast.packedGroup 2 0x1c180803f000a03a45d980ff0002017404580f5000a0364045803d0016057c4eb80cd04ee1a7c01c8698800301bc003800d00fa0c045d980ff05f203a400c8bb1007e002c218800701d22f841b2803717be001403f8b0f0986119c04c80210002051c5438a9f1546053c580842a800300f4000816502be) (ReplayFast.packedGroup 1 0x9000a10bc0018045003a001c01b8001094a0e6c01e8a630af215dc26e8a79080605ac03180c90135001600f8006800710c400440018006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17283 : (runProg 6 (evenMask 217) (s17283,get4 s17283 0) p17283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h70 h72 h80 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u104 (R u101 (R u70 Z1935 70) 101) 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s17283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6758 u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1469 u21 21),(R Z7643 u88 88),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2778 u38 38),Z4296⟩,⟨⟨Z480,(R (R (R Z7040 u21 21) u71 71) u85 85),Z480,Z480⟩,(R (R Z1653 u80 80) u88 88),(R Z3075 u44 44),Z4724⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R Z7221 u21 21) u85 85),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,Z2162,(R u120 Z3299 120),(R Z5376 u100 100)⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z7387,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,(R (R Z2432 u103 103) u112 112),Z3645,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1509,Z7695,Z1509,Z1509⟩,(R u120 Z2833 120),Z4412⟩,⟨⟨(R u91 Z544 91),(R Z7084 u71 71),(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R Z1759 u100 100) u102 102),Z3158,(R Z5066 u112 112)⟩,⟨⟨(R u1 Z833 1),Z7256,(R u1 Z833 1),(R u1 Z833 1)⟩,(R (R u108 Z2272 108) u112 112),Z3384,Z5443⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7510 u88 88),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2560,Z3750,(R Z6126 u71 71)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1536,Z7784,Z1536,Z1536⟩,(R u121 Z2938 121),Z4520⟩,⟨⟨(R Z666 u69 69),(R (R Z7112 u71 71) u88 88),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 Z1879 37),Z3205,Z5146⟩,⟨⟨Z930,(R Z7308 u88 88),Z930,Z930⟩,(R u101 Z2322 101),Z3471,(R Z5548 u100 100)⟩,⟨⟨Z1358,(R (R (R Z7567 u21 21) u85 85) u88 88),Z1358,Z1358⟩,Z2632,Z3858,Z6390⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),(R Z6846 u68 68),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,(R u27 Z1571 27),(R u121 Z2976 121),Z4604⟩,⟨⟨(R u70 Z705 70),(R Z7176 u88 88),(R u70 Z705 70),(R u70 Z705 70)⟩,(R u121 Z2096 121),Z3265,Z5321⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z7338 u88 88),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,(R (R Z2379 u102 102) u112 112),Z3589,(R (R Z5772 u100 100) u112 112)⟩,⟨⟨(R u91 Z1392 91),(R (R Z7594 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2663 52),(R Z4084 u100 100),Z6680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6763 u68 68),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1496,(R Z7650 u88 88),Z1496,Z1496⟩,Z2788,Z4320⟩,⟨⟨Z488,(R Z7047 u71 71),Z488,Z488⟩,(R (R Z1658 u80 80) u88 88),(R u57 Z3106 57),Z4910⟩,⟨⟨(R u16 Z781 16),(R (R Z7226 u21 21) u85 85),(R u16 Z781 16),(R u16 Z781 16)⟩,(R Z2193 u44 44),(R u120 Z3308 120),(R Z5401 u112 112)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R (R Z7489 u21 21) u85 85) u88 88),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,(R u16 Z2439 16),Z3663,(R Z6008 u68 68)⟩⟩,⟨⟨⟨Z35,(R Z6797 u68 68),Z35,Z35⟩,⟨Z1513,Z7735,Z1513,Z1513⟩,(R u120 Z2841 120),Z4436⟩,⟨⟨(R u91 Z557 91),(R Z7092 u71 71),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1787,Z3174,(R Z5078 u100 100)⟩,⟨⟨Z896,Z7264,Z896,Z896⟩,(R u37 Z2278 37),Z3390,Z5462⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7525,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2584,Z3799,(R Z6160 u71 71)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6820 u68 68) u88 88),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1541,Z7794,Z1541,Z1541⟩,(R u121 Z2942 121),Z4544⟩,⟨⟨Z671,(R Z7128 u71 71),Z671,Z671⟩,(R (R u37 Z1888 37) u38 38),Z3209,Z5197⟩,⟨⟨Z934,Z7318,Z934,Z934⟩,Z2341,Z3491,Z5578⟩,⟨⟨(R u91 Z1379 91),(R (R (R Z7573 u21 21) u85 85) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2642 u116 116),Z3864,(R (R Z6438 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z6855 u68 68),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1586 91),(R u121 Z2980 121),(R Z4652 u112 112)⟩,⟨⟨(R u70 Z715 70),Z7185,(R u70 Z715 70),(R u70 Z715 70)⟩,Z2135,Z3271,(R Z5330 u100 100)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z7353,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,Z2385,Z3613,(R Z5822 u112 112)⟩,⟨⟨(R u27 Z1401 27),(R (R Z7603 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2700,(R Z4164 u112 112),Z6704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6768 u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1501,(R Z7658 u88 88),Z1501,Z1501⟩,(R Z2804 u102 102),Z4348⟩,⟨⟨Z501,(R Z7052 u71 71),Z501,Z501⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z3137 121),Z4949⟩,⟨⟨(R u16 Z789 16),(R Z7233 u88 88),(R u16 Z789 16),(R u16 Z789 16)⟩,(R u108 Z2201 108),Z3341,Z5409⟩,⟨⟨Z1212,(R (R Z7496 u21 21) u85 85),Z1212,Z1212⟩,(R u121 Z2519 121),Z3716,(R Z6022 u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6804 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1517,Z7754,Z1517,Z1517⟩,(R u120 (R u104 Z2893 104) 120),Z4460⟩,⟨⟨(R u108 Z595 108),(R (R (R Z7098 u21 21) u71 71) u85 85),(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R Z1812 u100 100) u103 103),Z3193,Z5090⟩,⟨⟨Z905,Z7282,Z905,Z905⟩,(R u101 Z2304 101),Z3417,Z5497⟩,⟨⟨Z1350,Z7530,Z1350,Z1350⟩,(R Z2588 u116 116),Z3814,Z6210⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6827 u68 68) u88 88),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1545,Z7835,Z1545,Z1545⟩,(R u57 Z2947 57),(R Z4560 u100 100)⟩,⟨⟨Z677,(R Z7136 u71 71),Z677,Z677⟩,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z3232,Z5216⟩,⟨⟨(R u91 Z977 91),(R (R Z7323 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2351 u38 38),Z3546,Z5661⟩,⟨⟨(R u91 Z1383 91),(R (R Z7578 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u52 Z2649 52),Z3875,(R Z6476 u88 88)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z6873 u68 68),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1598 91),(R u57 (R u27 Z3012 27) 57),(R Z4672 u112 112)⟩,⟨⟨Z724,(R Z7203 u88 88),Z724,Z724⟩,Z2148,Z3280,Z5337⟩,⟨⟨Z1110,Z7361,Z1110,Z1110⟩,Z2398,Z3632,(R Z5852 u112 112)⟩,⟨⟨(R u91 Z1422 91),(R (R Z7621 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2738 101),Z4212,(R (R (R Z6736 u68 68) u71 71) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6774 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1505,(R Z7680 u88 88),Z1505,Z1505⟩,(R Z2827 u56 56),Z4368⟩,⟨⟨Z508,(R Z7058 u71 71),Z508,Z508⟩,(R Z1733 u38 38),(R u121 Z3144 121),Z5057⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z7242,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R u108 Z2259 108),Z3355,Z5428⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z7503 u88 88),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2541,Z3745,(R Z6114 u71 71)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1532,Z7761,Z1532,Z1532⟩,(R u121 Z2931 121),(R Z4476 u100 100)⟩,⟨⟨Z640,(R (R (R Z7105 u21 21) u71 71) u85 85),Z640,Z640⟩,(R u52 Z1821 52),Z3201,Z5115⟩,⟨⟨Z920,Z7290,Z920,Z920⟩,(R u101 Z2313 101),Z3446,(R Z5535 u112 112)⟩,⟨⟨Z1354,Z7558,Z1354,Z1354⟩,Z2592,Z3823,(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6839 u68 68),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1552,Z7847,Z1552,Z1552⟩,(R u57 Z2953 57),(R Z4580 u100 100)⟩,⟨⟨(R u16 Z687 16),(R Z7144 u71 71),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u37 Z1973 37),Z3258,(R Z5292 u112 112)⟩,⟨⟨Z1001,(R (R Z7331 u21 21) u85 85),Z1001,Z1001⟩,Z2365,Z3563,(R Z5733 u112 112)⟩,⟨⟨(R u91 Z1388 91),(R (R Z7587 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2656 52),Z3882,Z6562⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z6882 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u16 Z1622 16),(R u121 (R u91 Z3038 91) 121),Z4692⟩,⟨⟨Z739,Z7213,Z739,Z739⟩,(R u108 Z2156 108),Z3291,Z5357⟩,⟨⟨(R u70 Z1141 70),Z7369,(R u70 Z1141 70),(R u70 Z1141 70)⟩,Z2420,Z3639,(R Z5976 u68 68)⟩,⟨⟨(R u91 Z1426 91),(R (R Z7626 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2771,Z4272,(R (R (R Z6751 u21 21) u68 68) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6759 u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1483,(R Z7646 u88 88),Z1483,Z1483⟩,(R (R Z2779 u38 38) u56 56),Z4304⟩,⟨⟨Z481,(R (R Z7041 u71 71) u88 88),Z481,Z481⟩,(R Z1654 u88 88),(R u108 Z3094 108),Z4728⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R Z7222 u21 21) u85 85),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,Z2168,(R u120 Z3301 120),(R Z5377 u100 100)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z7389,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R (R Z2433 u103 103) u112 112),Z3649,(R Z5988 u68 68)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6794 u68 68) u88 88),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1510,Z7696,Z1510,Z1510⟩,(R u120 Z2834 120),Z4416⟩,⟨⟨(R u91 Z548 91),(R Z7085 u71 71),(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1760 u100 100) u102 102),Z3161,Z5067⟩,⟨⟨(R u65 Z866 65),Z7259,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R u108 (R Z2274 u100 100) 108) u112 112),Z3385,Z5452⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7512,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2573,Z3754,(R Z6128 u71 71)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6816 u21 21) u68 68) u85 85),Z88,Z88⟩,⟨Z1537,Z7785,Z1537,Z1537⟩,(R u121 Z2939 121),(R Z4528 u112 112)⟩,⟨⟨(R Z668 u69 69),(R (R Z7113 u71 71) u88 88),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 Z1880 37),Z3206,(R Z5172 u112 112)⟩,⟨⟨Z931,Z7310,Z931,Z931⟩,Z2329,Z3472,(R Z5559 u112 112)⟩,⟨⟨(R u27 Z1365 27),(R (R (R Z7568 u21 21) u85 85) u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2636,Z3859,Z6394⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),(R Z6847 u68 68),(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,(R u27 Z1572 27),(R u121 Z2977 121),Z4612⟩,⟨⟨(R u70 Z706 70),Z7177,(R u70 Z706 70),(R u70 Z706 70)⟩,(R u121 Z2106 121),Z3267,Z5327⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z7340 u88 88),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z2380 u102 102),Z3591,(R Z5774 u100 100)⟩,⟨⟨(R u91 Z1393 91),(R (R Z7595 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2667 52),Z4116,Z6686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6765 u68 68),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1498 u85 85),(R Z7654 u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u120 Z2790 120),Z4328⟩,⟨⟨Z497,(R Z7048 u71 71),Z497,Z497⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),(R Z4914 u112 112)⟩,⟨⟨(R u16 Z783 16),(R Z7228 u88 88),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u108 Z2197 108),(R Z3313 u112 112),Z5403⟩,⟨⟨Z1202,(R (R Z7491 u21 21) u85 85),Z1202,Z1202⟩,(R u16 Z2445 16),Z3665,(R Z6010 u68 68)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6800 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1514,Z7738,Z1514,Z1514⟩,(R Z2858 u103 103),(R Z4444 u112 112)⟩,⟨⟨Z565,(R (R (R (R Z7095 u21 21) u71 71) u85 85) u88 88),Z565,Z565⟩,Z1788,Z3178,(R Z5081 u112 112)⟩,⟨⟨Z898,Z7278,Z898,Z898⟩,(R u37 Z2284 37),Z3412,Z5463⟩,⟨⟨Z1324,Z7526,Z1324,Z1324⟩,Z2585,Z3810,(R Z6162 u71 71)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6823 u68 68) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1542,Z7795,Z1542,Z1542⟩,(R u121 Z2943 121),Z4548⟩,⟨⟨(R u16 Z672 16),(R Z7131 u71 71),(R u16 Z672 16),(R u16 Z672 16)⟩,(R u101 Z1898 101),Z3210,Z5202⟩,⟨⟨Z935,Z7319,Z935,Z935⟩,Z2342,Z3493,Z5587⟩,⟨⟨(R u91 Z1380 91),(R (R (R Z7575 u21 21) u85 85) u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2644 u116 116),Z3866,(R (R Z6442 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z6869 u68 68),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1591 91),(R u121 Z2981 121),(R Z4656 u112 112)⟩,⟨⟨Z716,Z7186,Z716,Z716⟩,(R u108 Z2144 108),Z3274,(R Z5333 u112 112)⟩,⟨⟨Z1095,Z7356,Z1095,Z1095⟩,Z2388,Z3616,(R Z5845 u112 112)⟩,⟨⟨(R u27 Z1403 27),(R (R Z7604 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 Z2703 37),Z4180,(R (R Z6731 u68 68) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6769 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1502,(R Z7673 u88 88),Z1502,Z1502⟩,Z2806,Z4352⟩,⟨⟨Z504,(R Z7054 u71 71),Z504,Z504⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z3138 121),(R Z4972 u112 112)⟩,⟨⟨(R u16 Z793 16),(R Z7235 u88 88),(R u16 Z793 16),(R u16 Z793 16)⟩,Z2222,Z3351,Z5420⟩,⟨⟨(R Z1222 u8 8),(R (R Z7499 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u121 Z2525 121),Z3719,(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6805 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1518,Z7756,Z1518,Z1518⟩,(R u120 (R u104 Z2899 104) 120),Z4464⟩,⟨⟨(R u108 Z607 108),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u108 Z607 108),(R u108 Z607 108)⟩,(R (R Z1813 u100 100) u103 103),Z3194,Z5091⟩,⟨⟨Z906,Z7284,Z906,Z906⟩,(R u101 Z2307 101),Z3441,Z5506⟩,⟨⟨Z1351,Z7536,Z1351,Z1351⟩,(R Z2589 u116 116),Z3816,(R Z6246 u88 88)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6829 u68 68),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1546,Z7840,Z1546,Z1546⟩,(R u57 Z2949 57),(R (R Z4564 u100 100) u112 112)⟩,⟨⟨Z678,(R Z7139 u71 71),Z678,Z678⟩,(R u37 Z1970 37),Z3233,(R Z5228 u112 112)⟩,⟨⟨(R u91 Z980 91),(R (R Z7326 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2353 u38 38),Z3547,(R (R Z5710 u100 100) u112 112)⟩,⟨⟨(R u91 Z1384 91),(R (R Z7579 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2650 52),Z3879,Z6496⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z6875 u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1606,(R u57 (R u27 Z3014 27) 57),Z4676⟩,⟨⟨(R u16 Z726 16),Z7205,(R u16 Z726 16),(R u16 Z726 16)⟩,Z2150,Z3283,Z5341⟩,⟨⟨Z1113,Z7364,Z1113,Z1113⟩,Z2401,Z3633,Z5854⟩,⟨⟨(R u91 Z1423 91),(R (R Z7622 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2740 101),(R Z4216 u100 100),(R (R Z6738 u68 68) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6776 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1506,(R Z7685 u88 88),Z1506,Z1506⟩,(R Z2829 u56 56),Z4380⟩,⟨⟨Z510,(R Z7065 u71 71),Z510,Z510⟩,(R Z1734 u38 38),(R u121 Z3149 121),Z5058⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z7246,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u108 Z2265 108),Z3357,Z5431⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z7506 u88 88),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u52 Z2553 52),Z3746,(R (R (R Z6118 u21 21) u71 71) u85 85)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1533,Z7762,Z1533,Z1533⟩,(R u121 Z2932 121),(R Z4488 u112 112)⟩,⟨⟨Z642,(R (R (R Z7106 u21 21) u71 71) u85 85),Z642,Z642⟩,Z1822,Z3202,Z5116⟩,⟨⟨Z922,Z7291,Z922,Z922⟩,(R u101 Z2316 101),Z3449,(R (R Z5544 u100 100) u112 112)⟩,⟨⟨Z1355,Z7559,Z1355,Z1355⟩,(R Z2593 u116 116),Z3824,Z6362⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6842 u68 68),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1554 27),Z7848,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2973 121),(R Z4584 u100 100)⟩,⟨⟨(R u70 Z702 70),(R Z7162 u71 71),(R u70 Z702 70),(R u70 Z702 70)⟩,(R u37 Z1974 37),Z3259,(R Z5297 u112 112)⟩,⟨⟨(R u52 Z1002 52),(R Z7333 u88 88),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z2374,Z3564,(R Z5735 u112 112)⟩,⟨⟨(R u91 Z1389 91),(R (R Z7588 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2657 52),Z3883,Z6598⟩⟩,⟨⟨⟨Z455,(R Z6883 u68 68),Z455,Z455⟩,(R u16 Z1623 16),(R u121 (R u91 Z3040 91) 121),Z4700⟩,⟨⟨Z766,Z7214,Z766,Z766⟩,(R u108 Z2157 108),(R u120 Z3292 120),Z5367⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z7383,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,Z2427,Z3641,(R (R (R Z5978 u21 21) u68 68) u85 85)⟩,⟨⟨(R u91 Z1427 91),(R (R Z7630 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2774 u38 38) u56 56),(R Z4276 u100 100),(R (R Z6752 u68 68) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6761 u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1494 u85 85),(R Z7647 u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u120 Z2780 120),Z4308⟩,⟨⟨Z482,(R Z7043 u71 71),Z482,Z482⟩,(R (R Z1656 u80 80) u88 88),(R u108 Z3097 108),Z4732⟩,⟨⟨(R u16 Z778 16),(R (R Z7224 u21 21) u85 85),(R u16 Z778 16),(R u16 Z778 16)⟩,Z2170,Z3303,(R Z5379 u100 100)⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z7390,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,(R Z2434 u103 103),Z3651,(R Z5990 u68 68)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6795 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1511,Z7699,Z1511,Z1511⟩,(R u120 Z2837 120),Z4428⟩,⟨⟨(R u91 Z554 91),(R Z7089 u71 71),(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1761 u100 100) u102 102),Z3172,Z5074⟩,⟨⟨Z883,Z7262,Z883,Z883⟩,(R (R u108 (R Z2275 u100 100) 108) u112 112),Z3386,(R Z5454 u100 100)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7513,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2574,Z3756,(R Z6130 u71 71)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6817 u21 21) u68 68) u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1538,Z7786,Z1538,Z1538⟩,(R u121 Z2940 121),Z4532⟩,⟨⟨(R Z669 u69 69),(R (R Z7115 u71 71) u88 88),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 Z1881 37),Z3207,(R Z5176 u112 112)⟩,⟨⟨Z932,Z7315,Z932,Z932⟩,Z2332,Z3475,Z5572⟩,⟨⟨(R u27 Z1377 27),(R (R (R Z7569 u21 21) u85 85) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2639,Z3860,(R (R (R Z6402 u21 21) u85 85) u88 88)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z6850 u68 68),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u91 Z1584 91),(R u121 Z2978 121),Z4616⟩,⟨⟨Z707,Z7178,Z707,Z707⟩,Z2112,Z3268,Z5328⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),(R Z7341 u88 88),(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,(R (R Z2381 u102 102) u112 112),Z3593,(R Z5776 u100 100)⟩,⟨⟨(R u27 Z1395 27),(R (R Z7596 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R u52 Z2670 52) u56 56),Z4148,Z6688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z6766 u21 21) u68 68) u85 85),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1499 u85 85),(R Z7655 u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u120 Z2792 120),(R Z4332 u100 100)⟩,⟨⟨Z498,(R Z7050 u71 71),Z498,Z498⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),(R Z4945 u112 112)⟩,⟨⟨(R u16 Z784 16),(R Z7229 u88 88),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u108 Z2198 108),Z3326,Z5405⟩,⟨⟨Z1203,(R (R Z7492 u21 21) u85 85),Z1203,Z1203⟩,(R u16 Z2451 16),Z3666,(R Z6012 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6801 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1515,Z7739,Z1515,Z1515⟩,(R u120 Z2887 120),Z4448⟩,⟨⟨(R u16 Z570 16),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u16 Z570 16),(R u16 Z570 16)⟩,Z1791,Z3181,Z5082⟩,⟨⟨Z901,Z7280,Z901,Z901⟩,(R u37 Z2285 37),Z3413,Z5475⟩,⟨⟨Z1329,Z7528,Z1329,Z1329⟩,Z2586,Z3811,(R Z6188 u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6824 u68 68) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1543,Z7796,Z1543,Z1543⟩,(R u121 Z2944 121),Z4552⟩,⟨⟨(R u16 Z674 16),(R Z7132 u71 71),(R u16 Z674 16),(R u16 Z674 16)⟩,(R u101 Z1899 101),Z3211,Z5208⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7320 u21 21) u85 85) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2348,Z3495,Z5596⟩,⟨⟨(R u91 Z1381 91),(R (R (R Z7576 u21 21) u85 85) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2645 u116 116),Z3868,(R Z6454 u88 88)⟩⟩,⟨⟨⟨Z406,(R Z6871 u68 68),Z406,Z406⟩,(R u91 Z1592 91),(R u121 Z2982 121),(R Z4664 u112 112)⟩,⟨⟨(R u70 Z717 70),Z7187,(R u70 Z717 70),(R u70 Z717 70)⟩,(R u108 Z2145 108),Z3276,Z5334⟩,⟨⟨Z1106,Z7359,Z1106,Z1106⟩,Z2392,Z3619,(R Z5850 u112 112)⟩,⟨⟨(R u27 Z1404 27),(R (R Z7618 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2732 101),Z4184,(R (R Z6732 u68 68) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6770 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1503,(R Z7675 u88 88),Z1503,Z1503⟩,Z2821,Z4360⟩,⟨⟨Z506,(R (R (R Z7055 u21 21) u71 71) u85 85),Z506,Z506⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z3142 121),(R Z5005 u112 112)⟩,⟨⟨(R u16 Z796 16),(R Z7236 u88 88),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u108 Z2252 108),Z3352,(R Z5421 u100 100)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z7500 u21 21) u85 85),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u121 Z2529 121),Z3742,(R Z6102 u71 71)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z6806 u21 21) u68 68) u85 85) u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1528,Z7757,Z1528,Z1528⟩,(R u120 (R (R Z2907 u88 88) u116 116) 120),Z4468⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z7102 u21 21) u71 71) u85 85),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,(R (R Z1814 u100 100) u103 103),Z3198,Z5104⟩,⟨⟨Z909,Z7285,Z909,Z909⟩,(R u101 Z2310 101),Z3443,Z5507⟩,⟨⟨Z1352,Z7554,Z1352,Z1352⟩,(R Z2590 u116 116),Z3817,(R Z6248 u88 88)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6830 u68 68),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1548,Z7841,Z1548,Z1548⟩,(R u57 Z2950 57),(R Z4568 u100 100)⟩,⟨⟨(R u16 Z683 16),(R Z7140 u71 71),(R u16 Z683 16),(R u16 Z683 16)⟩,(R u37 Z1971 37),Z3234,(R Z5261 u112 112)⟩,⟨⟨Z985,(R (R Z7329 u21 21) u85 85),Z985,Z985⟩,(R Z2354 u38 38),Z3550,(R Z5725 u112 112)⟩,⟨⟨(R u91 Z1385 91),(R (R Z7583 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2651 52),Z3880,Z6526⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z6877 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u16 Z1614 16),(R u57 (R u27 Z3015 27) 57),Z4684⟩,⟨⟨(R u16 Z728 16),Z7209,(R u16 Z728 16),(R u16 Z728 16)⟩,(R u108 Z2154 108),(R Z3288 u56 56),Z5346⟩,⟨⟨(R u70 Z1138 70),Z7367,(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2404,Z3635,(R (R Z5958 u68 68) u71 71)⟩,⟨⟨(R u91 Z1424 91),(R (R Z7624 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2748 u85 85),(R Z4227 u112 112),(R (R Z6747 u68 68) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6777 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1507,Z7688,Z1507,Z1507⟩,(R Z2830 u56 56),(R Z4384 u100 100)⟩,⟨⟨Z511,(R (R (R Z7082 u21 21) u71 71) u85 85),Z511,Z511⟩,(R Z1735 u38 38),(R u121 Z3150 121),Z5059⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z7251,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,(R (R u108 (R Z2270 u100 100) 108) u112 112),Z3359,Z5432⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7507 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u52 Z2554 52),Z3747,(R (R (R Z6120 u21 21) u71 71) u85 85)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1534,Z7766,Z1534,Z1534⟩,(R u121 Z2934 121),Z4512⟩,⟨⟨Z647,(R (R Z7108 u71 71) u88 88),Z647,Z647⟩,(R u52 Z1828 52),Z3203,Z5127⟩,⟨⟨Z924,Z7292,Z924,Z924⟩,(R u101 Z2317 101),Z3469,(R Z5545 u100 100)⟩,⟨⟨Z1356,Z7565,Z1356,Z1356⟩,Z2594,Z3825,Z6364⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6843 u68 68),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1560 27),Z7852,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2974 121),(R Z4588 u100 100)⟩,⟨⟨Z703,(R Z7164 u71 71),Z703,Z703⟩,(R u57 Z2067 57),Z3260,Z5316⟩,⟨⟨(R u52 Z1005 52),(R Z7334 u88 88),(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R (R Z2376 u102 102) u112 112),Z3570,(R Z5736 u112 112)⟩,⟨⟨(R u91 Z1390 91),(R (R Z7591 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2661 52),Z3886,Z6600⟩⟩,⟨⟨⟨Z471,(R Z7037 u71 71),Z471,Z471⟩,(R u16 Z1626 16),(R u121 (R u91 Z3041 91) 121),Z4704⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R (R (R Z7215 u21 21) u85 85) u88 88),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,(R u108 Z2158 108),Z3294,Z5371⟩,⟨⟨Z1156,Z7385,Z1156,Z1156⟩,(R (R Z2429 u103 103) u112 112),Z3642,(R (R (R Z5980 u21 21) u68 68) u85 85)⟩,⟨⟨(R u91 Z1428 91),(R (R Z7632 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2776 u38 38) u56 56),(R Z4288 u112 112),(R Z6753 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6762 u68 68),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1495 u85 85),(R Z7649 u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u120 Z2781 120),Z4312⟩,⟨⟨Z485,(R Z7044 u71 71),Z485,Z485⟩,(R (R Z1657 u80 80) u88 88),(R Z3100 u116 116),Z4907⟩,⟨⟨(R u16 Z780 16),(R (R Z7225 u21 21) u85 85),(R u16 Z780 16),(R u16 Z780 16)⟩,(R Z2191 u44 44),(R u120 Z3305 120),(R Z5397 u112 112)⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z7391,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,Z2438,Z3661,(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z6796 u68 68),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1512,Z7703,Z1512,Z1512⟩,(R u120 Z2839 120),(R Z4432 u100 100)⟩,⟨⟨(R u91 Z555 91),(R Z7090 u71 71),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1765,Z3173,Z5077⟩,⟨⟨Z894,Z7263,Z894,Z894⟩,Z2276,Z3388,Z5461⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7520,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2577,Z3757,(R Z6158 u71 71)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6819 u68 68) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1540,Z7789,Z1540,Z1540⟩,(R u121 Z2941 121),Z4536⟩,⟨⟨(R Z670 u69 69),(R Z7118 u71 71),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 Z1885 37),Z3208,(R Z5177 u112 112)⟩,⟨⟨Z933,Z7317,Z933,Z933⟩,Z2335,Z3489,Z5574⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z7572 u21 21) u85 85) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2641 u116 116),Z3861,(R (R Z6406 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z6853 u68 68),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1585 91),(R u121 Z2979 121),Z4620⟩,⟨⟨(R u70 Z714 70),Z7183,(R u70 Z714 70),(R u70 Z714 70)⟩,Z2117,Z3270,Z5329⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z7351,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,Z2382,Z3596,(R Z5780 u100 100)⟩,⟨⟨(R u27 Z1398 27),(R (R Z7602 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R u52 Z2672 52) u56 56),(R Z4152 u100 100),Z6702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6767 u68 68) u88 88),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1500,(R Z7657 u88 88),Z1500,Z1500⟩,(R u120 Z2794 120),(R Z4344 u112 112)⟩,⟨⟨Z499,(R Z7051 u71 71),Z499,Z499⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z3136 121),Z4947⟩,⟨⟨(R u16 Z787 16),(R Z7232 u88 88),(R u16 Z787 16),(R u16 Z787 16)⟩,(R u108 Z2200 108),Z3339,Z5407⟩,⟨⟨Z1206,(R (R Z7495 u21 21) u85 85),Z1206,Z1206⟩,(R u121 Z2516 121),Z3670,(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6803 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1516,Z7740,Z1516,Z1516⟩,(R u120 (R u104 Z2888 104) 120),Z4452⟩,⟨⟨(R u16 Z576 16),(R (R (R Z7097 u21 21) u71 71) u85 85),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1811,Z3192,Z5089⟩,⟨⟨Z904,Z7281,Z904,Z904⟩,(R u37 Z2291 37),Z3415,(R Z5488 u112 112)⟩,⟨⟨Z1330,Z7529,Z1330,Z1330⟩,Z2587,Z3813,Z6192⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z6826 u68 68) u88 88),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1544,Z7834,Z1544,Z1544⟩,(R u121 Z2945 121),(R Z4556 u100 100)⟩,⟨⟨(R u16 Z675 16),(R Z7134 u71 71),(R u16 Z675 16),(R u16 Z675 16)⟩,(R u101 Z1901 101),Z3219,(R Z5215 u112 112)⟩,⟨⟨(R u91 Z971 91),(R (R Z7322 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2350 u38 38),Z3545,Z5606⟩,⟨⟨(R u91 Z1382 91),(R (R (R Z7577 u21 21) u85 85) u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2646,Z3874,(R Z6472 u88 88)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z6872 u68 68),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1596 91),(R u57 (R u27 Z3003 27) 57),(R Z4668 u112 112)⟩,⟨⟨(R Z720 u80 80),(R (R Z7202 u21 21) u85 85),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u108 Z2147 108),Z3277,Z5335⟩,⟨⟨Z1108,Z7360,Z1108,Z1108⟩,Z2394,Z3620,(R Z5851 u112 112)⟩,⟨⟨(R u91 Z1421 91),(R (R Z7620 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2734 101),Z4188,(R (R (R (R Z6735 u21 21) u68 68) u71 71) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6773 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1504,(R Z7679 u88 88),Z1504,Z1504⟩,Z2824,Z4364⟩,⟨⟨Z507,(R (R Z7056 u71 71) u88 88),Z507,Z507⟩,Z1726,(R u121 Z3143 121),(R Z5041 u112 112)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z7238,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R u108 Z2253 108),Z3353,Z5426⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z7502 u88 88),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2537,Z3743,(R Z6104 u71 71)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1531,Z7758,Z1531,Z1531⟩,(R u121 Z2930 121),Z4472⟩,⟨⟨Z618,(R (R (R Z7104 u21 21) u71 71) u85 85),Z618,Z618⟩,(R Z1815 u100 100),Z3200,(R Z5108 u112 112)⟩,⟨⟨Z914,Z7286,Z914,Z914⟩,(R u101 Z2311 101),Z3445,Z5508⟩,⟨⟨Z1353,Z7555,Z1353,Z1353⟩,(R Z2591 u116 116),Z3818,(R (R Z6350 u21 21) u85 85)⟩⟩,⟨⟨⟨Z165,(R Z6833 u68 68),Z165,Z165⟩,⟨Z1549,Z7846,Z1549,Z1549⟩,(R u57 Z2952 57),(R Z4572 u100 100)⟩,⟨⟨(R u16 Z684 16),(R Z7142 u71 71),(R u16 Z684 16),(R u16 Z684 16)⟩,(R u37 Z1972 37),Z3237,(R (R Z5270 u100 100) u112 112)⟩,⟨⟨Z989,(R (R Z7330 u21 21) u85 85),Z989,Z989⟩,(R Z2355 u38 38),Z3551,(R Z5732 u112 112)⟩,⟨⟨(R u91 Z1387 91),(R (R Z7585 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2655 52),Z3881,Z6528⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z6881 u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u16 Z1620 16),(R u121 (R u91 Z3029 91) 121),Z4688⟩,⟨⟨(R u16 Z733 16),Z7212,(R u16 Z733 16),(R u16 Z733 16)⟩,(R u108 Z2155 108),(R Z3289 u56 56),Z5352⟩,⟨⟨(R u70 Z1140 70),Z7368,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2406,Z3637,(R Z5974 u68 68)⟩,⟨⟨(R u91 Z1425 91),(R (R Z7625 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2753,Z4256,(R Z6750 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6778 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1508,Z7691,Z1508,Z1508⟩,(R Z2831 u56 56),(R Z4395 u112 112)⟩,⟨⟨(R u27 Z531 27),(R (R Z7083 u71 71) u88 88),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1737 u38 38),Z3155,Z5062⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z7255,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,(R (R u108 (R Z2271 u100 100) 108) u112 112),Z3382,Z5441⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7509 u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u52 Z2557 52),Z3749,(R (R Z6124 u71 71) u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1535,Z7768,Z1535,Z1535⟩,(R u121 Z2935 121),(R Z4516 u100 100)⟩,⟨⟨(R Z665 u69 69),(R (R Z7109 u71 71) u88 88),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u52 Z1834 52),Z3204,(R Z5141 u112 112)⟩,⟨⟨Z927,(R (R Z7307 u21 21) u85 85),Z927,Z927⟩,(R u101 Z2320 101),Z3470,(R Z5546 u100 100)⟩,⟨⟨Z1357,Z7566,Z1357,Z1357⟩,(R u52 Z2600 52),Z3854,Z6380⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6845 u68 68),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1566 27),(R u121 Z2975 121),(R Z4596 u112 112)⟩,⟨⟨Z704,(R Z7171 u71 71),Z704,Z704⟩,(R u121 Z2093 121),Z3264,(R Z5317 u100 100)⟩,⟨⟨(R u52 Z1008 52),(R Z7337 u88 88),(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R (R Z2377 u102 102) u112 112),Z3572,(R Z5737 u112 112)⟩,⟨⟨(R u91 Z1391 91),(R (R Z7592 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2662 52),Z3891,Z6678⟩⟩,⟨⟨⟨Z478,(R Z7039 u71 71),Z478,Z478⟩,Z1628,Z3052,Z4708⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z7217 u21 21) u85 85),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,(R u108 Z2159 108),(R u120 Z3295 120),(R (R Z5375 u100 100) u112 112)⟩,⟨⟨Z1158,Z7386,Z1158,Z1158⟩,(R (R Z2430 u103 103) u112 112),Z3644,(R (R Z5982 u68 68) u88 88)⟩,⟨⟨(R u91 Z1429 91),(R Z7633 u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2777 u38 38) u56 56),Z4292,(R Z6754 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17283 ok17283)
