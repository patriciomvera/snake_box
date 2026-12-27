import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s17437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8781343808202534502408) (lf 57349) (lf 57349)) (node (lf 11216124826914795126824) (lf 7674611236765148987428) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7583965233) (lf 7084360458003596869660)) (node (node (lf 83418980732527781374738436) (lf 7674539165976971395084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96718788228421268288241696) (lf 8781587024572645507120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 3260681) (lf 6862999537914772619308)) (node (node (lf 103914654638235) (lf 6493974571253223391252) (lf 103914654638235) (lf 103914654638235)) (lf 103972048137830297584173128) (lf 3342687) (lf 125352379465828)) (node (node (lf 8412526040113556504708) (lf 8781541976481743814682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1153045214564843680) (lf 131953878499386) (lf 114360618450986))) (node (node (node (lf 2483101701) (lf 6494019600652427411464) (lf 2483101701) (lf 2483101701)) (node (lf 12148048020) (lf 8191246171619522560036) (lf 12148048020) (lf 12148048020)) (lf 13872528070710125068344) (lf 6641602578033813061672)) (node (node (lf 48929945346057) (lf 7674584201973245181964) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 9445669823322025230406) (lf 1630279) (lf 1630279)) (lf 3244315) (lf 954857687056285740)) (node (node (lf 121508719730829) (lf 8117333085738890510356) (lf 121508719730829) (lf 121508719730829)) (lf 139103322218653) (lf 3539325) (lf 96766150443016)) (node (node (lf 1342104577880981547) (lf 6936714450018637217824) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7584129065) (lf 15033417824) (lf 114362497499206))) (node (node (node (lf 1122439) (lf 891787498916200456) (lf 1122439) (lf 1122439)) (node (lf 33539064504365) (lf 7674638261661448142890) (lf 33539064504365) (lf 33539064504365)) (lf 70927023841393) (lf 900812290222784552)) (node (node (lf 120407194837147) (lf 8191147079233580695564) (lf 120407194837147) (lf 120407194837147)) (node (lf 5973286921) (lf 999920069864292440) (lf 5973286921) (lf 5973286921)) (lf 3244331) (lf 8855337980866691924032)) (node (node (lf 10625756950164884652056) (lf 8781587009179482718228) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14967062686) (lf 123155772080156) (lf 114358605185036)) (node (node (lf 33538124898341) (lf 7305703374689027883040) (lf 33538124898341) (lf 33538124898341)) (lf 16175161517) (lf 8855193843688383250456) (lf 5682227753418909384712))) (node (node (node (lf 1206988891270258692) (lf 8781650052977196253192) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 139100906021021) (lf 8781587021274110623786) (lf 139100906021021) (lf 139100906021021)) (lf 70926084087873) (lf 1008898682353614888)) (node (node (lf 51129237069845) (lf 9445669791436188024844) (lf 51129237069845) (lf 51129237069845)) (lf 16107839688) (lf 3293511) (lf 109959216676936)) (node (node (lf 11409850531) (lf 8117306067439661121562) (lf 11409850531) (lf 11409850531)) (lf 70925010280529) (lf 11275321384) (lf 90170691190816)) (node (node (lf 11879686285) (lf 936836689329520672) (lf 11879686285) (lf 11879686285)) (lf 1648386740367253606) (lf 9298239960631389061144) (lf 6936642379230459625480)))) (node (node (node (node (lf 286727) (lf 8781370829800298774536) (lf 286727) (lf 286727)) (node (lf 97318524526761) (lf 7305703376888051138596) (lf 97318524526761) (lf 97318524526761)) (lf 141303419363537) (lf 8855274910680699322396)) (node (node (lf 117108257235091) (lf 9445426597056309575692) (lf 117108257235091) (lf 117108257235091)) (node (lf 141300197630113) (lf 8781641067768174051376) (lf 141300197630113) (lf 141300197630113)) (lf 3195149) (lf 810742497772208172)) (node (node (lf 103914386186381) (lf 8781370836397368541204) (lf 103914386186381) (lf 103914386186381)) (lf 14832853147) (lf 3309929) (lf 138546787582054)) (node (node (lf 3288670245) (lf 8191291202118238208026) (lf 3288670245) (lf 3288670245)) (lf 7449927751) (lf 123158187999296) (lf 114361021104176))) (node (node (node (lf 9463472261) (lf 8117333079141820743688) (lf 9463472261) (lf 9463472261)) (node (lf 33539064422427) (lf 8191291207615796346916) (lf 33539064422427) (lf 33539064422427)) (lf 14020102025499227422780) (lf 8412490009113151242280)) (node (node (lf 48930482233353) (lf 8781388846397831544844) (lf 48930482233353) (lf 48930482233353)) (node (lf 13423403142) (lf 1153030364848652358) (lf 13423403142) (lf 13423403142)) (lf 3178785) (lf 8855274923874838855732)) (node (node (lf 8117414157133615939724) (lf 8191147083631627206676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1135028616763703452) (lf 92369177608216) (lf 9127526408)) (node (node (lf 102815948431523) (lf 8117306070738196004896) (lf 102815948431523) (lf 102815948431523)) (lf 8121098313) (lf 1032294) (lf 13959364688))) (node (node (node (lf 9740061028098481635332) (lf 936823495189987336) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 68723570860077) (lf 7305757423382114566186) (lf 68723570860077) (lf 68723570860077)) (lf 70927023808609) (lf 900812292504485928)) (node (node (lf 120409073901723) (lf 8117414146134136815628) (lf 120409073901723) (lf 120409073901723)) (node (lf 14027399305) (lf 9445732885811436437596) (lf 14027399305) (lf 14027399305)) (lf 3178801) (lf 1008911877701107776)) (node (node (lf 123705863954589) (lf 1153002877057957908) (lf 123705863954589) (lf 123705863954589)) (lf 70925010329693) (lf 10469965852) (lf 130851279847436)) (node (node (lf 26941055082509) (lf 8191147090228696973344) (lf 26941055082509) (lf 26941055082509)) (lf 16980517093) (lf 774702704563159064) (lf 6936606350433440595976))) (node (node (node (lf 94568470126724) (lf 5903624713299868942348) (lf 94568470126724) (lf 94568470126724)) (node (lf 139101174472877) (lf 8191345254109859774506) (lf 139101174472877) (lf 139101174472877)) (lf 141304157569216) (lf 1026913080863129640)) (node (node (lf 18143888187405) (lf 1152998479011446796) (lf 18143888187405) (lf 18143888187405)) (lf 14832803989) (lf 3244369) (lf 123152148201558)) (node (node (lf 88255274414894044227608610) (lf 7305703371390492999706) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 123710025212113) (lf 131952938975276) (lf 108862389141536)) (node (node (lf 12684992653) (lf 990879885126467616) (lf 12684992653) (lf 12684992653)) (lf 16108085482) (lf 7379454319987958022172) (lf 8117233999950018412552)))) (node (node (node (node (lf 1204357) (lf 6936714436824497684488) (lf 1204357) (lf 1204357)) (node (lf 864788446912544936) (lf 8191147092427720228900) (lf 864788446912544936) (lf 864788446912544936)) (lf 16174948529) (lf 1080949679992913948)) (node (node (lf 117110136348821) (lf 7305631306099873546252) (lf 117110136348821) (lf 117110136348821)) (node (lf 140750441808032) (lf 990895278289256508) (lf 140750441808032) (lf 140750441808032)) (lf 3178773) (lf 8264979109117012951084)) (node (node (lf 103914654638229) (lf 6936714443421567451156) (lf 103914654638229) (lf 103914654638229)) (lf 68725987057693) (lf 3285391) (lf 1135039055949430896)) (node (node (lf 96768365985928) (lf 8191345245313766752282) (lf 96768365985928) (lf 96768365985928)) (lf 6913040425) (lf 12885934144) (lf 130853695766576))) (node (node (node (lf 10000375941) (lf 7674638242969750470664) (lf 10000375941) (lf 10000375941)) (node (lf 12617998490) (lf 999889283538681892) (lf 12617998490) (lf 12617998490)) (lf 141304224522429) (lf 7379508369780556333096)) (node (node (lf 10268868744) (lf 765688908372852748) (lf 10268868744) (lf 10268868744)) (node (lf 5436416071) (lf 1071971067906162768) (lf 5436416071) (lf 5436416071)) (lf 3326241) (lf 1026919677798563892)) (node (node (lf 52229017165851) (lf 8781496937186935144468) (lf 52229017165851) (lf 52229017165851)) (lf 1576329145255452758) (lf 109961363914776) (lf 140746616209416)) (node (node (lf 1053937981860438178) (lf 6936741471616401489952) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13282196226605658701896) (lf 16912449656) (lf 140751448047696))) (node (node (node (lf 9740205152083657170950) (lf 9445669789237164769288) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 35738221912093) (lf 891806190613872682) (lf 35738221912093) (lf 35738221912093)) (lf 70927023611969) (lf 8265096200508301541416)) (node (node (lf 981886983952621714) (lf 8117459182130410602508) (lf 981886983952621714) (lf 981886983952621714)) (lf 761937) (lf 3309873) (lf 1080969472141819968)) (node (node (lf 106113677893785) (lf 6936696432321592819738) (lf 106113677893785) (lf 106113677893785)) (lf 70925010329681) (lf 109962437656616) (lf 9932832788)) (node (node (lf 11879686315) (lf 8191201133424225517600) (lf 11879686315) (lf 11879686315)) (lf 138554573144292) (lf 954846692342661144) (lf 8117197971152999383048))) (node (node (node (lf 11678236806) (lf 7674512144379207122956) (lf 11678236806) (lf 11678236806)) (node (lf 9298023808194401632412) (lf 7674737344151785357360) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 3195139) (lf 1080956277062680616)) (node (node (lf 51129505521677) (lf 8781650055176219508748) (lf 51129505521677) (lf 51129505521677)) (lf 66526426882133) (lf 3227993) (lf 8053899350)) (node (node (lf 125905424130211) (lf 8191147086930162090010) (lf 125905424130211) (lf 125905424130211)) (lf 123710025113761) (lf 102266661453876) (lf 122056528871456)) (node (node (lf 11879702699) (lf 8191345248612301635616) (lf 11879702699) (lf 11879702699)) (lf 8657969263) (lf 8855193845887406506012) (lf 6051225685288554807304)))) (node (node (node (node (lf 1335443) (lf 8117306057544056471560) (lf 1335443) (lf 1335443)) (node (lf 103915996881045) (lf 8781496945983028166692) (lf 103915996881045) (lf 103915996881045)) (lf 8121131093) (lf 1080949680932519964)) (node (node (lf 7822230218758660702340) (lf 8781370831999322030092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15302557896) (lf 936857580050448454) (lf 15302557896) (lf 15302557896)) (lf 3293461) (lf 8855301941074556616748)) (node (node (lf 121508719763613) (lf 8191093040436098662420) (lf 121508719763613) (lf 121508719763613)) (lf 123709890977949) (lf 3506553) (lf 84671522357256)) (node (node (lf 11812544648) (lf 9445732849527552720922) (lf 11812544648) (lf 11812544648)) (lf 8121016393) (lf 983126) (lf 12617187388))) (node (node (node (lf 1220741) (lf 8781442887394336833544) (lf 1220741) (lf 1220741)) (node (lf 35738222026805) (lf 8781641061171104284708) (lf 35738222026805) (lf 35738222026805)) (lf 69827243663455) (lf 864783494277496872)) (node (node (lf 1270046982769180699) (lf 7305703363693911605260) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4899528713) (lf 9445723872015111913552) (lf 4899528713) (lf 4899528713)) (lf 3260709) (lf 1008905279423381556)) (node (node (lf 122056529404058) (lf 8191246162823429537812) (lf 122056529404058) (lf 122056529404058)) (lf 15034212570) (lf 138548666662936) (lf 93467883945996)) (node (node (lf 1417261) (lf 8117333092335960277024) (lf 1417261) (lf 1417261)) (lf 1958123) (lf 8855139800492854706200) (lf 122060555403356))) (node (node (node (lf 756688309476966532) (lf 1152996279988191240) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106115557187741) (lf 9445624771932588654634) (lf 106115557187741) (lf 106115557187741)) (lf 70926889394241) (lf 1008898681950879784)) (node (node (lf 33537319477275) (lf 936825694213242892) (lf 33537319477275) (lf 33537319477275)) (lf 1513271053890756680) (lf 3162439) (lf 109959619199048)) (node (node (lf 1008911880453062808) (lf 6493992588950267789338) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 70925010313305) (lf 11275124776) (lf 108861986488346)) (node (node (lf 11611234445) (lf 8117459193125526880288) (lf 11611234445) (lf 11611234445)) (lf 138554573095084) (lf 83571340132376) (lf 5682263782215928414216))) (node (node (node (lf 10335977619) (lf 6272586616372495335436) (lf 10335977619) (lf 10335977619)) (node (lf 35738221944865) (lf 8781541988576371720240) (lf 35738221944865) (lf 35738221944865)) (lf 3514795) (lf 1080956278002286632)) (node (node (lf 51131384569877) (lf 7674539170375017906196) (lf 51131384569877) (lf 51131384569877)) (lf 66526426882073) (lf 3211615) (lf 123153356210272)) (node (node (lf 6641602578041397330052) (lf 8781496940485470027802) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141302345375905) (lf 138550545711156) (lf 114360215797796)) (node (node (lf 1450033) (lf 9445732852826087604256) (lf 1450033) (lf 1450033)) (lf 70926084202545) (lf 7084324429206577840156) (lf 7674539163777948139528))))) (node (node (node (node (node (lf 155653) (lf 9445426594857286320136) (lf 155653) (lf 155653)) (node (lf 11216124835161333678124) (lf 765702102512386084) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 17248952559) (lf 8264952078723155656732)) (node (node (lf 83418980840616371656237074) (lf 693631314334793740) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106115557105825) (lf 990888681219489840) (lf 106115557105825) (lf 106115557105825)) (lf 3293449) (lf 7084360466799689891884)) (node (node (lf 121506840682651) (lf 6936696429023057936404) (lf 121506840682651) (lf 121506840682651)) (lf 103972048137830297584074776) (lf 3178857) (lf 1080989262948466788)) (node (node (lf 8412526040113757855876) (lf 9445624763136495632410) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1153045214430625952) (lf 138550948364346) (lf 120957688315946))) (node (node (node (lf 1409392645) (lf 6936741458422261956616) (lf 1409392645) (lf 1409392645)) (node (lf 103366241058964) (lf 8781541981979301953572) (lf 103366241058964) (lf 103366241058964)) (lf 8523849851) (lf 7084324435803647606824)) (node (node (lf 18143619751945) (lf 738667310608580620) (lf 18143619751945) (lf 18143619751945)) (node (lf 1468229559387750471) (lf 990900775847395398) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 3277083) (lf 94566053756972)) (node (node (lf 6936696433977169445004) (lf 7674638249566820237332) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139103053717661) (lf 3359103) (lf 103363220307976)) (node (node (lf 1342104577746755618) (lf 7305649331493499338784) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 8121000009) (lf 131956697071716) (lf 120959567364166))) (node (node (node (lf 13355786375) (lf 8117459179931387346952) (lf 13355786375) (lf 13355786375)) (node (lf 33539064504349) (lf 792726998811541546) (lf 33539064504349) (lf 33539064504349)) (lf 70927023841377) (lf 8412616109902717845544)) (node (node (lf 120409073885339) (lf 8781442889593360089100) (lf 120409073885339) (lf 120409073885339)) (node (lf 14027399367) (lf 1153042459476590680) (lf 14027399367) (lf 14027399367)) (lf 3260715) (lf 8855392024062220468288)) (node (node (lf 10625756967207516225564) (lf 9445669795834234535956) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1843297) (lf 125354795368476) (lf 9395961868)) (node (node (lf 24741897609229) (lf 7674638256163890004000) (lf 24741897609229) (lf 24741897609229)) (lf 16980467941) (lf 756688308335345688) (lf 5903588682303826657288))) (node (node (node (lf 10470137988) (lf 9445732839631948070920) (lf 10470137988) (lf 10470137988)) (node (lf 106115557138605) (lf 9445669807928862441514) (lf 106115557138605) (lf 106115557138605)) (lf 141304224686305) (lf 1008898683561574440)) (node (node (lf 33537051025421) (lf 990868890010189836) (lf 33537051025421) (lf 33537051025421)) (lf 16107962577) (lf 3342663) (lf 1080973869785677896)) (node (node (lf 1351717) (lf 8191093043734633545754) (lf 1351717) (lf 1351717)) (lf 53332287299617) (lf 105564659515436) (lf 93469226123296)) (node (node (lf 103915460010125) (lf 8117504229121800667168) (lf 103915460010125) (lf 103915460010125)) (lf 1648379043718676526) (lf 1134990677303558168) (lf 7305577260705321746440)))) (node (node (node (node (lf 286739) (lf 9445453616455050592264) (lf 286739) (lf 286739)) (node (lf 106114751783081) (lf 7674638258362913259556) (lf 106114751783081) (lf 106114751783081)) (lf 132507191877809) (lf 8412616103305648078876)) (node (node (lf 117108525703317) (lf 6051252709085342334988) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115489988768) (lf 8781650074967428808752) (lf 106115489988768) (lf 106115489988768)) (lf 3244301) (lf 8855247897879028072492)) (node (node (lf 121506572230797) (lf 9445453623052120358932) (lf 121506572230797) (lf 121506572230797)) (lf 14967070875) (lf 3162479) (lf 8456700006)) (node (node (lf 2751766537) (lf 8781587012478017601562) (lf 2751766537) (lf 2751766537)) (lf 7584145509) (lf 131954281152576) (lf 11811881008))) (node (node (node (lf 10000343173) (lf 8191120055436793167880) (lf 10000343173) (lf 10000343173)) (node (lf 103916399583387) (lf 8781587017975575740452) (lf 103916399583387) (lf 103916399583387)) (lf 14020102025498824769596) (lf 774711501729923112)) (node (node (lf 84628054252200188107210772) (lf 9445471633052583362572) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630342) (lf 8781641079862801956934) (lf 1630342) (lf 1630342)) (lf 3211553) (lf 9297996781644673400884)) (node (node (lf 8117414155484147122316) (lf 8781442893991406600212) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1135030266232471708) (lf 94568200896536) (lf 120955406614536)) (node (node (lf 102816082649251) (lf 8191093047033168429088) (lf 102816082649251) (lf 102816082649251)) (lf 8121098281) (lf 16107110512) (lf 120960238452816))) (node (node (node (lf 9740205143286557491204) (lf 8117504215927661133832) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35738221977645) (lf 8117414162626811232298) (lf 35738221977645) (lf 35738221977645)) (lf 70927023808577) (lf 9298059825442386935848)) (node (node (lf 837756402579759250) (lf 8781496932788888633356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 114362699792520) (lf 9445804943405474496604) (lf 114362699792520) (lf 114362699792520)) (lf 3211569) (lf 1008911878103760960)) (node (node (lf 106113677910169) (lf 8191345242015231868948) (lf 106113677910169) (lf 106113677910169)) (lf 53332690018385) (lf 10470015004) (lf 140746884644876)) (node (node (lf 33538393350157) (lf 8781442900588476366880) (lf 33538393350157) (lf 33538393350157)) (lf 16175112365) (lf 774702706844860440) (lf 7305541231908302716936))) (node (node (node (lf 1294470) (lf 6051198665889813790732) (lf 1294470) (lf 1294470)) (node (lf 139101174472861) (lf 8781641064469639168042) (lf 139101174472861) (lf 139101174472861)) (lf 141304157438144) (lf 8855464068462118993960)) (node (node (lf 33537319477269) (lf 8191345237617185357836) (lf 33537319477269) (lf 33537319477269)) (lf 14765695124) (lf 3260753) (lf 123153356161110)) (node (node (lf 88255274378863047984037892) (lf 7674638252865355120666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141302345490653) (lf 11543707692) (lf 114359947362336)) (node (node (lf 6936768500368374268044) (lf 999887084515426336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 131957436268718) (lf 8264898035527627112476) (lf 8191020976244990836744)))) (node (node (node (node (lf 1335429) (lf 7305649318299359805448) (lf 1335429) (lf 1335429)) (node (lf 1080961229026328744) (lf 8781442902787499622436) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 141303419117745) (lf 85769960865820)) (node (node (lf 6641530511650192507012) (lf 7674566187574735667212) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1153027620096835744) (lf 1071960072789884988) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 3195157) (lf 8855274919476792344620)) (node (node (lf 121506840682645) (lf 7305649324896429572116) (lf 121506840682645) (lf 121506840682645)) (lf 12839492374438441811996) (lf 3309935) (lf 138546921832568)) (node (node (lf 11812544676) (lf 8781641055673546145818) (lf 11812544676) (lf 11812544676)) (lf 8121098343) (lf 13422805064) (lf 140749300564016))) (node (node (node (lf 11074117765) (lf 792708307113869320) (lf 11074117765) (lf 11074117765)) (node (lf 103366643761306) (lf 1071946878650351652) (lf 103366643761306) (lf 103366643761306)) (lf 16980353213) (lf 8855247895680004816936)) (node (node (lf 10738671752) (lf 8117333081340843999244) (lf 10738671752) (lf 10738671752)) (node (lf 44535120453641) (lf 1153035862406791248) (lf 44535120453641) (lf 44535120453641)) (lf 3178789) (lf 98962892308532)) (node (node (lf 10805829787) (lf 7674737328758622568468) (lf 10805829787) (lf 10805829787)) (lf 1576312652513853470) (lf 123155503644696) (lf 84671790792716)) (node (node (lf 1053944579064430763) (lf 7305676353091263610912) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13282160192310947151912) (lf 1032312) (lf 14764703832))) (node (node (node (lf 9740205152083657170948) (lf 990866690986934280) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 68723839311917) (lf 8117459198623085019178) (lf 68723839311917) (lf 68723839311917)) (lf 70926889590897) (lf 954855486825070632)) (node (node (lf 1286173) (lf 8191246158425383026700) (lf 1286173) (lf 1286173)) (lf 663565) (lf 3350935) (lf 1135012667536113728)) (node (node (lf 123708011454621) (lf 7674566195271317061658) (lf 123708011454621) (lf 123708011454621)) (lf 53332689952801) (lf 116559507521576) (lf 120956211920916)) (node (node (lf 11611234469) (lf 8781496943784004911136) (lf 11611234469) (lf 11611234469)) (lf 131957100675244) (lf 83569729519640) (lf 8190984947447971807240))) (node (node (node (lf 1204243) (lf 666609716570521612) (lf 1204243) (lf 1204243)) (node (lf 8523358271) (lf 891809489148756016) (lf 8523358271) (lf 8523358271)) (lf 3219847) (lf 92367030632488)) (node (node (lf 51131384602653) (lf 9445804899425009385484) (lf 51131384602653) (lf 51131384602653)) (lf 48934106603545) (lf 3277145) (lf 138546787434582)) (node (node (lf 125906229436579) (lf 7305757414586021543962) (lf 125906229436579) (lf 125906229436579)) (lf 141302345474257) (lf 105565196386356) (lf 130852622024736)) (node (node (lf 16040468655) (lf 8781641058972081029152) (lf 16040468655) (lf 16040468655)) (lf 7584211025) (lf 756690507358601244) (lf 6493947543058389352456)))) (node (node (node (node (lf 89070240841860) (lf 8191093033839028895752) (lf 89070240841860) (lf 89070240841860)) (node (lf 103366241058964) (lf 7674737337554715590692) (lf 103366241058964) (lf 103366241058964)) (lf 8121131097) (lf 1134992876326813724)) (node (node (lf 7822230220957683957892) (lf 9445453618654073847820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14228717700) (lf 8117504250012521594950) (lf 14228717700) (lf 14228717700)) (lf 3490073) (lf 9298023798844391161900)) (node (node (lf 103914386137229) (lf 6494019607249497178132) (lf 103914386137229) (lf 103914386137229)) (lf 121510733455517) (lf 3187075) (lf 87970057289736)) (node (node (lf 1400875) (lf 9445804907121590779930) (lf 1400875) (lf 1400875)) (lf 8121016361) (lf 15033221216) (lf 120958896275516))) (node (node (node (lf 1351813) (lf 8117414143935113560072) (lf 1351813) (lf 1351813)) (node (lf 35738222026797) (lf 9445723847825856102436) (lf 35738222026797) (lf 35738222026797)) (lf 14093889002893577404478) (lf 8855301938875533361192)) (node (node (lf 1270046982634954770) (lf 7674638245168773726220) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 5973352521) (lf 8781650092559614853200) (lf 5973352521) (lf 5973352521)) (lf 3309861) (lf 1008905280631341108)) (node (node (lf 1318945) (lf 936830092259754004) (lf 1318945) (lf 1318945)) (lf 123160269373598) (lf 10201579544) (lf 96766418878476)) (node (node (lf 26941055131685) (lf 8191120068630932701216) (lf 26941055131685) (lf 26941055131685)) (lf 1925291) (lf 702645113209454616) (lf 140752253354076))) (node (node (node (lf 900803497552822404) (lf 8191345235418162102280) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 139101174472891) (lf 936842186887659562) (lf 139101174472891) (lf 139101174472891)) (lf 70926621089889) (lf 92365822541864)) (node (node (lf 51129505521691) (lf 8117504218126684389388) (lf 51129505521691) (lf 51129505521691)) (lf 132506252353737) (lf 3211591) (lf 1026930673049174088)) (node (node (lf 1335331) (lf 7305649328194964455450) (lf 1335331) (lf 1335331)) (lf 53332555800609) (lf 131952670539816) (lf 114359544709146)) (node (node (lf 11879686309) (lf 8191246169420499304480) (lf 11879686309) (lf 11879686309)) (lf 1957999) (lf 1080947480969658392) (lf 6051198663690790535176))) (node (node (node (lf 1220629) (lf 6493947545257412608012) (lf 1220629) (lf 1220629)) (node (lf 70922862567473) (lf 936845485422542896) (lf 70922862567473) (lf 70922862567473)) (lf 3178761) (lf 1134999473396580392)) (node (node (lf 51131384569869) (lf 693635712381304852) (lf 51131384569869) (lf 51131384569869)) (lf 66526963769429) (lf 3244383) (lf 1080987063925211232)) (node (node (lf 8412526040113757855906) (lf 7674737332057157451802) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1153045214564942032) (lf 105565599039546) (lf 11006574628)) (node (node (lf 62125695688745) (lf 9445804910420125663264) (lf 62125695688745) (lf 62125695688745)) (lf 62129856716849) (lf 7379472334386467536924) (lf 693629115311538184))))) (node (node (node (node (node (lf 286725) (lf 7305631303900850290696) (lf 286725) (lf 286725)) (node (lf 11216124835161333678120) (lf 8117333094534983532580) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 16175194321) (lf 8855247889082935050268)) (node (node (lf 83418980840616371454885892) (lf 8117261023746805940236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 141300197728433) (lf 1071953475720118320) (lf 141300197728433) (lf 141300197728433)) (lf 3326217) (lf 810742496698466348)) (node (node (lf 86322065875085) (lf 7674566191972782178324) (lf 86322065875085) (lf 86322065875085)) (lf 103972048137830297449857048) (lf 3211625) (lf 131949449314406)) (node (node (lf 1384489) (lf 936833390794637338) (lf 1384489) (lf 1384489)) (lf 1876069) (lf 116561118134336) (lf 103365904662576))) (node (node (node (lf 2483134469) (lf 7674611221371986198536) (lf 2483134469) (lf 2483134469)) (node (lf 8120639513) (lf 936838888352776228) (lf 8120639513) (lf 8120639513)) (lf 2072701) (lf 7379472340983537303592)) (node (node (lf 48930482233365) (lf 8117306059743079727116) (lf 48930482233365) (lf 48930482233365)) (node (lf 1468220762355195910) (lf 999907975236354118) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 3293467) (lf 1080958477025542188)) (node (node (lf 8117288054694580748428) (lf 792714904183635988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1135030266232520916) (lf 3383707) (lf 108860778528776)) (node (node (lf 102816082665643) (lf 7674584212968361459744) (lf 102816082665643) (lf 102816082665643)) (lf 8120999977) (lf 16107044966) (lf 122059079008326))) (node (node (node (lf 1630343) (lf 8191246156226359771144) (lf 1630343) (lf 1630343)) (node (lf 68723570860085) (lf 8117360119431282688042) (lf 68723570860085) (lf 68723570860085)) (lf 70927023841345) (lf 900812291296526376)) (node (node (lf 102815008776339) (lf 7305757406889440149516) (lf 102815008776339) (lf 102815008776339)) (node (lf 13490512009) (lf 1153043558988234840) (lf 13490512009) (lf 13490512009)) (lf 3309867) (lf 105559962075200)) (node (node (lf 10625756967207516209176) (lf 990873288056700948) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 53332690051161) (lf 10469818396) (lf 120955675049996)) (node (node (lf 33538124898317) (lf 792721501253402656) (lf 33538124898317) (lf 33538124898317)) (lf 15772459181) (lf 6641602569237720039448) (lf 6051162634893771505672))) (node (node (node (lf 11543879812) (lf 9445804897225986129928) (lf 11543879812) (lf 11543879812)) (node (lf 139101174472885) (lf 990885382684606506) (lf 139101174472885) (lf 139101174472885)) (lf 141304224686273) (lf 9298167911833444024360)) (node (node (lf 51129237069837) (lf 999876089399148556) (lf 51129237069837) (lf 51129237069837)) (lf 1744981) (lf 3178833) (lf 109959619477576)) (node (node (lf 55528357437477) (lf 7674611231267590848538) (lf 55528357437477) (lf 55528357437477)) (lf 70925010280481) (lf 11543429164) (lf 96767761055776)) (node (node (lf 12684992677) (lf 8781587015776552484896) (lf 12684992677) (lf 12684992677)) (lf 1648386740367253550) (lf 83571340410904) (lf 7674512142180183867400)))) (node (node (node (node (lf 1161947396767268868) (lf 6272631650169745866760) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 132504104607919) (lf 792723700276658212) (lf 132504104607919) (lf 132504104607919)) (lf 17248952529) (lf 900805695434719260)) (node (node (lf 117108257235077) (lf 6493974566855176880140) (lf 117108257235077) (lf 117108257235077)) (node (lf 140750441906352) (lf 8117459208518689669180) (lf 140750441906352) (lf 140750441906352)) (lf 3260685) (lf 9297969755648862617644)) (node (node (lf 121508719730843) (lf 6272631656766815633428) (lf 121508719730843) (lf 121508719730843)) (lf 122060556427418) (lf 3211631) (lf 1135039055815180400)) (node (node (lf 3288670217) (lf 9445669799132769419290) (lf 3288670217) (lf 3288670217)) (lf 8121016421) (lf 12885884992) (lf 120958090969136))) (node (node (node (lf 11074084997) (lf 9445498652451324379144) (lf 11074084997) (lf 11074084997)) (node (lf 103366643761306) (lf 9445669804630327558180) (lf 103366643761306) (lf 103366643761306)) (lf 17249050845) (lf 8855211866882985787432)) (node (node (lf 88520954912905) (lf 7305676342096147333132) (lf 88520954912905) (lf 88520954912905)) (node (lf 1646665) (lf 990906273405534288) (lf 1646665) (lf 1646665)) (lf 3244321) (lf 9298023803242437673012)) (node (node (lf 8117414157133615890572) (lf 7305757411287486660628) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1826911) (lf 95667712540696) (lf 122054918258696)) (node (node (lf 129204361715875) (lf 8781388857392947822624) (lf 129204361715875) (lf 129204361715875)) (lf 7583899689) (lf 138554572243056) (lf 122059750096976))) (node (node (node (lf 9740205152082650513412) (lf 8191291192222633558024) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35738221977629) (lf 8781496949281563050026) (lf 35738221977629) (lf 35738221977629)) (lf 70927023743073) (lf 900812292907139112)) (node (node (lf 981871590655615122) (lf 7674737324360576057356) (lf 981871590655615122) (lf 981871590655615122)) (lf 1925339) (lf 3244337) (lf 1080969471739166784)) (node (node (lf 123705863954585) (lf 8781641052375011262484) (lf 123705863954585) (lf 123705863954585)) (lf 70925010329689) (lf 94569274638376) (lf 87970862596116)) (node (node (lf 33538124849165) (lf 7305757417884556427296) (lf 33538124849165) (lf 33538124849165)) (lf 16980517037) (lf 900803495203504152) (lf 7674476113383164837896))) (node (node (node (lf 1425542) (lf 6936642381429482881036) (lf 1425542) (lf 1425542)) (node (lf 7084401006900703232156) (lf 9445723851124390985770) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1157563658807279808) (lf 1026913082071089192)) (node (node (lf 51129505521685) (lf 8781641047976964751372) (lf 51129505521685) (lf 51129505521685)) (lf 52232775721031) (lf 3293521) (lf 123153758814294)) (node (node (lf 88255274414894044026257412) (lf 792718202718519322) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 123710025212065) (lf 138550008840236) (lf 10738139168)) (node (node (lf 1433647) (lf 1071944679627096096) (lf 1433647) (lf 1433647)) (lf 16040935598) (lf 8412471988117571960860) (lf 8781316786604770230280)))) (node (node (node (node (lf 1204359) (lf 7674584199774221926408) (lf 1204359) (lf 1204359)) (node (lf 1080969475564863656) (lf 7305757420083579682852) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1153054011731607728) (lf 1080949680529866780)) (node (node (lf 7822122132367603810436) (lf 720652912099065868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15369674953) (lf 8191345264005464424508) (lf 15369674953) (lf 15369674953)) (lf 3227925) (lf 9297996777246626889772)) (node (node (lf 103914654638221) (lf 7674584206371291693076) (lf 103914654638221) (lf 103914654638221)) (lf 123709890978005) (lf 3342703) (lf 76974940848136)) (node (node (lf 96768365985928) (lf 9445723842328297963546) (lf 96768365985928) (lf 96768365985928)) (lf 7584145481) (lf 15033172054) (lf 108864268189756))) (node (node (node (lf 1155205) (lf 8117360100739585015816) (lf 1155205) (lf 1155205)) (node (lf 12550750362) (lf 1153011673150980132) (lf 12550750362) (lf 12550750362)) (lf 140754468700348) (lf 7379535391378320605224)) (node (node (lf 87971199090824) (lf 8191120057635816423436) (lf 87971199090824) (lf 87971199090824)) (node (lf 5973286983) (lf 8191345275000580702288) (lf 5973286983) (lf 5973286983)) (lf 3195173) (lf 98964100268084)) (node (node (lf 14966595743) (lf 891794095985967124) (lf 14966595743) (lf 14966595743)) (lf 1576329145255452702) (lf 131951596797976) (lf 87970325725196)) (node (node (lf 1053944578930204834) (lf 7674611234566125731872) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13282196221107966115880) (lf 16912466044) (lf 14898937944))) (node (node (node (lf 110512261111943) (lf 999873890375893000) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538661785629) (lf 8191246174918057443370) (lf 33538661785629) (lf 33538661785629)) (lf 70926889590849) (lf 8855392010868080934952)) (node (node (lf 18143888236565) (lf 8781541968785162420236) (lf 18143888236565) (lf 18143888236565)) (lf 761869) (lf 3522881) (lf 105561572966464)) (node (node (lf 123708011454617) (lf 720660608680460314) (lf 123708011454617) (lf 123708011454617)) (lf 70925010329633) (lf 11274993704) (lf 87971265249306)) (node (node (lf 103915460059277) (lf 7674737335355692335136) (lf 103915460059277) (lf 103915460059277)) (lf 138554573144236) (lf 1080947480969527320) (lf 8781280757807751200776))) (node (node (node (lf 1812111379) (lf 8117234002149041668108) (lf 1812111379) (lf 1812111379)) (node (lf 8523341871) (lf 8117459201921619902512) (lf 8523341871) (lf 8523341871)) (lf 3227907) (lf 92367433285672)) (node (node (lf 33537050976269) (lf 5903651739295679725588) (lf 33537050976269) (lf 33537050976269)) (lf 66526963769431) (lf 3178845) (lf 8456552534)) (node (node (lf 125905692598437) (lf 846761398247063578) (lf 125905692598437) (lf 125905692598437)) (lf 123709890896033) (lf 12080431156) (lf 140748226822176)) (node (node (lf 16040452267) (lf 9445723845626832846880) (lf 16040452267) (lf 16040452267)) (lf 7584210993) (lf 6641602571436743295004) (lf 6936669400828223897608)))) (node (node (node (node (lf 872488965) (lf 8781388844198808289288) (lf 872488965) (lf 872488965)) (node (lf 12617949348) (lf 891802892078989348) (lf 12617949348) (lf 12617949348)) (lf 8658034777) (lf 85770363666460)) (node (node (lf 7822230220957885309060) (lf 6493992581253686394892) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15302459524) (lf 8191291226307494019142) (lf 15302459524) (lf 15302459524)) (lf 3162395) (lf 8855337969871575646252)) (node (node (lf 121506572181645) (lf 6936741465019331723284) (lf 121506572181645) (lf 121506572181645)) (lf 139103322218709) (lf 3219847) (lf 90169080578056)) (node (node (lf 10994520702001000833058) (lf 6272631663363885400096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6912811049) (lf 131956428636256) (lf 122058407919676))) (node (node (node (lf 1105927) (lf 8781496930589865377800) (lf 1105927) (lf 1105927)) (node (lf 35738222026781) (lf 8781650068370359042084) (lf 35738222026781) (lf 35738222026781)) (lf 2105473) (lf 864783495485456424)) (node (node (lf 87421711769747) (lf 792710506137124876) (lf 87421711769747) (lf 87421711769747)) (node (lf 48933703852041) (lf 9445732879214366670928) (lf 48933703852041) (lf 48933703852041)) (lf 3162411) (lf 1080962874132447284)) (node (node (lf 53330676293661) (lf 8117504222524730900500) (lf 53330676293661) (lf 53330676293661)) (lf 123160269373598) (lf 92369446043676) (lf 103363488743436)) (node (node (lf 33538393350187) (lf 8781415878990712094752) (lf 33538393350187) (lf 33538393350187)) (lf 16040943787) (lf 8264898033328603856920) (lf 140752387571806))) (node (node (node (lf 900812293645844612) (lf 8781641045777941495816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 139100906021045) (lf 8117504234619358806058) (lf 139100906021045) (lf 139100906021045)) (lf 70926621089857) (lf 1080956277062549544)) (node (node (lf 15944730714125) (lf 8191291194421656813580) (lf 15944730714125) (lf 15944730714125)) (lf 131956429430984) (lf 3227975) (lf 1026930674257133640)) (node (node (lf 2885984291) (lf 7674584209669826576410) (lf 2885984291) (lf 2885984291)) (lf 70925010313297) (lf 11275272232) (lf 10335485978)) (node (node (lf 103915728511117) (lf 8781541979780278698016) (lf 103915728511117) (lf 103915728511117)) (lf 69826572574823) (lf 83570937610264) (lf 6272559592575707807752))) (node (node (node (lf 29139004497941) (lf 6936669403027247153164) (lf 29139004497941) (lf 29139004497941)) (node (lf 70922862567457) (lf 8117504237917893689392) (lf 70922862567457) (lf 70922862567457)) (lf 3211529) (lf 92367433433128)) (node (node (lf 88521223397525) (lf 8117261028144852451348) (lf 88521223397525) (lf 88521223397525)) (lf 66526426865689) (lf 3277151) (lf 1080987064327864416)) (node (node (lf 8412490009117514285188) (lf 8117459189826991996954) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1013431976714698912) (lf 12482953274) (lf 120957285662756)) (node (node (lf 62126769446957) (lf 6494019616045590200356) (lf 62126769446957) (lf 62126769446957)) (lf 8657969233) (lf 8855211860285916020764) (lf 8117261021547782684680))))) (node (node (node (node (node (lf 155655) (lf 7674566185375712411656) (lf 155655) (lf 155655)) (node (lf 11216124835161333661736) (lf 8781415881189735350308) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16175194289) (lf 7084387479601361141788)) (node (node (lf 83418980840616371656237060) (lf 8781343810401557757964) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 141300197728417) (lf 8191345257408394657840) (lf 141300197728417) (lf 141300197728417)) (lf 3178765) (lf 8264952087519248678956)) (node (node (lf 121506572230805) (lf 8117288049742616723476) (lf 121506572230805) (lf 121506572230805)) (lf 14967087323) (lf 3228009) (lf 131949851967590)) (node (node (lf 26940786647049) (lf 8117504225823265783834) (lf 26940786647049) (lf 26940786647049)) (lf 1876133) (lf 12885606464) (lf 108863462883376))) (node (node (node (lf 2483200005) (lf 765686709349597192) (lf 2483200005) (lf 2483200005)) (node (lf 1531963) (lf 8117504231320823922724) (lf 1531963) (lf 1531963)) (lf 114852675792889672658288700) (lf 7822194198753371848744)) (node (node (lf 48929945329673) (lf 8191093036038052151308) (lf 48929945329673) (lf 48929945329673)) (node (lf 1468229558448218118) (lf 1071965570348023878) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 3326235) (lf 7084387492795500675124)) (node (node (lf 8117414157133615939732) (lf 8117360107336654782484) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135030266232520860) (lf 85772107743256) (lf 114358336749576)) (node (node (lf 129204361732267) (lf 738678305724858400) (lf 129204361732267) (lf 129204361732267)) (lf 6778593321) (lf 983142) (lf 130855172161606))) (node (node (node (lf 1122313) (lf 8781541966586139164680) (lf 1122313) (lf 1122313)) (node (lf 33539064438813) (lf 8781442906086034505770) (lf 33539064438813) (lf 33539064438813)) (lf 70927023808625) (lf 8855337967672552390696)) (node (node (lf 120407194820755) (lf 846753701665669132) (lf 120407194820755) (lf 120407194820755)) (node (lf 114912455614601) (lf 1153052355081388120) (lf 114912455614601) (lf 114912455614601)) (lf 3326251) (lf 8855446067257749012544)) (node (node (lf 106113677910173) (lf 1071938082557329428) (lf 106113677910173) (lf 106113677910173)) (lf 53332690051153) (lf 131951865233436) (lf 122055186694156)) (node (node (lf 33538393350181) (lf 8117360113933724549152) (lf 33538393350181) (lf 33538393350181)) (lf 16980467885) (lf 7822194189957278826520) (lf 6493884492663606050824))) (node (node (node (lf 11544002701) (lf 5682263784414951669772) (lf 11544002701) (lf 11544002701)) (node (lf 106115557073053) (lf 1071950177185234986) (lf 106115557073053) (lf 106115557073053)) (lf 141304157569248) (lf 1008898683964227624)) (node (node (lf 51131384569883) (lf 1071933684510818316) (lf 51131384569883) (lf 51131384569883)) (lf 51133264076821) (lf 3211601) (lf 8855446078252865290324)) (node (node (lf 88253503491431971867082756) (lf 8117333089037425393690) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 70925010214945) (lf 123156845821996) (lf 103364830920736)) (node (node (lf 11611185293) (lf 9445669802431304302624) (lf 11611185293) (lf 11611185293)) (lf 132507192090799) (lf 6862945485923151052828) (lf 666607517547266056)))) (node (node (node (node (lf 1106053) (lf 6493992579054663139336) (lf 1106053) (lf 1106053)) (node (lf 106114751766697) (lf 8117360116132747804708) (lf 106114751766697) (lf 106114751766697)) (lf 17248952497) (lf 1026906485001322524)) (node (node (lf 117110136316053) (lf 6936696424625011425292) (lf 117110136316053) (lf 117110136316053)) (node (lf 140750441906336) (lf 8781541995173441486908) (lf 140750441906336) (lf 140750441906336)) (lf 3293453) (lf 7084387488397454164012)) (node (node (lf 88521223348365) (lf 6493992585651732906004) (lf 88521223348365) (lf 88521223348365)) (lf 1810525) (lf 3244399) (lf 131949852033136)) (node (node (lf 97318121808009) (lf 990876586591584282) (lf 97318121808009) (lf 97318121808009)) (lf 6913040457) (lf 138551351017536) (lf 122057602613296))) (node (node (node (lf 1122437) (lf 7305703361494888349704) (lf 1122437) (lf 1122437)) (node (lf 12617998506) (lf 990882084149723172) (lf 12617998506) (lf 12617998506)) (lf 17249050813) (lf 774711502937882664)) (node (node (lf 10738671764) (lf 7674611223571009454092) (lf 10738671764) (lf 10738671764)) (node (lf 48933703852103) (lf 999913472794493008) (lf 48933703852103) (lf 48933703852103)) (lf 3277089) (lf 900818888366293044)) (node (node (lf 1302559) (lf 8117414150532183326740) (lf 1302559) (lf 1302559)) (lf 69825498701911) (lf 105563317338136) (lf 130851011411976)) (node (node (lf 837765199746654370) (lf 6494019613846566944800) (lf 837765199746654370) (lf 837765199746654370)) (lf 8120770601) (lf 16107159664) (lf 130855843250256))) (node (node (node (lf 79791760605869319544422404) (lf 8781587002582412951560) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 68723839311925) (lf 7674737340853250474026) (lf 68723839311925) (lf 68723839311925)) (lf 70927023743041) (lf 954855485751328808)) (node (node (lf 981886983818403986) (lf 891789697939456012) (lf 981886983818403986) (lf 981886983818403986)) (lf 1917146) (lf 3260721) (lf 9298239982621621616704)) (node (node (lf 123708011454623) (lf 9445723839029763080212) (lf 123708011454623) (lf 123708011454623)) (lf 53332690018337) (lf 102265856147496) (lf 114359142055956)) (node (node (lf 97318390292645) (lf 8117414157129253093408) (lf 97318390292645) (lf 97318390292645)) (lf 16980418733) (lf 9298113859841822457880) (lf 630578720528236552))) (node (node (node (lf 1425566) (lf 7305577262904345001996) (lf 1425566) (lf 1425566)) (node (lf 9298023808194401697964) (lf 8781650071668893925418) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 3162371) (lf 1026913082473742376)) (node (node (lf 33537319477261) (lf 9445723834631716569100) (lf 33537319477261) (lf 33537319477261)) (lf 53332287348821) (lf 3342673) (lf 131948912361558)) (node (node (lf 88255274414894044227608580) (lf 8117360110635189665818) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 141302345490641) (lf 11543756844) (lf 120957017227296)) (node (node (lf 61026184060971) (lf 1153009474127724576) (lf 61026184060971) (lf 61026184060971)) (lf 1974385) (lf 756690506150641692) (lf 9445399573259522048008)))) (node (node (node (node (lf 1335431) (lf 738665111585325064) (lf 1335431) (lf 1335431)) (node (lf 33538661720085) (lf 8117414159328276348964) (lf 33538661720085) (lf 33538661720085)) (lf 1007733) (lf 9298239962830412316700)) (node (node (lf 7822230220957885309074) (lf 8117288045344570212364) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15369576581) (lf 8781641074365243818044) (lf 15369576581) (lf 15369576581)) (lf 3277077) (lf 8265006130714777223212)) (node (node (lf 121506840682637) (lf 8117306064141126238228) (lf 121506840682637) (lf 121506840682637)) (lf 139103322218715) (lf 3252619) (lf 81372987424776)) (node (node (lf 11342741640) (lf 8781650062872800903194) (lf 11342741640) (lf 11342741640)) (lf 7584145449) (lf 835670) (lf 114361826410556))) (node (node (node (lf 11074183301) (lf 8191147077034557440008) (lf 11074183301) (lf 11074183301)) (node (lf 1548349) (lf 8191345250811324891172) (lf 1548349) (lf 1548349)) (lf 70927023726687) (lf 8265006128515753967656)) (node (node (lf 1270031589472165906) (lf 8781415867995595816972) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 48933166964745) (lf 8781641085360360095824) (lf 48933166964745) (lf 48933166964745)) (lf 3227941) (lf 8412724202890844700724)) (node (node (lf 14966579355) (lf 8117459186528457113620) (lf 14966579355) (lf 14966579355)) (lf 123710025195679) (lf 10201530392) (lf 90169349013516)) (node (node (lf 1053944579064422562) (lf 765699903489130528) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13282196226605658472488) (lf 702645111598841880) (lf 17180917848))) (node (node (node (lf 110512261243017) (lf 1071931485487562760) (lf 110512261243017) (lf 110512261243017)) (node (lf 68723570810925) (lf 8781541985277836836906) (lf 68723570810925) (lf 68723570810925)) (lf 70926889525313) (lf 954855488033030184)) (node (node (lf 18143888236557) (lf 9445624755439914237964) (lf 18143888236557) (lf 18143888236557)) (lf 1712209) (lf 3547567) (lf 1135012667670364224)) (node (node (lf 1008911880453079196) (lf 8117288053041151606810) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 53332555800657) (lf 125355600674856) (lf 96767358402586)) (node (node (lf 12684992683) (lf 891800693055733792) (lf 12684992683) (lf 12684992683)) (lf 138554170441900) (lf 1134990677303279640) (lf 9445363544462503018504))) (node (node (node (lf 10403094675) (lf 5903651734897633214476) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 8191246178216592326704) (lf 1581121) (lf 1581121)) (lf 3318163) (lf 1080956277599633448)) (node (node (lf 51129237020685) (lf 6936669407425293664276) (lf 51129237020685) (lf 51129237020685)) (lf 53332287348761) (lf 3162463) (lf 1026943868396666976)) (node (node (lf 125906229469349) (lf 8117414153830718210074) (lf 125906229469349) (lf 125906229469349)) (lf 141302345474209) (lf 131953475846196) (lf 96768029491236)) (node (node (lf 130853696299178) (lf 8781650066171335786528) (lf 130853696299178) (lf 130853696299178)) (lf 70926084202577) (lf 6862963500321660567580) (lf 7305604282303086018568)))) (node (node (node (node (lf 1409359877) (lf 9445471630853560107016) (lf 1409359877) (lf 1409359877)) (node (lf 12617949332) (lf 8117459195324550135844) (lf 12617949332) (lf 12617949332)) (lf 8120901689) (lf 1134992876461064220)) (node (node (lf 1253401) (lf 7305649320498383061004) (lf 1253401) (lf 1253401)) (node (lf 15302557828) (lf 8781587036667273412678) (lf 15302557828) (lf 15302557828)) (lf 3195163) (lf 954857684774584364)) (node (node (lf 121508719730837) (lf 7674611227969055965204) (lf 121508719730837) (lf 121508719730837)) (lf 123709890928797) (lf 3375485) (lf 93467615510536)) (node (node (lf 1342097980676988962) (lf 6493992592248802672672) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8121098341) (lf 15033368672) (lf 140750105870396))) (node (node (node (lf 4764803079) (lf 7674737322161552801800) (lf 4764803079) (lf 4764803079)) (node (lf 68723839311931) (lf 7305703380186586021930) (lf 68723839311931) (lf 68723839311931)) (lf 70927023841401) (lf 864783495888109608)) (node (node (lf 102815008792731) (lf 8117360102938608271372) (lf 102815008792731) (lf 102815008792731)) (node (lf 5436416009) (lf 9445804936808404729936) (lf 5436416009) (lf 5436416009)) (lf 3195179) (lf 9298023806540972556346)) (node (node (lf 10625612834976808796184) (lf 8191291198819703324692) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 15034212510) (lf 105563585773596) (lf 108861046964236)) (node (node (lf 26941055131661) (lf 9445498665645463912480) (lf 26941055131661) (lf 26941055131661)) (lf 16175161573) (lf 756688307127386136) (lf 5460866824533992112136))) (node (node (node (lf 1155085) (lf 9445723832432693313544) (lf 1155085) (lf 1155085)) (node (lf 103916399599773) (lf 8191291210914331230250) (lf 103916399599773) (lf 103916399599773)) (lf 70926620958785) (lf 92367030501416)) (node (node (lf 33537051025429) (lf 8781587004781436207116) (lf 33537051025429) (lf 33537051025429)) (lf 15034097864) (lf 3260743) (lf 1080973869248725064)) (node (node (lf 11476967587) (lf 738675007189975066) (lf 11476967587) (lf 11476967587)) (lf 70925010313249) (lf 138549740404776) (lf 120956614574106)) (node (node (lf 12685025453) (lf 9445624766435030515744) (lf 12685025453) (lf 12685025453)) (lf 69826572574767) (lf 1080947481506611224) (lf 6493920521460625080328))) (node (node (node (lf 83417800140907063963435012) (lf 7305604284502109274124) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 70922862469153) (lf 8191291214212866113584) (lf 70922862469153) (lf 70922862469153)) (lf 3227913) (lf 1134999473530830888)) (node (node (lf 88521223397517) (lf 6272613642368306118676) (lf 88521223397517) (lf 88521223397517)) (lf 66526963769369) (lf 3318163) (lf 123153759010912)) (node (node (lf 8412526037914533249156) (lf 8191246166121964421146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1153045214564941984) (lf 12483084346) (lf 108863060230186)) (node (node (lf 62126769446953) (lf 7305676355290286866468) (lf 62126769446953) (lf 62126769446953)) (lf 8657969201) (lf 6862999529118679597084) (lf 8191047997842755108872))))))
set_option maxRecDepth 524288 in
private def p17437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2055c41905fa02ac23c842084e7111413982808c871b6c3248645071a190a36dc6dd074a0e6c36d46dd8dc20e4436e440787720f521f5c40707d52fce1c48bf187662d3e23b84e0835f2d3c0d74bef859a0f4a5f6c031023a01a2025c01f00952fae16988c497d304d40354be783da01ba48ec48509dd244648e81c312212f96216832497c705740b54be189ba13a25efc13509a92c3609b8b0c97bb034c5784bdb8596193a5eccad302d52d6615b8b5897af042c0314bd580ea2eca5e9c12f016d2f4609b8b0e895f12bc0a04bcf807e007c15c8b5316c6012a5e6c1e100c92f2e165829a9793042c5784bc780560ba410e809a978b035c098833309f213ec24f84dd016e001c1524bc382be074c0be4bc1808200b20b9c01b02e6026a5dfc1ed00d92ef60838077019d2d660c1803f05da2d625ddc30706492ee618382ce976f0a841654bb595be068a5d9c131016d2ec603b8baf845e033a5d6c49d028105fe00b817e8a17041c2854bab816a149a5d4c07501012e9e1dc8adc96db0e1c5b64ba5870e146a5d1c18b15d5012e051804a974300d40344b9f8362004c0344b9d83ce00cc0344b9b85da2e5a5ccc135161d2e5e1c482a2969b10745a64b95805e0e1c0ed818f02f605f400b8059015a087a5c9c309059d2e462688200971f0bb41524b8d874617ca5c5c3d307ae10b420a42a9808a0aa25c4c3b903e60faa5c3c01902f92d2e1c38b3a813b2d2c10f4097813a004404b4b85861208c25c1c3bb03a206c21e1c3c3059d2d7e06e8b5e97030e1c01d83e496db0ee40ed8b6c8933131424c4b7f83ea01b25bec42d07a12dee162838708452b46012815d00c22b4456c4b7983b217925bbc1e10bc92dd601d8387053d2dce0f6820096e307c40364b6f8986128c05b4b6d880e0f4a5b5c1f115ed2da60af81b496cf0ccc1d8c4fd09bd05961db816507612d961838b0696c7136423d4b6187ae0c8c14f4b5f80ea02da5aec15d033d2d6e013816f010a0e14172829e82b7056c11381b496b311ec26c82a496af00e414f4b5580ea02ea5a9c389054d2d46153851d87c613fc270402d805a063c02c451b80720ba414f451783e601b226ac1f300dd109e26a84268a230114038450b80ee0252269c04500d5126e06e849a898f134c26344a789a6129a006c51d001912d628e84b489e7144427944758a2e11d2283c5170a0d13c628b84f089bb145c26e446f8a3611ba27bc51b0a1511c628d84f6801b11c4006447588ea0032237c46f00190f7e07f806284eb09d41ef4af783a62bda5a7c1f1026601ba27ec51109f92d3621b870e8a2710742d541af839e06ba27fc4ff0a250f96165829c835f07c40af8231035d0db621b83e486770c1c1b6833a969700dc0be4b4987120ec25a3c01f014e012a5a2c117168700a4031448589a6121259ec37305c52af601f8abc965702a41ad8144830700fc59e417b8306004c0bd495392a603bc59549539126038c4a94b29898a129224fc51d093d12be59484ae8cff0c2c09b867e96832544447887d01b623224a8c95101ae03c44bb4951939e03944a84b3f831a0142244c51d091105d60ba8194967b02a415b804a967700ec14e4b39803a2cc233fc0cd0cf7005403546658cf61994224867e966f01040158058966b02a4025487790ee03bc06c80f3110921de59a80fb01ce21da59ac89701c6255a582c36f16092cce2c8858908921632598c18d15d52cbe4c6822914c52cb600b817c965703644404b298a221202593c0a900a12c961a780a90281124e23e80538a3a124a028c0530002014223fc47f0a2e133224ac5170929127624e851b09512c8e020806c8963134c2584b2184f2050a58fc07500fd2c0e1ba82de897b013c58184bc963b02b402d4b1b86de0b8a58cc01700d92c5e28884ae962b12f428d84c896270ef41674b11860e0cf2587c04100d506de1de81b6961b01dc18580cc961713442764ac98232056255ec01d0099128e28884a28087010c16282a889a313fc268433b826a0cea1abcb0b157a0d2c1ab8ac8957b2c2c55c834515792c2e1a6836106b22ad2584c03905d20a6a583c3bb059d10ee057805a884700bc14e43df884611041ef843a960b10241714b038a3611ea580c88d01ca271a57fc51708fd1496078896e8a4714942914afd82a60a4a290c4b7090d135e27b851b09c9135626a84d70a41146607c888488f311e428c4afb81c221da57cc8f701ca24ba47ac0f111e9126e07280d7120d11e623c849a95ef0eec0af81b0892f144424b4af58612033231fc63f0c6e112431e46fd8d961bf422e86fe8e1b1b3438684450e1d2bce08b8af1806a018a577c10f0a11196604585098062018a23bc4770a11195e0f3803300c91946018811d00c5193e01a829c8bcb00d403242ef8bca197c33182ef0cad17962f2865905e219422f2c2f505f6193a2e8c5e50bb20bc42e84aed891214742654aeb85722b6a25fc51b097911ce23984bf033d2ba616a8ac295cf00840c5804c898b11dc2624ae587720b3a571c41105c512ee27f84ba95c310141dc83d295bf147425f4add86160b3a56dc03f00992b660f7819e95af07640324ad58326017226cc51b09b12b4e25a851d08f92b4625e851b090d2b3e20282e0959b11ec25bc51b09390e8628b84b687170e2c38283a10ce50e2e1c583910ced) (ReplayFast.packedGroup 6 0x566144837702b1254657c80e301f623f2371c1df0dc504060788950819b03440668101045d1b8e2078cce864f10cc193425f88620c9a12cc0d1019a096412f821486df29343cb426d86de2b8a088c111043209b236fc3950dc61b7c1cd86469223001c5c7490d922207140e6890c84bb09740e281cd101927463cf836706a2274205dc0bb0016068a612c15d184933561b48ae28ddb0bb41a684370dd92fe60ef8bf899a70b34194425d9022070c411409b84ba026a668c43307ad23d647a8796999f0a1410a4ccd88262cf2665c18b17c533264f782ed13f1331e599844b08a2167a108c0fb01c6261a0d7c1af050607c41084c9981ae04c464c4327861204341934c97820e325a662c2ab0f452eee1b48bba99870d3c6514cc182260caa65fc18d15d532f60fa807099770c240684bb381ae2eca65bc36705b10f7e65b83de8103029c0708080884308a42104cb9826a1eb265bc00f0db532d653a8389151132ce1c483b28dbb04cc36e4b1f81b2028c10b8b1e990f09ec4f3449d81b2321c24e8b209963127c5d94caf8152028c49d4c95814a3252656c2d1138d30b60738c2c99570364643c229190d32a609780b8994f0dac19243ed83ea0ef41f64c8f8712323a652c3f318c930260de8c0899470bb46494ca180122e3a590c13116410c061728300993f0d8c16c4b2181b22c8264ec1f51645326e09b867b01a12e7e09081d5173d02160058084993309fc1aa8142992f0c241944c9581d60512649c1310665324621b86d0991f07bc1f140c5818a04e261dc27f040d2ef61848c3a970f0c245de495786be09f40a148f581de03d4482449b893623d407480f712ad23d624d88f511f92a560088b86949b07140e68a0094330b341ea495181a603bc0748951152a2c344974903943203ec07b89029433273c07a8906940f293450c81c5140d29360e681c3149932360568b369917077c21983d89913077c61e4c87826202e2642c13700d5320e1c4843705da1bd2640c10302662bd633d8af498ff057c0da402b808200aa0dac231036931f60c08c7d07ad30ee0838bb0980b10741824213832e084a383c38907e210dc3834b71843205ea54cc04116e109460138a98847b06f461d422584a208f2055c22501552b460df8ad0875300746024395872a0ea263ec25d046131ee132821c96d30eec5b445b58b66164422a85b498f30a0c10a446f88de11ec026409d813a05ea63bc37115c531d61848103064d31ce2198c6c866b11c419a42c7858e2c0a638c40d07a931be15e8b46897f12cc25f81a288470b242114c6d861204341944c6b83d20192634c34f05da0cca58ec36905c500ae0158b1c805b02b40164c6783ee2c8a632c3890b49318e052814098c307640344c5f87760f4a5eac0d517a92ea606a8ba898bb06542ad4c5b8742133262cc38505310f9601c83e498af0eec0d84c5585860b82629c41105c1314601782c5053503260648230989f2b4c0b34c4d80822c3c01782c905be05360a6805a98970ae45a94c498082145a623c1c900c12d0603b80ca90ef0de4171422190ee2d020d0c4bf034105de0bb8220988b0e1c1e946e1803a1b82621c40b08312556621895501ca27a2621c0d701e2263a620c0e301de255261fc42f07a930f621983d4910703844414aed84062bb40304c3b8452304c59484209873099c1494c2b824230aa085c10b00d130de0ae8ad8867b0c1c19e4c2f814e30ba19ec369067930d60ae81a2986704142844c31838e3022617c2c100a130ae0198c2a83c700cc0f18064985b08a4609800b180530ae0f18068854f0e240f782a6985301d424f80ba88cb11940ac44738376057410084730995309e0ae81c307c630740cf42ab808a0aaa612c2290345308e176859498430e243224b2d801e2cb25d1c4e109fe0f8228ec02117450a9e28e82a6983f0f8c60ec4c70a29306e027849300fd30665b1804e982f00a40324aeb807e0ae45758b6316a52b261418ac8982b129426281a2982708a407380ba9823042c5a14bff83ca0eec5ff4c0f850e0a0c20a4c0d88020b625b4c1d316d1302e0f48066981309e41034b67856e00fc1768b670549301e06d80b6980b03bc0304c03896e12fc05c819d17cf04bc5f34c01877e0f14316443b808210ea5ffc15f045606d2153c03f054d2ff61b482de97f709fc1b281448d370d8c15e80a90d360b625fcc42f07b12f96183836b17c92fde01a829e923b247416c469b923a0142347c03f171d05fe007817e834f069c1674683805e0a7a340c0f5039a01822fbc11700cd0236090806881130234044801a8beb00ec14f425184a2095412386a6849b093411e85f5047217e211ec24d047a090c34143a9875219241c98644849b17dc340824d0d1d1a565fb88b884e30464138468d97f21a6c34682390d292fe65fc868f048a1a0a5fcc23f049e1a023bbc18d03161dda275c4a309d52a660c4821702dd101e20184068dc31224030456780462d7c06e84a3091a01822b2c5670aca0bd42b5461185a622e21d6c39b0c210ea61d583970dc10e561ca83a9075a19ca420c037012520fe420883f056a0ae4424483f90822a64160883e90830ac415f82bb10812fde46082ed11792fd60148bcc8dbb040c57a46db826601aa067c0cf003206d223cc03f054910860f781a088330dd41714281808a)) (q (ReplayFast.packedGroup 6 0x122002c16f000a05a22f1c5e3141e063440c45e38312062c41a44f9856a178a1d8c131056a328c1d884f9000e32c22f1c18b15a5175e0108cca8b9f178c2e782f10bad19ae1cb866c8b472eec2d1866b071a19c25ddc3ab07260e7c3344b29808e02ca153c3f5054d0dc61e282ce867f0dc409a833e8e230ba428d830707862eea355c2c9159d1a9e00e8b588b470e942d1442b97c20b62214c3890bb5105e1dd8c7e817302e4594819c86af10a420b842a8493095c12486a6868f112c227867684970cb41ab8346847708ec129824b0d551c36367870d0e221b42237c03f056611ba61dc40d16351b9e37384e095b700840c38ada986f06340c48810984b03c4074892e975b04c45d6469b831a1a6a60dc1bb186d2fe62078bf89833007c60d468f856e1a3a047c021011d302e09984d2975b2f541a980d501462eb2603c15d0312222a5e3c021030e013234dc4010d35222e1fa888a978309fc3cf4b7f87fe30ea569c021007e02a40278ad319950ef61618b02836f2dfc1de81f5002e0b3c03780c9036d1c4e16182a8829b2c3c020814c8da71c4438684578e22115a367c6d30e1a1c4436746d3888e113c22086d288af115c389471188ba112c38846cf888e10fc367471188aa1c425d1c34f18c52e1e15b803f0d1e2b165b18b4687632e3c1d88c68958700bc03b810705d22f1c04dc09b18d921f607f8b42811b07a4046467f821219fa365c12115e106d60fb806e8027019400981b48d9307a421784068c0f00a463545638526158a300c40505c517fe0f485e488c30074030424d808201c204dc11f00ee026c5c34225849a089423085ff04761802230c24b0482181a1a4c34908c21b2422786fe88c3113423086d48693117422d84470d9500de01b821903010386464886d01c221f21a3c34915860d1c5594ac1998e16821a4c34906a22ab21aec357158a2abc1ae8ac082fb0e1c01d817c964b10b4203410f821e2d0a263c0e303960182253c131164902ee25384c701752e5608a8c0a8c67085c3194b6f87722ee25a9c18904012c561e5855a96170afc57348a7842e1882445cad903de1f0e58a82008b1f2c2c16c4573818204a2025c2b3009509162b9857b048a163a0b6c02702d907760ee81268a2f00bc14d43eb87d6145a375c217045215c21f5c00f179907ce0f983b907d514261858c9a8237046c284406983d201a227ec0d712f901460c58050895f12bc028433196a600b427e83310f860b4c403433186620b4c27e876a866313f4198802d0dba138423b889307e60a845c083e511160e140c58cb289fb0cc454a86eb066213f4169802d114e11d227ec6eb066200b43e688a709f91bae3758b5386622a560188bcc8dd71bac16986eb06620a8401683e5070e229c0bd82d111491bae19882a1005a0f941c38a9511461baa54cc3890dba0fc421b8ba2952b00b454a46eb82f61baa54aca951142008404780a911b12a56150838707c9228e15088a2914f0a8401688a385962c22198cb77066106be0ae81ae90d70ab45a547d185422e02198c33105420d9e0168b80866300b41b38331122a26945e788148dd70b545134331805a0cc416987c4866300b415980b505a621ac44588a30146007c1b1818316b22bfc45384e905a20cc445286eb11550d9e0bd83668dd70dac29946dd807e312a2e6c307194d11d616887d086cf0d9c2e6802d0f7e1f0c15080b50f9e0abc23a45cd85a60d9a27ec2d510950d9e1b3802d0fca201c15080b5109211d605282cb071217321b3c02d054220fa198c36707ee0b62138c2ed0d1e10dc0e7c4df09fa0cc20d7c075045211d42608c34831f0704612417b8042062c575408f857200fc0c58c1916a501ce20e82ed0dd500b6039818f011e05ec020802d16ea076c1c38b9505d62a5414184330dba08d4138417b839e06ba047c073031e2f040578b7503b60e1c047817a80e731240398cf117ea1ebc0b2c2d30e9101ce1558cf117ea01cc5cc816515321d0c39f874705da0e241f986f10dde1074207874a95330aac678807317320b4c0b246e788ee0eda287c2f5076d05963d08cf30f5901ce5fa8cf1005e01041558b6f19ea1cdc39a873f07120fcc1588cdf0e8e321454c8b2300d61ccc0b0873903da04bc00d8c1f00e601e41f181650a1a143c3a1849f09ba0d8c20e8c0705461d2c3a282f1081e0dac17486e699bf0aac39f83f307120cb439a874305da33ac66f86ee99eb0b4c5b7ccf116de2fd43a04b6f99e21dac3bc802f008233d43d68c8515322c8c035875b02c21e040f6812f01ae006c0e18b5d00e62dba67ac2ab19e21e84679c38919ce1ea2678c2c918a5308e1a58c228a0314045ea4ce185a63382475c2d111d533be16a8ab499db0b545564ceb869e0bb43744ce98712339e17685968a0f2ca45aa416587c60594283850e99bf103c1c04c938562337a280cc93094e140266eccdd07c5339616888d099c70b5454d4ce185aa278a5cdc2b51735307e60f8b5c99bf0bb463483b1172d3376286850f15be13740cf800916a532ce1588cb299b7009c075821700fd305606f8911845213ee0ae81c1182a2d520b6c21702d902de17681311926036427c84fb093e137448880b6970707c45c14cd9915a07044624cd78712333e20e83f10e0909be1f8836c82ef05dc1374af981ba25da526c0d71325) (ReplayFast.packedGroup 6 0x18fa0b7cb6f02dd1c2621e89d1038e09ec10347038dea1da436986f30906134423e84b5030e011c0bd8035011a058c4e981c7040e09ec4fd842d0e060e140028195049e157a381c2d717b51bd63b286f505a61cd237ac6f30ed2011c16b8b810dea007c38189ab16de32fc4d647038dea2e1c4d34701870e0f6237ac76103ce2fb43a646f385a21dba378c2d113511b7e11181c7114d0e765bb83db05ae0b4c1ce45ef805a17bc404431183de061c0dd831081fb01dc01c801a810f03f45a0408587fa32da041c217010a05b2001c0870006020a36bcbbd0866325a369c2b315b51b160c4881c8a4b1b1406b85248d8b2c043aa469d831a062c508446d850e11b2335c10900d119a64b582291481191e50388a9038222da305c1c50f0910ee53883891501078e0f18126820304ec080414d829a10ea067c3bb019d10860168c66854f06f4210425385720a9a0a6c14d05bd0926129824888af113c22b45b183ca19a228bc2c90a2d06be0e081ae88df12dc616445787de115a222c3f31965110e0108b1e851f03cc4ab4251838e09420d2c1a504590996132828e8873075c1eb441f8016059a20dc185013e01621dec15d074f061c237422b86122b92067c22b03ae033a195c40d10ed09861fe879281db098407680ef01e603ac43a43058f3e072c3c942ff87760f42163c3230869098648180ed10d203e444b40ed84c2309407688c884c3240c447423184160a420c8c20b032105460a8828a841f083c145419f874e013413040ed81da03cc436414b807e029c027413d87720fa209ac2710f3d03de0f283d881bb0ddc235404d85a60374026875a80e710742da85b1088a1632026c0f7009a03743af404d809a03a406e875500e631343fd40738e2603743ac80f501ba03a43aa804d033e03a406e8755009a03d41ba8135083210cc300840d027a265c039899a827b0e240a58803133204f4587414b883a1c2438584430df104f61c482ed0dea1bc437486f3088610e420d841f05fe04f42e9814b0d89067e1ba87f5058e2e641718601081a25cc4ba879d12f2320c3cf404d81ba01343ae41818776075c61e40b183a6191a026c0dd05a602c402682ab12f5013616082d301ba02c401f804d13162b1436e404d8162013416980dd12d603a43aa8bdf170e2622058c04d0d3a03a406e875501ea01ec0c0813501622e1c30540b186ea04d46218ccd01621e743cf8a9912f102c602380b1159106060c083bd12d106061ba8135188633341de8981130625fc20e834d086e1bfa026c69d01d203743aa80f501a606040cf8023031a0b04026848109e60b041ba80a7083218042068135046219ac3898973130610cc20e834d06560b94182466b877a25fa118cb870ab2265a0cfc2d301ba1d6a0c0c69d05a603a406e875501ea002401e866b0f2e07e40c68c2f08fa120c56f84d100da07b40c081b9046206fc3238964830308040cf83f507fe25944c58181131919ae01f8375007a106416f8be90e2625fc2068983083a0d34335469d85a603a406e875501ee261c4c7871312fa2e1c19f8990880f2bfc6174261928a039447d423192d607244ae409b80720ba404d4181885e075c203410583b20eec0fa8c570366005c03880c9160d00ce0ec83bb07ae00cc5ce8b6902be09841188181020a087a30ec1bb0c39014615f8050810301d4040466d85ca3162333c2ab0ed1197e32f81c9070e1d8232fc1cb037e07240dc865f0cce0b544dc466b85b6167a333c1b9039206fc0e5865f0cce0b544d44667837207240e581bf0cbe199c334cbff0c8d199e16a89ce8cbf1d8c1dd8cd1134200ec28d815f043e0602323c3bb16d2057c1c3803b18f901ce1a680728c87107433b463f8d3a05d4323461f871218760f78c1e8c3707bc66e4427983a2b62199c2ed06960cca188c7c318350a160ec8c1684e70a1423441dd8bca077457841f1970607c458c413d827a0c442138272846309841184271869a09c230cc5ed0a8d09c615b82708c2f1074176818b0cbd160e36786d30dad116636e838905722fc222ac63f0cca111422a84590dfd156600e8cbe8aaf15742ac838d0aad15e62bc82390b05184e16a87ba8c1f035c4ca460d8c1a16aa305c97101ba24a22b0c43f0ac117ce220861c841b083414845f18be2229445f81bb116517c62f881c9037e28122f8ca0f0386291227ec9d909fa23422f6c49b0bda221443a80d5112d17b62f68afb10d117b607680db10cd0ebe3e3818b11390e9e439888311c50e8e57488e886bb0d741d183a717190e8e30783af0bd90d761d1860a8497092c1ae45198732114c21f861881c31464070895101ee2be2070c51901c117be1988804873b226419888908733185c30d84470c3d0e561ce86df072a0e641d78670875b17cc1d685ef072617c21d6c3ab075917ce2f98615072e184a306c39b0b4917a61cb85a6873b1b7c1ca8705073a19da2d1c12d1976048a28cc5a30a32219c07388748a33037c28c45a381ea25421d2c43f0ccd0e8e2f483a50c190e3e32185a3071e0e9c1d186728b47168c1cc839d0cd9168e33483af0e010e2e2d1838b0e0619ac380473d8ece1cd43a280f30e791d9e3b3879b01de1dba3b3c0f101f61d9a040c01f05ce0202569c4b709522e8a19ec3f1083a1c3a09ac13506790ec61a783b082df33244ef41698042))) (q (q (ReplayFast.packedGroup 6 0x2ee41df82cb06d61b0220dc82b103621840de861e877b2dbc39643a7838e085c34442b387121872129c035011a07e4129819b050a07643ed819508361f840c48389038e18aa129c1f90e2e07ee2828c6683bb0d4c25f8bd482b70e240b7408595e601a60348085055e1d82042c08500d20b4415781dd0f1902160fc82a100d202e416882af02b623f43fe803f179e0634025899309062bfc26884e9010a265436481270da625dc5ce875e82b7195c0ad41d59722120a0adc2d10efa0a8403481f905a2178c0ca80b9006a0b5c0fd825303aa2e8406983bd07da056c1c482cb0c89056e03a802710ba0acc1d383bb02b50ef615787e90d362512129c2af024e31820fdc2a100d207e416885e3080202e416b81fb04a6009c03a87830376187c1de885d0d92217c04284e7096a1da2129c2af0fd22484129851d129a2bfc36484e9010a253a0fdc2a100d207e416885e301720b5c2668bda829307e42f187e9125e147423f875e80d301a416881fb02922fd436f857d0ec51b7e32b8a0e8afb17940ec87c3168604540698657142e08a45cc8a2f146e0d2c5aa84bf89d630320a4c1fb00d217940dc8b43022a00d41688027029225dc5fa8ad7042e25bc4b3818902ba263c0b384b317322c3c2388991025e0cca0a4c069005a058c0fd80691686045401a82d1055e05243c28ad70fba29120a4c1fb00ea01a45a1811505a22de42be84bf15222e64587879d0292308a25fc15d004e17940dc84be8afb17940dc8b43022a034c01a8a4b042e0624532850709ce30341a58b9914d107ee0348b43022a00d416882af11fa24bc56b892104522e644a2822d12960bb42be4069806a2f3401a82d1055e07ec47e896f0ffa01a44bb86d312ce1b7c3b1c65712c11b7e0de801f02ba1d8a369c97712de23f405881d912c206542f186de8c43088c31041fb85a22de40fd86d3006a0b4415780690ff600d403487c70cae285c06f8229100a30a423e4805807e31bc51747c7803e00fc03a83bd0f8d1fee41d865710321f7610b8229045a088c2b847c7835e1e12369c035055e249c3f48069125e08a40de8657122e05743698bb508f907ee01a82af12422914414807500d2292c06f81fb0f87195c50241fb830e1b4c0e381fa8ed306ec5f1838517b51d9e01380f9038e085c20f8765838e085c5ad4069822a01a23b1c1870da6085c62741fb842e141c23e419d82ba009c03a82291826085c25284bb098a059c0fd819c8ec300a4635812700c50abe32882ae802707641dd801288371f7408287ec855f0ac454a86570ec22bbc15080b905a20a143c68c170372100417b8a2f06c6106c15742f7880206243b182f704011d8e20084cb09a22b7c2768c9f14ca0bdc5ae476185ae0a841f2838505a2178c57780b90236133450788350f0a00fc585817b08fa2a2425a8105148a07042eb44cd870a10042668761020a1d8c618883b02f62a5a3b1c81914721b745a784448ec31d7c50b883b1496057401f8b0b004206ec5ec475f880230243af44cd899a2bfc395803f16161df23afc401140a20a4618803f08fe2c2a3a6c2291805106e5788c1701a606e420d46c185261b02385c1e516e1106e27784b109da134420d40f381e609e45954709814621ca067c309019d1c0e1dd81d719a1033e08680ce8deb0ee45be46f380a6110a378c279192918fe1a9849c86d70c1c1b583388c3707443c9827d0f090db60f78c1b183a0db220dc02900822c8c58781ed025e080420d81408107009c0e38082855f0abc64f416d801605b2041c0eb010517be0108b588a1f085c00141d184f22f020dbc1d107a902e616980b881cb03943aa40b981721cd20b7c1bd0c350486157834b08562e3a05cc16f01720b5c1f585ee817304842878505006a31ac090850f073a143c0db85e503722bc40698b0f025e2c8c0f687550cae0b444e789a90452057405c41b7824217940db86f48a1f05bc38d450598222c3c5b78138873b2c3c57280c116850bde0f68b22834f305c18381a7164504865bc81208343085c2bb4121806a179457881b90de219445eb81210eaa0bdc4e089dd136627340f783fb0cae08a40d089a309922d4a17bcaf101a617940dc85050a1e272c1ce89010f0a2714013821700ea08a41578c3507e61304262849509ba13b403f8b9705ee0b62287c5050a1e0fec32b86f315be1434647450f8bca06e431f890913a6057401384bf842e08a40c484bf02cd141657880d30bca06e401a89af137a23fc4d889b707f6195c03a82af133a06241c482170a0e136c2738505172e143c16c450780a612d45ad42a7854e08a428346f18bca06e437a86f11382277432b8c0713451bc637a8703195a195c1fd85e50372187c378470385a227ca37ac2d113711bce60d82a713411a261c4868887af10bc1eb41b783aa06da31fc65713590e7632b899e82df18fc0b7839d05a607cc44c463f806a2f340b74361870a0f92159c01f16aa05d65668b3082df1bcc3b486f502de00fc159851d02f611ec4e584d916de27245c789c482df1bd437987690566011c16986d3030e2bfc274816f02f6226420083b905b20d8444d8403164a156c0ba8b7c86c30d8444a416f88021bcc01a808d0ed20acc37a86d308f6136423c8aff09d2120c2688187008e0b5c16c870307722dbc384816f08062c945be81b90596) (ReplayFast.packedGroup 6 0x58617b88310312205203ccae5020a01e415085e507962f6a0afc3b907d20fbc0f48c1705422e040ca83ed172a1b24000815f05ee0ae4165862482bf0004150815f0fca209440a8851100e0624013827f040e316c3b4407980822c3c0148af10182058403c801a865b00043a04301837a071c50041fb800207ea0bec17d0cae1d0217bc18d0316282a128c18d075d081600081b90bca07ee1dc8741080a0fa20bec38715c105ae1758b7482bf20c460b88ba8243101409e40cf870e03da05bc0b70c16208205bc1cb037e208a02acb4b02be074c058817d00aa03f2042c0ef010900061698000810b03a4498400b83ee01b2000c00105ae0a841b380b7001605ac067812100022d2c156808500161d1c1a982d909ca13645cd8742824300045a582ad024202140058b650e860d8c16c87390e7613b427f8c8e819f02dc06740f7886603da0a4c31d16e902de0008b6d000204845d28121000202dc20083fd0f260e1c0a440b78016021409082b116de07ec1a982d909ca11c45728309040a02dc399420590ce330c43941fb80161d1a0a4c4030de902160a48121010a00040058b7516de1d1c176834b15ca0c542ca414980161d0a090c00b05a21d12042c121008e0212090c2a10172002c16b8121029202145cc802d11e232941c4841506ee166c47285a705ea165a0a4c121054202e400582d7010a00b40b58149071207ec20a88f30a26239a0fdc00b03f6239a0a4c0b905ae169420a83770b3616a41978596810b02140004121854202e4005812102922e64475412180160524016816b05a223b41d388e28003002c1698737000207cc09040018002011c0ca818b05620b5c15082cb0aa10486000817b05a6033e005874880030b4400082d300161c52000c121005a0b4c005800108021cea000c2d30562002c150830101720d8c16c84e508e200041dc82cf019e22fc5dc83091182330c43d40cf854202e4000800b05a6033c3a283b917721d1a067c189054202e400083b900160b4c158836305b2139423884ed09a20b5c1968cc304a204bc03782f707d207b42018201040a0e040dd85f103a20c9c43c400185a6002c39d82b106c60b64276847709a2139c56f82d3001606246188001019e23b44648389183611141db88b3070a10741dd81d707ae23ba067c7490312306c2228385019e2d9439c40cf8f3a1c0c45a400185620d8c16c84ed09a2062461884e508e20b4c00583a7198623b446588870002033c0dd88b686030b4c158800b17322c3c097874704a30d2c19984d705b1048601682d300160484128840111790946169800b117a010464e818900da07b423988b082430b4c005812102d70fcc20088c282430b4c00582a1024202e447388bd071218740b588e311622d94472416b871218740c482d30562002c1a982d909da134423b8c31088a0e1412888e282430b4c00588e71732239400582d3117a06241c482b102420e14222850308ee136427b84ed172e0f841978c0c82430e2400582d3117a187447188b10a3609443818873042e088c2ba400185620d2c09082ed05b2002400084e709ca13a425a84d909e205ac1518385071a0c0434143a785620d2c2158b9a873b00b440e436b805a214a0fdc34b05da07ea17bc04119790ace16888ec855f085c07a800284a3231c38188b083f70ddc2ca4149801611d2025c2d1117d002e158800b1792012a084c18d0d89002e084800b03ce305a084c00b010b0b5c3e8400b85622ddc150804b05a204241ef80b900162f4460b81b9050a0e740428a89196a2a1c52283f3183e07b412681fb150502161428c170372012c15083df0172042416882f6801700d4150804b05a204241ef80b9055e178c00588350fd21004013866b04a220ea005c04b05a2042415083df0172178c28e817b004211f42418053096a13440a480a30cd60acc5448785020a085c66d8a4500160212159c4010d3630c4548414985420f7c05c82af124e25343358105029109460e38217186203ac26584b5083e141a084c2d100960b5c1ef810906620fac51c410985a2283c150804b05a20f7c05c82af122e094440c8bd115e228dc0848353142e303427784b10de228ba128c01f179e2cc451c8aff174e13a451b83531819012e5bb804a810b07040b3404b809602143ab41fb825e324a0eec1ed049901a6183833880972ddc0ee813b00d207ec02540b786a62f5427582d8809702dc042803500d202343c281dd0276094c157822304a20acc01f804b179e11f43798a1285670a8416b880f1072085c1c482cb0d5d09465b78721175a1e3a05bc085006a01a4046878503ba04ec12982af121e24941b180b712522dbc49583f305b2139c56f818f16ca246a0eec06905422bcc05c4085810a07e4034825305ae0a840ee804717b607e40ca818d08022c542f241dd810a07e4034825303ba02141508035017207e403482af011a09440fdc28503f5094620082d717b61f643f887f5070a06241288c5b1861077604281f900d20774129cc2b006a0b5c5ce8b75070e079c18f832316c20a2c1ec83b908d610520eec085054200d405c8069055e023412981dd05660a140ec8b65020a206c430879d04460e9a159c2a1017207740fc81fb006a023420083bd06d6208c40882b310790dae15082d7077a2f6c01a808d080202e40fc82790836)) (q (ReplayFast.packedGroup 6 0x34c087865710fa1e5c27380430339139e5058a4112d6248c33484fa833b003402b8b43022a1e5c0148065037203fc5a2810f0cae21f4111819d09ce286c6038a4e89cf139c52e844d144d139e26b84cf07ea0e2415a86bd02de139610b8a0089af2454226891e833b2adc4a0898b14c228ac0ce81a0899f24ec52d8985012f01d411e40578086025c02b83d780021cfa147c00119c9059600088d4812f1d0402bc2d300ae1ec41bb842d08cd015e1eb800d00ae059404b8abb153a0fd46324097801a015c6768097099e0a3c0b2c2eb18a1015e00680ad0086059455d8aaf153a0fd41c4802b166e015c3774165808633b40b282d51536133e1fa84cd87120bb437744bf85da1402254c0a902e7271441980a31249041e017851b15860ba4083807702e511fe1a786f088f30d3c590447584d6032a239c1250c31101e0c6840708c107560c681d5185d11b651382171279117e1bb843108d9116e5f98b9a88a3136c5cd444f8176138a224c0a5195e212202bc0570bb60be4382437b814614d21a4c43707e216ba0b2c00d012f0b5455b407d889210f41a4807d012e0f3c2f24097806a0a7c18e837a80fb0d2421e838102ca01f421b85ae80fb0d24006844902ca025c190831d16ea01f21a4c165069111261db816582ca10f4159c00d048d05960b2843705650fde1c3821c85670fdc2d7416596ee00340b24097801a0aca03ec547042216ac0aa8c7b083a14d404b857700fa251a1a8c44f140e232a1a4c3510b390ace16982b2868f0b44555433586aa32640988335095109861bd859c84ab18ec1a38678848f098422d4241848217f434582430d2509061208255048e1aa2120c6090482181211dc3490476112422f84510e1d112611d83490da211243664117822e2e7222ec1db0e01116e1f883ff15010e9622d83a50b5611242d7445b8b42167c223859c88af0fd4647445380be1492227c2370c8d11360dd844c81ff2e5407f414b856e052a226c3f50c3d112e0068b8a8297007c0a5444585a6233a20fc0b913a90fae2b5856d087e15ba1dfcb33198e2b0422f85b2876f16ac2d7843f0b590e9622d844d0b6509de2c58581047e16b2108c21104ee117422785b281f303e43cb42778b56112c2d742398d221a1c11c8696849f157c2b0855c849319941d28662848b331c2da42118b161634223859081f709142bc823f049e15c206cc0d90f2d03e607d88db01f221c207dc0fb01ea24f206cc21101b2236a11dc3490dfa1bec22586c6820b041434682490d5a090435f422b8d9e160c386845708a61b52082c27704761a32006c3bf076e107c365800d076e107c15583eb020a1114239822b15e602e43ca863f0efd08ae20f822b055600343ac4473855600343c34445883e0aac5b7800d0f4910ae13c83530805107e00682ab05a21e8a20dcaff055a2d1a1dbc3b7077f0aac1df4407880e122a201c58f040d0ede15583b687fb10742ae43d785aa29f21dfc00d0f410ef609c806a876f00340d743a78c3614fa1b3c367141228540de89fe86cf0d9c52481bb0f090d9e0e081c7147d0ae615c889f142a07144ff432d85a6227a15cc2b919b10986200826083eb07340fa42b983860734524428f99c623320fac1c90f0906be169873e82eb0b4416988d08243141c26d40ff83b2004c07f806681cf0ba436b4073804a008c48a400d83e6003432b807281b3039c4404073851e0cb2006c073045600043c480010ef204841dc828f06ce00345dc800105421b2c3cb87270466061c06c8aaf1312297c15b8229032a0b2c31a40d9854200041b3828f001a048457986cb0e4e061c119879702ea04740ca82cb0572036432082ed130903663c082290bce03643b5417580021d6c000836702421e5c393803f0f0200840d7890502ea32aa090c28f06ce0034082c3b903ea2e7c082400d800222843e68881007e0084598847d07da22bc0ae81bb001a048403a887086cf0a3c1968b450a090d8602680e311f10a3e1b3828f00022c3c1b08cb90f621ea4176841d0b310e0e0c98c8c86cf00043b5800100e60d9c3d482b515ca0c2400082ed069e2f143ad436787722ee400087ac86c3100c09e43338a4232aa147c07300020ccc41882a107722e04505828f08f6136453d868f177229fa199c33302c601cc00082a107720d84424819502c20b2c15a8bb9109a0bb4320436186660724039800105420ee401f82cb16120ae45e3847d08f62ee424484d915ca1184184804d08f224ec176893e8667000419987d110290cce039800105420ee41998b81144a24545c38bb914510cce4518072851f000428e883084a30adc55e407380e6000416a87aa840b09440c487c480f3014c25a876680e7081403c81f300e5048600082a10f9a22bc450818b0a3a008423e84b506c22f8a039c12100e507ee30683ab0bd105f661b878480e707ec08d8aef02fa0ee400082a100e606540b083e5051e0a4c0af862305ef0f2c09e415f82be1e5a039c3b900e60a3e20183e880e72b9408d8b0f019204bc5918001020a04f408d8aef05260e0c61981ed182e1e5c1f783cd07962fdc32c8b37030a01cc147861b16661e4a147c201099e2c5c13c828f16662ae2039c9e100e6279a147c279051e2cbc2bd417d800207ec0f3817c82bf186c64389c280f307cc10281fb0242057c0b580790279) (ReplayFast.packedGroup 6 0x31c206fc3f1169902ee20988768173029c03c408d85561cfa028cc150ea9000616b800d05a602ec02880df022a042c01781650226023416b8051005602e40008a8f14f22a9c07f8a23080209e40e383630312100a0b5c1a718cd0456000810b0176045432881ae822b02ec06f83f3021604540b58b4b02260ab416b8051005602e4222836305b213bc258861105a621bc37888c482d7037c05d810b02ea045402883f3050a0cb45b282d305ae014401580b91172067446288d3031205aa0bac05101be319a08ac051005e02340d7410b81760b4427380bb05a20004028802d14ea0b4c4688657050a287c0568a528177010c02840ad831206da04bc22901750146000805080a70f2c338405185561c9400082ab05ae00343d380ad02ea045400082ab03f20b5c1fd8bdb006a044c046818d032a01441b38c0100a60af40dd4053800207e41b383fb15e62ee405c8053062228542158a2080a70004524842b14a9014608a81f90226063401a808d00020eec0ec8bb917da042c57980b900a228844898bad12b5014615f83fb000207740518051012e11f41a980530f3a110c4bf41dd800224e40b5892c82eb000415582d7001a0d1c0ba865702ea0aac08a83fb000200d41688a1f06222b5c52941bb943a0c445284175855605d20dbc15d0376222a0d1c1c9037e20320b9c5ed024a149a0b7c16f0152029c484416f928e028c4f6416b838e10aa0a8c1f9031a31720a3c0d70e3104865b48b85160d0166216840f00b1045e33f830b0a122c1c117411581be0aac00087868227045c129410f888612640c740df96ee02b206ec2170b8902b615582d307ad025e1f9891d00a101e603a80df042e3062039c4a902e6029c4804059877606da02bc039179500c60f08bcd00ce00c409340558082083c0a8805880970a14633402b8056015c03e824b0086012c0158b95051e0b4c025c04b00861e82025c05700fa00ac5ca83ef00aa22ec00688df085e2e6403988d911ba228415a8189089a116c02588ae80ab1e24015805700fa0a1c21780dd001a01cc5cc805519dd01ce01585b10841015602b807d0056003421783ef05aa289c5568ab70312113415a845b14ba012e1c283bb087100ae0158b450086015c03e8377001a0154025861100862e645a282d3118622f4460869507120d2c374404b80aa00ac0218b45009600045f5404b80aa00ac02b807d06ee00342168c750086012c5a28073016201e416988d510fe21bc45680df054d01e6000805480e70ddc0258b451732010c111800105a6233c469886f113e0d2c0e382170d0e0f2c35b86b9071a1aea02ac7890f2e00ac02b807d06ee00342168c750086012c5a283ef00aa2d2c05882ad07060d84039897b149e24cc1538a9e80e70d845cc807300f22aec0ad8a5e80f3072c03c838902de296c4b28b9b09b6138424f84ff16be04bc0ee83e280f32ac44c58a6104522d5425284a1098a137465081a280e7247c0ad894080ab1e5c015805700fa0ddc006842d18ea2e640258b45005e088c02a8073127e28a44c488dd01ea008c0e3818900ea01e4030407386ee10b463a804b168a010c017807311be233446c8871110222845cd80df00ea071c0c48217024101ce02180730f4101e6247848b097612543b24073809601cc1bb842d18ea0d840e582ad005e0fbc03c809705da02b4030848709b22e6a056c2ad131628ac03a8189042e141c34284db07960a8c358838d0d69025e0e5802f156226145128115071201d410b850709b614341f183e1172e07b4197824d08d6051c30140798082250449d8b9b0712138427f8bbf07c50156020802f15a9012e1bb80ad0226091c158402b9732010c006802b0f0a015403c804b0cae088c1688a8314ea1b7c5438927196a025a03cc10f009501560218b99087629c453d8ce714fd00ae0218b9900ae00341f7802b10fa043c32b8285182e015411181b9055a08cc03c82d109ce000450f8c0714a5025e10b82ed0d6501e63cb82610576025c13d816b00f228a42268a5e812f25ec5278933012e2a7a0b5c27b05da01e41c4816f09ca1aca03cc98b14561bac530402b8056010c0ba4055808200bc02e8b4b032500ae3cb802b001a00bc0218b9902d6015445088df10e2236c46688d911ba062403c845080ab0034015816b0446010c3cb8b9905aa2a6c556846d156e2ad417683890d6500ae3cb8043001a015c1f7802b055a015415d82d50707237c466815b115d0aee54d8ab702b6297202ac0550705012e169804a85630ba4660427b89ae2502130caad099e2ac2125c00d085a0ddc607846a80ff085c07a807e848f118c232407d801a105202bc043048e015c1258b9900fa0b4454382d3168a2302123c24b001a015c21e82470a2629ea125c00d04962e6402b807d087a091c5cc80010a262a920bac00102e9092e0068057087a091c1258261019e1e5c13d828d0b150986017805700820e94108815503260162125c00d00ae10f41238b99049609820d0c1cb004603d4576419d85760ac446741158312289207fc2bb154d015e5cc8043033a015c07f8b43022a034c5a2810f10fa06843c282d10dbe249c4b7891114890686006819d00ae03fc5a18115168a043c32b822305a2139c1fd84e900022a340d08a1e89d324dc48b844d1241139e0008aaa833b015c07f8b43022a)))) (q (q (q (ReplayFast.packedGroup 6 0x143c6802d041e216c1008843000a20d4674836a841f094c002883504da217c002883506d6094c208820119ae210a100c253000a20d41618c5283f30b6c36c40c9837e109c22b40058e56083c00281f907b6319a002c3db000a075c00981a701922da411e825b07d61eea064c04103f200bc1648ad4800b0eec002824716d100161fa83db00260eec14282cf0efa1e6c59181ed0312080426584b5189a062458780c90ae6108c1c2800504860e2466242438afe090c2a2420f8e56083c0e4877d07b610841dd8b690b62091e58780c9059d08f65ff83bb161e069c16787bb061a0cdc1df420f8372305c3a241e9885a0a4a0eec3891089069e20681a683570fe464841a78776075c61f417b836e05ec20f418f839607141a3416d804a311a08dc2d5120d03f648c817b127103e60bd8a5081e704941ae40d985aa216a043c18d03162832040c02b0875004e009852080f3113c347401380262ddc03c407f8a260cc4158404b8a120cc420f40138a42004c276804b00fe02043038086810301fc20a80d9088a012c107801f010e00d433583530102125c240818305560a8a06cc07f0096046c043c2d5022501fe02582d500fe181c085407f809601fc16a80b5010e000406c85ff0a26140c0f781f70a59036600080b506fa2c1c1858173006a0bac05cc29b05560b2a043c07f0096114416a850503d200d460b866b048e1d540538081092e1204279407f8096046c03cc2d50215012e02584e680eb12840ce82bd089a12a2025c2d500ea012c085407589d61584079851c80a72bfc2794021814e1142009c52100260b545ca810a8027004c32b810b05aa1482009c51d005613b4010843b08720b5428983df15de0f8425080750102124425b8c1300260b42010c51d09da01fc01081a702ea07741ef8aef07ae067403a823d006a2b5c0d7402185561474015802109ca13a412982a707be2bbc0c382b7007e0e0c05c849880430aac28e802b00a60084283820f08da0f7c0e3821706c601d411e858f0695008628e8021010e0f7c01a8ad700f203641b083f306a60adc01f80a7030e12f460d40d9831e130424a808108c501e616c84a9068e0f8c15b803f014e061c03c4087822611ac1588187014e0b9c0a5849302d9014e155851d00562bbc28381130562071c0c382b70562044c0ca82cb07ca0fd41c480530c4901fe03f82af05aa02b4274407f89da021c157851d00be00ac0e682d509d2094c1538187007e094403f847d08f6126424484d908c21a3c06980d9161a135a043c32d055e147401584ed010e165c02f80f90a3a073416a8499080e13a2043c02b02c2131c2ca804502660a0404381ab01f9131e015859701c600940e684ed05aa13a41fa82c1098e123c243848b09a212dc57f820115ce07b40038bd30a2116b6506818b10650ebe06180fa81e306340c4881681cb03c40724205840a0eba2d4c405027904460f281108b4f00ac25845a5886a08aa2cfc80b014e242a079c0a901e613ca2cec4111915166e16a84388b330a4c07d453f8a7e036c07888868a7f293447645338252088429f40f389022c5c07944f385822cfa26fc2290a390df61be8533069e0d6c26b4303883a0a9617682a509be13cc181432d85aa0cb22cbc2d504a5165616a83828a6314d429882db0a65163e0ec8161032a1882133c3bb15ba105a02ac26700a90546023815080972fd4025445b856a116a039c04700e5105e0e984168b071aac006458195c200322bec6010019143e567800c880b1014006441b87121b9a201c40305aa1412157c2d5034d05b607c850f0a3901fe053857d00fe106c245407f839a15f4247848b09761254157866d02da01fa2bec0250d0101fe012807e800315b4000846c8af702a404740dd814a03722bcc40d167915de1b28c0484bf0dcc12f4575856a0b043e5457187e22d22224c68f09c612140a540018002112206cc00101b103e600080f8860300041804161800205820afc00102bd0dbe000836e8adf000447a456d800232ba2b5c00112a5158600087268a4b00043ad452180021eaa28ec0010f2d144e00088de8a1b000446c450980022792283c0010f99141600088928a07000445745018002238227fc0010f6113ee00087ae89df00043d644ed80021ea2275c0010ed513a60008a7c89cf00043c444e58002236a26ec0011571135e0008ab4899f000446e44b180022132254c001123d1296000893e894300044a04499800224f2236c0010fc911ae000887088cb00044a1446380021d3a228c0011209111600089228887000455d443b8002213a21cc001156d10ae0008abe882b00044e144138002279a201c00113c510060008ab287f700043c043f3800223e21f1c00112c90f86000898a87af00044ae43838002261a1b3c00113190d8e00087f886c300044bd4353800225aa1a5c00110490d1e0008a40865b000452e42d98002293a16bc00114c50b4e00089b485a3000453042bf80022a7a15ec00112650aee0008a1a8563000446642a780022a6a151c00114e10a3e00087a084f70004550426180022892129c0011095092e0008850848f0004403420f800220c20eec001141506ee0008a2c836f00044d241af800228020d3c001144d0676000891482eb00044504165800228aa08ac0010ef1044e00088ba821700043a040ff885a) (ReplayFast.packedGroup 6 0x245a840558b42164c16d85ae80a3123c24684d1162e080c5f38142809309fc14881aa805700b4015404380060b5428040358b4e00b42584033851a0664596826302fd000e048800d00262f24048800d00262bcc2768b7702422bc401a831b063e000c1c380330a4a139c27583fb0672090c277400381220034009803515e20aac191811d16ee048411b822300060a140ec819502c20b2c41f86310c4a095c3254003824208dc048800d00262bc408e8223006a0b9400183ef15e62ddc0218055008e02d404181150092044c2224043812200340098af1023a2bcc0908451036e01441694003812200340098af316ee048405c81e703b201d402380030086030203ac091001a004c05c81e703b22bcc5bb82ab00ea03060068251082901d65bb8091001a004c0608af1023a00d405c81e703b2048457982ab00ea02d411b822305ca020c024811480eb003403a844480930154024810f068d02e6048800d0026030401a8af1064604745798b77024208dc1ec83d5070e088c1dd8233020900d6048803500fa02e2060c091001a2f240094091806a2ddc09082370cae018c0ad85e5032a03045fb809118660f7c11180f1071608dc1e0840d059e0a4c1d7409181822fdc2f2803500c6048411b809102ba0f04167831b018a049a0aec03500c603045fb809101e2195c090823704462b5c11982e3063e059a078c32305d5024601a8121046e2b5c11980c117ee00d4031809115de193c2f2815b0cae2ddc090823701e20b8c1e6840d0b3103c60ca80eb85b60e2a060c5e5037200d403180d316ee056c32b819515ae048411b83c5079e0f2c16782e305c20c6414a80c115de30cc119817b02ba03ac58d829301e103ae0bd80c118662bbc01a8ad716ee03aa0aec3850e2605f4390815d1412256450989fd0452113c36e415d82ba26bc523857b147d05762eb815d09661d343aa84f912d105f65418833141a290c4b685d708de12ca0bdc2f70bc903c60bd80f104a607fc13b417b82f6153c11f855e82f718e431d83930c7903062f283c507960fa432b8121046e088c2f283c5059e0f2c171803500c60c641e78ad7018208cc0b3c12702a603ea060c5e5078a0b3c01a80630182059c0374121806a31ac090416b851e139c65f84fa82d305ec28441218a3a056c090879f081a04f428e815b02421e7c2068b1b10ee195c01a8b77032a1794031816700de04e406082cf078a0e2a0b3c03515ae2ddc0fb415b806a2b5c59185830515048628e85e5006a018c32b8b77032a05f4090815b0f3a059c20283c1079a0f2c1678bf70c9e0c6c16d8a93152e0d1412441678a3a00d45bb843d00c60b8c57e821082b7147432b8b7702fa065421e833f0526056c58e85a48243147432b8b7702fa065421e878507f204843ce833f052609540adc5e5079a0f2c32782db08a904865bb878507f2195c0be81950bca10dc33c83cb0cde19d41c6867c822706742548311094100c608b8c77006103ae09c81b4818b0f7c19f830c800b001442e4083804e0f5c1f983e30146085c02481c10b8a07841a94027801a0314041846301d213ec27680a5004e020c09d8029015e03761c485b6804f158403e80dd052a020c23180c50ac2034c02a851d0026009c03e84ed05ca0294011870301d62ea424b848d00c206fc1fd40eb821a149206ec561018a004c02f8b4b00fa0c6c069802d059e05a408a40c580aa147400680130d96042a041c56100fa0ba4107406587b207a434c40558ac2000e001820f022a21ac02a802704f2195c11b8b7b0216020c090806507f5020e00684fa80cb0fd40f781a102b60af202ac2e900f900a6155828e804f00b4273401b831e044c0de85028007083c09d856100fa00b4001865117922bc4014832300ca015400d800d02d5006e11b8163044604ec07d804100360694126401b845a03140d4801a800701f4174802d09ce020c01683bb16ca13b403e816705ca03740758217004e02940018497092a1234256806108fe133a06ec02d02ce11ac25280ef004a01842468b1708f22e4c1f94083805a01f4273800d046e058c11181eb01ba0094077816705ca01840b4848f0916112c25d8495070a0a5404182a900e903760b3813b08d6143405780dc82d300341dd84fb07f6139c568810a82cf08dc0fa81c7022501c665480708093085c0758027038e061c05181690006059c24b8009090201220b4c0a3097212ec24b848319b6001c0b4420783120fd410342a386ca325214dc3f906d90a2e01681f685030a042e486a305fa1a7a140c2810b8e0be4350428185e60bc42e5407d80fa083a083c3f508b502fe0e381cb02e901f6341802d050202fc21e807d056600b4015843d0526057c36686c3020e1b1c17d84ec820f00b4015843d05260e0418383c3045502fe140851d0d0600b4015804109fe2c3c5f281390612041c5ba842d04460ca405f8371020b0a2c082428198e62c3c14086cb005a00ac14d850108261004097813906ce0c1c06b82a3068610cc194811f08ca02940a084ab093e2d7a151c02d00562c3c09c830708660c9214dc43118da173409c4281805a10f41598281083a13b2140c02d087a01f42d542538b0a1634178858684a30b4c20f81b7089a1422123cad317a9090e1a7849c847b0af400683310941083e00680128403178421f85de800b)) (q (ReplayFast.packedGroup 6 0x5ca060c0a9014e21a2052c071014a02e60588004814b035405280b9014e046a05cc0d5008e02d4052805f024a126c16a89070172271c32f84068173035438989d9019203744f940b1859202c2052c2d500e2017c06a849b024a1d4c05280af0a4d02de0168baa816300bc0a6409b81521c22038c13706160d02032c8d71156023c479405581522fea024c6dd16c6060a012c1c5075100160328005004a2dac38f402580ca1c7c02a871b004e001400183bb03a62da416780250092069c07f84170186066439e83ac8093009439085a900e2015438d87310e5e01243964025800a2bdc39085a900e2015438d8027081a1cc4397872d041a09fc21b8590800b009402a871b004e16a440e8065101a07c43908071103600140d3881f086e09fc1488590800b009402a871b004e16a440e8065101a07c439083f500061f140ca881101de09e40e5809b000a158a04dc40d03f6156a038c0250136019440680030f8a2d94038409b80ca026c133871e813701942d8871e80cb000c38a806500e1020e1f8842880cb015438d802700ca333403280250106076c38e408380ca026c012871d046e020a04dc73100ca015438d80270822066c01280030b522b8c1b4809b0f8a09741ce881b086e0fc4352409b80aa1c6c013806515c61044048c14908b9020e02a871b004e1044067872280cb1c8402a871b004e16a4041815b0336009400180650f8a207c40e809104fe07bc10184c909ee115c389881280cb020c02a871b004e2d2c03282db0106015438d80270b521c8400187150e5203040df856480cb015438d8027070e2dd439085a902b6000c08780cf00ca0f6438a819901de0b1c1d6408380aa1c6c2bc802680130fd40f78389001101460cb86e2804b009402840058e361c840a18004804b0094038c5a9017100962b0808302c6000c02a871b0b5202c439080710faa20f40848025039202dc4328b7f09961224030814701d2026c3f640b7800616a43ea81c9004a10341b9825f05ba051c38c8061090e11c4161884710ae330c034886080e315842bc80b10e4215842d480550e36056c05b8051018201c41dd80ad0e3d01c60e4802517260b3c0a3871900c22b44247848709a212dc103827f105a06245b9807081831c6c39083c1028600145c98146816f02c439085610b52056c0b181950006043c05b820500061f5c32187ce816f02c40b181950e4207240c4862c80cb1c6c0018c5f07b210cc3e480b70c360192058c56101062b8c2088ccd06d202c4060879f0f3a037c3cc40c1816215840f88ae306d233342088003022a03043e987d701be1f3a08ac8271056037c41640c18ac210440b181df042607b421981f10b3a33345718c8905c20da42d480550e36070c5ae84c309460a543898c7319a604740598719023e0a045ea87e680ab01542b040838ac201442d481150106335405c4083822a104462a85a90182020a08ec7bd10c2077441583f1184d020e04187bd10c207746678854818301442d480c1022b014401280550e360734077872100c2123c2688279040e02c62d4872e80a3000c38a40058b52043c1e083cb022a0014001871b01621f544308355059e058416d8051061202e2058c10f0b520f041e58115000a000c05887d3086e164461c854a816316a405c87210b52043c1e083cb022a00141e5851b0e360f045c987190162075c0f2811d105602b440d411d886e0cd2002c1b900061f5c3de811d000a2e4c40180550e3604c42b3851b0fdd0476001815c822b043c1e085a90e42000c06a871b15ba059c4328bb9023a04542994167821e0f045dc810f01aa1c6c1e08add00a20b6c2d4800506be03540b0c589187215020aec2d50fad056e1ff83f510c9050e13f81d1022a2192087c10f0b52050c432872107ea047408a861b0b15050e39080550e3609fc1ff858b052609a41db411d8e4204ec149811583ae079441680ad103d043e02a871a80e30b340d881b3002e089c0384105831606344cf40f18316063450440d989162bfc59340d5867e035419d801281ab0cfc00640cd808e033405180a9129103362cf89ee8193102c5c440c5859a1b6c0998015019901d612580270056104a028c02705be143c013840d0e320fbc0018b4b0686014403a8bfd000a0aa416a81950faa1f2c2ba82051841014641987cf10b2205c13f805080eb04ec1bf8b0901aa0d0c013807501920aa406240c98192009a028c0d7004a0724028806081ab2f740a387c101aa1efa064c055016a1c4c2d4871b01b21fdc06487e281b3015438d834f01b20294064880107ea0ad429840d98fc60ec43ec407580aa02d438985a90e36000c3e987ff0fd6035c05280750a4e15e409240c98262091a062c8370fe620bc25f87de8183333405c40b18006048c208840d05260e9a048c1a3012101562d4805506560cfc00187d30e26030403a8ae306ea036203ac86310c20fc40ee8855108a0ad400187d3106e02c403a882a816320dc431886103ba215420e80b1032a206c0c486728183015419f80030fa6320406c40838e621c94397872907e2133202ac5a900aa020a05cc2d500090156195841916061014398872f0e520d3421b8054812320840e1880e8107001416a808280ab0fbc156805481070cac00187d50fae1f3c21b834d0e261f2c17681cf173501d60f780098192) (ReplayFast.packedGroup 6 0xb543b7401980262b8c2088091070e2dd400881f1046a2fe41bf828302220baa003c01308222b8c010805f002204ec003801908ba02441bf842f044204a42a485470726151200cc0130822001c0ed802d000a04ec62982ad15c60d0c1368cd500c60e1c22e8bef068210d4059812f006e1c2c10c8019030a2104069826b095e084405487b6800f00f401680050042004c0f9801d000e3354012808d14721c4c0248a1e804b00f43bd4007807a012c00981f3002200b400280071462257c51980250e261e6402880c8800f00f401680050042004c0f9801d00b2001c51e871300922882003c02101ae00b4002801318a60ab400e84a7095612b424f8aff000e2eca02cc01300420044016800512c61c4c353895a809707c40258a02807b00f40168005002607c40f9804b14ce1c4c07c404b805a0014010813b002607c40f9801d0022012c6668cd5008a0164353804914dd016600981f1082207cc52c8a550692295a025c08d005a0014010801303e207cc00e8a6b0e260124529403d8042070c016800500960164230848f0916131457f80210386004c62982ad005a0014573803d177e2d7202cc0210022035c3ae404b80261c4c01081c318a60ab42088011005a00140c580c700962c9c07780d708fa12d42eb83851916146c47b404b805a0014010813b03e6007402f8011018e039429f804909f9010e2208200802707cc00980d50189004e15584ef01a203340f9801309da0084008802d000a0b2c025816500860aec584868f04e2067426d81bb009a127c02c840f16aa06bc22f84de809700b416581f300262c2427781f309da00b4002818b00960afc22484a0809713bc06881f3002613b4010802d000a012c11e82bd0d1e023c13884e3013e119402c840f02b212a422f80d30386025c28e404b805a0b2c41f80d109de07cc00984ed000a029c047804b05b2016413d8437083a1b92025c021002201340f9801309da070c60a80c70a3a012c08c81df0bf503460088524819b00b41558b8081970b6c3724007800e2cd2063c02d000a0b0401081c3031603642304025804200b400283330049023616a802183e6000c3a48021011901fe28c83990be61852010c02100fe104466b8021018e09b43a54045808a0ef2063c74900fe0234674874680ff000c3a1406f802204e4037404382ca0cc415d40218006042a008c021019a008464080c7002201fc02184dc80ff008409984d518160354008802d000a166c16a84d715320a9a010c2ab01ba03440018011019614740168005001a2e04073804b004201fc11e827d06de0ea42468b17054613b206ec0d106122c4c00880c481a3004410740cd818e0044016800501aa0f7c0998c0b099e140415884d51532144a065c0cb0022034409980cd00e2031c1c0832681a303340868af4819b00440094021818e0044215833104f500060008020818f0044066840f018d0336008813305121354009810306ee055a065c0110019031e0148331171213ea062c029066213ea04dc2ed013617541c985d2817b10dc15b82ed03f21bb204dc03f0549021601f82ed054a175422385d880ef033400bc0170bbe17041cd85da802f005c2df83930b85005e1cb83ab0bb900462088ae318a601c400b81330022037c1bf859d052a31ca008c1f3082201c400b8133002201dc041c1090ee901de0f88ae300e2005c099801106fe2ef45e4812f068610440f9802d000a1c4c0488083003a01dc074808501de03f43cc8b591259020e00b80710e262b8c099801106fe1044048802d03e22ef405a81f31792314c1568343000a026c032808d007e020c473830311e101de002807708c20d4415c8bcf121901de0028487091a136458b81410152028c0b786dd126900466668017026604bc0388ae30686314c208871300220b9414a807701a6000c01680050716065c22e8425017a1ecc6628b670f7102f618982d509ea1cd43a1873f0e8e11c46344077882207c4666801118a60a54175802d17622fbc0ed81970715004600b8003199a04cc208802d16ea0314008801500ee02f4063829f00da03b41e1846903220eb2062c0170006333409981f118a6104401680c516ae0a7c096800f175e03ec03640c596ea000c14b873d032e08740598099025a0eb200bc07103e2314c5718411005a01ac0378015001e2f3400b822f01960344062832b0b4603fc1c3829501b903fe06880fb859a0f4c104838a81bb08740598098818b0c241bf8153086a037200bc41100d6037c07d81df002a01bc0f8802d01fe10cc3098017032e085412d8474802f005c00780c5042208c413281788213199c3b887070ee503160628c4481ff104403581df002a00b450c825908ba065a07dc06b001e2f340f984d308221cfc3a480710e8e1c1c3a580df885e09ca06ec22b0c261d2a064ca31143a2a6451a40c3838a1b7437084da80cf035402380b509da01c466a8411006217b423980670a96149c2a283dd02dd03061c3819480c703044a280c305aa21ca018c0c301aa30ec0908b7900c608dc01882930466086c07d40c3973a035408b81e280cf0354038812480c7035408b8121046e049c0318067001e0f1c1e6806b059e0cdc17140c181622bc406a80b100e217fc09340b98a6a14bc0ff85288163035405280b10186030405c40b1816202d2061c0d500e2))) (q (q (ReplayFast.packedGroup 6 0xb4467845911cd00b600285750c9219343258641087e0be40324021800e00940088005002a00b445e85a9004100b6003800f0022001400a8031004a03541618295055a0e14060832b0b5200cc1ff802d119e00bc473402d85de0b6c016403391d2235c3de810711e500c60038387040900be5f986dc805b195432e82f10ced00960018011000a005439a4017870e003a008c041189a0b24017801100b9005600b8015008e0b040c68007004a06642a84025800e003c14a81990aaa154c178855c802b16a40038017003a011c0078385004a272c38982c113820e2401f86dd09c2138c23b8485005a00541da804f02960ecc05080ab07de0b8414a80c10ca500561c38014805b10742b8402580be0086195800701aa1c4c0108047001e1e4c0128a77058210741f88cd7070e00b40184025800e1e4c21b834d0582107419e80cb0dfd008600380d5008e003c545838701821c4c1958a1314f2185c3c940178b52001c00b80250ab20634023800f13da0e1c060832b14662b1c01083cf049d00960038017003a003c2d48a8515d60e1c0434017802e16a43898aa6802f001c00b871314e5005e0038047001e06341fa8713070e03040a88a1d07960082007c007001e108c00b8b3b05b606641c54017800e108c0ca800f002e0b6c1c74017800e108c0ca838a801f001c00b82df0846066400782e305860fbc15680050006010c3c3878b0f221cec3bb80250089005e003842303320b8c007803b007a10f45e1800b002e00cc01b403d800e0b8c01e840d0f2500f60038423033200f4002404580620e24330865b0cea0bd4197876d01aa1ed2021c007000a065401ec18d0aad005e0038016806f0f34122403188361b72016c0070f26001410285ad031603c45098025002a035405e869c804b007402440218392153200bcb2d0015004e314862f073e18b2007c57d0772003c20483e8801f004c09e82db053a0a64007806d07ce0b3c18a837f0db60c32009c013174e108c00b8039053a03ac00cc0070331005e1b4802080272e9c06a8423002617d45fb8b5716de04942f680b10031004e58280690006001c06a80130526160420283b904d20f42009c01303721602009c007004a108c5d380170586008417282ad01aa0014009802d0062225444b888d083a0d640c686628063001c21180050062238c45e835f04fe00da018c365083a198c37b83910df100b600387930746226c47788890152063406d835b0bd6022c2de4013974e0354002802d0746004c0038793003a02a40188053091500c603082d50c1d00b601682d5174e035401889e9031a0ffc20e84050ced00c613f803112aa0d9401bc18d0c6d00c6230848b091a2bfc58b805516722a8a016c007174e03542298461091613c416a89c7150602a42bb4025800e108c0cc402181aa00c4058819f024a15142a4838d0a8500660038005032a021c29e4017800e2e9c06a84230c9e2cec14e8195007201a4058819f01e50056003810480270b544fa4011800e00bc02084230a2e016c56a8171011202ba003c08d000e01ec0098ae303e600b4002801519aa0dd401e8019006e0044051816f13d62a644eb40118032004c0f9801515c60dd4016800700f602d40108011009a104400b80250b6e16e42dd83dd13d9005e01b801315c60054208802d06ea0244003807b016a008402f80110642048c0ef82130456082c00b40378032004c00a8cd515c60dd401e8ccd000e07cc016800513de2aa45e78ac68033004c5718015082200b41ba8091000e01ec05a8ccd03e2008402f8011000a029c00c831f0642048c0ef8c8b046a084c2e885cf008601dc10581768033001c0168005014e004c00a8cd515c60dd401e81f300f602d466680210022013462982ad0686104401285b70b7216ec1ee89f713ba02144fd4015800e01ec0098c53055a2b8c1a184110042017c008802d000a00dc00a80b5024a006401289d913d227c4053809a804b00840088007009a01ec0168005014602da00cc00700f6004c0f98021005a00140528066802b004c00c81df082231e40168015032d006600980110042001c026807b0822017c095801900fe004c00a80bb000e07c4008879f1476265460a8a6c8033004c05d8434802b004c05d80d50822117400c8434800f005406a801319aa001c0f98037011a27cc13689f513d227642088cd6802b008416a8015007a004400381f103e600840168005004a01143cc89d713da26dc62080c2808b005401e8007002607c40f9802d000a01144dd89b3137a26e46668271137d01160088007002a1d540108025008a038c01e8013082207cc0e2822900a2333402589f713b6335c4fc404b800e00540128045009607b40374051807a00443aa802d000a276403c89f0804b0054012801315c600b402c805106fd016600a8013082207cc66680070105012e010802d000a004400380150eaa038c0e280970a2a08a401e801303e601e44ec89dd199a09bc4ef4045807a004c0f9802d000a273c3ce89d3139a333409a403d8022011200ac0250026104420c8ae3005a012c141815502a6053c0cb806b002a003c10e80930079012e01280130176104420c8021005a065c10a861303be169201ec0130822008402f8011025603841d640378e26004a012c013000e1044571845d0122006421a80bb0042) (ReplayFast.packedGroup 5 0x14040e5801280370c5c5838001062e10b40058321063a003c001851d16ea088c016822f00760902000c321085a03541b48bb916ca00bc02480030a3a0f1c00d8001007e17e2005c419059e0f0c01783c70015004e280803301ea015a005c00b00260c8c2fa401380160104216858118be0f4c009804f009601b2027c06b00d1012e00c80630139010602080191659004e20c800f0a3a08bc10f8224801710b462f800b0832003c28e84ed0446004c1178224802717dc20c851d009e00540818321064608cc034823900420634032400b885a160462f800b00de08ec03480430f3e063400982e3009501be216806b800e0e02005c0210082002a034c23b05c601d2033c0270276003c023803d0a5d0006038800080cb18bc17d862680c706b4018400181aa018c06a805f1652001c007851d0ad60004091852680c7001c030c0270a09017e003850c808f011c05a4019808e0062010c04700410016162800480830104002405d801e044a02dc00704c101660ea801480a70aac0294057880e005202ac00f08c5005e00b8aea8023004400a404f817e0052025c301002900fe007856e807b003c2b6403581aa00d201dc43d009500e600784a0806f003c2354033801e1192015c00f08a1005e0c680148003003c0238000802b001c019400f801e00a2008c65f0a09003e10780150022003c0134015841e0ba401582a100ad00461508011000a00540068168802b2e9400184028023000c282807d05d23382007cb09008e2eda003c003001e001c01e400f8022005409d80b30022001400b818d0042005400180070a5202a43a14007801e0e1c0038011007e0012003c0150022001401c8037001e001c09d80b5009e14a201bc2d5006e00e401d4037807200dc01c800f070e0ba4008802105de0dcc1fe80428073005409d8011007202d4002800f000e14a405480a30ea100e602a8711002a004409d80b300aa0ba401c850b00b600e400a813b001e0fdc02c809880b700e4174850b002a04ec08f809500b304e433d40558e26003c1c382d50efa00540088005003a0154598847d09120b5424184d1096a32fc0078385039205b42eb8b7f00b217bc3d94059802a04043c181a707da2b2a02ac2d50f45001e00380c080a7001c0b5400b800e002a00dc007003501460038080809f001c039404b800e0aca024c00702bd011600383048087001c3c9403f800e1dda01ec0070e7500ee003878c806f001c3c54033800e139a018c00703ed00be0038292805b001c0f54025800e064a010c007032900560018007004a008416f8379001e0b841f78011000a00541c2838701821c4c28783c90062)) (q (ReplayFast.packedGroup 4 0x6600a800f0a02144c01b850500c2004e1fc80a3008e14d2008c009001a000411b81210302035400980cf0021004e004800d002a00040c0801300ea00cc21582d703de06fc1fa80ad019e016402d401380020464219807f00aa32040264011802a140426785130a060a6c0ba40098002117c00c8009000208dc09085050056008c008818105a6033c00981b6801300240008015004e003c033803d008e006c29a81e503fa14aa00cc009000203dc00c801b802a009c007803d008e008405c4019800203dc005c00b036d004e0068509002a07bc5ae84c107420e140c48be28013000414380090016033c0db400b801a1424000818105a602b400a400980020a1c11b8027087a0034007818108660c3c01e80470a7214d41ab851f0a4614ec13a80310a590006000813b000e003c013803d008e14d429b83ab003214a2000c00700022d2c01283948003000c006801500020ab400582ff07f6042c27d80090051002e005800f0a3a00341c3822300260ddc01684ed09f6335c0144013802a00ac28481b70026085c1fa8021000a1af41c4841e802700540158509036e0fd40c486328017001c1d28003000213b4233800a800300042168007000613b41d2800b8a3a01d428080450025000621683170002006c3cf800b005b010c001840100ea) (q (ReplayFast.packedGroup 3 0x16003800900021014002805f0562144c0308ce9006900160048005055100261558009003e001c01b4009800210140038513002e0ac2000c007000208dc0908181002a003400480110032002c03a803308560b5c0df83f50035002e0008181001a004400a800b005600e401383f900420172005c001030200340088015001e002c16982d10026009a005c001046e048400680090022006400a81bf00161424013827f01d2028c230848d162e051409f834306aa04bc5888442801700540008237024200340048011003206fc1fc800b0036009a005c0110016008606780008037005400783110ad20794023837b036d) (ReplayFast.packedGroup 1 0x1c107800700060014004801d000210140294009800e0024000840500a200d42768ce900510026003802709d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17437 : (runProg 6 (evenMask 217) (s17437,get4 s17437 0) p17437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h72 h98 h103 h108 h116 h118 h123
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u92 := (R u123 (R u91 Z1382 91) 123)
  have u95 := (R u123 (R u91 Z1389 91) 123)
  have u83 := (R u123 (R u91 Z1391 91) 123)
  have u75 := (R u123 (R u91 Z1392 91) 123)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s17437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6777,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1224 u8 8),Z7493,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u52 Z2878 52),Z5116⟩,⟨⟨Z481,Z6924,Z481,Z481⟩,⟨Z1629,Z7665,Z1629,Z1629⟩,Z3355,Z5431⟩,⟨⟨Z700,Z7190,Z700,Z700⟩,Z2244,Z3757,(R (R Z5854 u115 115) u124 124)⟩,⟨⟨Z934,Z7368,Z934,Z934⟩,(R Z2486 u108 108),(R (R Z4845 u8 8) u72 72),(R u123 Z6420 123)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1357 u89 89) u92 92) u122 122),Z7534,(R (R (R Z1357 u89 89) u92 92) u122 122),(R (R (R Z1357 u89 89) u92 92) u122 122)⟩,(R Z3075 u59 59),Z5314⟩,⟨⟨Z574,Z6951,Z574,Z574⟩,⟨Z1765,Z7775,Z1765,Z1765⟩,Z3445,(R Z5478 u124 124)⟩,⟨⟨Z717,Z7221,Z717,Z717⟩,Z2371,Z3879,(R u123 Z5984 123)⟩,⟨⟨(R (R Z1066 u5 5) u53 53),Z7400,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,(R u52 Z2660 52),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u123 Z6572 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6849 u108 108),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1505,Z7570,Z1505,Z1505⟩,Z3266,(R Z5374 u107 107)⟩,⟨⟨Z648,Z6977,Z648,Z648⟩,⟨(R u52 Z1838 52),(R Z7818 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3521,Z5713⟩,⟨⟨(R Z799 u8 8),Z7270,(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R (R Z2434 u103 103) u107 107) u127 127),(R (R Z4761 u8 8) u72 72),(R u123 Z6072 123)⟩,⟨⟨Z1100,Z7425,Z1100,Z1100⟩,(R u118 Z2783 118),Z4948,Z6715⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z6876,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1536,Z7610,Z1536,Z1536⟩,Z3284,(R Z5398 u115 115)⟩,⟨⟨Z678,Z7015,Z678,Z678⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),Z3649,(R (R Z5780 u115 115) u124 124)⟩,⟨⟨(R (R (R Z878 u83 83) u89 89) u113 113),Z7314,(R (R (R Z878 u83 83) u89 89) u113 113),(R (R (R Z878 u83 83) u89 89) u113 113)⟩,Z2452,(R (R (R Z4798 u8 8) u72 72) u127 127),(R u123 Z6296 123)⟩,⟨⟨(R u118 Z1137 118),(R Z7461 u108 108),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R (R Z2827 u39 39) u53 53),Z5052,Z6753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6791,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1228,Z7503,Z1228,Z1228⟩,Z2893,Z5134⟩,⟨⟨Z489,Z6931,Z489,Z489⟩,⟨Z1652,Z7676,Z1652,Z1652⟩,Z3373,(R Z5438 u115 115)⟩,⟨⟨Z705,Z7200,Z705,Z705⟩,(R u101 Z2311 101),Z3799,(R (R Z5866 u115 115) u124 124)⟩,⟨⟨(R u52 Z1002 52),Z7372,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u52 Z2600 52),(R (R Z4852 u8 8) u72 72),(R u123 Z6464 123)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6812,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1455,Z7541,Z1455,Z1455⟩,(R Z3182 u54 54),Z5321⟩,⟨⟨Z583,Z6957,Z583,Z583⟩,⟨(R (R (R Z1814 u97 97) u103 103) u115 115),(R Z7781 u108 108),(R (R (R Z1814 u97 97) u103 103) u115 115),(R (R (R Z1814 u97 97) u103 103) u115 115)⟩,Z3469,Z5594⟩,⟨⟨Z721,Z7233,Z721,Z721⟩,(R Z2380 u102 102),(R (R Z4735 u8 8) u72 72),(R u123 (R Z6004 u108 108) 123)⟩,⟨⟨Z1073,Z7405,Z1073,Z1073⟩,(R u52 Z2664 52),(R (R (R (R Z4897 u8 8) u72 72) u115 115) u127 127),(R u123 (R Z6604 u108 108) 123)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6856 u108 108),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1509,Z7579,Z1509,Z1509⟩,Z3270,(R Z5379 u124 124)⟩,⟨⟨Z660,Z6986,Z660,Z660⟩,⟨(R u98 Z1857 98),Z7836,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3545,(R Z5735 u124 124)⟩,⟨⟨Z807,(R Z7277 u108 108),Z807,Z807⟩,Z2438,(R (R (R Z4765 u8 8) u72 72) u124 124),(R u123 Z6096 123)⟩,⟨⟨Z1107,Z7429,Z1107,Z1107⟩,(R u118 Z2790 118),(R Z4958 u107 107),Z6720⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6902,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1541,Z7618,Z1541,Z1541⟩,(R (R Z3312 u124 124) u127 127),(R Z5403 u115 115)⟩,⟨⟨Z682,(R Z7021 u108 108),Z682,Z682⟩,(R u98 Z2161 98),Z3691,(R (R Z5818 u107 107) u115 115)⟩,⟨⟨Z905,Z7334,Z905,Z905⟩,Z2463,(R (R Z4809 u8 8) u72 72),(R u123 Z6316 123)⟩,⟨⟨(R u118 Z1141 118),(R Z7468 u108 108),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R (R (R Z2853 u103 103) u115 115) u127 127),Z5078,Z6758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1248 u72 72),Z7507,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u118 Z2901 118),(R Z5183 u115 115)⟩,⟨⟨Z504,Z6937,Z504,Z504⟩,⟨(R (R Z1657 u92 92) u95 95),(R Z7712 u108 108),(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩,Z3412,Z5447⟩,⟨⟨Z709,Z7204,Z709,Z709⟩,Z2345,Z3823,(R Z5871 u127 127)⟩,⟨⟨(R (R Z1036 u83 83) u92 92),Z7383,(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,(R u52 Z2651 52),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u123 Z6488 123)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R Z7547 u108 108),(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,Z3200,Z5342⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R Z6964 u108 108),(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨(R u52 Z1824 52),(R Z7801 u108 108),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z3475,(R Z5626 u107 107)⟩,⟨⟨Z728,Z7246,Z728,Z728⟩,(R (R Z2403 u39 39) u45 45),(R (R Z4741 u8 8) u72 72),(R u123 Z6028 123)⟩,⟨⟨(R Z1091 u69 69),Z7412,(R Z1091 u69 69),(R Z1091 u69 69)⟩,(R u52 Z2668 52),(R (R (R Z4901 u8 8) u72 72) u124 124),(R u123 Z6628 123)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6862,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1514,(R Z7598 u108 108),Z1514,Z1514⟩,Z3274,Z5383⟩,⟨⟨(R Z670 u69 69),Z7003,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u38 (R u37 Z1907 37) 38),Z3550,(R Z5749 u127 127)⟩,⟨⟨Z815,Z7296,Z815,Z815⟩,Z2443,(R (R Z4789 u8 8) u72 72),(R u123 (R Z6208 u108 108) 123)⟩,⟨⟨(R u118 Z1125 118),Z7439,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u118 (R Z2800 u102 102) 118),(R Z5028 u127 127),Z6725⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z6909,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1550,Z7652,Z1550,Z1550⟩,Z3319,(R Z5408 u115 115)⟩,⟨⟨Z686,Z7029,Z686,Z686⟩,Z2226,Z3727,(R (R (R Z5829 u107 107) u115 115) u124 124)⟩,⟨⟨Z913,Z7338,Z913,Z913⟩,Z2470,(R (R Z4826 u8 8) u72 72),(R u123 Z6332 123)⟩,⟨⟨(R u71 Z1177 71),Z7474,(R u71 Z1177 71),(R u71 Z1177 71)⟩,(R u52 Z2864 52),Z5084,Z6765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1350,Z7520,Z1350,Z1350⟩,(R u57 Z2949 57),(R Z5189 u127 127)⟩,⟨⟨Z509,Z6944,Z509,Z509⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z7769 u108 108),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z3418,Z5460⟩,⟨⟨Z713,Z7210,Z713,Z713⟩,Z2359,Z3863,(R u123 Z5968 123)⟩,⟨⟨(R (R (R Z1040 u83 83) u92 92) u116 116),Z7391,(R (R (R Z1040 u83 83) u92 92) u116 116),(R (R (R Z1040 u83 83) u92 92) u116 116)⟩,(R u52 Z2655 52),(R (R (R (R Z4880 u8 8) u72 72) u107 107) u124 124),(R u123 (R Z6508 u108 108) 123)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z6827,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1501,Z7555,Z1501,Z1501⟩,Z3225,(R Z5368 u115 115)⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z6973,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u52 Z1828 52),Z7807,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3493,(R Z5633 u115 115)⟩,⟨⟨(R (R Z773 u75 75) u95 95),Z7260,(R (R Z773 u75 75) u95 95),(R (R Z773 u75 75) u95 95)⟩,(R (R (R Z2429 u103 103) u107 107) u127 127),(R (R Z4749 u8 8) u72 72),(R u123 Z6052 123)⟩,⟨⟨Z1095,Z7417,Z1095,Z1095⟩,(R u118 (R u101 Z2729 101) 118),Z4917,(R u123 Z6656 123)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6868 u108 108),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1529,Z7604,Z1529,Z1529⟩,Z3280,(R Z5390 u107 107)⟩,⟨⟨Z674,(R Z7009 u108 108),Z674,Z674⟩,(R (R Z2036 u8 8) u39 39),Z3642,(R (R Z5767 u107 107) u127 127)⟩,⟨⟨(R Z829 u72 72),Z7308,(R Z829 u72 72),(R Z829 u72 72)⟩,Z2447,(R (R (R Z4794 u8 8) u72 72) u115 115),(R u123 Z6260 123)⟩,⟨⟨(R u118 Z1131 118),Z7455,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u118 (R Z2805 u102 102) 118),(R (R Z5035 u107 107) u127 127),Z6748⟩⟩,⟨⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z6919,(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨Z1620,Z7658,Z1620,Z1620⟩,Z3337,(R Z5414 u127 127)⟩,⟨⟨Z690,Z7180,Z690,Z690⟩,Z2233,Z3752,(R (R Z5844 u115 115) u124 124)⟩,⟨⟨Z930,Z7351,Z930,Z930⟩,Z2481,(R (R Z4836 u8 8) u72 72),(R u123 Z6372 123)⟩,⟨⟨Z1201,Z7482,Z1201,Z1201⟩,Z2868,Z5091,Z6771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1225 u8 8),(R Z7494 u108 108),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u118 Z2887 118),Z5120⟩,⟨⟨Z482,(R Z6925 u108 108),Z482,Z482⟩,⟨Z1646,(R Z7667 u108 108),Z1646,Z1646⟩,Z3357,Z5432⟩,⟨⟨Z701,Z7191,Z701,Z701⟩,Z2248,Z3793,(R Z5857 u124 124)⟩,⟨⟨Z935,Z7369,Z935,Z935⟩,(R Z2487 u108 108),(R (R Z4847 u8 8) u72 72),(R u123 Z6428 123)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6807,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1358 u89 89) u122 122),Z7537,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,(R u57 Z3106 57),Z5316⟩,⟨⟨Z576,(R Z6952 u108 108),Z576,Z576⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z7776 u108 108),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z3446,(R (R Z5485 u107 107) u124 124)⟩,⟨⟨Z718,Z7230,Z718,Z718⟩,Z2374,Z3880,(R u123 Z5988 123)⟩,⟨⟨(R (R Z1067 u5 5) u53 53),Z7402,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,(R u52 Z2661 52),(R (R Z4890 u8 8) u72 72),(R u123 Z6580 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6850,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1506,(R Z7571 u108 108),Z1506,Z1506⟩,Z3267,Z5376⟩,⟨⟨Z654,Z6980,Z654,Z654⟩,⟨(R u98 Z1845 98),(R Z7822 u108 108),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3522,Z5721⟩,⟨⟨(R Z801 u8 8),Z7271,(R Z801 u8 8),(R Z801 u8 8)⟩,Z2435,(R (R Z4762 u8 8) u72 72),(R u123 (R Z6076 u108 108) 123)⟩,⟨⟨Z1101,Z7426,Z1101,Z1101⟩,(R u118 Z2784 118),(R Z4949 u124 124),Z6716⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6877,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1537,Z7611,Z1537,Z1537⟩,Z3304,(R Z5400 u124 124)⟩,⟨⟨Z679,(R Z7016 u108 108),Z679,Z679⟩,(R (R (R Z2061 u72 72) u102 102) u103 103),Z3651,(R Z5783 u124 124)⟩,⟨⟨Z883,Z7315,Z883,Z883⟩,Z2453,(R (R Z4802 u8 8) u72 72),(R u123 Z6300 123)⟩,⟨⟨Z1138,Z7462,Z1138,Z1138⟩,(R (R Z2829 u39 39) u53 53),(R Z5054 u124 124),Z6755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1232,Z7504,Z1232,Z1232⟩,Z2895,Z5151⟩,⟨⟨Z498,Z6932,Z498,Z498⟩,⟨(R (R Z1653 u92 92) u95 95),Z7680,(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩,Z3375,Z5439⟩,⟨⟨Z706,Z7201,Z706,Z706⟩,(R u101 Z2317 101),Z3818,(R (R (R Z5867 u115 115) u124 124) u127 127)⟩,⟨⟨(R u52 Z1005 52),Z7375,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u52 Z2648 52),(R (R Z4855 u8 8) u72 72),(R u123 (R Z6468 u108 108) 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1481,Z7544,Z1481,Z1481⟩,(R Z3184 u54 54),(R Z5322 u115 115)⟩,⟨⟨Z588,Z6958,Z588,Z588⟩,⟨(R (R (R (R Z1817 u97 97) u103 103) u107 107) u115 115),Z7785,(R (R (R (R Z1817 u97 97) u103 103) u107 107) u115 115),(R (R (R (R Z1817 u97 97) u103 103) u107 107) u115 115)⟩,Z3470,Z5596⟩,⟨⟨Z722,Z7236,Z722,Z722⟩,(R Z2381 u102 102),(R (R Z4736 u8 8) u72 72),(R u123 Z6008 123)⟩,⟨⟨Z1079,Z7406,Z1079,Z1079⟩,(R u52 Z2665 52),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u123 Z6608 123)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6857,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1511,Z7582,Z1511,Z1511⟩,Z3271,Z5380⟩,⟨⟨(R Z665 u69 69),Z6990,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1869 u108 108) u116 116),Z7842,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3546,(R Z5737 u127 127)⟩,⟨⟨Z809,Z7278,Z809,Z809⟩,Z2440,(R (R (R Z4767 u8 8) u72 72) u127 127),(R u123 Z6100 123)⟩,⟨⟨Z1109,Z7432,Z1109,Z1109⟩,(R u118 Z2792 118),(R Z4963 u124 124),Z6722⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z6903,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1542,Z7621,Z1542,Z1542⟩,(R (R Z3313 u124 124) u127 127),Z5404⟩,⟨⟨Z683,Z7022,Z683,Z683⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3692,(R (R Z5820 u107 107) u124 124)⟩,⟨⟨Z906,Z7335,Z906,Z906⟩,Z2464,(R (R (R Z4810 u8 8) u72 72) u124 124),(R u123 Z6320 123)⟩,⟨⟨Z1142,(R Z7469 u108 108),Z1142,Z1142⟩,(R (R Z2855 u103 103) u115 115),Z5081,Z6759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1250 u72 72),Z7510,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2905,(R (R Z5184 u115 115) u124 124)⟩,⟨⟨Z506,Z6938,Z506,Z506⟩,⟨(R Z1658 u92 92),(R Z7716 u108 108),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z3413,Z5450⟩,⟨⟨Z710,Z7206,Z710,Z710⟩,(R Z2352 u45 45),Z3824,(R (R Z5872 u124 124) u127 127)⟩,⟨⟨(R (R (R Z1037 u83 83) u92 92) u116 116),Z7386,(R (R (R Z1037 u83 83) u92 92) u116 116),(R (R (R Z1037 u83 83) u92 92) u116 116)⟩,(R u52 Z2652 52),(R (R (R Z4867 u8 8) u72 72) u127 127),(R u123 Z6492 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6822 u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z7550 u108 108),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u118 Z3204 118),Z5348⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z6965,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨Z1825,(R Z7802 u108 108),Z1825,Z1825⟩,Z3488,(R (R Z5627 u107 107) u115 115)⟩,⟨⟨(R u71 Z752 71),Z7257,(R u71 Z752 71),(R u71 Z752 71)⟩,(R (R Z2404 u39 39) u45 45),(R (R Z4744 u8 8) u72 72),(R u123 Z6040 123)⟩,⟨⟨(R Z1092 u69 69),Z7414,(R Z1092 u69 69),(R Z1092 u69 69)⟩,(R u52 Z2670 52),(R (R (R (R Z4902 u8 8) u72 72) u124 124) u127 127),(R u123 (R Z6632 u108 108) 123)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6863 u108 108),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1515,Z7599,Z1515,Z1515⟩,Z3275,(R Z5385 u115 115)⟩,⟨⟨Z671,Z7004,Z671,Z671⟩,(R u38 (R u37 Z1909 37) 38),Z3613,(R Z5750 u124 124)⟩,⟨⟨Z819,Z7299,Z819,Z819⟩,Z2444,(R (R Z4790 u8 8) u72 72),(R u123 Z6212 123)⟩,⟨⟨(R u118 Z1128 118),Z7442,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u118 (R Z2802 u102 102) 118),(R (R Z5031 u107 107) u115 115),Z6726⟩⟩,⟨⟨⟨Z406,(R Z6910 u108 108),Z406,Z406⟩,⟨(R u27 Z1560 27),(R Z7653 u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z3320,(R (R Z5409 u115 115) u124 124)⟩,⟨⟨Z687,Z7036,Z687,Z687⟩,Z2227,Z3729,(R (R Z5830 u107 107) u115 115)⟩,⟨⟨Z918,Z7344,Z918,Z918⟩,Z2475,(R (R Z4827 u8 8) u72 72),(R u123 Z6344 123)⟩,⟨⟨(R u71 Z1184 71),Z7477,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u52 Z2865 52),(R Z5085 u124 124),Z6767⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6801,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1354 u89 89) u92 92),Z7531,(R (R Z1354 u89 89) u92 92),(R (R Z1354 u89 89) u92 92)⟩,(R u52 Z3066 52),(R Z5190 u124 124)⟩,⟨⟨Z510,Z6945,Z510,Z510⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7770,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z3437,Z5462⟩,⟨⟨Z714,Z7215,Z714,Z714⟩,Z2362,Z3866,(R u123 Z5972 123)⟩,⟨⟨Z1042,Z7397,Z1042,Z1042⟩,(R u52 Z2656 52),(R (R (R Z4884 u8 8) u72 72) u115 115),(R u123 Z6512 123)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6833,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1502,Z7556,Z1502,Z1502⟩,(R Z3233 u59 59),Z5369⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z6974,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u52 Z1835 52),Z7810,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z3495,(R Z5635 u124 124)⟩,⟨⟨Z777,(R Z7265 u108 108),Z777,Z777⟩,(R (R Z2430 u103 103) u107 107),(R (R (R Z4750 u8 8) u72 72) u127 127),(R u123 Z6056 123)⟩,⟨⟨Z1096,Z7418,Z1096,Z1096⟩,(R u118 (R u101 Z2736 101) 118),(R Z4920 u127 127),(R u123 Z6672 123)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6869,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1530,(R Z7605 u108 108),Z1530,Z1530⟩,Z3281,(R (R Z5392 u107 107) u115 115)⟩,⟨⟨Z675,Z7010,Z675,Z675⟩,Z2054,Z3644,(R Z5774 u115 115)⟩,⟨⟨Z830,Z7311,Z830,Z830⟩,Z2448,(R (R Z4795 u8 8) u72 72),(R u123 Z6264 123)⟩,⟨⟨(R u118 Z1134 118),Z7456,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2806,(R Z5047 u115 115),Z6750⟩⟩,⟨⟨⟨Z459,Z6920,Z459,Z459⟩,⟨Z1621,(R Z7660 u108 108),Z1621,Z1621⟩,Z3351,(R Z5415 u124 124)⟩,⟨⟨Z691,(R Z7181 u108 108),Z691,Z691⟩,Z2235,Z3753,(R Z5847 u124 124)⟩,⟨⟨Z931,Z7362,Z931,Z931⟩,(R Z2482 u108 108),(R (R Z4838 u8 8) u72 72),(R u123 (R Z6376 u108 108) 123)⟩,⟨⟨Z1208,Z7488,Z1208,Z1208⟩,Z2869,Z5092,(R Z6772 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1226 u8 8),Z7495,(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u118 Z2888 118),Z5123⟩,⟨⟨Z484,Z6926,Z484,Z484⟩,⟨Z1647,(R Z7671 u108 108),Z1647,Z1647⟩,Z3359,(R Z5435 u107 107)⟩,⟨⟨Z702,Z7194,Z702,Z702⟩,Z2249,Z3794,(R (R Z5863 u115 115) u124 124)⟩,⟨⟨Z989,(R Z7370 u108 108),Z989,Z989⟩,Z2541,(R (R Z4850 u8 8) u72 72),(R u123 Z6452 123)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1404 27),(R Z7539 u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z3158,Z5317⟩,⟨⟨Z578,Z6953,Z578,Z578⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z7777 u108 108),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z3447,(R Z5505 u127 127)⟩,⟨⟨Z719,(R Z7231 u108 108),Z719,Z719⟩,(R Z2376 u102 102),Z3881,(R u123 Z5996 123)⟩,⟨⟨Z1070,Z7403,Z1070,Z1070⟩,(R u52 Z2662 52),(R (R (R Z4894 u8 8) u72 72) u115 115),(R u123 Z6584 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6851,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1507,Z7572,Z1507,Z1507⟩,Z3268,(R Z5377 u115 115)⟩,⟨⟨Z656,Z6983,Z656,Z656⟩,⟨(R u98 Z1848 98),(R Z7826 u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3524,(R (R Z5727 u107 107) u115 115)⟩,⟨⟨(R Z803 u8 8),(R Z7272 u108 108),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2436,(R (R (R Z4763 u8 8) u72 72) u115 115),(R u123 Z6080 123)⟩,⟨⟨Z1103,(R Z7427 u108 108),Z1103,Z1103⟩,(R u118 Z2786 118),Z4953,Z6717⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6883,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1539,(R Z7612 u108 108),Z1539,Z1539⟩,Z3305,Z5401⟩,⟨⟨Z680,(R Z7017 u108 108),Z680,Z680⟩,Z2117,Z3689,(R (R Z5787 u124 124) u127 127)⟩,⟨⟨Z896,Z7324,Z896,Z896⟩,Z2454,(R (R (R Z4805 u8 8) u72 72) u107 107),(R u123 Z6304 123)⟩,⟨⟨(R u118 Z1139 118),Z7466,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R (R Z2830 u39 39) u53 53),(R (R Z5055 u124 124) u127 127),Z6756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z6793,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1236,(R Z7505 u108 108),Z1236,Z1236⟩,(R u118 Z2899 118),(R Z5154 u124 124)⟩,⟨⟨Z500,Z6934,Z500,Z500⟩,⟨(R (R Z1654 u92 92) u95 95),Z7699,(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,Z3376,Z5441⟩,⟨⟨Z707,Z7202,Z707,Z707⟩,(R (R Z2325 u105 105) u125 125),Z3820,(R Z5869 u124 124)⟩,⟨⟨(R u52 Z1008 52),Z7376,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u52 Z2649 52),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u123 Z6472 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1494 u89 89) u95 95),Z7545,(R (R Z1494 u89 89) u95 95),(R (R Z1494 u89 89) u95 95)⟩,(R u118 Z3198 118),Z5323⟩,⟨⟨Z602,Z6962,Z602,Z602⟩,⟨Z1818,(R Z7797 u108 108),Z1818,Z1818⟩,Z3471,Z5606⟩,⟨⟨Z723,Z7239,Z723,Z723⟩,Z2382,(R (R Z4737 u8 8) u72 72),(R u123 Z6012 123)⟩,⟨⟨Z1081,Z7409,Z1081,Z1081⟩,(R u52 Z2666 52),(R (R Z4899 u8 8) u72 72),(R u123 Z6612 123)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6858,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1512,Z7586,Z1512,Z1512⟩,Z3272,(R Z5381 u127 127)⟩,⟨⟨(R Z666 u69 69),Z7001,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 Z1901 101),Z3547,(R Z5747 u124 124)⟩,⟨⟨Z810,Z7281,Z810,Z810⟩,Z2441,(R (R Z4784 u8 8) u72 72),(R u123 Z6176 123)⟩,⟨⟨Z1112,Z7435,Z1112,Z1112⟩,(R u118 Z2794 118),(R Z5016 u115 115),Z6723⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z6906,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1547,Z7622,Z1547,Z1547⟩,(R Z3316 u124 124),(R Z5405 u124 124)⟩,⟨⟨Z684,Z7025,Z684,Z684⟩,Z2175,Z3694,(R (R Z5822 u107 107) u127 127)⟩,⟨⟨Z908,(R Z7336 u108 108),Z908,Z908⟩,Z2465,(R (R Z4811 u8 8) u72 72),(R u123 (R Z6324 u108 108) 123)⟩,⟨⟨Z1148,(R Z7472 u108 108),Z1148,Z1148⟩,(R (R (R Z2858 u103 103) u115 115) u127 127),Z5082,Z6762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6798,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1253 u72 72),Z7513,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R Z2910 u116 116),(R Z5187 u124 124)⟩,⟨⟨Z507,(R Z6939 u108 108),Z507,Z507⟩,⟨(R u98 Z1752 98),Z7718,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z3415,Z5452⟩,⟨⟨Z711,Z7207,Z711,Z711⟩,Z2356,Z3825,(R u123 Z5956 123)⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z7387,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,(R u52 Z2653 52),(R (R (R Z4876 u8 8) u72 72) u107 107),(R u123 Z6500 123)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6823,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z7551 u108 108),(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,(R (R Z3207 u122 122) u125 125),Z5353⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z6966,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u52 Z1826 52),Z7803,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z3489,(R (R Z5629 u107 107) u124 124)⟩,⟨⟨(R u71 Z759 71),(R Z7258 u108 108),(R u71 Z759 71),(R u71 Z759 71)⟩,(R (R Z2406 u39 39) u45 45),(R (R Z4747 u8 8) u72 72),(R u123 Z6044 123)⟩,⟨⟨(R Z1093 u69 69),Z7415,(R Z1093 u69 69),(R Z1093 u69 69)⟩,(R u52 Z2671 52),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u123 (R Z6636 u108 108) 123)⟩⟩,⟨⟨⟨Z177,(R Z6864 u108 108),Z177,Z177⟩,⟨Z1517,Z7600,Z1517,Z1517⟩,Z3277,Z5386⟩,⟨⟨Z672,Z7007,Z672,Z672⟩,(R u38 (R u37 Z1914 37) 38),Z3619,(R (R Z5751 u124 124) u127 127)⟩,⟨⟨Z822,(R Z7300 u108 108),Z822,Z822⟩,Z2445,(R (R (R Z4791 u8 8) u72 72) u107 107),(R u123 Z6236 123)⟩,⟨⟨Z1129,Z7453,Z1129,Z1129⟩,(R u118 (R Z2803 u102 102) 118),(R Z5032 u107 107),Z6729⟩⟩,⟨⟨⟨(R u1 Z411 1),Z6911,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1571 27),Z7654,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z3321,(R (R Z5411 u115 115) u127 127)⟩,⟨⟨Z688,Z7173,Z688,Z688⟩,Z2229,Z3742,(R (R (R Z5831 u107 107) u115 115) u127 127)⟩,⟨⟨Z922,(R Z7346 u108 108),Z922,Z922⟩,Z2476,(R (R (R Z4833 u8 8) u72 72) u115 115),(R u123 Z6348 123)⟩,⟨⟨(R u71 Z1190 71),Z7478,(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R u52 Z2866 52),Z5089,Z6768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6804,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1355 u89 89) u92 92) u122 122),(R Z7532 u108 108),(R (R (R Z1355 u89 89) u92 92) u122 122),(R (R (R Z1355 u89 89) u92 92) u122 122)⟩,(R u52 Z3069 52),(R (R Z5191 u124 124) u127 127)⟩,⟨⟨Z511,Z6947,Z511,Z511⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7771,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z3441,Z5469⟩,⟨⟨Z715,Z7216,Z715,Z715⟩,Z2367,Z3868,(R u123 Z5976 123)⟩,⟨⟨(R Z1063 u5 5),Z7398,(R Z1063 u5 5),(R Z1063 u5 5)⟩,(R u52 Z2657 52),(R (R Z4885 u8 8) u72 72),(R u123 Z6516 123)⟩⟩,⟨⟨⟨Z88,Z6837,Z88,Z88⟩,⟨Z1503,Z7559,Z1503,Z1503⟩,Z3264,(R Z5370 u124 124)⟩,⟨⟨Z645,(R Z6975 u108 108),Z645,Z645⟩,⟨Z1836,Z7811,Z1836,Z1836⟩,Z3517,(R Z5643 u115 115)⟩,⟨⟨Z793,Z7266,Z793,Z793⟩,(R (R Z2432 u103 103) u127 127),(R (R Z4752 u8 8) u72 72),(R u123 Z6060 123)⟩,⟨⟨Z1097,Z7421,Z1097,Z1097⟩,(R u101 Z2742 101),Z4945,(R u123 Z6688 123)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6872,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1533,Z7606,Z1533,Z1533⟩,Z3282,(R Z5393 u107 107)⟩,⟨⟨Z676,Z7011,Z676,Z676⟩,(R (R Z2058 u102 102) u103 103),Z3645,(R Z5776 u124 124)⟩,⟨⟨(R u1 Z836 1),Z7312,(R u1 Z836 1),(R u1 Z836 1)⟩,Z2449,(R (R (R Z4796 u8 8) u72 72) u124 124),(R u123 (R Z6268 u108 108) 123)⟩,⟨⟨Z1135,Z7459,Z1135,Z1135⟩,Z2811,(R (R Z5048 u115 115) u124 124),Z6751⟩⟩,⟨⟨⟨Z471,Z6921,Z471,Z471⟩,⟨Z1622,Z7661,Z1622,Z1622⟩,Z3352,(R (R Z5416 u124 124) u127 127)⟩,⟨⟨Z698,Z7182,Z698,Z698⟩,Z2239,Z3754,(R Z5849 u127 127)⟩,⟨⟨Z932,Z7364,Z932,Z932⟩,(R Z2483 u108 108),(R (R (R Z4841 u8 8) u72 72) u107 107),(R u123 Z6380 123)⟩,⟨⟨Z1216,Z7489,Z1216,Z1216⟩,(R u52 Z2876 52),Z5098,Z6773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6785,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1227 u8 8),Z7499,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u118 Z2889 118),Z5127⟩,⟨⟨Z485,Z6930,Z485,Z485⟩,⟨Z1648,Z7673,Z1648,Z1648⟩,Z3372,Z5436⟩,⟨⟨Z704,Z7196,Z704,Z704⟩,(R u101 Z2304 101),Z3795,(R (R Z5865 u115 115) u127 127)⟩,⟨⟨Z1001,Z7371,Z1001,Z1001⟩,(R u118 (R u98 Z2586 98) 118),(R (R (R Z4851 u8 8) u72 72) u107 107),(R u123 Z6460 123)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6811 u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1447,Z7540,Z1447,Z1447⟩,Z3181,Z5318⟩,⟨⟨Z580,Z6954,Z580,Z580⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7780 u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z3449,Z5587⟩,⟨⟨Z720,Z7232,Z720,Z720⟩,(R Z2379 u102 102),(R (R Z4733 u8 8) u72 72),(R u123 Z6000 123)⟩,⟨⟨Z1072,(R Z7404 u108 108),Z1072,Z1072⟩,(R u52 Z2663 52),(R (R (R (R Z4895 u8 8) u72 72) u115 115) u124 124),(R u123 Z6596 123)⟩⟩,⟨⟨⟨Z141,Z6854,Z141,Z141⟩,⟨Z1508,Z7576,Z1508,Z1508⟩,Z3269,Z5378⟩,⟨⟨Z657,(R Z6985 u108 108),Z657,Z657⟩,⟨Z1851,(R Z7832 u108 108),Z1851,Z1851⟩,Z3525,Z5734⟩,⟨⟨Z806,(R Z7276 u108 108),Z806,Z806⟩,Z2437,(R (R Z4764 u8 8) u72 72),(R u123 Z6084 123)⟩,⟨⟨Z1106,Z7428,Z1106,Z1106⟩,(R u118 Z2788 118),Z4957,Z6719⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6901,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1540,(R Z7616 u108 108),Z1540,Z1540⟩,(R (R Z3311 u124 124) u127 127),(R Z5402 u127 127)⟩,⟨⟨Z681,(R Z7020 u108 108),Z681,Z681⟩,Z2130,Z3690,Z5798⟩,⟨⟨Z904,Z7326,Z904,Z904⟩,Z2455,(R (R Z4806 u8 8) u72 72),(R u123 Z6308 123)⟩,⟨⟨(R u118 Z1140 118),Z7467,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2836,Z5076,(R Z6757 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1238,Z7506,Z1238,Z1238⟩,(R u118 Z2900 118),(R Z5180 u124 124)⟩,⟨⟨Z501,Z6935,Z501,Z501⟩,⟨(R (R Z1655 u92 92) u95 95),Z7703,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,Z3378,Z5443⟩,⟨⟨Z708,Z7203,Z708,Z708⟩,Z2329,Z3821,(R (R Z5870 u124 124) u127 127)⟩,⟨⟨Z1027,(R Z7377 u108 108),Z1027,Z1027⟩,(R u52 Z2650 52),(R (R Z4857 u8 8) u72 72),(R u123 Z6476 123)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6820,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z7546 u108 108),(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,(R u118 Z3199 118),(R Z5324 u124 124)⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z6963,(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨Z1823,(R Z7798 u108 108),Z1823,Z1823⟩,Z3472,(R Z5612 u115 115)⟩,⟨⟨Z724,Z7242,Z724,Z724⟩,Z2388,(R (R Z4740 u8 8) u72 72),(R u123 Z6024 123)⟩,⟨⟨(R Z1089 u69 69),Z7411,(R Z1089 u69 69),(R Z1089 u69 69)⟩,(R u52 Z2667 52),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u123 Z6624 123)⟩⟩,⟨⟨⟨Z165,Z6861,Z165,Z165⟩,⟨Z1513,Z7597,Z1513,Z1513⟩,Z3273,(R Z5382 u107 107)⟩,⟨⟨(R Z669 u69 69),(R Z7002 u108 108),(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z3548,Z5748⟩,⟨⟨Z813,Z7282,Z813,Z813⟩,Z2442,(R (R Z4787 u8 8) u72 72),(R u123 Z6204 123)⟩,⟨⟨Z1122,Z7438,Z1122,Z1122⟩,(R u118 Z2797 118),Z5027,(R Z6724 u108 108)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z6908,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1548,Z7625,Z1548,Z1548⟩,Z3317,(R Z5407 u127 127)⟩,⟨⟨Z685,Z7026,Z685,Z685⟩,Z2224,Z3696,(R (R Z5828 u107 107) u115 115)⟩,⟨⟨Z909,Z7337,Z909,Z909⟩,Z2469,(R (R (R Z4812 u8 8) u72 72) u127 127),(R u123 Z6328 123)⟩,⟨⟨Z1152,(R Z7473 u108 108),Z1152,Z1152⟩,Z2859,(R Z5083 u115 115),Z6763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6799 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1324,Z7516,Z1324,Z1324⟩,(R u57 Z2915 57),Z5188⟩,⟨⟨Z508,Z6940,Z508,Z508⟩,⟨(R u98 Z1754 98),Z7721,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z3417,Z5457⟩,⟨⟨Z712,Z7209,Z712,Z712⟩,Z2358,Z3854,(R u123 Z5964 123)⟩,⟨⟨(R (R (R Z1039 u83 83) u92 92) u116 116),Z7390,(R (R (R Z1039 u83 83) u92 92) u116 116),(R (R (R Z1039 u83 83) u92 92) u116 116)⟩,(R u52 Z2654 52),(R (R (R (R Z4878 u8 8) u72 72) u107 107) u115 115),(R u123 Z6504 123)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1500,Z7552,Z1500,Z1500⟩,Z3219,Z5366⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z6969,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1827,Z7806,Z1827,Z1827⟩,Z3491,Z5632⟩,⟨⟨(R u71 Z765 71),Z7259,(R u71 Z765 71),(R u71 Z765 71)⟩,Z2412,(R (R (R Z4748 u8 8) u72 72) u124 124),(R u123 Z6048 123)⟩,⟨⟨(R Z1094 u69 69),(R Z7416 u108 108),(R Z1094 u69 69),(R Z1094 u69 69)⟩,(R u52 Z2672 52),(R Z4916 u115 115),(R u123 (R Z6652 u108 108) 123)⟩⟩,⟨⟨⟨Z187,(R Z6867 u108 108),Z187,Z187⟩,⟨Z1518,Z7603,Z1518,Z1518⟩,Z3279,(R Z5387 u124 124)⟩,⟨⟨Z673,Z7008,Z673,Z673⟩,Z2011,Z3620,(R Z5752 u127 127)⟩,⟨⟨(R Z827 u72 72),Z7301,(R Z827 u72 72),(R Z827 u72 72)⟩,Z2446,(R (R Z4793 u8 8) u72 72),(R u123 Z6248 123)⟩,⟨⟨(R u118 Z1130 118),(R Z7454 u108 108),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R u118 (R Z2804 u102 102) 118),(R Z5034 u107 107),Z6730⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6917,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,Z7655,Z1606,Z1606⟩,Z3326,(R Z5412 u124 124)⟩,⟨⟨Z689,Z7177,Z689,Z689⟩,Z2230,Z3750,(R Z5840 u124 124)⟩,⟨⟨Z924,Z7347,Z924,Z924⟩,Z2477,(R (R Z4834 u8 8) u72 72),(R u123 Z6356 123)⟩,⟨⟨(R (R Z1196 u83 83) u95 95),Z7481,(R (R Z1196 u83 83) u95 95),(R (R Z1196 u83 83) u95 95)⟩,Z2867,Z5090,Z6770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1356 u89 89) u92 92) u122 122),Z7533,(R (R (R Z1356 u89 89) u92 92) u122 122),(R (R (R Z1356 u89 89) u92 92) u122 122)⟩,(R u52 Z3072 52),(R Z5192 u127 127)⟩,⟨⟨Z565,Z6950,Z565,Z565⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7774,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z3443,(R Z5473 u107 107)⟩,⟨⟨Z716,Z7219,Z716,Z716⟩,Z2368,Z3873,(R u123 Z5980 123)⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z7399,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,(R u52 Z2658 52),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u123 Z6532 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6848,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1504,Z7569,Z1504,Z1504⟩,Z3265,(R Z5372 u127 127)⟩,⟨⟨Z647,Z6976,Z647,Z647⟩,⟨(R u52 Z1837 52),Z7817,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3519,Z5661⟩,⟨⟨(R Z798 u8 8),Z7267,(R Z798 u8 8),(R Z798 u8 8)⟩,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R Z4757 u8 8) u72 72),(R u123 Z6068 123)⟩,⟨⟨Z1098,Z7422,Z1098,Z1098⟩,(R u118 Z2780 118),(R Z4947 u115 115),Z6714⟩⟩,⟨⟨⟨Z247,Z6873,Z247,Z247⟩,⟨Z1534,Z7607,Z1534,Z1534⟩,Z3283,(R (R Z5394 u107 107) u124 124)⟩,⟨⟨Z677,Z7014,Z677,Z677⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),Z3647,(R Z5779 u115 115)⟩,⟨⟨(R u65 Z862 65),(R Z7313 u108 108),(R u65 Z862 65),(R u65 Z862 65)⟩,Z2451,(R (R Z4797 u8 8) u72 72),(R u123 Z6272 123)⟩,⟨⟨(R u118 Z1136 118),Z7460,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z2815,(R Z5051 u124 124),Z6752⟩⟩,⟨⟨⟨Z480,Z6923,Z480,Z480⟩,⟨Z1626,Z7662,Z1626,Z1626⟩,Z3353,(R Z5417 u127 127)⟩,⟨⟨Z699,Z7189,Z699,Z699⟩,Z2242,Z3756,(R (R Z5851 u124 124) u127 127)⟩,⟨⟨Z933,Z7365,Z933,Z933⟩,(R Z2484 u108 108),(R (R (R Z4844 u8 8) u72 72) u115 115),(R u123 Z6416 123)⟩,⟨⟨Z1219,Z7492,Z1219,Z1219⟩,(R u52 Z2877 52),Z5115,Z6774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17437 ok17437)
