import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s14091 : Store4 := (node (node (node (node (node (lf 57349) (lf 105016045559979) (lf 1657395039200723048) (lf 7084360458003596869660)) (node (lf 1253401) (lf 1630279) (lf 141304224768221) (lf 8855473093253559795784)) (node (lf 55528894308389) (lf 139103322218709) (lf 3260685) (lf 14898937864)) (node (lf 16040452267) (lf 131407277777063) (lf 6346382606463792283672) (lf 14765293604))) (node (node (lf 172037) (lf 33539064504349) (lf 2007219) (lf 8855473075661373751336)) (node (lf 120409073901723) (lf 5839151123) (lf 9445872510601273245884) (lf 9372081019704308629600)) (node (lf 15503532199) (lf 122610245099679) (lf 3195173) (lf 103364025614356)) (node (lf 434227) (lf 66527500738601) (lf 7379472332187444281368) (lf 130853293113386))) (node (node (lf 9740205152083657170948) (lf 139100906021037) (lf 16980549845) (lf 8412724198492798189612)) (node (lf 103914386186389) (lf 122609976631495) (lf 70927023743073) (lf 11408924714)) (node (lf 1342097980676988962) (lf 17181712604) (lf 3424567) (lf 93468823470106)) (node (lf 9002857885867424759956) (lf 16846266603) (lf 9150449835259330035736) (lf 14898937944))) (node (node (lf 83418980840616371656237074) (lf 17114325151) (lf 1153058410315284712) (lf 9150593965840568942644)) (node (lf 14966841503) (lf 66526426865689) (lf 9482770506746634698944) (lf 2023660)) (node (lf 15906218155) (lf 15369789605) (lf 3424613) (lf 720928)) (node (lf 4362543157) (lf 1135037413930598572) (lf 8486511163792654336024) (lf 140753058660456)))) (node (node (node (lf 1161947396767268868) (lf 105015911211163) (lf 16175194349) (lf 6420241649148895789096)) (node (lf 48929945329673) (lf 117661167575174) (lf 141304224719069) (lf 8265105231896812109908)) (node (lf 88255274414894044026257412) (lf 1135030266232520916) (lf 3195157) (lf 17180917768)) (node (lf 1433769) (lf 9076870068535266394310) (lf 8264843990133075312664) (lf 130852890460196))) (node (node (lf 1220741) (lf 35738221977645) (lf 2056371) (lf 6862999537914772619308)) (node (lf 981886983818403986) (lf 14698569875) (lf 9445881521099734106334) (lf 9372081032898448162936)) (node (lf 8486285992611741450374) (lf 1008928926708973726) (lf 3375401) (lf 9932832788)) (node (lf 1532083) (lf 66527500509225) (lf 9297933715856727310360) (lf 14765490236))) (node (node (lf 11678236806) (lf 9298023808194401697964) (lf 991351) (lf 9371954890327439704108)) (node (lf 103364630364308) (lf 1108003719927611542) (lf 70926889590881) (lf 16577429564)) (node (lf 837765199746654370) (lf 15772475619) (lf 3162439) (lf 10335485978)) (node (lf 93696104730989123072213014) (lf 16040943787) (lf 9150485864056349065240) (lf 17180917848))) (node (node (lf 7822122132367603810436) (lf 12953575613) (lf 1153058410315186360) (lf 9371954898024021098554)) (node (lf 10625756967207516225564) (lf 14967087323) (lf 3195139) (lf 17181892736)) (node (lf 15906349229) (lf 16443580645) (lf 3408241) (lf 1933344)) (node (lf 8120639529) (lf 69826572574767) (lf 9371954879332323426328) (lf 8120639529)))) (node (node (node (lf 1204359) (lf 9224218816401005428890) (lf 17248952557) (lf 9150359772062875484200)) (node (lf 12349284502) (lf 57730333745223) (lf 139104664527069) (lf 9150666041026793046100)) (node (lf 6641602578041397330052) (lf 1135030266232471708) (lf 3195163) (lf 9932374036)) (node (lf 12953428137) (lf 1908841) (lf 7379454317788934766616) (lf 8781496949281563050026))) (node (node (lf 1237127) (lf 68723839311917) (lf 2007157) (lf 9150395803058917769260)) (node (lf 2214830107) (lf 121510330785941) (lf 9408965512754617893054) (lf 16577101844)) (node (lf 11342766245) (lf 70925010329689) (lf 3195179) (lf 15838904340)) (node (lf 33538930286613) (lf 136905372803303) (lf 7379508360984463310872) (lf 13288276038))) (node (node (lf 10403094675) (lf 4228243487) (lf 2040055) (lf 8265006131814288850990)) (node (lf 120958896808084) (lf 48934106603545) (lf 70926889394241) (lf 2023512)) (node (lf 1053944579064422562) (lf 1876069) (lf 3342663) (lf 15838953498)) (node (lf 1515671) (lf 132507057873125) (lf 9150539907251877609496) (lf 15973711982))) (node (node (lf 7822230220957885309060) (lf 17248559289) (lf 16980598971) (lf 8855446067257749012544)) (node (lf 11208532131) (lf 14967070931) (lf 3211529) (lf 262152)) (node (lf 61027123585067) (lf 16443547813) (lf 3252619) (lf 93469494558756)) (node (lf 16711622837) (lf 140203773485231) (lf 9372062965723380514840) (lf 16711622837)))) (node (node (node (lf 1089541) (lf 35738222026797) (lf 1007715) (lf 8855337967672552390696)) (node (lf 1270046982769180699) (lf 15638012103) (lf 9445872513900345131228) (lf 9298240000213807661152)) (node (lf 8412526040113556504708) (lf 1576312652513853470) (lf 3211553) (lf 90169885884436)) (node (lf 1581225) (lf 66527500755017) (lf 9150341748868272947224) (lf 14765342762))) (node (node (lf 9740205143286557491204) (lf 106115557187741) (lf 16712114405) (lf 9297996777246626889772)) (node (lf 2214830101) (lf 134705007206549) (lf 70927023841345) (lf 2023456)) (node (lf 128105521160357) (lf 141302345490653) (lf 3440943) (lf 1062971567783002132)) (node (lf 103915996881045) (lf 136904835670185) (lf 9297969744653746339864) (lf 15839313990))) (node (node (lf 1220629) (lf 12819325103) (lf 2039929) (lf 8265006135112823734324)) (node (lf 10671579287) (lf 66526963769429) (lf 70926084087873) (lf 16577708126)) (node (lf 4094009387) (lf 130307766132963) (lf 3244383) (lf 129753378226208)) (node (lf 1564839) (lf 139104127590573) (lf 9150548914451132366872) (lf 130856782774366))) (node (node (lf 10671546515) (lf 15302557896) (lf 16846250171) (lf 9150666030031676768320)) (node (lf 8338730055520019054755) (lf 16846119067) (lf 3326217) (lf 12616957960)) (node (lf 16040452267) (lf 61029808136231) (lf 3219847) (lf 8781496945983028166692)) (node (lf 16711622809) (lf 1144046262788341934) (lf 6641602571436743295004) (lf 16711622809))))) (node (node (node (node (lf 155653) (lf 105016045559963) (lf 202318730371176) (lf 7084387479601361141788)) (node (lf 18143619768329) (lf 1468229559387750471) (lf 139105067180221) (lf 9150620998433449492552)) (node (lf 55528894341157) (lf 123709890928797) (lf 3293453) (lf 15570108424)) (node (lf 16040583343) (lf 128108608413863) (lf 6641530511643681980440) (lf 122056797306916))) (node (node (lf 303109) (lf 68723570860085) (lf 2023603) (lf 9150620980841263448104)) (node (lf 837756402579759250) (lf 14430150867) (lf 70927023726687) (lf 9150666050922397696102)) (node (lf 11745419427) (lf 140202699612319) (lf 3227941) (lf 990895282047123476)) (node (lf 483379) (lf 66528037642313) (lf 8264916047727113371672) (lf 140748897910826))) (node (node (lf 147337511141380) (lf 139100906021021) (lf 16980549813) (lf 8855446056262632734764)) (node (lf 121506572230805) (lf 118211661586583) (lf 70927023743041) (lf 12013879338)) (node (lf 1342104577880981547) (lf 15504023779) (lf 3277117) (lf 103364428267546)) (node (lf 9002839869819446395028) (lf 15906726059) (lf 8265042148516679974936) (lf 15570108504))) (node (node (lf 83418980840616371656237060) (lf 1581121) (lf 9445854497302812360888) (lf 9371954894725486215220)) (node (lf 999903581552459926) (lf 66526963769369) (lf 9482770504547611443392) (lf 15973376110)) (node (lf 130304812884139) (lf 134706081112293) (lf 3457381) (lf 1802272)) (node (lf 3825639449) (lf 1135039063399366828) (lf 8855446045267516456984) (lf 15973843054)))) (node (node (node (lf 1106053) (lf 138001260044443) (lf 16175194345) (lf 7084324435803647606824)) (node (lf 48930482233353) (lf 126457260597382) (lf 141304224653533) (lf 9150548947436481200212)) (node (lf 125905692565667) (lf 1008927827197329564) (lf 3227925) (lf 84672327663636)) (node (lf 1581231) (lf 9076870068535266394278) (lf 9150287705672744402968) (lf 140748495257636))) (node (node (lf 1351813) (lf 35738221977629) (lf 1859795) (lf 7084360466799689891884)) (node (lf 981886983952621714) (lf 981902380739747986) (lf 9445881521099734106302) (lf 1466376)) (node (lf 31338833158153) (lf 1144037465621479582) (lf 3408169) (lf 14765162516)) (node (lf 1466531) (lf 132506789404901) (lf 8264925054926368129048) (lf 122058407919676))) (node (node (lf 1204243) (lf 9298010295745849426076) (lf 1040503) (lf 9150666019036560490540)) (node (lf 120956816408724) (lf 1108007568553853078) (lf 70926889590849) (lf 13289021510)) (node (lf 1053937981860438178) (lf 15504007331) (lf 3211591) (lf 14765211674)) (node (lf 1515699) (lf 15772442795) (lf 7896161310237346398232) (lf 14899970142))) (node (node (lf 7822230220957885309074) (lf 17248559295) (lf 17114833147) (lf 8265096213702441074752)) (node (lf 10625756967207516209176) (lf 14832853203) (lf 3318163) (lf 738671705165299720)) (node (lf 130304812884133) (lf 15638241445) (lf 3441009) (lf 15972810784)) (node (lf 12953526453) (lf 69826438291503) (lf 9150666008041444212760) (lf 12953526453)))) (node (node (node (lf 1335431) (lf 9224227823600260169882) (lf 17248952553) (lf 9371720700947792756776)) (node (lf 12349284500) (lf 48933166964745) (lf 139104664527037) (lf 9150593984532266614870)) (node (lf 8412526040113757855906) (lf 1826911) (lf 3277083) (lf 129752304451604)) (node (lf 1417385) (lf 66528037642343) (lf 8264898033328603856920) (lf 108863060230186))) (node (node (lf 1368199) (lf 33538661785629) (lf 8389566565) (lf 9297969755648862617644)) (node (lf 33537319477275) (lf 14295916693) (lf 2105473) (lf 12013748250)) (node (lf 15637749927) (lf 53332690018337) (lf 3244331) (lf 130851816718356)) (node (lf 33538661720085) (lf 136904835915945) (lf 8264952076524132401176) (lf 14765572166))) (node (node (lf 14161191059) (lf 12953575611) (lf 2089207) (lf 9371954891426951331886)) (node (lf 1302559) (lf 66526963769431) (lf 70926621089889) (lf 1802419)) (node (lf 1417261) (lf 1603345245998456930) (lf 3227993) (lf 130852219371546)) (node (lf 1564851) (lf 139104396091627) (lf 9298113859841822457880) (lf 17181671552))) (node (node (lf 1237015) (lf 1153027620231151800) (lf 17114816747) (lf 9150593972437638709312)) (node (lf 11476967587) (lf 16846151899) (lf 3227913) (lf 11006148616)) (node (lf 1360147564766552102) (lf 9003074085041039229092) (lf 3449251) (lf 8781415881189735350308)) (node (lf 12953526425) (lf 1144046262788374758) (lf 8264852999531353325596) (lf 12953526425)))) (node (node (node (lf 73733) (lf 35738222026781) (lf 2056437) (lf 9150485872852442087464)) (node (lf 102815008792731) (lf 15570903238) (lf 9445872513900345131196) (lf 9372026976508780085344)) (node (lf 8412526040113757855876) (lf 1576329145255452702) (lf 3244321) (lf 1062939681945321492)) (node (lf 1974441) (lf 66527500754985) (lf 6641602569237720039448) (lf 122057199960106))) (node (node (lf 9740205152082650513412) (lf 139101174472891) (lf 16712114389) (lf 8265006130714777223212)) (node (lf 33537319477269) (lf 16443416725) (lf 70927023808625) (lf 11006271524)) (node (lf 15637881001) (lf 15101313244) (lf 3473717) (lf 1062977065341222932)) (node (lf 134702859460773) (lf 9150666052579048063144) (lf 8264979098121896673304) (lf 130855172161606))) (node (node (lf 46732801155093) (lf 12819325087) (lf 70926621024345) (lf 9298023803242437673012)) (node (lf 12819095707) (lf 53332287332377) (lf 141304224751809) (lf 15570722920)) (node (lf 4094009381) (lf 15638241507) (lf 3277151) (lf 11408850976)) (node (lf 1564823) (lf 1135039063399416036) (lf 9298122867041077215256) (lf 140752387571806))) (node (node (lf 14429642899) (lf 14228717700) (lf 16846119099) (lf 9372026958916594040896)) (node (lf 1351717) (lf 9224371956933029675162) (lf 3178765) (lf 13288128520)) (node (lf 1433767) (lf 131407277777123) (lf 3391869) (lf 108862657576996)) (node (lf 1531963) (lf 1974385) (lf 6862963500321660567580) (lf 1531963))))) (node (node (node (node (lf 155655) (lf 103916399583387) (lf 132507192107241) (lf 8855274910680699322396)) (node (lf 18143619751945) (lf 1468220762355195910) (lf 139105067049149) (lf 9150666034429723279432)) (node (lf 88253503491431971867082756) (lf 139103322218653) (lf 3391763) (lf 1933320)) (node (lf 12953444525) (lf 131407143526599) (lf 6862891440528599253016) (lf 127554355527716))) (node (node (lf 2483200005) (lf 33539064438813) (lf 2056419) (lf 9150666016837537234984)) (node (lf 981871590655615122) (lf 14698602707) (lf 141304358887647) (lf 9372063014101892137072)) (node (lf 15503515811) (lf 140202699579551) (lf 3260709) (lf 1062952876085051412)) (node (lf 417827) (lf 66528037642281) (lf 8855211858086892765208) (lf 108864268189756))) (node (node (lf 1433735) (lf 139101174472885) (lf 16443547829) (lf 9150593961442522431532)) (node (lf 121508719730843) (lf 1108007568553951430) (lf 70927023611969) (lf 16577282090)) (node (lf 1342104577746755618) (lf 15772459235) (lf 3350935) (lf 990895282449776666)) (node (lf 9002857884217955877012) (lf 16040943843) (lf 8486403077401597247512) (lf 1933400))) (node (node (lf 117110136316053) (lf 70922862567457) (lf 1153058410315284664) (lf 9150666023434607001652)) (node (lf 10625612834976808796184) (lf 66526426767385) (lf 9482761497348356702400) (lf 16577839214)) (node (lf 12684992677) (lf 15906709733) (lf 3285391) (lf 14898937888)) (node (lf 8120639541) (lf 1957999) (lf 9150593950447406153752) (lf 17181802624)))) (node (node (node (lf 1204357) (lf 9224227824150620029098) (lf 17248952559) (lf 8264916056523206393896)) (node (lf 10268885140) (lf 126458200121478) (lf 141304224653501) (lf 8855446078252865290324)) (node (lf 125906229436579) (lf 1135030266232520860) (lf 3277077) (lf 990876590349172756)) (node (lf 16174817455) (lf 9076843046387410583718) (lf 8264852997332330070040) (lf 7305757423382114566186))) (node (node (lf 1105927) (lf 68723839311925) (lf 1859763) (lf 7822230229749414133804)) (node (lf 1286173) (lf 1744981) (lf 9445881521099733975230) (lf 2023432)) (node (lf 57727112224777) (lf 1144036915530088606) (lf 3457321) (lf 122055723565076)) (node (lf 1466515) (lf 136904835916005) (lf 6862999526919656341528) (lf 127555966140476))) (node (node (lf 1812111379) (lf 9298023808193998979228) (lf 974951) (lf 9372026947921477763116)) (node (lf 120958896808090) (lf 53332287348821) (lf 70926889525345) (lf 16577511494)) (node (lf 1053944579064430763) (lf 15772442787) (lf 3227975) (lf 122056126218266)) (node (lf 1564857) (lf 16846250155) (lf 8265096191712208519192) (lf 15571058792))) (node (node (lf 7822230218758660702340) (lf 12953559225) (lf 16980599019) (lf 9150539929242110165056)) (node (lf 1335331) (lf 16846135515) (lf 3547567) (lf 9932275720)) (node (lf 1062952877763674276) (lf 16443613413) (lf 3482023) (lf 17180917792)) (node (lf 12416622761) (lf 132507192090855) (lf 9298239960631389061144) (lf 12416622761)))) (node (node (node (lf 1335443) (lf 1548349) (lf 1153054011731837160) (lf 8265006128515753967656)) (node (lf 1269787) (lf 57729259986953) (lf 139104664395965) (lf 9371972933313251541088)) (node (lf 8412490009117514285188) (lf 69825364418591) (lf 3293467) (lf 6272631656766815633428)) (node (lf 1581229) (lf 62129454243913) (lf 8412471985918548705304) (lf 9445624771932588654634))) (node (node (lf 1630343) (lf 68723570810925) (lf 7852564533) (lf 7084387488397454164012)) (node (lf 1946378261) (lf 16443482325) (lf 70927023841401) (lf 16577151002)) (node (lf 12416524453) (lf 70925010329633) (lf 3309867) (lf 140747421515796)) (node (lf 93091568025198314593337380) (lf 132506789388489) (lf 8412526029114077249560) (lf 122059079008326))) (node (node (lf 10403111059) (lf 12953575583) (lf 2023655) (lf 7084387492795500675124)) (node (lf 52229017165851) (lf 53332287348761) (lf 70926621089857) (lf 2023644)) (node (lf 33538124898341) (lf 1603338648727339044) (lf 3162463) (lf 140747824168986)) (node (lf 1466535) (lf 139104127639781) (lf 9371900836136794882072) (lf 127558247841886))) (node (node (lf 10671562903) (lf 15369674953) (lf 17114816731) (lf 9298167925027583557696)) (node (lf 15235063971) (lf 14967070875) (lf 3260681) (lf 129753378226184)) (node (lf 12819226795) (lf 1892455) (lf 3473785) (lf 7305757420083579682852)) (node (lf 16711688377) (lf 1080995317913796782) (lf 6862945485923151052828) (lf 16711688377)))) (node (node (node (lf 1409359877) (lf 68723839311931) (lf 2007267) (lf 8855446054063609479208)) (node (lf 120409073885339) (lf 1925339) (lf 9445872513900345000124) (lf 9298276029010826690656)) (node (lf 3154452519) (lf 140202833862875) (lf 3277089) (lf 6936741465019331723284)) (node (lf 1974465) (lf 57731273269289) (lf 6862963498122637312024) (lf 127554758180906))) (node (node (lf 79791760605869319544422404) (lf 139100906021045) (lf 16712114357) (lf 9298023798844391161900)) (node (lf 4093911069) (lf 1761367) (lf 70927023808609) (lf 12013830180)) (node (lf 1044936279962468516) (lf 140752589668572) (lf 3359031) (lf 10335027226)) (node (lf 6936804533563976614036) (lf 16040960235) (lf 7822284261949826400280) (lf 140750776959046))) (node (node (lf 83417800140907063963435012) (lf 17114325179) (lf 113643491687329514818043960) (lf 8265096207105371308084)) (node (lf 14966579355) (lf 66526426865737) (lf 9482770506747171700960) (lf 16577790056)) (node (lf 11611234469) (lf 128108474425509) (lf 3318163) (lf 12616957984)) (node (lf 1368215) (lf 1080994218402152620) (lf 9371909843336049639448) (lf 15839592552))) (node (node (lf 14429708439) (lf 15302459524) (lf 2072701) (lf 9372062987713613070400)) (node (lf 29140078338083) (lf 139103053766869) (lf 3195149) (lf 720904)) (node (lf 1564847) (lf 128108608643271) (lf 3416479) (lf 9445624768634053771300)) (node (lf 34638710399019) (lf 70926084202601) (lf 7084324429206577840156) (lf 34638710399019))))) (node (node (node (node (lf 286739) (lf 138001394393243) (lf 141303419363565) (lf 8265006121918684200988)) (node (lf 48930482233365) (lf 1468229558448218118) (lf 141304224719085) (lf 9372062992111659581512)) (node (lf 88255274378863047984037892) (lf 139103053717661) (lf 3178773) (lf 15972810760)) (node (lf 1433773) (lf 131407143297191) (lf 7379400274593406222360) (lf 15839035428))) (node (node (lf 11074183301) (lf 68723570860077) (lf 2056403) (lf 8264925065921484406828)) (node (lf 981886983952629915) (lf 14430134419) (lf 140204578824415) (lf 9372081028500401651824)) (node (lf 15503581351) (lf 1144037465621479638) (lf 3309861) (lf 108861583835156)) (node (lf 1482931) (lf 62129453998121) (lf 9150359763266782461976) (lf 12617187388))) (node (node (lf 1433759) (lf 139100905971869) (lf 16443416757) (lf 9298167914032467279916)) (node (lf 121508719730837) (lf 1108007568553951382) (lf 70926889590897) (lf 12617932860)) (node (lf 129205167038635) (lf 15369789603) (lf 3522881) (lf 108861986488346)) (node (lf 466983) (lf 16846282987) (lf 8855337958876459368472) (lf 15972810840))) (node (node (lf 6641530511650192507012) (lf 11806492703664705601592) (lf 1121531563521933496) (lf 9298023806540972556346)) (node (lf 10625756950164884652056) (lf 103972048137830297449857048) (lf 3162371) (lf 17181335680)) (node (lf 15906218149) (lf 130307766132901) (lf 3375473) (lf 15570108448)) (node (lf 3825541145) (lf 62129856897071) (lf 9298167903037351002136) (lf 140753461313646)))) (node (node (node (lf 1335429) (lf 9224227824150620029082) (lf 16175177961) (lf 8486276985408123666472)) (node (lf 101165338640532) (lf 1646665) (lf 141304224522429) (lf 9150593983432754987092)) (node (lf 125906229436549) (lf 1135028616763703452) (lf 3162395) (lf 1062934184387100692)) (node (lf 1974447) (lf 9076870067985174806694) (lf 6346436649659320827928) (lf 103365502009386))) (node (node (lf 4764803079) (lf 35738221912093) (lf 9224480056518695862450) (lf 8264952087519248678956)) (node (lf 18143888236565) (lf 14832804051) (lf 9445881518900173848766) (lf 12013699092)) (node (lf 10920940896786378440740) (lf 1843297) (lf 3162411) (lf 127553281785876)) (node (lf 1482805) (lf 128108608659657) (lf 7084360455804573614104) (lf 15839232060))) (node (node (lf 82814444134824463330082835) (lf 4362592303) (lf 974935) (lf 9372062976718496792620)) (node (lf 990895282651873428) (lf 66526426882133) (lf 70926889525313) (lf 1466456)) (node (lf 1053944578930204834) (lf 1053968771944571042) (lf 3260743) (lf 127553684439066)) (node (lf 1515687) (lf 9224444023324234498218) (lf 8855392002071987912728) (lf 1933532))) (node (node (lf 7822230220957683957892) (lf 17248559293) (lf 16980599003) (lf 8412724209487914467392)) (node (lf 2885984291) (lf 14832853147) (lf 3178761) (lf 10334978056)) (node (lf 1433647) (lf 15906676901) (lf 3539313) (lf 7305676355290286866468)) (node (lf 12416622745) (lf 131407411994799) (lf 9298275989428408090648) (lf 12416622745)))) (node (node (node (lf 89070240841860) (lf 35738222026805) (lf 958563) (lf 8486403086197690269736)) (node (lf 1270031589472165906) (lf 57730333745161) (lf 139104127525053) (lf 9150666047623862812768)) (node (lf 8412526037914533249156) (lf 1576329145255452758) (lf 3178785) (lf 6936714443421567451156)) (node (lf 1974445) (lf 62129454243881) (lf 8855193843688383250456) (lf 11409227818))) (node (node (lf 9740061028098481635332) (lf 95509714830349899516968988) (lf 16980582645) (lf 8264979109117012951084)) (node (lf 4093878299) (lf 14832803989) (lf 70927023841393) (lf 1466400)) (node (lf 15637749925) (lf 70925010280481) (lf 3359023) (lf 129752304910356)) (node (lf 93091568007182266614972436) (lf 128108474212521) (lf 8855247886883911794712) (lf 127556637229126))) (node (node (lf 14161240211) (lf 17114341567) (lf 2023639) (lf 9297996781644673400884)) (node (lf 52231030448159) (lf 66526426882073) (lf 70926620958785) (lf 14899634270)) (node (lf 3020251173) (lf 1603345245998456868) (lf 3211615) (lf 11006148640)) (node (lf 1466519) (lf 139104127639725) (lf 8265105198911463276568) (lf 15839510622))) (node (node (lf 14429659287) (lf 15369576581) (lf 17114816699) (lf 9371954901322555981888)) (node (lf 15235113123) (lf 14698569883) (lf 3293449) (lf 11408850952)) (node (lf 1433771) (lf 61029942616135) (lf 3187075) (lf 103365099356196)) (node (lf 16711622825) (lf 1144046262788374702) (lf 8264898035527627112476) (lf 16711622825)))) (node (node (node (lf 2483101701) (lf 33539064504365) (lf 2007251) (lf 9371954888128416448552)) (node (lf 102815008776339) (lf 1917146) (lf 9445872513899808129212) (lf 9372063005305799114848)) (node (lf 6912598055) (lf 123710025162911) (lf 3178789) (lf 93468420816916)) (node (lf 1080969475363537064) (lf 66528037642341) (lf 7084324427007554584600) (lf 15839084586))) (node (node (lf 9740205152083657170950) (lf 103916399599773) (lf 16980549861) (lf 8265096202707324796972)) (node (lf 4093878293) (lf 52232775721031) (lf 70927023808577) (lf 16577232932)) (node (lf 1400875) (lf 17181712606) (lf 3408183) (lf 90170288537626)) (node (lf 9002857885867424759972) (lf 15906726115) (lf 8265006119719660945432) (lf 1802328))) (node (node (lf 83418980732527781374738436) (lf 17114325167) (lf 141303956185273) (lf 8855446060660679245876)) (node (lf 14966579351) (lf 48933972287513) (lf 9482770506747171700928) (lf 1933491)) (node (lf 12684992683) (lf 15906676963) (lf 3391845) (lf 13288128544)) (node (lf 9076653869361316282518) (lf 1135039063399415980) (lf 8412724187497681911832) (lf 130857453863016))) (node (node (lf 7895918115861830975622) (lf 15302557828) (lf 1711438235534573684) (lf 8855392028460266979400)) (node (lf 29140078370853) (lf 139103053766813) (lf 3244301) (lf 1802248)) (node (lf 1958063) (lf 131407277777095) (lf 3383707) (lf 11006574628)) (node (lf 33539064422427) (lf 202317723713640) (lf 6862999529118679597084) (lf 33539064422427))))))
set_option maxRecDepth 524288 in
private def p14091 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2e445684ff09e6142c41a800500be0ab442b827e8d8f1b1c39088570ae122ce02988b185820aaa42bc36f0f5d1b1e3ae874301621be43d3808b0036016402680c90d8e0ab402f85070a16143c27f88a9115a1eac364c2e9053d1b1e3ae80b1108200ac36386c904fe0dbc1b0883d10ae0a7c185830f0f560ce4236849a821b043400b48af8096025a42bc75d0d8e1b2406a886d0a1e1ebc27d836d10ae22b600d8043108b21143d748ab839a038a454c0d5012d229e049828c828305bc0bb81410f1d2296018803303bd20fe06d883e914701442b9830f114302a406d8560913f059c089447784ba11dc106489d81de1e3a252c4a50681226e02580aa91330ef43f74897816202e43a18721112b0bbc449c051111a15ca428c36f10a122461b78570911f04b43f6488d80520adc034806f00ea07bc048488b810a00e2444c43d03e21192443c883053d221644180f510ad220e1e08881877e10ba43fc2ef053d21f615f828490f720f421783c1053d21e602982aa90ef005408a407186de20e2035c071001a01aa43ac3c302c2052a1eac35f06da09d441e830f07aa0a7a432c6c70d92055c432878f06be0db4439c83d100521c617b842e90df0f6c248885690db02d42bf486b86de21a601581e690a30ef40b3885090cf0f0c0b0880890cb054c0ab83dd07861e3a431c48b07b521860f684470381217e015836f04fd217623584b090b7097423b84b090b30d0c1c5409d829a012404e820e90af20f414f485585460b1a429c3bd10a310241ee484f877a10141ee484d81ee10ba425c36d07c2110413f484988821272423c2e91005211636386c907860f041df878f02ae1ddc015884106de10bc157827e903b0a1c406c54909dd2026207836507b91ffe2528326841f11ec107457f809a025a2bec0ef028115ee277854905090d7607a835c8af300a413f437186c20dc4217457786ee0a1a2b9c051014915c601482b704fd15b614c880486bb0d741bd834e8ac700d4024445d806a202201dc01b00750b4e17182d28893112422e41b7834206da2b0c1a91039157e2b98560801315e400445218af214822aac56d0ac5013e2be804e8aa715f42bd454d8afa157a29bc57f0a6d14fe2b885528a0b15c42a644e78aee139a274c5770aa9072629f81c8809f1414027400989d20022273c4e700111fee22887fa8fe70a9c3ff45dd88aa1772192c4530649173622885cc8acb11443f944a988a612a2109c1a9042508460d482108963114c25844ab88a612aa106c1a90419119e228846688c71144231446188a21182257c453095d07060d381c0871b11541c6438f88aa0e3a1c4c455071106d621a81b482431154090438b88aa0e2a07cc1ab01f10b1622b82c4858f115c16342cb88ae0b2a211c4231019156e2b2855a908704dc08a484180560ad41b8827e907b0bb441e412982f604a2294c35b06d210ba0f3c29b04f900ee01d803903ce14a22a2c01d011200e227cc54509f120ee017803a823700bc41d41138236003c089483f81b2077a41ec2eb085d20c605e80b70e7920b60d987888a2315e42884181830220c228ec82d0a3913f62bc84fc9077022c1498038907300ac13e41e18352078241bc4750959083e0d4825b041d20d604580388a83115c2a042c988ae0b22419c36b04fd117e22f81de90630f241fb482f80260452416c56509e91426045800080830ccc04580e6807f15e428440018082000401f4827904e0c22415c2b5055e2082414c501103603aa413c2b510470abc411450b8ae2142a1e5c3cb053d20961e683cb085d208e14f8821878e0f14217481f809a017217fc2ff053d2076238820c8a8715942a1481b8aca147240cc3c9053d205e174833906552056220849a90270144408c2f50149203e22b8453065920360ea842d071500ee00d803a8a271594289480b835a06ac00b480986fe0a6414548078fa60cc43e5480580520adc13d480387860a7a400c29d06511ffe03d82c68bb3114c12e85d8895b114c2564241848211c424d47fd856610ba232c45108c90ee622883b889e715c4279446988a211a23f5c4510fd51fee0fc87ea8ba3143c27d43b9877217422a0c2a3059107de22881f70a811fe60ab87868a7b097c1fa4529825e072429e85288fef114c23584a88feb069c12281eb08860702296c56d0a5907160d381c48aeb14b42b685748a8f13f42bc851889db13b42a345f188a210f40f884628bbb0d0c1c645d988ee12b22a0c43708c5070e22281c2837f069c0df41c3834e070a094c0f1025114362b2850c89430bbc05241bd834e06f224fc4a10836127a03bc45700ee0a8c163409388aa04941a5838a811b024c0e8808c84e319dc34d84d50d3d09ae138826b03bd14e60b981c90a7215cc2a045d183ee11a22e5c07701210b362e585d10bb20b342f245cd83f211a22e5c2d30bae0b3c2e642d385a60b642e545d58be2177416785d48fe710e4230432580fa0c9413082c7084e12b23f6c2950fd914be2bb852e8a6b10fc21744eb89d614d22aec3bd053d149e2ae85268fe30bc421745318af214c23f7c2f5053d1fb6017803a8fd710dc23245498aee152229ec57f0a7919b604280e68a1f15dc287452389fe15c429141e184ba11dc107412182420e2a0dac1e10342040c11481b48b83170433682db0ce51fa609d813303bd) (ReplayFast.packedGroup 6 0x69622b87f28347068c0d281448deb068c0d2815902891a4e245830c8a7b125c34443f38a7a0fca347c50b0a351a36042805c8d170bb4390468985de03141874201878608040a6468386660afc18c466b810e039a1e5c3cb085d02be05787768ccb0f240a6465d88761182328c36b107119061a8827883cf00a40f3463f8786052a31ec29906ca09e2107c0a1041d18e614a857684b309642b0463583d6110c0df463389b607d43f5463184b2084a316c36f023118ae29781428c530dbc1ee425584aa09ca21ec1f1087a06fa2a1c5430a01189e07781048a47148c0824623882212341ef460d892e0f7a303c495085d081617780c5040917e601a8016840b081405345f381de05122efc263049115fe057857e8b8303e400b45bd83fe05122c9c00b105d15d600f888e86870d0c1c4452d901a00f2289c02f052a1fb44068576889307b40de443181821eb21d0c205029906ee08a811301ea06ec21742e3817a010a16dc02f050d0b661af836d107a0c220a4c0f302910aae1b383e283cb0bd416081e380ae0aaa0dbc26d033d066e24683e283330ba419c889681030374055405b8016012200cc01909221f1200cc495013a00642fc851308861244220843f086e10c402c805b010206540c581990226066c19b87590366056c04682da833701640f181b10366023437a80890bca177c2d5859308b60474097852b06ad016e02c819b03c608a40db868f00b602342f241b789aa0794170808d036d079631f81970d19078e32e866105c202342d9419b84ca136426b822b0eb206cc0ad8631032e1992040c059011a170404086590cd6016c2df4019887e1244289801903ca0cdc2b8873681030b8c16c85bc8033124421f84950be610dc24a843f0882124422185130bf214b400c8607086202040cd81950326061c32c86730cd619bc30a865103c60b841d0419b886e125421f84410922110c28985f90a5a00643038431010211242b8815b0e36044c09b819903361cec339866f073e19c2224c63b0c5e191431f8641031606640f182e10c4e18341d0c11d0742040409785750891181e13281e58ae21c4a040c5df0bca16cc04085bf09aa08a40dbc5e3032e168a040c1e5032a062c0cc85a30b56164c07f811d074206da00cc0ad010217cc30380c30e260994075851909fa08ac13f871b003208ca303c571019117ce2b887248a5b17e42898491088210fc2448495061615c42f941b7825e14b40db45f38e261c9413282e905de1ce438783350166035430385f304aa038c0e882728bf3110422185f9092210fc24a830500d608ac398876901721ebc3828787010a186e0d985828bf310fc2fc4289806a0a220f9c1f304e5185e0ed81cd012117f6017887c8bf315c40464513892212243f243a7817e08ce0ad8042845f0dc4115c02b04fd08961178233044a1952110c22b043617e410b85fc843708ac10d82210c550b5616a861b0726185a115c5fb0c5208ac31a43a3874618f431982170c710e8e1d18635044618aa1d1c21d045a18a21cbc40711790b6e2cd82db0c590d661ac883c872b008443680b50a260b5e280804285ab0e941cb868285a70e541d183a70c450b4622a845307e50a461688291052a1bf2168c7b1052e1bea166c2cd05a60b5c16a82d10d1d0b5e34582db0d250b4e17082d305ae1a2245dc0a9117602920a7c3c3029d2306017828490170bd40534123802e202c09181de88df11b4237829e83f307e404848bf88560774161838e917b0ef41ef484388d612b2400c02b01e60dac42143f588120fd2193c801064e0984255452d8a5a14ea45dc25b0ac122e61748328916f0a741ee454d85de0c2a295c54d0a5522d614e830a8fff0ce43ff488b803a222a3fec2bb0ff922b615a82af05d2221a454c2ef0151227e22883ba91030f8c1ee846d110122761b28570909f0d944274833805620ca38ec3c1077e0ad4157842e801303bc00441c98112017a027c04f03911c5e38e81570e2d225e245830891270dbc44f48658ac202aa42bc0ef020d21161de83f690270c3c23683ce8f5b037440947ab841a11e414f457b852615ea1e6c2f3079a0a7a3d4c2f305e21c823d3c2f3053d1e961e487ee8f1f017c00280388eef0134454475d81a6039a28ec51d01cd1d0e14f82f905ee1c861af836d085d1be6017801d052a15dc406888a8d8f0dac08b45f780fa0b2a158c2b11105161e06f80e103bd0a9e15382c88283030c02880a8813b1ea42fb8777013a1d7437c87a70116201439080b90d8e1e9401a858705de0a7c42288ad0a061404275881b0e8601240bb889d02811d0e3ae80d301ba039c19987aa8b0f1b1c3d28035013a0a2c3ae88050e4202e404686f90f4e022c00d8743019201342c382970f5a215c27f850b00be0ab416e8279075a162a363c75d013a201439080b9011a1be43d3808b00360a4c08d858709e2032427e82ef115a0a7a2bdc11b005e0afc2bd45f7813a01c43d7409d8eba224c37c875d0f4e022c14786c7112e0a643d6812d000213c427e80350036010c456815302ae0a7c3d7878f05d221940bb809d0f5610440cd8333067e17da44bc7a70df2006c3ae87a50536046c27884fd10ae224e056889690af006c02188ad02a620243d746c78eee0a3c3d386f90d8e0bbc14f88570e42030c44948578eee00ac3ae808b0036)) (q (ReplayFast.packedGroup 6 0x20f4409829e82471f3c14081228107027400d8159009f0c6416a403982b20b5427f84f309f6152428184eb003600bc01d88c1050e20ec01c80ef0afa17cc22783790256020c273817103fe0a840274123900a15c41b5829a807700bc00d815905aa140c27d84ff09d6152427986f503da0b6c01c844d06f2020c01d817103fa050a07ec1370449011e07e804702460a044358704865303740244123808e03f41408123065221ac398432985021be443587dc82470a044358768808f03f414083e502461ab435580470e09048e091829301fa1f14038c28f00e1048e07e828107ca048c35886af008e1cc2091c123003600bc07e8137010a02e444584f109fa00fc021815306d608ac08982ad113d048e1f2828101fa1adc35c80470ed103c617a80dd0651011e1b5802b026e059c207885f11260aac40481150b2620bc22387f5011a0efc44180f1033e0e3c1518047077601fc0f8812281fb03f438c87570de6007405c86f90f0a1dfc08d84f10f0e13f43c0886700860a1430c434385d61a2a141c41306ca066a0f6c02f0c7103f607e87110506007c3b0808903d21d9c1a181ed0ec50d0e43e88670ed107b607e8283003e1c443b0808903d21d9c046828107ca1da4142840f06ca027408781ed0366160c2da85b70b3603241a182ef0eda1c340ca85b9099e16ba1a9c2e911850c6e0c48048840b035418d80ae81fb0a0c07e801f118e07a447587cf0f7e046c27887cd09fa219c30e804281fb0a0c00f88c703d2081407e43438966122c20185b90ad615a4219855f0aa60d4c20c847e840b231c046801f050208140b4828505361f0c149857b0b421f544238736840b231c00f802f013a043c0ad82d509fe13cc285803902360a3c39487c303660d9403182ad04f107b60e2844503d903f6463801f005e0d0c3e2811b0af61cc427884ef0fae02e427e803f00861fe41028751009a139c07e805c8687007c04e810f02b6010c18cc4ff09e6046c3e241ed887a07140de81ed077610740e7838e85071bfc38288e50dda1bc414083e5011a1bf4043828302d20a14381829b06ee17141a18389077e237a142c16906ca1dda141c6ed0dfa021c05c8023050202740ad81b30b620a6c43386f705061c0417485590be615f40fd81ff02de1fb43774283810e0ccc15f83190dde0bbc14185070a0a0014142854b0a9e14c42ad85f30d0607ec069889a850714bc2a484e9050615f22d8c5b1038a0db4223827891cb1bc437680b905020a3c37686f10d561ab404682910dfa1c0c0438365081e09e43d782b5055e02740e288830366160c18383da862f0afc2fe84a30a9e156c18b451f91ca147a2bbc1550b7914b617a80dd0149144e00f812d0a2507ce30b81f283d30a54017812d0a5a15da097c1e9025d110e22181c490eb220c46f4717891e1a220a6c16102990dce1a283cf08360dca2acc4eb0a06010a2abc4270935141601280bb03660172084c1b302110a0e14183eb062d048e0be812286330afc06a83190166155c2ac85110a0a1c5c04b474582ee21d218dc5110aae0c6a391c0b50e891c361eb829e816f1c8c05b870c91db0f0425548cf80fa0a3203ac07501c5181e24b88ce890b121430347f98ff21e7a475c0b90e551a0620e83ce8c331fcc04e439b85a61a14340839b0c31239e473878691d304d409881de847308e405548e782b60272472c52f0af921f63ab81570eb51c5e002887c8e2b1c5c0ac815b0e2902a6089882f116e02a22dec0ef0b79238e0b483e3092622020cdc1690335238614e830e847b08f4037420182ea0802112c3670449237e24b83e08c3b1e040ab87988c2b187430f84c30c291dde2078776821f043c04e48dd825a215a232c7eb08ca10ec18748db891e0322094c03502620e1c09448d982ca031441784a091af0bec14f48d582ca067a469c4270931234622983f8815308f4054422582ca0892270c45108a6138a22cc56108ee1382173c45905cd233e17780c50619228e06182ef114521de06188768623123c188462b83fe18aa3d6c0c30f59233641f856291970bbc05548c9834a0a3240fc0b3010a06cc40f48c7811602143944871810e21c2392c257095d172e14f8479042107be05981ff0e4901a60d2806f00d207bc2e5434f81ea0d3a462c37f0519230e19c830891430c7c19f4117834e06ac08b409f83b2038a03cc079013d081606e820481c303840c18562913f06bc031488f80aa02aa43bc2ef061d21c605d80ea8633035418c486d818a029a188c0c50621027e12d809f01c50506177814081d30994074483982361efa087c0bd017e1c42086c10f021920be0068876900302f43b147f382b2056c3b846bb81a21aec06647ed81ba1e46024801101551de622a8457006a0a323b9c7910ef205643b9479182b6055c3c847af82d21dde24b83e287bb0f0c0b083dc8eb31154146460d82d2183239dc3db053a0c222b9c051114215ca39cc6ed0dde02bc38047378f0a055c3ce42ab881e0aaa392c0d5013105361e1817702990e861e181770741092e0d381a904951c6e0d681a901511c4e06e818700910be617c88708d830a741f046bb80a202aa0dfc445037d0b8e22a889e83471aec3608157034508960dc81128437089410d42d580360b8a169c2d305a908060b182008e1f05744004635848a18d21aec3c506b9) (q (ReplayFast.packedGroup 6 0xd7621d843904f1099e127826686ab10ec0e5434f914a01221a1c3cd079500f6017808900790c861aa841706ad0c7602c855c85b70c3c47082da81eb05ac43a40278906124c42f836f056603d401343178d2e1a64265867085ff159432e827e85b701641ed40b5817202d439e42bd86861b020b1c1630786200c02c88de850f102445e4273870a0d3a12ac84106d60d7418f827e847b00a415b823c804f05ac013424780260124107c20f10050826237881482570c84095412f823a04ba0bac2ad0c810546104817502a20a74055421b818a22a20fac46f05f5075e13784de83ab0ef4204860c83a700a413f82ab0735072e0fa8462835b095c41b41ab86ee23b418e41a984e6095412980a6834f113c3fb83de81230cc4048413d82ee158a048c293062d023e04886db083a0a1c35e86ab00361b0c0ab813d008602b436f86d306ca091c2b8808f0d6504f614386bd0d8603bc0ab86ab0a061404275881b027a1acc369814503fe027414286de827b1adc040813d0dad02060d481ad05ea020209ec6d305b6091c06980ad00821b3a047c6af050e1af435581cb03ae06a40d38867050a1b0c04e86cf011e06cc0ff80890b590246367842103960e44233818d085a07540eb86b701221aac0458297027a06ac1c6829b0b92171c1c985c4827b1aac1c8818d03aa072c015813d0d7a04b42c885990b2e09dc1cf8594831b06340e986df05421b0c0ab86bc83a70af436f418d8dbe0af436f84110dce103c0e5842108c6074c214839d09561b6c211821b013a05a435583a903aa04f435e812d0c1e184c30883eb097e18240c6860a8437085421484210352069c0cb819d04360e8c36f841107a60bfc24e441d85421b7a1d4c6e3073b102436f439b86da10721ccc78902ae1e8207ac0f5085d06fe1778308816f06fc39180b682bb20c404e414982ba0522169c39d07360b4c1cc83a90c410e761cd82d30d460e7431244b181a2232c06441bf817e02da086c10d037d1236287851707dd11fe1e3829e88e7122c19f446988c2159421b83da88cb17641fc445982f21992227c473095111361b8822f085e111c08c444583ea119201bc01f006d0d1e0f7851509d616f207cc34701f110ce00f88dc884b0ebc1fc434d81f210ac212834d11ad0b3e2f785d3059e176a20ec7a9110d106615982bb11010da6014836880eb185c03a43a1803615ea0c1c1830091097e12f885c846b130c3504227846a089c32a4229900e1efa10cc219046208a432b431f907a208a15ec02b0579057e0af83a085570bc4459419b8822066a153c167055501f603e831e80f701ec15341bb803a1e3a08bc1170375104e239829e88070a4c2fe41e9803e07a218fc31f10a90b9633f85cf05ca1a421fac3f5099e1aa21fac4d5097e132c35343ef866619aa1f3c293005e17f44068544824f0fbc0938106847b08f434443d58e3a0a7a195c0dd06550eee005827a876f214c1c5c3bd07150ec641586c8872f12341cb438b8f520a7a108c21108f6172a1a5c01b00850496092834b071908f60638051047a0502110c3b108c211a420e81cf0715086e110821b076e17fc10c8600876f08a410f8602837306e41db867309861a7a1dbc4c109b219f20dcc4d509a612ec33b4027804e06e408c431d863a0a7a1c7c48b072d0e2606a8040850f00ac09b8286851700d4145437982ce04dc1b38112835706ac0d685f886ef0ef436442bd82ce0af21b4c36506c70a6413e435989621372193c36507b50c66015816b0579053e0b181ab0352053a16dc1a9035a232a084c02502110af60d581a70c590a860d581a902c2053a143c1ab034e1b1a125c17f077a0fd2123c2ef0e3508960b4813706ce0aac123811283fb220424883e28347206c02041358a3a0002098c0350ef204c409a81a283cf0adc2b880c705d222cc14f830f068a12120d1c587063505c60c3856282870a64328413f831e158a095c07d058d048e14f810786920e2a07ec8db061103b60c584588107034c10b80e4808f00e437880830072011c35b86b901da02743b480710ec503b601c876703da152c290801b008e0a043b481e706a20dbc3ab812d02b6215c083875b01da1d12041c039008e1da41b285710ec500e601c804701fa020c37f40fd80721bfc01c80470ae20d94382405986c60d62027c2e3110500e602382810072013c02c81e706de020c09f405986ca219c2b88798809f00e4023804f01fa1f3c02383e5024605dc0af86df0dc20162091c6c50d8604aa027c047009e03f63e7808385020a6c402404f80721e7c387809d0036239c02740598052031c40282b70ae20ed41ad8369076e20f40cf830f048a1214029806e80770a6c13d4039808e020c01d803902d2016407e8123027f1e0428987cc8247031c24b824b00e103f635f85130db9016601c8169005200bc1f28365081e0a14404827d03360f8c45b846f051e0d0402c815701fa14bc2a4857d11820a1c15e83e707d60c9c3fb864c81fb006c277883880b31afc35e80fc8073006c014813f00b2027430c82d50a0613ec27f84eb0a9213cc0d181ed023600e4147827d06ca1f0a07ec02906ca103c13f82b311c501c6063880507aa15c201dc28101f601c401d809d01fa0dbc0f34083827e011c1f2808302461e1c36f86e10a261f743e7812b818e0adc2b8835b06d2) (ReplayFast.packedGroup 6 0x15541ab411386ca12cc1bc824d0226091407441a7854e0f8c0b482a909461a6c34a86a10356131c0c8869f0f02187c21e81010cc5064e01084b303261fdc0d38219094607dc113c33506621d820fbc497013a124401084b30fee023c13883fd0dba1d9c13281f70cee06540e5836b02b61e1210cc02105b2125c04e847d011e00843b58265017a08640a9816707b21e242b88023046e1cca10cc0210dca125c04e849103961e240ad836b054a18ea0e5c36f02f222020d3c02109660aa425187cd07fa0bc20c9c08f0966008410c84a305a208d413883310396114c257844f034e089c15c81d907b6064c13a885905a61f0a0e5c4b30d4e1344264867b03961a9211ac2d10432023c259802107fa1b7415c871d0cba08d43e142d18432128c259802105a20bc6114827085a308641fe87cc84330084168821905b30cc43e34219804208641f183df0c860dbc1e1839885a30084372808f09660aa415c871d0f8e197411ac3df066207d4392823485730b6439d42a980421f42140c3d50c79088e32181fd02f21dca0fbc4b3044617c40fb82a50f0a185432c810101fe19bc1ec863a83970d540e5836d0e7509c6259869b0e4a1fdc13842198966065410c8271844e07d2130c44f0fee0c9a11ac195035706ac11a867484a319a410f8662837b069c32441b98966069c31781bd087a07ac0dc424d90be18a4236884881d306e4074824d09ae1314352424d81d206e433d84bd0cf1092e0b3831c812b02543d54227895e12a40e6841b08c5088e32e885e83c31de446641ad853a06b20d5c4cf03c1009e18c8026807b0a4c01e416385e222c20a7c14f02c500f600e803c82730ce40d5411391121fac09c811284331a6c34c84b90ce107d618b81f50d3a135433a41f5899e1334263867283c312dc266867683ab191c31782230c6d060e06d8182824b115c3ac411d85460a32084c2f9014903a60dc82710d2e12fc33840b7816e0e8c113865b043e199a05bc26304320e8a010c8510041025623d820c80430254010877b016e1af408e40cf84c2210a05bc781012b008404a86cb016e093401080950f6502de01080950d961ecc09281d5016e075404e80210d9604943c9839d06ee1d7c3a383470f69025604a808f023902561de840905a2023c04a815302b6055c04e83b7072e033c3cc4095881205fc422856304c2034c1258387006a023c1de81e1012a0e542ae810907ea1cac23a8231005203a415441e1881205fc422856304c2092c1c283bd05a2023c084855d07ea1d2c3a1831f05f104761de840905a2092c2ae838505d621ec1b6886e821310240bf8563108a0c8c2ae40e9877a1024168818102c211641ee874303c102de05b877502b21dba067c40902c211642ec8180816f055c0ad878c81470f8c45b8864804321441de8409004218341808169109d008605b83010042023c20483bd10ce0d94193817f04961574211884508de0dec17b8477085e121c22080a30af2034205bc39d0041026619a80e880b70adc20b402180421d2c04e80210e7e056c011808f1062010c27f84f3049a1bbc2ba874e804310241de809905a2016c0108301011e05fc125884506f6129c1b2802905f5026602d81f50043016c1808109016e033c1c8809d08120f9430c802109f613fc285817f108a078404c87710e3e1d6c1e586f68133143c0ff862b013218142fd825107fe064c2b385f50a6e04740b941098812058422c81e10301016e1de86c900b50086021834b00460084375405b811e0a041ba840902fe21142ae83bd057204241ed83f505fa098402d827e86eb023c12641f5860210141de8365064e15e42ae82b303e906b60d683f683df17440f742378366010c2a1823686c30a4c14a87c2869b1b44367842e86031f3437f8295005e092c1ba885106021e0215cc40902fe0ef4168824b07161d0c15c85dd03ba073c1d242fb8ffa09fa154c2fb069a0aa400b4301903a15d2051c899095a036c0c1801101450ae60ec85dd07e503d60bc80f4809f2104047836f10d605e40b38137081e013c404402790be0aec159888306de009a158c2b90561081e177802b02ca031446c84a1014e0d8400a8057040e113212ac02b04a90a1e180885e8213101c0844179855e217a09dc3c10f4d04961de840902f205841ee863f050e0e3c21f812501ee05e422c842d08c904ce099813b0841115615e829e800706cc05f8002863f121c1ed4255863e095414d444780ae02aa004c025001110ee1ee8059100504261de8862800f001c084443982fe108a11fc23f033d10b623782d10fe20a7a214c16107bd05ae252832c804f05ac01383e084730bd411c8810863f210413e827b06c20c7a211c45511a109361de840f04960b441bd824c8843161c1a741e385d60abc0f1441d85d21ffa18ec36f07c509361de831d10dd018e0288029002d018618183010499000e031800300c1105e451849710ed0fee157830a87eb20dc20984ac874b038c1a7423b88e2094c11d820c825f0e94097423182d2188a113c231044d0e3626183f4854b10dc1c6412b854a04aa1fac3fb07e90f4e00e868c8797007c40f43a9888e07121cfc2f308fd0e76177855c86870ba415a82af06850e4e20f8556871b136c0e5436b86d60e3432484bb0c890e3626084d30c9d0dae325864d097a190a195c2f50655)))) (q (q (ReplayFast.packedGroup 6 0x3ec10a802100460bbc1488035047a200c097808d0dda1bdc0d98155004a1c0438983290b36062c0be8443012a0872012c15501de009410a82270a0613fc28084eb0a16206c0a28505032207ec02580d30962029a011c0210d5a0a4408e86ef0dee15dc275850302aa02cc01140858a1602fa041c1fb010500de04285250a4e143427b8505000a00da031c08b00c504760cb814a81ef0cdc43840e3891e1a241a980e281a3034405a871081a302d4058870a819b0ba414f88b9065a0ce41f88069095502be24680ae819709c401340c18ea6011c3a340a98e621c9c01080470e65017e00e805e814717b425a85ea81270b94049868505c2171a049c2dd05be17aa02fc08500bd01a6179841280cf209407b842e80cb19443c340518e3a1832013c0f50fa2009c02387b2804f1bfc36a808f006a009c395808900a202343e780a10f32019404e80a302d21d8c19d82390b46055c3c0885f01520dbc3e6819b0fa6197411b40658dfe1d8c475872b011200d410a815901a20b542c085010e2605c440d87cb01a60fba028c7cf0dfe009c3a5872b016a0224065808d0ec601443cc8063013a05a42c081570f020dbc0cd834104621622031c21503fe08442c24051806a1d1409e880310ce04ac4534027806a1bfc36a80cd0ec6022c3e7802900c60da405080930f320a34028809d02d20304218802700ce01a419d82390f0201940ab85a280a302843cc86ff0ec6023c10a880102b2014416a80d301ba14040d187ca819b1bfc36a808f0e961d8c05887cf02ea0da43e68297019a02740138781025a142427884f509fa206c1a5838902ae1f2c3cc81b5027621343a240cd8ec61f3c3a580b10dfe085406681bb0f3208440ac81ff05aa17ec281816709d615dc3c040f18fc6011c3dc40a386521fbc0be80a306820a0c0e28127023a0792051c13b0ef203c419582c1038a12aa028c0a1006a018c028877902e204fc2b1813702fa05ec07c80a281430534050813c85231c1c02386fa848f1dac023875e837705dc0a682470e8900e63b287d900721ed20a7c4f30a1606ea07ac7c5003f1efc36786d10f8e007c07a81670d9e1b44015836f10be05e44488290803f011c3d8877f003e1b4405e8797092e05a401a87610dfa1b3c0ab8071050a0af4394808d025e1f0c14f80b9025a1c741a5858f0612140418d832f10361d7205ec14f0295007e3bf80470f621d8404e86fd003e1b3c368815b017a010c281852709d60a843cb80ef0aee1d24177821705021ca43e181b3025a0412150c86702950a464208115910a0452139c1750ae20d7c439427180421f3a130c0210f89097e1f3877a84a3107c469424d852e1d3a122c82b10fd08fe0108768847b0bbc401829f0562105a011c023008508e619987ca846f116c2f24083810602aa11ac0a5015608e411f423382ae1e7a118c3370fa5089e04e810f046508961f28224839300740e4414b8042052a0cbc2a1032d001e2e6800682030c4c08041198cba15941154115822a218408c417586da0aec2bc406b89c6097c27240078be21974035400382b6089c28184ff0a4e142c0018175000e02fa113c023074d02fe01180be825f231c09786ec843b16a42cf821d0b3901de0438076807b100c2a884f90079089619884a304e1088e072868f00b905ae06e816b01e10866208886283e30b1c09583fa837307c40ef40bb891610440dc4099817602620afc00507a5052e0a5884702bd03d6420836f01e9085e0618894841f04b42cb4113873e06d40894201856e0bbc061823d10ee20642b941f7819209b446a415f806a04f43a2815f0402024c46780e2832f103c21d414986ba118204fc56303ba027a079c19707b501e601a8177027a03cc03c8148837b0b040de816283970a641a183cd04f609e400681630a5104961f081251105045e1b88116822708bc1b882bb02261ff20a5c14b02790716118819b06da220a0dec011051906e61e18428834f11e40d341ab86da06aa0a5c20f02990286050880281ef03dc0a541b585660aaa0d5c8830e850596014857904f60d9414d413790be0dbc20c410981a60422054c22502ca0a9c2078367026e02a20d3c47b053d064e1518308817f06cc05f805c80df01bc1ac419181760fba037c4e504ae1372033c1a500ce01ba0c2c2910e060d843db407980f2005a03bc0bb0c35019e03b8066825f021c46386fc822720841394103811e059c42081ca8203089c081819302261244142809d113a219c01084b304c20d941c881a702ce07140d584a30d361a5433181b50d3e03a40c881850c3e194c080812f0a560c820dac6330fd619dc0e682170ac219a20d5c4b30e0e1f1c3998789011206cc2d986630cbe1fec25d8660834f040c0c9811309220a1404e889d011e219c01084b304c20d941c881a709461a540de81ab01d208ec3fa8250834f027401086e50e66072c1118773105a06e2089c08f06ca0c9c1f1873b07820efc15a82af0e3a0d3422882e3066206440fa4103896608a40c982a909460084259826106ca069c34a810302d2059c04e8113032218d430f866302021e02089c4b301d219dc21b843d093a198c23882170cd1040e0c98365004212cc13081a70552128c0de811310ce18641b28695072212cc0d580e9048a198c0818780835718cc44486770cc606d421a81030a76) (q (ReplayFast.packedGroup 6 0x10615680d300fa0104144851b051e053a032c06b065e01bc04e802305aa043c280881b01ce03ac069826301e205c403283050b0101be04e802305aa043c280881b01ce034c09e80f080d70274022815b01e21e1c0158078804b000c05d84110a7a06f430c82ef09160c3c056853d000610440de80bb013a085c00e812f011a00c407a8003065e0bbc009802300360d2c27f850109e6206c08d80e701d6034c1318065007202a43c980250ef501960b88563043a05f404a401d842e00c4177808f00461ae41238711003a01940b781770eb601ac3b484110a7a0a04081809d0c321d9c3ab81b301de04b4059406b85de01aa032c2ef0062091c10b86b9011e02dc2b180db00ca01ae07d876880cb008c388801d0d72023c071809d021e1da405d84110502040c3ad86190ece1d5c02181b301de04b4291403180421da4177829f078a206410b808d011e10340bf8423048a02dc0108003065e004c011812f00620b2c12a81ff03c605b404e810f008a208416a84890a0216a440d80eb04c608b40cf84490b3500c61778819004200d42b1818301a6038c04e810f008a039c2a382d48007023c001840d02fe108c05b802105de004c10b8245104e0a7c046881906220c2c2448821015a078c02b82cb006a158c0c180d301361da4097809d011e008c02282d50a02206c0728263006208ac01588e9002e042c0cf4031888605b42ce80830b35000e1778013011e000c01886b9048e00d414f830d0616123c2408489055e10bc4128349119222ea018c01305de000c34987d701ea0ccc10b801181ea008c045808d03f61cc2001c0f505de004c01180c3018a0274018801110aa225c3988769010e01bc1478297000601943ee401180260bbc05680c3018a0274018801101a601ac144828f00de1da4177808f00e501be00982ef015a030c062809d00620044069806b01ea023c03783330fae01ce24580fb037d01be07a80230116004404d80d3018a0274061808d015a039c2dd85190a3613f401f84f30a7e01bc39882d51116087c0af406f81ea0bbc009841109160a7c0df83c1055a0b9c037406b811a03d401182cb048e00e404583330082175c28c82bf09fa05643c9880301e1004601880c5018602341778013011e01fc055800d00220694035807308a606ec078406b811e04fc2b1828d02fa05ec0c5806b024501fe42d8073027e158c09e817d01d901ce07a80230596091c01c808b066616342f483150bad00c6062809d0186023407a82ef0026008c03981d103b6077401880d900aa01fc052885b019a091c01c82c501160ccc20f8427117e16342f485e10382083406b844b0b6605dc40181a10b561cc41f5811f036214e2066c08f027e078409e80ec816f07440ed80d9069d029606c888e8103029c02384390dc901ee05380470dc901ae03584e108bd00ce0a48686805b098407a401584860962009c2f501ba004c1028011001600d401880ab004e05fc0b582c90a82109c016829b081600cc12e87a5002900ce1fc83af04fd00b60098205006200d417a802702d615041dd401581ba0bd4055880f010204cc11a820c8027004c17a80dd101e020400a80490ac60044005829b01561b240d3827d04f60d141d888ad06860f3a00ac0130f5a023417a80dd101e02040bf817702fa061c0c780f5002a22b429e8095038a06ac0fe401580461eb40bf87310112006c17a829f02fa05dc06e8189030e062c01680ad018a0254055800d002a012c0198111035e017428682d7008b02f404e4033813a0dcc30c827f060e0872016c2f50046037440780811016025410380890f3e1da43c380b902ae1602009c2f501ba203c0408013065205f401680a51016003402b80cd034e01ec2948362805b004c194871302ee05f40c580c5013a1eb417a80dd101e020404a80cd038a02ac44782c9001a0a640a1827d04f60ea41ad81a3016d004e01182f501ba203c04080110016004c0168035006600c429680ab015a031402286c9034e084407a82470116084c423834302a2051c13f827b02660ed4294828f033e078c131826b03220cbc075851b003613cc41a4213834e1b2406282f501ba11dc195832d06060b2413f842b06ca0f3a108c8190816091423b827f084a09ea102c32902fe009a0acc15905a907fe34480c5090a078c02b85f7094107ee05c858883cb106c34041c581ba111a0dec2870495008e01186f0837721fc0f1871d035609fa0d1c46f0a69064e27f84f30a1106461c98192831b20cc01d40538856014c2e04155886e12620a2c18d07da06f44104137804e0d4c20a411d8f2a055c3be40af81aa02ba08ac0c5012903ee3bc83d4817f18c4109825b009102ce28f8104806f06cc01b80b2817b05643cf40b382aa189a011c70501661bcc3568023013a1bfc0108291017a1bdc01a81690e0e125c355828500e20af414f87030e3a055c18480bf0e120ff400f812f011a116c2d285a7027e0884450828c817f1bfc011809d092e05a435586ad057a0084148829f0e3a0c2419786890dde02f437b80b30de6055c03886ed0e0e10440cc812f011a1c0439c85a50a2a081427583e90af902ce011809d02d21bfc24b86ad0d56217c38e84548047008c379802b0dfe210435686ab042a1c1442f817911220dbc0b38114814f1de436640238dfe1c1437e86ad0d56) (ReplayFast.packedGroup 6 0x1cc4026802d055a0d0c157805f0f3e141c286850f0a020d2c0a9804502ae1e1c2bf802b028604c40698117004a01a440b402d8062023400c8007004e1da400787d70d9200b4011808b00061d44058808f0ef200dc3f28025066e050c14c81cb0f0e0a2414582790f3e0794160837d07560eb40ab842f0346024c1a58069071a20a201bc2e900060ce407e88b4804b00b401187dd052e00c404687690116001c3f28415004a116c2e385eb02320ee410787868063001c0138769001e1f5c17480190d9200b4011808b011e1de401481b503ce15c415b856d013a0d143ee81a3061204dc19c87e505fe009422d82650bd607cc33c400f80061d440588023000e009c016801b015e0e2406a87310a32146c402851109e60a3c04b80051069001e0018751005a006401a802302fe01243b480d301621f3c01887d7001e01d405783890e62146415b8511115e001a018c0030ea200643b480b1004600b40bf803500921f3c045845d0fba023c3bc86c901c2037c1d8839f07921e7c00e8787025223a40898841045e161c0468145058210743f2811908b607dc2c5401d80460a5c0ab812d03260d2a00cc0230036006400e802d011e1b843dc87d7005e0a4c3b480f1016220d43e784f104aa0ba427e8787103208cc1a5401d805a008c3dc83a10ed100660018750802b008c0f7815880271e24023877a8023000c060400f83a222aa003c0350ae200a444680c7021a01b2001c003011e032c0078019003a001c07882550dd200743b4801d001e0064003802b031a006400a80cb001e007410b800710d2000c13a8013030a0cfc046812f0022170a003c769000e027405e802300aa0b5427f84f30f7215d43c3401d8032003c0658007013a008c010804f00b6091c01880a904ca00da00cc00f01960bbc003809d002a000c0478023042e006407d885f003a01443b387110eae1d6c00d8619025a03bc0d981050a4e140c113405190be008c0208001813a008c38a87190e3e1cbc16a812d0a0613fc29384f308660d4413c828f025e0002020c09d04ca008401bc61905aa140440d80f7003d00763b687e10f461cd43c5801b025a00da00cc035003a05fc194808f0ef2032c43f83c705de001c001833f104e006424d401d8196085c00a80030046105400e8731004a004c07a833f011a1f5c19880890bc5003e06582ef000e027401181771032003c01a85630142085c19480d3003a1cc43eb806b021e0d2c3b4850110360262007c0cb05de206407880cb05de206403d8177002a023c3a2814d02c20f0c007820b1096019c157803a800f001c028823f0402014402080070042023c02a8731004603141778021017221fc37087b9078a00bc14a824511160c2c34484f5065e121424a881b0cda015c0844055802a1f72028c271000d01060038271000e0314177817f006a0ca43bc8003011e0cfc122830a80230cdc19a87c0800f00540018027018a004c0208415003a1f5c01280f5067e0cc411287df0ed6116c00880070d2d0106013801300060cfc30340398f06055c3cd40258fc60ff43ee401580820054012840f01e100960208015048e000c011801301ea0cfc01c83a1004900c600180310fcd007600187e4802b005414c8288802b00740018013067e0054207813f01b20b1c42a841f084e015424d80c503e1005600981a500060cfc00e805102ee05f40308055002a0b1c20f84270a9a0074001804100f60bbc04780c50502126a00ac2ef01b2029400a84a080c30694177885501b2029408a84a080a3004c0d28003067e010403d801d011e02dc2b182c710aa036c3f48061070607840328051037d019600e804100f60bbc047828080a3109c20f8003093601440db406185320a2a02ac00300260cfc0df4051884e107c24d824104350106001817f0816010401a837f0ac6231419283f88083023c0bf840b084602dc00e802105de000c0118013008201541fc838100c201940a08791107e0b2c19f8051011a09b410482cd00590196030840b02fe000c00e82ef0026010402a8181004608ec028c33f01d20142030c40b02fe000c00e82ef0026010402a83f7078e0fe42118021011e10dc1d988210936015c062821b088a09040cf40558bb2033c3c840518eda1f6c3de83a10f910106205817f0006004c00e8423067e0bbc0478826803b004c013801d000608a419e808f004205fc2058423016e06b402083f903020e0402a819500a10156001808f107e077c13482530d7606a2028c003039a09b40f5849f013a025402281d48083000c12b83f48063011c3de401d803a1efa012c0030f7a0404078401d800608a419e8391011e009c1f2802102fe102c21180b700622224012804103f20072020c02301161d8a00ec5e30b5616fc2d9801d0bcd00960aa846b00490076127822d099e0072018c08f004e102c0bf8423016e00840018229067a00c40fa80e904a2210c23582c70c2e126422082cc8063000c3e94025878e0fda00ec4010ace15bc29b84ed02e6071c1334003819600c407a800305de004c0478023042e023400e8041082206f40128081060603ec02883a9007202a404e807704bd010610b801d025e023401880f500060bbc009808f00461f5c39883a10172029c078806504de03142478717008221b42b1813f02e2128442d820302f6018402a81b903ad))) (q (ReplayFast.packedGroup 5 0x8c10a88310fe60324000830f01120f5c2c0400f800e0084004807b004e023c45681d302c9000610a80010012000c41880070042009c423801f00460234064871100c61c7a000c0070042009c004807b011e22b40cc8019108e008c001873d00221d5431e804103a60002004c0070012103c0108027011e01ec009829d00b2065c00783da80270a7c003802100f6009c04783c3001e1c74009400f800e0024207800f0042009c00184970916027419f81010029004e003802100f600242078027011e0b6c44e8009000e00840138003050a0322004c019000e0084013808f0006002401a814b002600940d2802b053e03ec1e08029017e0a2c01680c902d2125c184833f033609bc13b8249002e070c0e780f8805b00240038021004e023c012802b01f60a7c1878473116900ae3bc80070042009c047812b05da0bac0b8813f0e4207f2012c0070042009c0048779006a023c1468029053e0bb417580250e420bf407983e08053001c0108003020e049c04f4025801200d41468013011a1de40038021004e007c047829d05da0bac3908219067e0b3411084688027001c01080270012052c3bc80350032023c0018571056e05d4014835f107a21ec43c80530586073c0ec817b0749002600c80070042004c14d80070042009c402800f004a001c0108027003e008c015872f0fbe1edc026802f080602442a587e1001202ec3ce402b801e001c010801f004604b401587bb007a1cca015c0a90536061400780070042009c00f8023011207a40158793029a02ec42d87bd0946116c019402b800602d40038021003e007412340258032001c0108027003e000c01187530e9e1cfc012829b0e8e20140f480890e15009600180190e7e1d3c35a80070042009c00f808f02961d0439e801d01a201c40ae40158eaa1db400a87a2801f1b640038021004e007c047800300321e0c007872d00e22274139876502ba1f5400e879a8033001c0108027011e013c42f817906de21040b3803501f60bf4092400f80061d3402680070042007c0118089004e1e0c00c87d5001e0a142998085013900663c180070042007c0118089000602d400c87d9004e006c1c881e90f6a052c01c80428033001c01087d900061d34013801f004613ec27f85490a1600643ea81ed0f6a052c3cd80250e5a02d402681c9055a217c3c1801d0ec9009600c80070042009c01184fb0a921f643ea81ed0f6a052c3cd86d9003e023c001889100e21d940ae801d0f05006628184eb001f001c20780210db2000c3a68027050a219c081809d0f3615dc3c14007800e009c0018751011e00643bc80230ed202c400787d70062) (q (ReplayFast.packedGroup 4 0x9e4006839b07a215940b18093023a0ff43db40058046001c010801f0112009c004813b108e000c00580bf00f6023c45682e90002027424b8309065e0a140b4800f01a2006c147829b002609dc3d7819d027e092406981af0cda146428d803f09e6017400285448027001c010802700020274142829b051e008c008801f0112002c004807b011e22b4174849706120cbc0b48003001e0344046819900321b241df801b04fe0bfc1cd83d10582058c14682cf0096041c093812103b201240cf813901a6098c2ea8135044603fc3c584b70145002e0038021004e000404e8285001201ec04788ad001600d401d4011800e008400f80230112009c004807b011e22b41748001013a125c184832f050a000c00780d10276211c009834b0a02206c07380d3002a004431880bf0ac6002c01d40158046000c00780d1000e008400f834b09fe13cc0138001013a0a14002804d049a1512009c0070042009c000809d050a05a4004800f011a01ec04788ad0332006400f80230ece1d5c3b68297025a116c2d0858f0772169a008c0070042007c0118089004e002403d808f115a0ba4000809d092e0c2419781690006003c068801b069613fc280850b1036017407581af0bbd0006004800f011a0064003802100f6009c04788ad0d920ba4423801f0006) (ReplayFast.packedGroup 2 0x380210006007c0138009108e0064007800101a2027414280050e221c6438f801d0e5d001600c80070042009c00488470022002c002887c8017002400c80070042009c4238399008e000404e8285001e023403d808f115a0664364801f04f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14091 : (runProg 6 (evenMask 217) (s14091,get4 s14091 0) p14091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h71 h72 h88 h98 h103 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u68 := (R u88 (R u72 (R u71 Z385 71) 72) 88)
  have u80 := (R u88 (R u72 (R u71 Z387 71) 72) 88)
  have u104 := (R u88 (R u72 (R u71 Z389 71) 72) 88)
  have u24 := (R u88 Z1201 88)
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
  have u40 := (R u38 (R u37 (R u6 Z1909 6) 37) 38)
  have u46 := (R u38 (R u37 (R u6 Z1914 6) 37) 38)
  have u54 := (R u38 (R u37 (R u6 Z1915 6) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s14091 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1475,(R (R Z2884 u24 24) u40 40),Z5116⟩,⟨Z565,Z1765,Z3187,Z5779⟩,⟨Z898,Z2367,Z3376,(R (R (R Z6858 u40 40) u68 68) u104 104)⟩,⟨(R u71 Z1190 71),Z2627,Z4906,(R (R (R Z7540 u40 40) u46 46) u104 104)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),Z1506,(R u121 Z2934 121),Z5408⟩,⟨Z660,(R u57 Z2080 57),Z3210,Z5852⟩,⟨(R u91 Z971 91),Z2421,Z3489,(R (R Z7240 u40 40) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2662,Z4956,(R (R Z7610 u40 40) u104 104)⟩⟩,⟨⟨(R Z167 u8 8),Z1535,(R u121 Z2978 121),Z5488⟩,⟨Z703,Z2207,Z3272,(R (R Z6417 u40 40) u104 104)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R (R Z2487 u80 80) u104 104) u108 108),Z3575,(R (R Z7324 u40 40) u104 104)⟩,⟨Z1356,(R u101 Z2734 101),Z5009,(R (R (R Z7798 u40 40) u104 104) u108 108)⟩⟩,⟨⟨Z482,(R u91 Z1598 91),(R Z3099 u108 108),Z5635⟩,⟨(R u71 Z770 71),Z2239,Z3314,(R (R (R Z6620 u40 40) u54 54) u104 104)⟩,⟨(R u88 Z1125 88),(R u98 Z2577 98),Z3778,(R (R (R (R Z7461 u40 40) u80 80) u104 104) u108 108)⟩,⟨(R u27 Z1395 27),(R Z2804 u102 102),Z5037,(R (R Z7814 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1487,(R u88 Z2889 88),Z5313⟩,⟨Z580,(R (R Z1813 u97 97) u103 103),Z3196,Z5789⟩,⟨Z908,(R Z2376 u102 102),Z3413,(R (R (R Z6862 u40 40) u68 68) u104 104)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z2641,Z4914,(R (R Z7544 u40 40) u104 104)⟩⟩,⟨⟨(R u98 (R u65 Z70 65) 98),Z1511,(R u121 Z2941 121),Z5431⟩,⟨(R Z669 u69 69),(R u121 Z2109 121),Z3258,Z5872⟩,⟨Z985,(R Z2430 u103 103),Z3508,(R (R (R Z7265 u40 40) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2667,Z4964,(R (R (R Z7706 u40 40) u46 46) u104 104)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z1548,(R u57 (R u27 Z3003 27) 57),Z5493⟩,⟨(R (R Z718 u70 70) u80 80),(R Z2220 u108 108),Z3276,(R (R Z6504 u40 40) u104 104)⟩,⟨(R Z1089 u69 69),(R u121 Z2525 121),Z3642,(R (R (R Z7370 u40 40) u104 104) u108 108)⟩,⟨(R u27 Z1377 27),(R u101 Z2742 101),Z5018,(R (R (R Z7802 u40 40) u104 104) u108 108)⟩⟩,⟨⟨Z507,(R u88 Z1634 88),(R Z3103 u108 108),Z5692⟩,⟨(R Z801 u8 8),(R u101 Z2304 101),Z3319,(R (R Z6628 u40 40) u104 104)⟩,⟨(R u88 Z1136 88),(R u98 Z2581 98),Z3827,(R (R (R (R Z7465 u40 40) u54 54) u80 80) u104 104)⟩,⟨(R u27 Z1403 27),Z2815,Z5041,(R u27 Z1403 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1498,(R u88 Z2900 88),Z5324⟩,⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z1826,Z3201,Z5811⟩,⟨Z930,(R Z2381 u102 102),Z3443,(R (R (R Z7194 u40 40) u80 80) u104 104)⟩,⟨(R u88 Z1238 88),Z2647,Z4942,Z7586⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1515,Z2946,Z5440⟩,⟨(R u6 Z673 6),Z2150,Z3263,(R (R Z6204 u40 40) u104 104)⟩,⟨(R u88 Z1016 88),Z2441,Z3519,(R (R (R Z7269 u40 40) u54 54) u104 104)⟩,⟨Z1319,Z2678,Z4981,(R (R (R Z7769 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R u27 Z1570 27),(R u121 (R u91 Z3029 91) 121),Z5535⟩,⟨(R (R Z723 u70 70) u80 80),Z2227,Z3280,(R (R (R Z6604 u40 40) u104 104) u108 108)⟩,⟨(R Z1094 u69 69),Z2541,Z3651,(R (R (R Z7374 u40 40) u54 54) u104 104)⟩,⟨(R u91 Z1381 91),Z2780,Z5026,(R (R (R Z7806 u40 40) u46 46) u104 104)⟩⟩,⟨⟨Z511,(R u88 Z1650 88),(R u121 Z3138 121),Z5734⟩,⟨(R u65 Z859 65),(R u101 Z2313 101),Z3352,(R (R (R (R Z6785 u40 40) u68 68) u80 80) u104 104)⟩,⟨Z1163,(R u98 Z2587 98),Z3854,(R (R Z7493 u40 40) u104 104)⟩,⟨(R u91 Z1424 91),Z2847,Z5055,(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨Z35,Z1502,(R u57 Z2923 57),Z5378⟩,⟨(R (R Z642 u5 5) u45 45),(R u98 Z1847 98),Z3205,Z5848⟩,⟨Z934,(R (R Z2404 u39 39) u45 45),Z3470,(R (R Z7207 u40 40) u104 104)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z2655,Z4949,(R (R (R Z7606 u40 40) u46 46) u104 104)⟩⟩,⟨⟨(R Z163 u8 8),Z1529,(R u121 Z2974 121),Z5452⟩,⟨(R u6 Z682 6),Z2162,Z3268,(R (R (R Z6320 u40 40) u80 80) u104 104)⟩,⟨Z1030,Z2464,Z3539,(R Z7284 u54 54)⟩,⟨Z1350,Z2693,Z4989,(R (R (R Z7773 u40 40) u54 54) u104 104)⟩⟩,⟨⟨Z459,(R u91 Z1590 91),Z3052,Z5601⟩,⟨(R u71 Z761 71),Z2235,Z3284,(R (R Z6612 u40 40) u104 104)⟩,⟨(R u6 Z1103 6),Z2568,Z3753,(R (R Z7408 u54 54) u80 80)⟩,⟨(R u91 Z1387 91),Z2797,Z5033,(R (R Z7810 u40 40) u104 104)⟩⟩,⟨⟨(R u91 Z550 91),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u121 Z3149 121),Z5747⟩,⟨Z878,(R u101 Z2322 101),Z3359,(R (R (R Z6831 u40 40) u68 68) u104 104)⟩,⟨(R u88 Z1178 88),Z2613,Z3868,Z7520⟩,⟨(R u91 Z1430 91),(R Z2857 u103 103),Z5089,(R u91 Z1430 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1476,(R (R (R Z2885 u24 24) u40 40) u54 54),Z5127⟩,⟨Z570,(R (R Z1786 u33 33) u39 39),Z3193,Z5780⟩,⟨Z901,Z2368,Z3378,(R (R (R Z6859 u40 40) u68 68) u104 104)⟩,⟨(R u71 Z1194 71),Z2630,Z4908,(R (R Z7541 u40 40) u104 104)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1507,(R u121 Z2938 121),Z5409⟩,⟨(R Z665 u69 69),(R u121 Z2093 121),Z3219,Z5863⟩,⟨(R u91 Z973 91),Z2424,Z3491,(R Z7242 u46 46)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2664,Z4959,(R (R Z7611 u40 40) u104 104)⟩⟩,⟨⟨(R (R u6 (R Z268 u5 5) 6) u8 8),Z1536,(R u121 Z2979 121),Z5490⟩,⟨Z704,Z2211,Z3273,(R (R Z6418 u40 40) u104 104)⟩,⟨(R (R Z1066 u5 5) u53 53),(R u121 Z2516 121),Z3602,(R (R Z7345 u40 40) u104 104)⟩,⟨Z1357,(R u101 Z2736 101),Z5014,(R (R (R Z7799 u40 40) u104 104) u108 108)⟩⟩,⟨⟨Z485,Z1606,Z3100,Z5637⟩,⟨(R Z773 u80 80),Z2242,Z3315,(R (R Z6622 u40 40) u104 104)⟩,⟨Z1130,Z2578,Z3780,(R (R (R (R Z7462 u40 40) u46 46) u80 80) u104 104)⟩,⟨(R u27 Z1397 27),(R Z2805 u102 102),Z5038,(R (R (R Z7815 u40 40) u54 54) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1493,(R u88 Z2892 88),Z5316⟩,⟨Z583,(R (R Z1814 u97 97) u103 103),Z3198,Z5793⟩,⟨Z916,(R Z2377 u102 102),Z3415,(R (R Z7180 u40 40) u104 104)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z2642,Z4918,(R (R Z7545 u40 40) u104 104)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),Z1512,(R u121 Z2942 121),Z5432⟩,⟨(R Z670 u69 69),(R Z2112 u97 97),Z3259,(R (R (R Z5998 u40 40) u68 68) u104 104)⟩,⟨Z1003,(R Z2432 u103 103),Z3509,(R (R (R Z7266 u40 40) u46 46) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2674,Z4972,(R (R Z7707 u40 40) u104 104)⟩⟩,⟨⟨Z406,Z1551,(R u57 (R u27 Z3012 27) 57),Z5503⟩,⟨(R (R Z719 u70 70) u80 80),(R Z2221 u108 108),Z3277,(R (R Z6570 u40 40) u104 104)⟩,⟨(R Z1091 u69 69),(R u121 Z2529 121),Z3644,(R (R (R Z7371 u40 40) u46 46) u104 104)⟩,⟨(R u91 Z1378 91),(R u101 Z2745 101),Z5021,(R (R (R Z7803 u40 40) u46 46) u104 104)⟩⟩,⟨⟨Z508,(R u88 Z1641 88),(R u121 Z3132 121),Z5718⟩,⟨(R Z803 u8 8),(R u101 Z2307 101),Z3326,(R Z6750 u68 68)⟩,⟨Z1139,(R u98 Z2583 98),Z3828,(R (R (R Z7466 u40 40) u80 80) u104 104)⟩,⟨(R u91 Z1421 91),Z2824,Z5051,(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1499,(R u88 Z2903 88),Z5326⟩,⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z1827,Z3202,Z5820⟩,⟨Z931,Z2382,Z3446,(R (R Z7199 u54 54) u80 80)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z2652,Z4945,(R (R Z7597 u40 40) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1517,(R u57 Z2951 57),Z5441⟩,⟨Z674,(R u98 Z2152 98),Z3264,(R (R Z6262 u40 40) u104 104)⟩,⟨(R u88 Z1022 88),Z2442,Z3521,(R (R Z7270 u40 40) u104 104)⟩,⟨Z1324,Z2682,Z4984,(R (R (R Z7770 u40 40) u46 46) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R u91 Z1580 91),(R u121 (R u91 Z3038 91) 121),Z5571⟩,⟨Z724,Z2229,Z3281,(R (R (R Z6606 u40 40) u46 46) u104 104)⟩,⟨Z1095,(R (R Z2562 u34 34) u54 54),Z3727,(R (R Z7375 u40 40) u104 104)⟩,⟨(R u91 Z1383 91),Z2781,Z5027,(R (R (R Z7807 u40 40) u46 46) u104 104)⟩⟩,⟨⟨Z512,(R Z1655 u80 80),(R u121 Z3142 121),Z5735⟩,⟨(R u65 Z862 65),(R u101 Z2316 101),Z3353,(R (R (R Z6798 u40 40) u68 68) u104 104)⟩,⟨(R (R Z1173 u7 7) u24 24),Z2589,Z3861,Z7499⟩,⟨(R u91 Z1426 91),(R Z2853 u103 103),Z5066,(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1503,(R u121 Z2931 121),Z5379⟩,⟨Z647,(R (R (R Z1869 u68 68) u104 104) u108 108),Z3206,Z5849⟩,⟨Z935,(R (R Z2406 u39 39) u45 45),Z3471,(R Z7212 u54 54)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z2656,Z4953,(R (R Z7607 u40 40) u104 104)⟩⟩,⟨⟨(R Z164 u8 8),Z1530,(R u121 Z2975 121),Z5457⟩,⟨Z683,(R u98 Z2163 98),Z3269,(R (R Z6369 u40 40) u104 104)⟩,⟨(R u88 Z1033 88),(R (R (R Z2483 u80 80) u104 104) u108 108),Z3568,(R Z7287 u54 54)⟩,⟨Z1351,Z2695,Z4995,(R (R Z7774 u40 40) u104 104)⟩⟩,⟨⟨Z475,(R u91 Z1591 91),Z3069,Z5606⟩,⟨(R u71 Z764 71),Z2236,Z3303,(R (R Z6614 u40 40) u104 104)⟩,⟨(R u6 Z1112 6),(R u98 Z2570 98),Z3754,(R (R (R Z7415 u40 40) u80 80) u104 104)⟩,⟨(R u91 Z1388 91),(R Z2800 u102 102),Z5034,(R (R Z7811 u40 40) u104 104)⟩⟩,⟨⟨(R u91 Z554 91),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u121 Z3150 121),Z5749⟩,⟨Z883,Z2325,Z3372,(R (R (R Z6848 u40 40) u68 68) u104 104)⟩,⟨(R u88 (R u71 Z1180 71) 88),Z2621,Z3874,(R (R Z7531 u40 40) u104 104)⟩,⟨Z1447,Z2859,Z5090,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1481,Z2886,Z5134⟩,⟨Z576,(R (R Z1787 u33 33) u39 39),Z3194,Z5783⟩,⟨Z904,Z2371,Z3403,(R (R (R (R Z6860 u40 40) u54 54) u68 68) u104 104)⟩,⟨(R u88 Z1229 88),Z2632,Z4909,(R (R Z7542 u40 40) u104 104)⟩⟩,⟨⟨(R u1 Z43 1),Z1508,(R u121 Z2939 121),Z5412⟩,⟨(R Z666 u69 69),(R u121 Z2102 121),Z3245,Z5870⟩,⟨(R u91 Z977 91),Z2427,Z3493,(R Z7245 u54 54)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2665,Z4962,(R (R Z7697 u40 40) u104 104)⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),Z1539,(R u121 Z2981 121),Z5491⟩,⟨Z707,(R Z2217 u108 108),Z3274,(R (R Z6420 u40 40) u104 104)⟩,⟨(R (R Z1067 u5 5) u53 53),(R u121 Z2519 121),Z3613,(R Z7347 u46 46)⟩,⟨Z1358,(R u101 Z2738 101),Z5016,(R (R (R (R Z7800 u40 40) u54 54) u104 104) u108 108)⟩⟩,⟨⟨Z501,Z1622,(R Z3101 u108 108),Z5647⟩,⟨(R Z798 u8 8),Z2243,Z3316,(R (R Z6624 u40 40) u104 104)⟩,⟨(R u88 Z1132 88),(R u98 Z2579 98),Z3823,(R (R (R Z7463 u40 40) u80 80) u104 104)⟩,⟨(R u27 Z1398 27),Z2806,Z5039,(R (R (R Z7816 u40 40) u54 54) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1495,(R u88 Z2894 88),Z5320⟩,⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z1817 u97 97) u103 103),Z3199,Z5798⟩,⟨Z918,(R Z2379 u102 102),Z3417,(R Z7182 u46 46)⟩,⟨(R u88 Z1236 88),Z2644,Z4930,Z7579⟩⟩,⟨⟨Z88,Z1513,(R u121 Z2943 121),Z5434⟩,⟨Z671,Z2117,Z3260,(R (R (R Z6000 u40 40) u68 68) u104 104)⟩,⟨Z1005,(R Z2434 u103 103),Z3512,(R (R Z7267 u40 40) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2675,Z4979,(R (R Z7708 u40 40) u104 104)⟩⟩,⟨⟨(R u1 Z411 1),Z1552,(R u57 (R u27 Z3014 27) 57),Z5505⟩,⟨(R (R Z721 u70 70) u80 80),Z2224,Z3278,(R (R Z6572 u40 40) u104 104)⟩,⟨(R Z1092 u69 69),(R u121 Z2532 121),Z3645,(R (R Z7372 u40 40) u104 104)⟩,⟨(R u91 Z1379 91),(R u101 Z2746 101),Z5022,(R (R (R Z7804 u40 40) u46 46) u104 104)⟩⟩,⟨⟨Z509,(R u88 Z1643 88),(R u121 Z3136 121),Z5722⟩,⟨Z830,(R u101 Z2310 101),Z3339,(R (R (R Z6756 u40 40) u68 68) u104 104)⟩,⟨(R Z1146 u70 70),(R u98 Z2584 98),Z3830,(R (R (R Z7467 u40 40) u80 80) u104 104)⟩,⟨(R u91 Z1422 91),Z2833,Z5052,(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,(R Z2906 u104 104),Z5366⟩,⟨Z618,Z1828,Z3203,Z5842⟩,⟨Z932,Z2401,Z3447,Z7202⟩,⟨(R u88 (R u72 Z1241 72) 88),Z2653,Z4946,Z7604⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1518,(R u57 Z2955 57),Z5443⟩,⟨(R u6 Z676 6),(R u98 Z2160 98),Z3265,(R (R Z6264 u40 40) u104 104)⟩,⟨(R u88 Z1026 88),Z2445,Z3524,(R (R Z7271 u40 40) u104 104)⟩,⟨Z1329,Z2685,Z4985,(R (R Z7771 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z443 65),(R u91 Z1585 91),(R u121 (R u91 Z3040 91) 121),Z5587⟩,⟨Z728,Z2230,Z3282,(R (R (R Z6608 u40 40) u46 46) u104 104)⟩,⟨Z1100,(R (R Z2564 u34 34) u54 54),Z3750,(R (R Z7376 u40 40) u104 104)⟩,⟨(R u91 Z1384 91),Z2784,Z5028,(R (R Z7808 u40 40) u104 104)⟩⟩,⟨⟨(R u91 Z544 91),(R u98 Z1752 98),(R u121 Z3143 121),Z5736⟩,⟨(R u65 Z866 65),(R u101 Z2317 101),Z3355,(R (R Z6803 u54 54) u68 68)⟩,⟨(R u88 Z1176 88),Z2594,Z3862,Z7513⟩,⟨(R u91 Z1427 91),(R Z2855 u103 103),Z5076,(R u91 Z1427 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1504,(R u121 Z2932 121),Z5399⟩,⟨Z654,(R u101 Z1901 101),Z3207,Z5850⟩,⟨(R u27 Z941 27),Z2411,Z3472,Z7216⟩,⟨(R u88 (R u72 Z1247 72) 88),Z2657,Z4954,(R (R Z7608 u40 40) u104 104)⟩⟩,⟨⟨Z165,Z1533,(R u121 Z2976 121),Z5462⟩,⟨(R u6 Z685 6),Z2170,Z3270,(R (R Z6370 u40 40) u104 104)⟩,⟨(R Z1039 u68 68),(R (R Z2485 u80 80) u104 104),Z3572,(R (R (R Z7299 u40 40) u80 80) u104 104)⟩,⟨Z1354,(R u101 Z2729 101),Z5003,(R (R Z7775 u40 40) u104 104)⟩⟩,⟨⟨Z480,(R u91 Z1592 91),Z3076,Z5618⟩,⟨(R u71 Z765 71),Z2237,Z3311,(R (R Z6616 u40 40) u104 104)⟩,⟨(R u88 Z1122 88),Z2571,Z3756,(R (R (R Z7436 u40 40) u80 80) u104 104)⟩,⟨(R u91 Z1390 91),(R Z2802 u102 102),Z5035,(R (R (R Z7812 u40 40) u54 54) u104 104)⟩⟩,⟨⟨(R u91 Z557 91),(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3158,Z5751⟩,⟨Z888,Z2361,Z3373,(R (R (R (R Z6856 u40 40) u68 68) u104 104) u108 108)⟩,⟨(R u88 (R u71 Z1182 71) 88),Z2623,Z3875,Z7538⟩,⟨Z1449,Z2864,Z5091,Z1449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1483,Z2887,Z5141⟩,⟨Z578,(R (R Z1788 u33 33) u39 39),Z3195,Z5787⟩,⟨Z906,Z2374,Z3412,(R (R (R Z6861 u40 40) u68 68) u104 104)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z2639,Z4911,(R (R (R Z7543 u40 40) u54 54) u104 104)⟩⟩,⟨⟨(R u65 Z69 65),Z1509,(R u121 Z2940 121),Z5424⟩,⟨(R Z668 u69 69),(R u121 Z2106 121),Z3251,Z5871⟩,⟨(R u91 Z980 91),(R Z2429 u103 103),Z3495,(R (R Z7257 u40 40) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2666,Z4963,(R (R (R Z7705 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z1545,(R u121 Z2982 121),Z5492⟩,⟨Z716,(R Z2219 u108 108),Z3275,(R (R Z6502 u40 40) u104 104)⟩,⟨Z1077,(R u121 Z2523 121),Z3619,(R (R Z7362 u40 40) u104 104)⟩,⟨(R u27 Z1364 27),(R u101 Z2740 101),Z5017,(R (R (R Z7801 u40 40) u104 104) u108 108)⟩⟩,⟨⟨Z506,(R Z1628 u24 24),(R Z3102 u108 108),Z5661⟩,⟨(R Z799 u8 8),Z2249,Z3317,(R (R Z6626 u40 40) u104 104)⟩,⟨(R u88 Z1134 88),Z2580,Z3826,(R (R (R Z7464 u40 40) u80 80) u104 104)⟩,⟨(R u27 Z1402 27),Z2813,Z5040,(R (R Z7817 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1496,(R u88 Z2898 88),Z5322⟩,⟨(R (R Z615 u68 68) u108 108),Z1818,Z3200,Z5799⟩,⟨Z929,(R Z2380 u102 102),Z3441,(R Z7185 u54 54)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z2646,Z4937,(R (R Z7580 u40 40) u104 104)⟩⟩,⟨⟨(R u1 Z92 1),Z1514,(R u121 Z2945 121),Z5436⟩,⟨Z672,(R u98 Z2148 98),Z3262,(R (R Z6202 u40 40) u104 104)⟩,⟨(R Z1011 u24 24),Z2435,Z3517,(R (R Z7268 u40 40) u104 104)⟩,⟨Z1307,Z2676,Z4980,(R (R (R Z7709 u40 40) u54 54) u104 104)⟩⟩,⟨⟨Z429,(R u27 Z1558 27),(R u57 (R u27 Z3015 27) 57),Z5507⟩,⟨(R Z722 u70 70),Z2226,Z3279,(R (R (R Z6602 u40 40) u104 104) u108 108)⟩,⟨(R Z1093 u69 69),(R Z2537 u97 97),Z3647,(R (R Z7373 u40 40) u104 104)⟩,⟨(R u91 Z1380 91),Z2748,Z5025,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104)⟩⟩,⟨⟨Z510,(R u88 Z1647 88),(R u121 Z3137 121),Z5732⟩,⟨(R u1 Z836 1),(R u101 Z2311 101),Z3351,(R (R (R Z6771 u40 40) u68 68) u104 104)⟩,⟨Z1148,(R u98 Z2586 98),Z3832,Z7492⟩,⟨(R u91 Z1423 91),Z2845,Z5054,(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1501,(R u57 Z2916 57),Z5377⟩,⟨(R (R Z640 u5 5) u45 45),Z1838,Z3204,Z5847⟩,⟨Z933,(R (R Z2403 u39 39) u45 45),Z3469,Z7204⟩,⟨(R u88 (R u72 Z1243 72) 88),Z2654,Z4948,(R (R (R Z7605 u40 40) u104 104) u108 108)⟩⟩,⟨⟨(R Z162 u8 8),Z1526,(R u121 Z2973 121),Z5447⟩,⟨(R u6 Z679 6),(R u98 Z2161 98),Z3266,(R (R (R Z6318 u40 40) u80 80) u104 104)⟩,⟨(R u88 Z1028 88),Z2454,Z3536,(R (R Z7275 u54 54) u108 108)⟩,⟨Z1331,Z2689,Z4987,(R (R Z7772 u40 40) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),(R u91 Z1586 91),(R u121 (R u91 Z3041 91) 121),Z5596⟩,⟨Z734,Z2233,Z3283,(R (R Z6610 u40 40) u104 104)⟩,⟨(R u6 Z1101 6),(R (R Z2567 u34 34) u54 54),Z3752,(R (R (R Z7403 u40 40) u80 80) u104 104)⟩,⟨(R u91 Z1385 91),Z2788,Z5029,(R (R (R Z7809 u40 40) u54 54) u104 104)⟩⟩,⟨⟨(R u91 Z548 91),(R u98 Z1754 98),(R u121 Z3144 121),Z5737⟩,⟨(R u65 Z875 65),(R u101 Z2320 101),Z3357,(R (R (R Z6810 u40 40) u68 68) u104 104)⟩,⟨(R u88 (R u71 Z1177 71) 88),Z2600,Z3866,(R (R Z7514 u40 40) u104 104)⟩,⟨(R u91 Z1429 91),(R Z2856 u103 103),Z5081,(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1505,(R u121 Z2933 121),Z5402⟩,⟨Z656,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z3208,Z5851⟩,⟨(R u27 Z954 27),Z2415,Z3488,(R (R Z7219 u40 40) u104 104)⟩,⟨(R u88 Z1249 88),Z2658,Z4955,(R (R (R Z7609 u40 40) u54 54) u104 104)⟩⟩,⟨⟨(R Z166 u8 8),Z1534,(R u121 Z2977 121),Z5474⟩,⟨(R u6 Z688 6),Z2175,Z3271,(R (R Z6372 u40 40) u104 104)⟩,⟨Z1042,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3574,(R (R Z7312 u40 40) u104 104)⟩,⟨Z1355,(R u101 Z2732 101),Z5005,(R (R (R (R Z7797 u40 40) u46 46) u104 104) u108 108)⟩⟩,⟨⟨Z481,(R u91 Z1597 91),Z3096,Z5634⟩,⟨(R u71 Z768 71),Z2238,Z3312,(R (R (R Z6618 u40 40) u54 54) u104 104)⟩,⟨(R u88 Z1123 88),(R u98 Z2573 98),Z3776,(R (R (R Z7453 u40 40) u80 80) u104 104)⟩,⟨(R u91 Z1393 91),(R Z2803 u102 102),Z5036,(R (R Z7813 u40 40) u104 104)⟩⟩,⟨⟨Z560,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z3179 u46 46) u54 54),Z5757⟩,⟨Z894,Z2365,Z3375,(R (R (R (R Z6857 u40 40) u46 46) u68 68) u104 104)⟩,⟨(R u88 (R u71 Z1184 71) 88),Z2626,Z3881,(R (R (R Z7539 u40 40) u104 104) u108 108)⟩,⟨Z1455,(R (R (R Z2882 u24 24) u40 40) u54 54),Z5115,Z1455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14091 ok14091)
