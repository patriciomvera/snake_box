import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s39200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841393) (lf 8781541969884674048014) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1116979578335592478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 9298023790048298139676) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 9150612004428334268512) (lf 15772459235) (lf 15772459235))) (node (node (lf 92919001325701) (lf 3522833) (lf 90165859401764) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 1116999922052169780) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953559217) (lf 8265006128515753967656) (lf 12953559217) (lf 12953559217)) (node (lf 136904835916005) (lf 16577708126) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371454885892) (lf 3244363) (lf 127556637229126) (lf 83418980840616371454885892)) (node (lf 8781505959783715618958) (lf 1135030260728823904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 893005) (lf 9298122878036193493036) (lf 893005) (lf 893005)) (node (lf 1144045712696983726) (lf 103363220307976) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946378253) (lf 3211649) (lf 1946378253) (lf 1946378253)) (node (lf 2023609) (lf 864774698855563288) (lf 2023609) (lf 2023609)) (node (lf 66526426882073) (lf 9298113881832055013440) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 122055186694156) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1138823) (lf 70926621089857) (lf 96766955749396) (lf 1138823)) (node (lf 125906229436549) (lf 107213658914856) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557138589) (lf 1008892085954936860) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681061) (lf 1135043453861691504) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1171595) (lf 3391773) (lf 1062939679261392932) (lf 1171595)) (node (lf 33538124898317) (lf 900827140743299136) (lf 33538124898317) (lf 33538124898317)) (node (lf 56630687899719) (lf 9371900844932887904296) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 5682227753418909384712) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309060) (lf 3277151) (lf 130857722298476) (lf 7822230220957885309060)) (node (lf 7583703085) (lf 1117019164512288870) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 8412526041208705155118) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132323242032) (lf 6493893502061884063756) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 103914386137229) (lf 1026904287253135384) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543129) (lf 9150548914451132366872) (lf 4362543129) (lf 4362543129)) (node (lf 745499) (lf 9372081002112122585152) (lf 745499) (lf 745499)) (node (lf 1153058410315186360) (lf 9445777877827245113356) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 9445777882225291624468) (lf 2483200005)) (node (lf 11745419399) (lf 94567329038380) (lf 11745419399) (lf 11745419399)) (node (lf 4362592315) (lf 756691606333358110) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 9529876494) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044522893318) (lf 3309873) (lf 1044943972181000234) (lf 81605370723245044522893318)) (node (lf 130304007577765) (lf 1008916280780783688) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 9372062974519473537064) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630988) (lf 6493920521460625080328) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330573011789929414664) (lf 3260781) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 434227) (lf 1144050657881211000) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 7379535397975390371892) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419))) (node (node (lf 105014032031887) (lf 878304192388087836) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 8412471988117571960860) (lf 1531963) (lf 1531963)) (node (lf 12839492371139302883356) (lf 9371972920119112007752) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 8658067565) (lf 8191048001141289992206) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 11208302727) (lf 3260681) (lf 10335485978) (lf 11208302727)) (node (lf 97318121824393) (lf 95666840666158) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114325167) (lf 1134993975838375966) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755017) (lf 98416626171930) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 3375425) (lf 108864268189756) (lf 1812111379)) (node (lf 61026184060971) (lf 1135023667417153620) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695949) (lf 7822320301741961707564) (lf 1695949) (lf 1695949)) (node (lf 9298226494919463764140) (lf 8191093033839028895752) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590831888008332066826) (lf 3252619) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6936804533563976614036) (lf 8264898033328603856920) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 1135006070466281524) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 1062926485121482764) (lf 7852564533) (lf 7852564533))) (node (node (lf 123155906789528) (lf 1134992876326379548) (lf 123155906789528) (lf 123155906789528)) (node (lf 68723839311931) (lf 783712104586002460) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265145767599913156766) (lf 1026937270790029396) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 792711605648752654) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155655) (lf 70927023808609) (lf 1152999578523074574) (lf 155655)) (node (lf 125905424130211) (lf 878296496611885096) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714830349899516968988) (lf 8412616103305648078876) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772442787) (lf 1144037459111051360) (lf 15772442787) (lf 15772442787))) (node (node (lf 756688309476966532) (lf 3277077) (lf 8707655926492527198244) (lf 756688309476966532)) (node (lf 90067113590792198824411146) (lf 864793392365174842) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 141300197695665) (lf 9371810772940340330536) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915945) (lf 16577822828) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117110136283283) (lf 3359063) (lf 14898937944) (lf 117110136283283)) (node (lf 35737416622125) (lf 1035953271707844708) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679501) (lf 9298167914032467279916) (lf 1679501) (lf 1679501)) (node (lf 9372022478413690945710) (lf 9127526408) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4093878293) (lf 702645114081869848) (lf 4093878293) (lf 4093878293)) (node (lf 1564839) (lf 7822320290746845429784) (lf 1564839) (lf 1564839)) (node (lf 66526426865737) (lf 1008911877164236864) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 140746884644876) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 116061638510497148122693696) (lf 846758099712180244) (lf 1204363)) (node (lf 8412526037914533249156) (lf 783720902490964012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472861) (lf 1026906484464451612) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079461) (lf 12013600776) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5167620109) (lf 3309861) (lf 11811553322) (lf 5167620109)) (node (lf 26941055082509) (lf 1008913531800387648) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 8412724196293774934056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 76974940848136) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 3375461) (lf 1062971565098647640) (lf 10268893331)) (node (lf 7583834161) (lf 136352529055856) (lf 7583834161) (lf 7583834161)) (node (lf 14966972559) (lf 7822320302841473335342) (lf 14966972559) (lf 14966972559)) (node (lf 958563) (lf 5682263784414951669772) (lf 958563) (lf 958563))) (node (node (lf 52228882915343) (lf 1134990678310223896) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639513) (lf 9298185917435860516888) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 954873079682203720) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 666610812995141646) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 738675007189975066) (lf 10000375941)) (node (lf 1384489) (lf 1135001673426501676) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 7895981169550786134046) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 891811142040076302) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837190347636870) (lf 3473717) (lf 140746079010858) (lf 927837190347636870)) (node (lf 103915460010125) (lf 1144024269602144328) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 6862999537914772619308) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824868412175078228012) (lf 8191020976244990836744) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893333) (lf 3211631) (lf 10268893333) (lf 10268893333)) (node (lf 1466531) (lf 6346382606463792283672) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 8265006135112823734324) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 738667307521572876) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140077751713934) (lf 954848888547205148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550665754) (lf 6420241642551826022428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 1117002666804641864) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389500989) (lf 90169483231246) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 130852219371546) (lf 13355835527)) (node (lf 97318121808009) (lf 1116999921649516590) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806208975238779568176) (lf 8264916056523206393896) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 62129454227529) (lf 2023466) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161191059) (lf 3506497) (lf 129754989428796) (lf 14161191059)) (node (lf 61026049810447) (lf 1026938372113596502) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679499) (lf 9150485875051465343020) (lf 1679499) (lf 1679499)) (node (lf 69826572574823) (lf 9127149576) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857884217955877012) (lf 7822194189957278826520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 9298059835337991585850) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 96766418878476) (lf 16712114389) (lf 16712114389))) (node (node (lf 123158188490904) (lf 1144021518205829148) (lf 123158188490904) (lf 123158188490904)) (node (lf 33539064438813) (lf 7822230220953321111580) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371950412022486253726) (lf 1135023662652325972) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887615) (lf 846754801177296910) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548883) (lf 70927023611969) (lf 693635712381304852) (lf 548883)) (node (lf 99517413531813) (lf 878304193193394216) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472891) (lf 7896161312436369653788) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930430971941) (lf 1035953266137808996) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 900812294652502150) (lf 3424537) (lf 11006574628) (lf 900812294652502150)) (node (lf 1417261) (lf 102263910432826) (lf 1417261) (lf 1417261)) (node (lf 1597507) (lf 8486403086197690269736) (lf 1597507) (lf 1597507)) (node (lf 128108474212521) (lf 17181892736) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339626117) (lf 3178845) (lf 17180917848) (lf 99516339626117)) (node (lf 62125695688745) (lf 1117018061242564708) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302181903) (lf 9371972904725949218860) (lf 5302181903) (lf 5302181903)) (node (lf 70926084202601) (lf 130851011411976) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10537361549) (lf 878296495538143256) (lf 10537361549) (lf 10537361549)) (node (lf 2023591) (lf 7896161310237346398232) (lf 2023591) (lf 2023591)) (node (lf 66526963769369) (lf 1026926275673751616) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643491687329514818043960) (lf 9445624755439914237964) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597603) (lf 141304358969569) (lf 122055723565076) (lf 1597603)) (node (lf 6912548903) (lf 878304193461829676) (lf 6912548903) (lf 6912548903)) (node (lf 139100905906333) (lf 1116978477548830748) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099005867797004452) (lf 9396215820) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 918828891447050372) (lf 3162411) (lf 103359999082538) (lf 918828891447050372)) (node (lf 59926672416781) (lf 105562445316160) (lf 59926672416781) (lf 59926672416781)) (node (lf 7896134315035445444742) (lf 8486529186987256873000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764565946594) (lf 8559919828922833928200) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671546515) (lf 3359079) (lf 1153051255569743960) (lf 10671546515)) (node (lf 106114751783081) (lf 139647305891952) (lf 106114751783081) (lf 106114751783081)) (node (lf 123159128408264) (lf 9150539919346505515054) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056437) (lf 7305577262904345001996) (lf 2056437) (lf 2056437))) (node (node (lf 12819095707) (lf 774704907143184412) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 1143997876692451352) (lf 16711622837) (lf 16711622837)) (node (lf 8389402709) (lf 8412679177889687191624) (lf 8389402709) (lf 8389402709)) (node (lf 17114816747) (lf 666610816082149390) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 3318163) (lf 84668301262874) (lf 1105927)) (node (lf 31338833158153) (lf 878300895061114926) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575611) (lf 9297933719155262193694) (lf 12953575611) (lf 12953575611)) (node (lf 1908841) (lf 16577101844) (lf 1908841) (lf 1908841))) (node (node (lf 3288457229) (lf 3424567) (lf 11811881008) (lf 3288457229)) (node (lf 846773498580074636) (lf 1008922877850550356) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876621) (lf 9371756731943835041836) (lf 876621) (lf 876621)) (node (lf 139104127639725) (lf 84671522357256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12416393365) (lf 3309935) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337380) (lf 8412417942723020161048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852466261) (lf 9298059832039456702516) (lf 7852466261) (lf 7852466261)) (node (lf 8389599349) (lf 738667310608580620) (lf 8389599349) (lf 8389599349))) (node (node (lf 12953313433) (lf 1008913529384468508) (lf 12953313433) (lf 12953313433)) (node (lf 1126004373065261234) (lf 8264916049926136627228) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862875) (lf 9372062992111659581512) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 846754799298101262) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2751668233) (lf 3162383) (lf 999883785980543002) (lf 2751668233)) (node (lf 101716705222793) (lf 837768496066019380) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806492703664705568816) (lf 7084333443002902364200) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 57731139051561) (lf 16577429564) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 8560181066288524214332) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 1135024766928781398) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695883) (lf 8412670155297269645356) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332567834702) (lf 1062924286098227208) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8043618172539944263818) (lf 3187075) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516135) (lf 9150359763266782461976) (lf 516135) (lf 516135)) (node (lf 53332287348821) (lf 7822320312737077985344) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 103363488743436) (lf 16980549813) (lf 16980549813))) (node (node (lf 1017911383462019235) (lf 878296495940796446) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738221977629) (lf 7379535384781250838556) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329689) (lf 9372081013107238862932) (lf 70925010329689) (lf 70925010329689)) (node (lf 140203773386943) (lf 9530179598) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138821) (lf 70926889525345) (lf 8707601874500905631764) (lf 1138821)) (node (lf 125906229469349) (lf 1008913530189774888) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399599773) (lf 9150539909450900865052) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134568226422340206628) (lf 1144039658134306916) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 122891) (lf 3244315) (lf 130852890460196) (lf 122891)) (node (lf 59926672416811) (lf 1135009370007896122) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630403) (lf 7896161319033439420456) (lf 1630403) (lf 1630403)) (node (lf 1049465172316979368) (lf 135805524607064) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822122132367603810436) (lf 3293533) (lf 140752387571806) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 1144039659006836836) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695943) (lf 9298276000423524368428) (lf 1695943) (lf 1695943)) (node (lf 62129722695729) (lf 1152996279988191240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 103914386186381) (lf 878307490654584856) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 9150539907251877609496) (lf 4362543157) (lf 4362543157)) (node (lf 103972048137830297584074776) (lf 1135012667536048192) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153058410315284712) (lf 1152998479011446796) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1409359877) (lf 141304224751809) (lf 140747421515796) (lf 1409359877)) (node (lf 11342766215) (lf 1008900883859898412) (lf 11342766215) (lf 11342766215)) (node (lf 9298023808194401632412) (lf 9372062967922403770396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 61029942616135) (lf 76973800620044) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2080497671) (lf 3309867) (lf 15570108458) (lf 2080497671)) (node (lf 59927477723149) (lf 1135012668542779456) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 9150620980841263448104) (lf 1646665) (lf 1646665)) (node (lf 62129722662957) (lf 78074452492296) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429642887) (lf 3309929) (lf 14429642887) (lf 14429642887)) (node (lf 97318457409704) (lf 1135043453861691459) (lf 97318457409704) (lf 97318457409704)) (node (lf 15034073288) (lf 9150620984139798331438) (lf 15034073288) (lf 15034073288)) (node (lf 2056439) (lf 9445399575458545303564) (lf 2056439) (lf 2056439))) (node (node (lf 12819095695) (lf 810733704162213916) (lf 12819095695) (lf 12819095695)) (node (lf 12416524441) (lf 7084306414808068325404) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438240485452) (lf 9371954905720602493000) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 16846119099) (lf 6493947546356924235790) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 8191147086930162090010) (lf 2617368583)) (node (lf 89464347790445215167578120) (lf 954870335063883822) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 12819325103) (lf 8265096195010743402526) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 1112518860265586708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 149536802717704) (lf 3244349) (lf 130853695766576) (lf 149536802717704)) (node (lf 1062952877763625100) (lf 116555749425219) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 745539) (lf 864785693971841068) (lf 745539) (lf 745539)) (node (lf 1135037413930598604) (lf 738665108498317320) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269787) (lf 3539313) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 6346436649659320827928) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154714497172) (lf 9298113875234985246772) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566565) (lf 9395585036) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100780697) (lf 1116978478823964700) (lf 15100780697) (lf 15100780697)) (node (lf 1548349) (lf 6641611578635998052380) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 8412724220483030745172) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606975676) (lf 1152999578522697742) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 79791760605869319544422404) (lf 3326223) (lf 1153006175592841242) (lf 79791760605869319544422404)) (node (lf 6789194545579406164104) (lf 1008913530995081268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744817) (lf 9297969753449839362088) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500509225) (lf 2023512) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 3342663) (lf 9445732868219250393148) (lf 46732801187861)) (node (lf 855780697969049742) (lf 123158389456992) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794187) (lf 9371900847131911159852) (lf 1794187) (lf 1794187)) (node (lf 140203773485231) (lf 792708307113869320) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944730714125) (lf 3539325) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515699) (lf 9297969744653746339864) (lf 1515699) (lf 1515699)) (node (lf 66526963769431) (lf 9371846814931498893376) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040562678857908) (lf 8707709956493916209164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 55528357437477) (lf 878307491057238046) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311901) (lf 7896071240443822080028) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821471) (lf 9150621006130030886998) (lf 17248821471) (lf 17248821471)) (node (lf 9445881518900173848766) (lf 130851414065166) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 155653) (lf 70927023841377) (lf 9445624756539425865742) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1116999920575774750) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95507501207548606221221916) (lf 9371810766343270563868) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15369789603) (lf 1035951067114553440) (lf 15369789603) (lf 15369789603))) (node (node (lf 110511187370117) (lf 3178773) (lf 1062939679261016100) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 1135006071473012788) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197728433) (lf 8486367057400671240232) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608659657) (lf 15570722920) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371656237060) (lf 3260747) (lf 129755660517446) (lf 83418980840616371656237060)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 630797) (lf 9371909854331165917228) (lf 630797) (lf 630797)) (node (lf 1076488969238724782) (lf 846751502642413576) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 4093878299) (lf 3277185) (lf 4093878299) (lf 4093878299)) (node (lf 1564851) (lf 9150449835259330035736) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 9371900858127027437632) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089207) (lf 127552744914956) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204359) (lf 70926620958785) (lf 792714904183635988) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1116999921246863400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 9298167905236374257692) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081112293) (lf 1144050653250650224) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1269899) (lf 3359007) (lf 1153011673150980132) (lf 1269899)) (node (lf 59927477723179) (lf 954870336271843392) (lf 59927477723179) (lf 59927477723179)) (node (lf 98531217821735768226848834) (lf 8265105207707556298792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742819) (lf 6051162634893771505672) (lf 7315742819) (lf 7315742819))) (node (node (lf 1237015) (lf 3318163) (lf 140753327095916) (lf 1237015)) (node (lf 4362477609) (lf 1135033563021803622) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 810743597954924590) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323209264) (lf 78074720927756) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 846763051944411276) (lf 83572212760600) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8120705081) (lf 9150593950447406153752) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 7896161336625625464904) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 9445795892225754628108) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9463472261) (lf 1157564759124213952) (lf 9445804903823055896596) (lf 9463472261)) (node (lf 15503581351) (lf 107213927350316) (lf 15503581351) (lf 15503581351)) (node (lf 4362592303) (lf 9297915704756752678942) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 12013649934) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 96217938911367) (lf 3375413) (lf 122052099637290) (lf 96217938911367)) (node (lf 103915728511117) (lf 109964249923656) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532535098123534344) (lf 9372080988917983051816) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 110016824881924623630630956) (lf 6936642379230459625480) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10330573028832560988180) (lf 3309933) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 483379) (lf 1144052853146370172) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 8264979113515059462196) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 693631314334793740) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076303) (lf 864776899690758172) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064422427) (lf 8486258964412544385052) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492374437837766684) (lf 1035937872975020104) (lf 12839492374437837766684) (lf 12839492374437837766684)) (node (lf 70926889492541) (lf 9445426598155821203470) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 122056126218266) (lf 13355786375)) (node (lf 128104984289447) (lf 95665028358190) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325151) (lf 6420241649148895789096) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 12013830180) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5570207763) (lf 3408193) (lf 12617187388) (lf 5570207763)) (node (lf 61026184060943) (lf 1144030866671910996) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 7896107278036934131756) (lf 1679555) (lf 1679555)) (node (lf 1135037413527748780) (lf 8707601867903835865096) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 85232590957989897477251082) (lf 3375481) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857885867424759972) (lf 756688307798474776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 8265006138411358617658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 1071933684510441484) (lf 7852433461) (lf 7852433461))) (node (node (lf 1008911880251736216) (lf 1135014318951071772) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 33539064504365) (lf 6862999529118679597084) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194654) (lf 9150611997831264501844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 8707655914397899292686) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286727) (lf 70927023808577) (lf 6493947549655459119124) (lf 286727)) (node (lf 99517413499043) (lf 878297596123529256) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187765) (lf 9150485866255372320796) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 9298276029010826690656) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 900803497552822404) (lf 3293461) (lf 103365099356196) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 878307492936286266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 17248559289) (lf 7822320299542938452008) (lf 17248559289) (lf 17248559289)) (node (lf 128108608430249) (lf 15973376110) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516339658901) (lf 3211609) (lf 15570108504) (lf 99516339658901)) (node (lf 3288719405) (lf 125353654616164) (lf 3288719405) (lf 3288719405)) (node (lf 15906480269) (lf 9371954890327439704108) (lf 15906480269) (lf 15906480269)) (node (lf 62129856946281) (lf 122054918258696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4093878285) (lf 878287699444989976) (lf 4093878285) (lf 4093878285)) (node (lf 1564823) (lf 8412616101106624823320) (lf 1564823) (lf 1564823)) (node (lf 48933972287513) (lf 9150593972437638709312) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926621024345) (lf 8191246158425383026700) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1335435) (lf 141304359002361) (lf 8560136008302017871892) (lf 1335435)) (node (lf 8412526040113556504708) (lf 878297596391964716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103915996946589) (lf 9150611967044938924060) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099008067021611234) (lf 16577003528) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 81000834017453136196747268) (lf 3326245) (lf 96762929217578) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 1026926277485690944) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 1008898683024703528) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 7305541231908302716936) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3391845) (lf 1153043558988234840) (lf 10671562903)) (node (lf 91882494649641645491191848) (lf 138547794247792) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16040714383) (lf 9371846805035894243374) (lf 16040714383) (lf 16040714383)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667))) (node (node (lf 10551816850382935736334) (lf 1135014318682636312) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953526453) (lf 9298194924635115274264) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 9150539933640156676168) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 6936642382528994508814) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 3227907) (lf 8707601877799440515098) (lf 11074117765)) (node (lf 22542605918217) (lf 1135014320024813612) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341883) (lf 8412490003615593103390) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 1112479277846396948) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 927837191354310794) (lf 3522869) (lf 103365904662576) (lf 927837191354310794)) (node (lf 130304812884133) (lf 963886881576763476) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 7084360466799689891884) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623227781164) (lf 8559955857719852957704) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 84122774184073) (lf 3244399) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466515) (lf 7084252369413516525592) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 864790092018352180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 6493992581253686394892) (lf 1728691) (lf 1728691))) (node (node (lf 10671595673) (lf 954870333855924252) (lf 10671595673) (lf 10671595673)) (node (lf 105016045559963) (lf 6641602571436743295004) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 1135017065582559304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 7305649321597894688782) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355901063) (lf 3260685) (lf 140747824168986) (lf 13355901063)) (node (lf 128104984289445) (lf 1135002772938129454) (lf 128104984289445) (lf 128104984289445)) (node (lf 96718788228421268288241712) (lf 774711502401011752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129454227497) (lf 12013928496) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403111059) (lf 3522881) (lf 130854501072956) (lf 10403111059)) (node (lf 97318524477583) (lf 1035945575126450262) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695939) (lf 9371846803936382615596) (lf 1695939) (lf 1695939)) (node (lf 62129856897071) (lf 891787497708011528) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120407060603027) (lf 3473785) (lf 120407060603027) (lf 120407060603027)) (node (lf 516153) (lf 7895981166252251250712) (lf 516153) (lf 516153)) (node (lf 1108007568553951382) (lf 9371846811632964010042) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 792710506137124876) (lf 16712114357) (lf 16712114357))) (node (node (lf 2885984291) (lf 756691608145297438) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860077) (lf 810733702350274588) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1144030862041284692) (lf 1843297) (lf 1843297)) (node (lf 141304358756543) (lf 8560136005003482988558) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 548899) (lf 70926889590897) (lf 9445426601454356086804) (lf 548899)) (node (lf 95119098552453) (lf 878307491728326696) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399665325) (lf 8265096193911231774748) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328745918501) (lf 9150621013826612281444) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 900812294652502148) (lf 3490073) (lf 122056797306916) (lf 900812294652502148)) (node (lf 26941055131685) (lf 107214866874426) (lf 26941055131685) (lf 26941055131685)) (node (lf 581699) (lf 900812291967615016) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 1112518863621029958) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136348821) (lf 3195229) (lf 127558247841886) (lf 117110136348821)) (node (lf 4362477615) (lf 1117018065000661092) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 1116987273641852972) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 140746616209416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684861595) (lf 878297595049787416) (lf 12684861595) (lf 12684861595)) (node (lf 2023575) (lf 8265096191712208519192) (lf 2023575) (lf 2023575)) (node (lf 66526426767385) (lf 9150611986836148224064) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445145505848) (lf 999876089399148556) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 7158066364012550996100) (lf 141304358969537) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 864785695783780396) (lf 6912598055) (lf 6912598055)) (node (lf 7084401006900703232156) (lf 1134992876326748188) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008066820260004) (lf 16577036300) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 918828892453707914) (lf 3195179) (lf 13288128554) (lf 918828892453707914)) (node (lf 33538124849165) (lf 107215269527616) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 1026913081534218280) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 8707493781512778776584) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 3408231) (lf 9445777922907221852254) (lf 14429642899)) (node (lf 106114751766697) (lf 139646433361987) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159128408264) (lf 9298113871936450363438) (lf 123159128408264) (lf 123159128408264)) (node (lf 2007267) (lf 666609716570521612) (lf 2007267) (lf 2007267))) (node (node (lf 14966579355) (lf 878296495806578716) (lf 14966579355) (lf 14966579355)) (node (lf 12953526441) (lf 6346391615862070296604) (lf 12953526441) (lf 12953526441)) (node (lf 6510256157) (lf 963880278936961096) (lf 6510256157) (lf 6510256157)) (node (lf 17114816731) (lf 8191020979543525720078) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1006706695) (lf 3326211) (lf 6936768489915630878746) (lf 1006706695)) (node (lf 57727112224777) (lf 878304193596047406) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575599) (lf 9371720695450234617886) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243941) (lf 98416223518740) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288457225) (lf 3359035) (lf 122057602613296) (lf 3288457225)) (node (lf 1062952877965025444) (lf 1026937272601968724) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 745551) (lf 7084387488397454164012) (lf 745551) (lf 745551)) (node (lf 139104127590605) (lf 693629115311538184) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337364) (lf 6641539518842936737816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385237) (lf 9371846808334429126708) (lf 5973385237) (lf 5973385237)) (node (lf 8121131109) (lf 8191093036038052151308) (lf 8121131109) (lf 8121131109))) (node (node (lf 15100797081) (lf 1026906486276390940) (lf 15100797081) (lf 15100797081)) (node (lf 9224227824150620029082) (lf 774704905331245084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 9372081006510169096264) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 9529802766) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4899151881) (lf 3211535) (lf 1044919782925336602) (lf 4899151881)) (node (lf 128105521225897) (lf 878307492533633076) (lf 128105521225897) (lf 128105521225897)) (node (lf 11806492703664571351088) (lf 7822203205952626606120) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 66528037642313) (lf 13289021510) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3227975) (lf 999902477678215228) (lf 1220629)) (node (lf 131403519221903) (lf 1144031961552699403) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794243) (lf 954857686519414828) (lf 1794243) (lf 1794243)) (node (lf 110620845065368920025317422) (lf 1152996279987814408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8043618171440365453450) (lf 3219847) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516119) (lf 9297933715856727310360) (lf 516119) (lf 516119)) (node (lf 48934106603593) (lf 900825486107148352) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443547861) (lf 7305757406889440149516) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 783713205909569566) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 7822257242551085383708) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838169) (lf 1008923971792142422) (lf 8657838169) (lf 8657838169)) (node (lf 9445881521099734106334) (lf 122055320911886) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204357) (lf 70926889525313) (lf 792714901499232276) (lf 1204357)) (node (lf 125905424130181) (lf 1026913083346157608) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100906021037) (lf 9298113862040845713436) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418583777316) (lf 9372063007504822370404) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 221195) (lf 3277083) (lf 140748495257636) (lf 221195)) (node (lf 33538124898341) (lf 1135014320964337722) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728707) (lf 8265096200508301541416) (lf 1728707) (lf 1728707)) (node (lf 1117020816129196200) (lf 1112518865231642718) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7822230220957885309074) (lf 3342685) (lf 129757942218856) (lf 7822230220957885309074)) (node (lf 3288703017) (lf 1144039662764933220) (lf 3288703017) (lf 3288703017)) (node (lf 1827023) (lf 9372062976718496792620) (lf 1827023) (lf 1827023)) (node (lf 70926084186161) (lf 8707863076682223829000) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10537312397) (lf 954846689523949592) (lf 10537312397) (lf 10537312397)) (node (lf 3825639449) (lf 9298113859841822457880) (lf 3825639449) (lf 3825639449)) (node (lf 103972048137830297449857048) (lf 1144019866925006912) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9445854497302812360888) (lf 8560289126291302236172) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483101701) (lf 141304224555201) (lf 8707754996888236507156) (lf 2483101701)) (node (lf 15503532199) (lf 1008913530458210348) (lf 15503532199) (lf 15503532199)) (node (lf 9298010295745849426076) (lf 9372080982320913285148) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 108203214782563847118798886) (lf 135799081992204) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3154370575) (lf 3326251) (lf 15838576682) (lf 3154370575)) (node (lf 90673421238059478307602444) (lf 1135014321366990912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745223) (lf 1116985074618597416) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930637) (lf 639585919782993928) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105564995961004) (lf 1135043458626453624) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034056904) (lf 9371981913024715604014) (lf 15034056904) (lf 15034056904)) (node (lf 2023651) (lf 6493947545257412608012) (lf 2023651) (lf 2023651))) (node (node (lf 14966579343) (lf 810733699330375708) (lf 14966579343) (lf 14966579343)) (node (lf 16711622825) (lf 7379454319987958022172) (lf 16711622825) (lf 16711622825)) (node (lf 12839366270349736509468) (lf 8486529204579442917448) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 9372081034554964132026) (lf 6936669404126758780942) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 103364428267546) (lf 4764852231)) (node (lf 89464347826477860678565896) (lf 1026916381881040942) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819325087) (lf 9298113863140357341214) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642343) (lf 1153057304226037780) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 149536802701320) (lf 3277117) (lf 140749300564016) (lf 149536802701320)) (node (lf 8707709976289488437388) (lf 116561319690324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876611) (lf 9150449846254446313516) (lf 876611) (lf 876611)) (node (lf 1135037413930598572) (lf 6493992579054663139336) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 7084306412609045069848) (lf 103915996881045) (lf 103915996881045)) (node (lf 134154714497172) (lf 8265105214304626065460) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566549) (lf 891789696731267084) (lf 8389566549) (lf 8389566549))) (node (node (lf 15101075613) (lf 1116978477548462108) (lf 15101075613) (lf 15101075613)) (node (lf 35738222026805) (lf 7084333436405832597532) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610245099679) (lf 1008922872280514644) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609606910140) (lf 6936768483318561112078) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 92919001325703) (lf 3440913) (lf 792723697592254500) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 1026919680415924276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 17248559295) (lf 837761897184313384) (lf 17248559295) (lf 17248559295)) (node (lf 108807751488355205487820872) (lf 14898937907) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 83417800140907063963435012) (lf 3490121) (lf 9445777904215524180028) (lf 83417800140907063963435012)) (node (lf 1071961176731410598) (lf 1117015862219309152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925259) (lf 8265105209906579554348) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 8191147077034557440008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537051025429) (lf 3359103) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 9297996766251510611992) (lf 1564857) (lf 1564857)) (node (lf 53332287348761) (lf 8265096213702441074752) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 9445579719443640451084) (lf 991351) (lf 991351))) (node (node (lf 55528894308389) (lf 1026907585788018718) (lf 55528894308389) (lf 55528894308389)) (node (lf 33538661785629) (lf 8265006121918684200988) (lf 33538661785629) (lf 33538661785629)) (node (lf 2105569) (lf 1117010363386036310) (lf 2105569) (lf 2105569)) (node (lf 9408965512754617893054) (lf 140747018862606) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 286725) (lf 70927023841345) (lf 999877188910776334) (lf 286725)) (node (lf 95119098552483) (lf 1134993976845107230) (lf 95119098552483) (lf 95119098552483)) (node (lf 95509714830349899919622172) (lf 7822320292945868685340) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 1117015860944175200) (lf 15772475619) (lf 15772475619))) (node (node (lf 110512261111941) (lf 3195157) (lf 96768029491236) (lf 110512261111941)) (node (lf 32438747504683) (lf 1135014320561684532) (lf 32438747504683) (lf 32438747504683)) (node (lf 17248559293) (lf 864783494948585512) (lf 17248559293) (lf 17248559293)) (node (lf 128108608659625) (lf 16577790056) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516071190675) (lf 3293515) (lf 130855172161606) (lf 99516071190675)) (node (lf 1450033) (lf 1144037463741677664) (lf 1450033) (lf 1450033)) (node (lf 7315496973) (lf 1008900882047959084) (lf 7315496973) (lf 7315496973)) (node (lf 1144045712696787118) (lf 9445579717244617195528) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 33537050976269) (lf 3309953) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466535) (lf 9298023787849274884120) (lf 1466535) (lf 1466535)) (node (lf 66526963769429) (lf 963875880890449984) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 129751768203276) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335431) (lf 70926084087873) (lf 8560081965106489327636) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1135014319756378152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557073053) (lf 9371954881531346681884) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132901) (lf 1144052852273938544) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3178789) (lf 9445795905419894161444) (lf 1155085)) (node (lf 59926403964941) (lf 963877535526600768) (lf 59926403964941) (lf 59926403964941)) (node (lf 98530627489893313900199942) (lf 8486466136592473571368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255283307) (lf 630578717441228808) (lf 8255283307) (lf 8255283307))) (node (node (lf 2080579607) (lf 3342687) (lf 140753461313646) (lf 2080579607)) (node (lf 62126769446953) (lf 1144040762276560998) (lf 62126769446953) (lf 62126769446953)) (node (lf 13893165199) (lf 8486367060699206123566) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188991536) (lf 639588118806249484) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1302559) (lf 107212585173016) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 9298167903037351002136) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 8265096218100487585864) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 5682263785514463297550) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000343173) (lf 1157564758855778496) (lf 6493992588950267789338) (lf 10000343173)) (node (lf 15503515783) (lf 1116987274916986924) (lf 15503515783) (lf 15503515783)) (node (lf 4362592287) (lf 7084324430306089467934) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 9530433550) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 783713206178758790) (lf 3391797) (lf 129749620555818) (lf 783713206178758790)) (node (lf 130304812916909) (lf 1135017070347386952) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 7084333445201925619756) (lf 15638012103) (lf 15638012103)) (node (lf 110016382146554406048989228) (lf 81372987424776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573028832560988168) (lf 3342701) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1482931) (lf 1144052856904466556) (lf 1482931) (lf 1482931)) (node (lf 14698602707) (lf 837768494254080052) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 8559982881516640485388) (lf 2056371) (lf 2056371))) (node (node (lf 122606218043535) (lf 878307490923020316) (lf 122606218043535) (lf 122606218043535)) (node (lf 67624059232299) (lf 756690506821730332) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826911) (lf 9150620998433449492552) (lf 1826911) (lf 1826911)) (node (lf 8658067517) (lf 738668407033200654) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 10134610055) (lf 3178765) (lf 127553684439066) (lf 10134610055)) (node (lf 128104447402121) (lf 107214061568046) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 7084324435803647606824) (lf 1581121) (lf 1581121)) (node (lf 57731273269289) (lf 16577232932) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10134659219) (lf 3440961) (lf 122058407919676) (lf 10134659219)) (node (lf 25841409253391) (lf 1008923970718318603) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794253) (lf 8412616112101741101100) (lf 1794253) (lf 1794253)) (node (lf 1957999) (lf 9445471630853560107016) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 3408249) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857885867424759956) (lf 6420241640352802766872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 9298023806540972556346) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 1152998479011069964) (lf 16980582645) (lf 16980582645))) (node (node (lf 123158188507292) (lf 1144000076588236828) (lf 123158188507292) (lf 123158188507292)) (node (lf 33539064504349) (lf 7084360458003596869660) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 9298185950421209350228) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747966) (lf 103363622961166) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548871) (lf 70927023743073) (lf 6936669407425293664276) (lf 548871)) (node (lf 125905692565667) (lf 878300894658461736) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187757) (lf 9298059818845317169180) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 9372063005305799114848) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3326229) (lf 8707709969688055742500) (lf 900812293645844612)) (node (lf 90068884532267570048622602) (lf 1026922978950807610) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 17248559281) (lf 7896107275837910876200) (lf 17248559281) (lf 17248559281)) (node (lf 136904835899593) (lf 16577839214) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525703317) (lf 3227993) (lf 15838576728) (lf 117108525703317)) (node (lf 35737416622121) (lf 125351842578499) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 1026915280557473836) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202605) (lf 127552476479496) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10478020865789331144716) (lf 878288798956634136) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2023615) (lf 900803495874592792) (lf 2023615) (lf 2023615)) (node (lf 66526426865689) (lf 9298167925027583557696) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943288) (lf 8560181039900245147660) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1335443) (lf 141304359002337) (lf 108861583835156) (lf 1335443)) (node (lf 8412526040113757855876) (lf 878300894926897196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971885) (lf 1035913683719208988) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 9395658764) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774704907278172292) (lf 3424553) (lf 1062946276330831914) (lf 774704907278172292)) (node (lf 33538393350157) (lf 1026927930309902400) (lf 33538393350157) (lf 33538393350157)) (node (lf 127007083520135) (lf 9298167911833444024360) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726115) (lf 630578720528236552) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3424613) (lf 1153049056546455640) (lf 10268893319)) (node (lf 97318524526761) (lf 138546787516483) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101190345) (lf 8265096203806836424750) (lf 15101190345) (lf 15101190345)) (node (lf 111830139851395718072385586) (lf 6936642381429482881036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671579287) (lf 711654512359882780) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 1116976278525575192) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 9371900862525073948744) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 81373390077966) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 792718200034115610) (lf 11074183301)) (node (lf 26940786647049) (lf 1144008872681259052) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341871) (lf 774706004842872862) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266164902) (lf 1112492471986126868) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574514024582) (lf 3359031) (lf 8707709976285125509168) (lf 7600842271574514024582)) (node (lf 130303739076749) (lf 1008922874092453972) (lf 130303739076749) (lf 130303739076749)) (node (lf 127556839325832) (lf 7822230229749414133804) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639781) (lf 693629112224530440) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893321) (lf 3260783) (lf 10268893321) (lf 10268893321)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9298023803242437673012) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 6936714439023520940044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12953313437) (lf 963856091493089308) (lf 12953313437) (lf 12953313437)) (node (lf 138001394393243) (lf 6862963500321660567580) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 1144024264971518024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180221) (lf 738668410120208398) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 891797394520850458) (lf 13356032135)) (node (lf 101716168319113) (lf 1135014320159031342) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806492703664705601592) (lf 9297933724652820332584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500738633) (lf 16577331248) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 3547567) (lf 140750105870396) (lf 14161207443)) (node (lf 131403519221927) (lf 117660831318102) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794255) (lf 7896161321232462676012) (lf 1794255) (lf 1794255)) (node (lf 69826572574767) (lf 74772696612872) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6862900449933387776138) (lf 3506553) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 466983) (lf 8264916047727113371672) (lf 466983) (lf 466983)) (node (lf 1108003719927611542) (lf 9298167921729048674362) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 8191147079233580695564) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 878294296917508126) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 9297969746852769595420) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338137) (lf 9298276022413756923988) (lf 6510338137) (lf 6510338137)) (node (lf 140204578824415) (lf 9445579720543152078862) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590881) (lf 90169885884436) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 954870334661230632) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665309) (lf 8412670146501176623132) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604257418583777378) (lf 1117018059967430756) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1138699) (lf 3162395) (lf 127554355527716) (lf 1138699)) (node (lf 33538393350187) (lf 1116994971498381370) (lf 33538393350187) (lf 33538393350187)) (node (lf 680003) (lf 9150485872852442087464) (lf 680003) (lf 680003)) (node (lf 1117020816129425608) (lf 122057803939928) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136283269) (lf 3244381) (lf 129757271130206) (lf 117110136283269)) (node (lf 62126769446959) (lf 1135032459752079460) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989263) (lf 1135001672419770412) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202545) (lf 999873890375893000) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86322065875085) (lf 837753102903230488) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653869361316282518) (lf 8412670144302153367576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 103972048137830297584173128) (lf 9371972915721065496640) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905641238713) (lf 1044912086343942156) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1089541) (lf 141304358772929) (lf 129752305074196) (lf 1089541)) (node (lf 11342766243) (lf 878307491996762156) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808194401697964) (lf 1144000075715706908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611172) (lf 76971719942156) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7527046286980775231620) (lf 3244331) (lf 720938) (lf 7527046286980775231620)) (node (lf 59927477723173) (lf 1116998270033264704) (lf 59927477723173) (lf 59927477723173)) (node (lf 8486466154191170060422) (lf 9150611973642008690728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712109) (lf 9445363544462503018504) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10671546503) (lf 3424615) (lf 9445795942803289505896) (lf 10671546503)) (node (lf 864788446912544936) (lf 139651063988336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 13826097352) (lf 9371900848231422787630) (lf 13826097352) (lf 13826097352)) (node (lf 2007251) (lf 8191020978444014092300) (lf 2007251) (lf 2007251))) (node (node (lf 10671546511) (lf 783712106397941788) (lf 10671546511) (lf 10671546511)) (node (lf 12953526425) (lf 6346436651858344083484) (lf 12953526425) (lf 12953526425)) (node (lf 8389402653) (lf 9150548940839411433544) (lf 8389402653) (lf 8389402653)) (node (lf 17114816699) (lf 8559955861018387841038) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 96767358402586) (lf 4764803079)) (node (lf 57727649128457) (lf 878307492130979886) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575583) (lf 7822320294045380313118) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 1112511163684077588) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288440841) (lf 3522875) (lf 127555160834096) (lf 3288440841)) (node (lf 1062946280693858444) (lf 1035944475614822484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 876623) (lf 9297996777246626889772) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 8191047997842755108872) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393353) (lf 3457393) (lf 12416393353) (lf 12416393353)) (node (lf 93091568007182266614972436) (lf 6862900447727854010392) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16376307922) (lf 8265096207105371308084) (lf 16376307922) (lf 16376307922)) (node (lf 8121131093) (lf 8707601870102859120652) (lf 8121131093) (lf 8121131093))) (node (node (lf 15101075615) (lf 85771236016156) (lf 15101075615) (lf 15101075615)) (node (lf 1126003273486450842) (lf 9150359765465805717532) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 8265105231896812109908) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606975724) (lf 891790796242894862) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4899282953) (lf 3244303) (lf 1062934181703254042) (lf 4899282953)) (node (lf 128104984289417) (lf 954870335466537012) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953575613) (lf 783718701655769128) (lf 12953575613) (lf 12953575613)) (node (lf 66528037642281) (lf 16577511494) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 29139004497941) (lf 3260743) (lf 1044938474623008828) (lf 29139004497941)) (node (lf 131403384938639) (lf 1026943869671735392) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 9150539918246993887276) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567638062) (lf 96766150443016) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8043618172539877081226) (lf 3391869) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 319511) (lf 9371720692151699734552) (lf 319511) (lf 319511)) (node (lf 66526426882133) (lf 9150485886046581620800) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 846753701665669132) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139809902627) (lf 837756401438113822) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221912093) (lf 9297996768450533867548) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821471) (lf 9150593984532266614870) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106302) (lf 127552879132686) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1335429) (lf 70926889394241) (lf 9932455956) (lf 1335429)) (node (lf 99517413499013) (lf 1026927928699289640) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100906021021) (lf 9371900838335818137628) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307766132963) (lf 1117019159479058534) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 352267) (lf 3293467) (lf 891802892078989348) (lf 352267)) (node (lf 24741897609229) (lf 1144016569262653498) (lf 24741897609229) (lf 24741897609229)) (node (lf 1859779) (lf 8412670153098246389800) (lf 1859779) (lf 1859779)) (node (lf 1117020815994978472) (lf 1071984266676387944) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7822230218758660702340) (lf 3162463) (lf 130857453863016) (lf 7822230218758660702340)) (node (lf 4362477613) (lf 126453166243942) (lf 4362477613) (lf 4362477613)) (node (lf 1958095) (lf 9372080991117006307372) (lf 1958095) (lf 1958095)) (node (lf 70926084153393) (lf 9445732839631948070920) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12684861589) (lf 954870333587488792) (lf 12684861589) (lf 12684861589)) (node (lf 8120639541) (lf 8265105198911463276568) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 9298276011418640646208) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 9445732841830971326476) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1409392645) (lf 141303956119745) (lf 1062930883168370708) (lf 1409392645)) (node (lf 11745419427) (lf 1026915282369413164) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808193998979228) (lf 6641584558137745408030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407277777123) (lf 1153057303689166860) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5301854223) (lf 3457325) (lf 15972810794) (lf 5301854223)) (node (lf 103915728511141) (lf 1144019867797536832) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 1134999473396514856) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 9445372551661757775880) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 105564995961000) (lf 1144050654123114616) (lf 105564995961000) (lf 105564995961000)) (node (lf 5839167571) (lf 1135002771931398190) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 6936669403027247153164) (lf 2023635) (lf 2023635))) (node (node (lf 14966841503) (lf 878300893853155356) (lf 14966841503) (lf 14966841503)) (node (lf 16711622809) (lf 7822176177757792567324) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438240485404) (lf 1026930673720262728) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 2072701) (lf 84671925010446) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3211529) (lf 8560136011600552755226) (lf 9597689991)) (node (lf 97318121824421) (lf 1026927929101942830) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325179) (lf 9371909846634584522782) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 12013748250) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 3309885) (lf 999895880608448560) (lf 1204243)) (node (lf 1433647) (lf 1117009268907638868) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 9298023798844391161900) (lf 876635) (lf 876635)) (node (lf 1067481769849749676) (lf 90169080578056) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 32437673615379) (lf 3424627) (lf 32437673615379) (lf 32437673615379)) (node (lf 134702859460757) (lf 7822176175558769311768) (lf 134702859460757) (lf 134702859460757)) (node (lf 16376307860) (lf 8412724202890844700724) (lf 16376307860) (lf 16376307860)) (node (lf 8389566517) (lf 76971719868428) (lf 8389566517) (lf 8389566517))) (node (node (lf 15101075609) (lf 1116999920441557020) (lf 15101075609) (lf 15101075609)) (node (lf 35738222026797) (lf 7822203199355556839452) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 9150593983432754987092) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139548161054703804) (lf 96766553096206) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 110511187370119) (lf 3457297) (lf 846766893926006820) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 1035935128759353396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115557171377) (lf 9297996775047603634216) (lf 106115557171377) (lf 106115557171377)) (node (lf 108807751488355205487591464) (lf 14899634270) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 13288276038) (lf 83418980732527781374738436)) (node (lf 1071953480082833550) (lf 1117015860944044099) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8634058124478226382986) (lf 963864885774172204) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203773255855) (lf 8707655911099364409352) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (node (lf 1515687) (lf 7379562404179991855128) (lf 1515687) (lf 1515687)) (node (lf 66526426882121) (lf 954868681635692608) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040503) (lf 108861046964236) (lf 1040503) (lf 1040503))) (node (node (lf 55528894341157) (lf 86870747643934) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 864776897878818844) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 8486529217773582450784) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 8191246159524894654478) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 548869) (lf 70927023808625) (lf 1062927584633487374) (lf 548869)) (node (lf 99517145063587) (lf 1144001176099864606) (lf 99517145063587) (lf 99517145063587)) (node (lf 95509714816837451367415836) (lf 7896107269240841109532) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504007331) (lf 1135030259722092640) (lf 15504007331) (lf 15504007331))) (node (node (lf 110512261243017) (lf 3227925) (lf 792723700276658212) (lf 110512261243017)) (node (lf 32438613270563) (lf 1144021519816441908) (lf 32438613270563) (lf 32438613270563)) (node (lf 12953526449) (lf 9298023796645367906344) (lf 12953526449) (lf 12953526449)) (node (lf 136904835915977) (lf 15839158380) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339626131) (lf 3342667) (lf 140750776959046) (lf 99516339626131)) (node (lf 26941189365801) (lf 1035953267949748324) (lf 26941189365801) (lf 26941189365801)) (node (lf 1941709) (lf 9150593961442522431532) (lf 1941709) (lf 1941709)) (node (lf 1144045712428351662) (lf 108860778528776) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1946329101) (lf 125353654517827) (lf 1946329101) (lf 1946329101)) (node (lf 1466519) (lf 9371810764144247308312) (lf 1466519) (lf 1466519)) (node (lf 53332287332377) (lf 8412724209487914467392) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023639) (lf 130851279847436) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597575) (lf 116061638510497148659695712) (lf 103364025614356) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1144021519011135528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 8486529180390187106332) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705812644005) (lf 9372081032898448162936) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3020136461) (lf 3227941) (lf 846773490995822634) (lf 3020136461)) (node (lf 33538393350181) (lf 1008911878976176192) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 963862686750916648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 6936606350433440595976) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838675991) (lf 3514795) (lf 9445777909713082318918) (lf 5838675991)) (node (lf 7583703081) (lf 136348770959472) (lf 7583703081) (lf 7583703081)) (node (lf 16040845519) (lf 864786793483468846) (lf 16040845519) (lf 16040845519)) (node (lf 1007733) (lf 9445372553860781031436) (lf 1007733) (lf 1007733))) (node (node (lf 17044242358287) (lf 1116999920173121560) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639529) (lf 9150611964845915668504) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 8412670170690432434248) (lf 16846151899) (lf 16846151899)) (node (lf 8523833403) (lf 6051198666989325418510) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 1157563659344150720) (lf 90170288537626) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1116999921515298860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523358271) (lf 7822194193255813709854) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 16577052686) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927828394254614662) (lf 3424565) (lf 130849266401322) (lf 927828394254614662)) (node (lf 130304007577741) (lf 1144024265844047944) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 783720900679024684) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630434348) (lf 666607517547266056) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10330573028832560971784) (lf 3162479) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1532083) (lf 6198808653873847435288) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 9297996781644673400884) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 9445426597056309575692) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592719) (lf 954848892238331932) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178124558541550665770) (lf 9150341751067296202780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 9371981927318366765128) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389566573) (lf 6936714440123032567822) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 129752707727386) (lf 11208351879)) (node (lf 101716705222821) (lf 1116988374428614702) (lf 101716705222821) (lf 101716705222821)) (node (lf 70922862567473) (lf 7379472340983537303592) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642341) (lf 1466410) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 3473729) (lf 127555966140476) (lf 10403094675)) (node (lf 61027123585067) (lf 1008923977362178134) (lf 61027123585067) (lf 61027123585067)) (node (lf 1925325) (lf 900814490990870572) (lf 1925325) (lf 1925325)) (node (lf 69826572574827) (lf 792708304429465608) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 85232590957989897410068490) (lf 3424633) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002839869819446395028) (lf 7379472332187444281368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 900822187572265018) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 6936768482219049484300) (lf 16712114405) (lf 16712114405))) (node (node (lf 123158188507288) (lf 1144000075715338268) (lf 123158188507288) (lf 123158188507288)) (node (lf 68723570860085) (lf 7379508363183486566428) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 1117009263874408532) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887647) (lf 7305757407988951777294) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286739) (lf 70927023743041) (lf 84672327663636) (lf 286739)) (node (lf 125906229436579) (lf 837761898996252712) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187741) (lf 9371846795140289593372) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520101) (lf 9372081019704308629600) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7379454317793297612932) (lf 3408153) (lf 108862657576996) (lf 7379454317793297612932)) (node (lf 90068884532266470469812234) (lf 1035935129162006586) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9445602264933595545776) (lf 8412616109902717845544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899561) (lf 17181335680) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136316053) (lf 3277145) (lf 15972810840) (lf 117110136316053)) (node (lf 3288719401) (lf 125357412712548) (lf 3288719401) (lf 3288719401)) (node (lf 7449731143) (lf 9150611975841031946284) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946225) (lf 129751499767816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537361557) (lf 878294296514854936) (lf 10537361557) (lf 10537361557)) (node (lf 1368215) (lf 9371846792941266337816) (lf 1368215) (lf 1368215)) (node (lf 66526963769417) (lf 9371954901322555981888) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 8707754992490189996044) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1597587) (lf 141304359002305) (lf 9932832788) (lf 1597587)) (node (lf 3154452519) (lf 837764098019508268) (lf 3154452519) (lf 3154452519)) (node (lf 139100905971869) (lf 9150620974244193681436) (lf 139100905971869) (lf 139100905971869)) (node (lf 1062977070778040484) (lf 12013633548) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 918820095354028164) (lf 3457321) (lf 12616957994) (lf 918820095354028164)) (node (lf 59927477755949) (lf 1035935129564659776) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466157489772093634) (lf 9371954888128416448552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 8190984947447971807240) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 3539301) (lf 1071986461069115480) (lf 14429659287)) (node (lf 106114751783085) (lf 138551552344176) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173961) (lf 8412670156396781273134) (lf 15101173961) (lf 15101173961)) (node (lf 2023669) (lf 81373255860236) (lf 2023669) (lf 2023669))) (node (node (lf 10671579279) (lf 756690508633669660) (lf 10671579279) (lf 10671579279)) (node (lf 12416622745) (lf 1134990677303492632) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868826) (lf 8265105225299742343240) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 7305577264003856629774) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 738671712145571973) (lf 3293443) (lf 10335109146) (lf 738671712145571973)) (node (lf 57727649128485) (lf 1144021519279570988) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523341855) (lf 9150359766565317345310) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 12013699092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739465) (lf 3408183) (lf 108863462883376) (lf 1006739465)) (node (lf 130304812884109) (lf 1008922871206674499) (lf 130304812884109) (lf 130304812884109)) (node (lf 745549) (lf 9297969755648862617644) (lf 745549) (lf 745549)) (node (lf 130307900350637) (lf 6493947543058389352456) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10268876937) (lf 3285391) (lf 10268876937) (lf 10268876937)) (node (lf 33538661720085) (lf 7822122132363240767512) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385299) (lf 7896107282434980642868) (lf 5973385299) (lf 5973385299)) (node (lf 2007157) (lf 90169349013516) (lf 2007157) (lf 2007157))) (node (node (lf 15100797085) (lf 1008892084880957468) (lf 15100797085) (lf 15100797085)) (node (lf 855787295844221082) (lf 7084324429206577840156) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424395685918) (lf 9298276015816687157320) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719037) (lf 792711602964348942) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1122313) (lf 3326221) (lf 8560181047596826542106) (lf 1122313)) (node (lf 128104447385737) (lf 1144021519413788718) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806492703664705601584) (lf 9371720700947792756776) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 66527500738601) (lf 12617932860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3162439) (lf 891816086218522684) (lf 14161240211)) (node (lf 105015240155279) (lf 1117010368419266646) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 8265096202707324796972) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 999873890375516168) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043492070650799079562) (lf 3539321) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 466967) (lf 774702706307989528) (lf 466967) (lf 466967)) (node (lf 1108007568553853078) (lf 1135009369001164858) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 8707655913298387664908) (lf 16980549845) (lf 16980549845))) (node (node (lf 15235063971) (lf 774706006654812190) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977645) (lf 7084387479601361141788) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838175) (lf 9372062998708729348180) (lf 8657838175) (lf 8657838175)) (node (lf 140204578824383) (lf 108861181181966) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1106053) (lf 70926889590849) (lf 738671708655091732) (lf 1106053)) (node (lf 99517145063557) (lf 1008898681950724136) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100906021045) (lf 954848890426392604) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 1135032458745348196) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 106507) (lf 3195163) (lf 129753378816036) (lf 106507)) (node (lf 26941055131661) (lf 1116999922454822970) (lf 26941055131661) (lf 26941055131661)) (node (lf 811075) (lf 9371846801737359360040) (lf 811075) (lf 811075)) (node (lf 1117020816129425576) (lf 129754385449048) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 130856782774366) (lf 6641530511650192507012)) (node (lf 7583703087) (lf 1135032463510175844) (lf 7583703087) (lf 7583703087)) (node (lf 7449731087) (lf 1144008871808729132) (lf 7449731087) (lf 7449731087)) (node (lf 70926084186217) (lf 1062924286098604040) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914386186389) (lf 878304192119652376) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515577) (lf 954846691403137048) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1116998268758130752) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141303956185273) (lf 1062926485121859596) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 872488965) (lf 141304224751841) (lf 130851816718356) (lf 872488965)) (node (lf 11745435815) (lf 900827139401121836) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808194401697948) (lf 9298275991627431346204) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 98415686647820) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3260715) (lf 14898937898) (lf 1171471)) (node (lf 59926403915789) (lf 1116999922857476160) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466157489704943750) (lf 1035920280788975656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 5460875831733246869512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3211625) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544936) (lf 1135043454868357240) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15034073292) (lf 1008901981559586862) (lf 15034073292) (lf 15034073292)) (node (lf 2007219) (lf 8559955859918876213260) (lf 2007219) (lf 2007219))) (node (node (lf 14966579351) (lf 878297595318222876) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 6420223628153316507676) (lf 16711688377) (lf 16711688377)) (node (lf 8389304349) (lf 9371909869724328706120) (lf 8389304349) (lf 8389304349)) (node (lf 16846250171) (lf 6051225688587089690638) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 792718202718519322) (lf 1543626759)) (node (lf 89464347826477860678582308) (lf 954858784151855150) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17114341567) (lf 9371846796239801221150) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498697) (lf 1062947928283119636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 149536802717708) (lf 3178813) (lf 129754184122416) (lf 149536802717708)) (node (lf 1062952877965025420) (lf 116557561593940) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 647179) (lf 8265006130714777223212) (lf 647179) (lf 647179)) (node (lf 139104127393965) (lf 9445426594857286320136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 828746454143238280) (lf 3482023) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447573) (lf 9297870665461944008728) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295908500) (lf 8412670159695316156468) (lf 14295908500) (lf 14295908500)) (node (lf 8121131061) (lf 792710503452721164) (lf 8121131061) (lf 8121131061))) (node (node (lf 12953297049) (lf 107212853608476) (lf 12953297049) (lf 12953297049)) (node (lf 1126004372998078618) (lf 9371720694350722990108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 9150548947436481200212) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 78071231496206) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 40134926082057) (lf 3293455) (lf 1071941381092212762) (lf 40134926082057)) (node (lf 128105521160329) (lf 963877534721294388) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953575601) (lf 810740299420041256) (lf 12953575601) (lf 12953575601)) (node (lf 62129453998121) (lf 1466456) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801155093) (lf 3293511) (lf 1071960072789884988) (lf 46732801155093)) (node (lf 131404458745999) (lf 123152819290179) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925339) (lf 9298113870836938735660) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332299202606) (lf 7305703361494888349704) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 8412526029114077249560) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48934106603545) (lf 9298059838636526469184) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443416757) (lf 8560136003903971360780) (lf 16443416757) (lf 16443416757))) (node (node (lf 29140078370853) (lf 864777999202385950) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311917) (lf 7822284264148849655836) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 1035945569556414550) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 129751902421006) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 70926621089889) (lf 81369766379540) (lf 1597573)) (node (lf 125906229502117) (lf 1035935127954047016) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 8265105201110486532124) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108474425509) (lf 1144040757645934694) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155211) (lf 3326235) (lf 999889283538681892) (lf 1155211)) (node (lf 59926403964965) (lf 1144021520219095098) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 954855487496159272) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 5460866824533992112136) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 140753058660456) (lf 7822230220957683957892)) (node (lf 62126769446957) (lf 126456924340326) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695887) (lf 7084360467899201519662) (lf 1695887) (lf 1695887)) (node (lf 111225898279995991999184944) (lf 9445804897225986129928) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12684861581) (lf 963877532842246168) (lf 12684861581) (lf 12684861581)) (node (lf 4362543145) (lf 963853890657894424) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 9372062987713613070400) (lf 778331) (lf 778331)) (node (lf 1121531563521933496) (lf 8781695091172493295628) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483134469) (lf 1157564759124410560) (lf 8707863083279293595668) (lf 2483134469)) (node (lf 15503515811) (lf 1035935128222482476) (lf 15503515811) (lf 15503515811)) (node (lf 1564735) (lf 7084306415907579953182) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 1112485874513608718) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5301985295) (lf 3211569) (lf 17180917802) (lf 5301985295)) (node (lf 97318390243469) (lf 1144021520621748288) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 1144006672785473576) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 666607514460258312) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 48929945329673) (lf 3244397) (lf 48929945329673) (lf 48929945329673)) (node (lf 105564995944616) (lf 1144050653250650179) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430150867) (lf 7084387492795500675124) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 84671790792716) (lf 2023603) (lf 2023603))) (node (node (lf 87421577519247) (lf 837755301926486044) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 8264898035527627112476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438240419868) (lf 9150611991234194735176) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 8389615725) (lf 693632413846421518) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 10134560903) (lf 3227913) (lf 108861986488346) (lf 10134560903)) (node (lf 92919941079177) (lf 1035923581135798318) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 8412724190796216795166) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243881) (lf 16577151002) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1543675923) (lf 3350935) (lf 1062946276331159600) (lf 1543675923)) (node (lf 26941189349391) (lf 1135023663659057236) (lf 26941189349391) (lf 26941189349391)) (node (lf 99740291233317385855844362) (lf 9371810775139363586092) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1135037413930401964) (lf 738665111585325064) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 85231410240267290920763402) (lf 3539315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134702322458773) (lf 7895963151853741735960) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 9298167918430513791028) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1044912086343565324) (lf 7852564565) (lf 7852564565))) (node (node (lf 105563720745112) (lf 1134992877333479452) (lf 105563720745112) (lf 105563720745112)) (node (lf 35738222026781) (lf 8264925057125391384604) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194702) (lf 9298167936022699835476) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609204256956) (lf 7305703364793423233038) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 110512261111943) (lf 3490065) (lf 11006197796) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 107214464221236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953559225) (lf 7822284270745919422504) (lf 12953559225) (lf 12953559225)) (node (lf 108807751488355205353373736) (lf 14899142750) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83418980840616371656237074) (lf 3195211) (lf 122059079008326) (lf 83418980840616371656237074)) (node (lf 1071961176731410574) (lf 1117015865977405536) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1679437) (lf 9150548925446248644652) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983758) (lf 8781442887394336833544) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537051025421) (lf 3441023) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 8412580072309605793816) (lf 1515671) (lf 1515671)) (node (lf 48934106505241) (lf 9150539929242110165056) (lf 48934106505241) (lf 48934106505241)) (node (lf 974951) (lf 9395961868) (lf 974951) (lf 974951))) (node (node (lf 88253503491431971867082756) (lf 107212987826206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 9150449837458353291292) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 1026943867859796064) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8560181040999756775438) (lf 70927023841401) (lf 70927023841401)))))))
set_option maxRecDepth 524288 in
private def p39200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a427889a90a6e027c0508f2101463cec2fb81d51eda06a450249a9a4aa028c00c80292486076c0ee81d513be26a450280a71492103420f8a991506045c0ad80f52015495e3c087a0a4ab13a4278853723d22a64051809f03b607544ef8a0502b6414e829818b1e75494e2fd8536a4a3075429b524f8bf6490a905c9ad017626d28bcc1db0a6d2cf617c82430dfd24f64b9893c96631e048bc49eba41628024bcc3bd22f1259e3ff881316610f2659e8801164d0d0e1a1815b079123ae1a183c8906349343fe809f119620c44fa89fd14021e941f0877b07461d4423588e511d625a4476896712f21e343e586750cce1acc35e89eb13f627bc10a82d4a49b110422389f51196281a925c97d12f549265538ab4a48f1e041dd879aa48b168c0d48160a48713a42788536a48323bc49d45dd8bba273291fc161112a21928d3c693234d48f629f856ca47723ac4768978918f25a4463523981ee0d4a469c97d11a548de22f82f8a45f48bc52652358302403a919c0a32463105c8e5522f9466202c522522d8476192a915c2190db948a6229921ea44f40c480781a91f59297e37686e914bd489630e874ca44703dc8195221a3e60d4a8edc7810776476a447c88f06a5487e11b833105f148763c0868f0f35486e3c091daa43308dc17c5217846e0c0a904c7430fb1242623087028a7b1dec3aa853d0f22482448452158ee20d9a909c18b205548164098a4091971174902485790ae232a1a9c34106a548463c187a90fe5483e4e1882113a948361a2842307561dc41b2520b93ee20844fe520992fa258a558d209102e204c55852099656208455c48af92ae22ba903c37d05f148160519203868e1ed41eb4a6b93be204c4ea4a6194c2204c535520191ca47fe4b48966a3fb2a644098a90a3f71db43ec51f984520b628fbc85512d90da61a28368a3d3028c1a391e8a3eb0d141d58364a3e723144b24aa7a3e62c0440b8aa6a3e720544118ab8947328e440a8a48a3e31d043ea45dd88c61772806c181201947be3b887d8a3db215c47551eb8bfe18aa448c969112147a622883ce8bbb028c05081370bb9479e0388144a3cb1e043b391e106fa1e6a8f1c7810ed60ec43cd488f8286231444751e18bfe192a8efc8e3118b25dc46248cd8f6a1fda42cc859119a0dda456c8e512d222b2498c97d12614776448896911c9476e3b2879a92ab255c4aa51d98e8a0e528ebc78308c21fdc3fc874505da0e52449c7a90faa0b143ec485590aa224a2eec5dd039147561a387830f6a1d321b1c34506c50d9e1a28366a3a7027c01580190452089c21682d6a3a31f0486b4f4b813e3d2c856d1cf215a0adc7ab51cf853a0a7c7b751cd966e2cf44028ab4a14f0ae4853507b8f4a0f1e1a183c69e97027c771d0891e960a9483d4ed9903a2cda759c505054a1a9c3634ea38f521fd217fc2ff1d463acc14f8ea49d470bfc15b829d1de10bfe04f8ea31db20a9477142fd85fa0e2417f488996e216145b447df929e22221b0c34506c11f6e3ef87310fb5472e1a387af07a947263c3812f0a7e15aa8e3c7810ece2e728e2c347079d46fe3c091be96ff2e045bf86b71709470e3b787dca2db110c238837722da23828cec781233947063c2823f0c0e192231ac7310e861562317c62f0e6618d28dfc3bb0ed21e7a8decd8f1c12208470651bb86f60e2413f51b99b2e38844028e22a36f1dcc31551b5809645528d9c1570337066c8d8c09f009202ba49cc1bd072912262448479072921464288938a35f027c166850b009602c28d6c389091d46ae1db87a08967126425951a98f02469e1dd87a097432e841c587f8a34b0ecc1dc81e68abb19fc49e8973126d155e2ab87350ab9468e39887430aa9468615f80b097470ee41a58129229d2e863c1856b0e861fca141c23b0c9909f613e837d05052e761dd879e97332e745cc8ba10ae22e8a8cfc3bd0f4146761de879e973b2e445ce857517252e462bc85851721466e05080c8a3331d9c3cc5197826e1774231856b0e861fda8cac86712e622fa8c9c0a1018e0324046808b026e117c1dc914ea2ab027c8aa428b813a0a2a458c971116146462df918f90d6245e4a78916a31b1db43a648b990a222e28c5c6ab09f946260a78116a30f141c29b48a9924622a28c2c5a50e99460e28e851f060546060c585bea2ff1aac36e48b392e622ca8acd159116545f628f8534a2f71aa4170828aa2f31d943ce5177804a00748bac275011945ce1dd827892b725dc4ad48ef92e223ba8b8c025003a02328b7c70f0d8945b64be88cca2d7142429a516984d202328b3c8b112e221928b2c26f0119458e28391618a3a14d28a8c4630f5245428afc2c10db921c64b88870a2bb05341ca489592e222528adc89722b325cc43951579286248c43651558a1202c28a9c869114f2584453453b8a3e032229cc53909c214ea2b1c36f06e611b229ec53d0ac545463c185d7105a1fda8a7c78504760e528a6c45d0f6a0f4a8a5c52b01994526104821b0065451e3c186fb228b090c3275143a28638743358cb8a287194c32c8cba8caf194c32b8dc8a28308ec324513f84761a2c255864aa27b194c2fe8616a2770e641a081fd07de0d426fed13b1bfa196c6ff513b8cce19547015139825e15aa131c27304c60e5289bc39907b611aa109c5fd0c75081610282130065) (ReplayFast.packedGroup 6 0x1fee3c187fa8feb1e0c3fa416f814605ba2a5c49b0a9502ce04f80b2816b027c05a40ad813e02b23cfc7810f3d1e6e3c0879a8f331e043cc47f98f061fe2078c34b01e10d961a283648c971e1432551458f0a4512327c7850c9d191e3c28646a2771d8489d51418f0a4502324c7850c9119363c2864c89631264258460b893a182a0f8c34903e144fe3c3913e818f0284063453b814214ea058c09f016102be04f80aea2731e1c89c45698f0e15a22b5c7870ad515be3c3856e819314ac0644e3f8e7e38fa956c51f1fb54936222924ca38f1a3c8e352ab8dea17344a6c94d1243253c490523f812e05e4070923f01554aa61ca815106b2045a953c52309f94a963f18e22a54709c413081b1035a0e5294cc14f24fe09c413089f72532077a950c56109be129447f897311e14a7e175839492a3248c4a8529d8fc61bd294dc2f30e054a664fb80a108ee0cc41ca806501893f8e24388cf80be233a4adc47705e20cf2467c0610729218e46f8862812709d4048c091002e024a26bc7c90b7d0bd61bb872d12b6233a116c4d709a63f8a112c22d003a0892064c0a100ce0bd406452978eda1f7294ac5410b5d4a4e13b8394a52322e444e5229908648a4422489792e6225a947c69d0d3617fc327526b814216a40e1926a90cf25cc433528d842a09f2945c7c121d945361a3914ca513035475e526ba4d605ba943c7b30fed4a163e486c6a50717cc7c95281a4be13948b6527f80ba49f6022808887a70d1c22d83d2a4f7282451a830d1455467e3c0919ea4f3142429b5277868e0f4a1e8c34707a149d62f192738b4a15b63c3856c926b25a449a526d802e49b2938c797072949be0128226a4db0094111526b8046031a5fcc58117f149a644a88d6a4931f9c27284e71686492437f81b7048611ea933c85d110b25cc4425265827a079a931c23705f5221e4b08886a4c301748cd523d8f0e48f292fc1bb1685032e05080ca9fc73f8c1e188b71136058a92ed1a504f5496e01784fc968717e45a147f18fe2179292cc04702aa09b404952558e661d043ee52498fce1c12914c7650fb9487e3d783d0a3fb12743a651cd8bde16fa7f1c4d709aa3f8a8d3c14f011545b62fa8536a0b3250420288db929e236a437c8df10dd22fe45f891392e6244a829c941122e16fa7f1c3c305193f6e050805d018d3db627284e11db31e1c3c185de9c7f0e143a486489137253c44d4b438fce179257dc61121212a0e27384e10c7e1bfa19ac2bd066929ae363848b8bce246223dc47b09160e52503c4e309d228161a58349006527f68ab86c69287248c4a186c69183248c46044b58932453c1ca84b3096a08d427885210066151c2b549f7836a06e41ca42318462084a4f9c505007a02ac8ab86c48bcf248c4a145e38bce13b42f1497b826615aa466c78308ba23323fbc7830fed20c61a2810b075e0d923d0c0a3079f0d1c1e7479d803200a40bb8a6b1c7e1e741ab8151022d1e7653583d90f42028457d879d0ffa2a0c4fb8a05249a11bc470897d12f62d0c41889fd140e1df43d187e50dca1bb44f94b438f422bec0bb81e495071e7457d8a8302ee1e840f285f90302027c0508f21166f06a47b6479d95f62a0c3d090db0f3a28040ad8ab911962a2455eca99102e2a5255cd1cd16862ae43ff8abc8f3b38fc5358177003200a43c0879d06ba1da408f4afb9c7e29ac0bb87a115f63b641ae8fdb071a2cdc7ed84631fc52d0e405881716853f6e5358e3f0f4205dc57d8ed906ba028c05081c907263f6c59bd0db0f3a2ac65588ab5166e206c5934fdb94d638fc3d08177013e2bec76c835b1fb610e416a80a1014607241c782f906ba13ec27484f10db2416438185ff0c621a0482950599c7e05dc57d80a1014607240a48fe30052006408c839323461fea829c5fb108d3f8e3d085fb10853f6e3d0817714d638fc57d8ed9068a028c1eb8029003202840e4814923460462172c2e522d93b6605180190052028421b811708b605240e44afb9c7e29ac0bb87a1014606f457d87370e620d741eb843695f72bec3c0879d0bf2490a57dc7a11db22bec86d4ed98f4217e44234afb8bee2a9e9248aa71db22bea71fca83013e38fc0be8f2a9f73028c0508efd86fe0dec0e44a0193ee281440b8a009c7f0604541c0a3013e3cec541818720152a0e0bb80a31506416404f8f3b01423ee43d080cf1d9e053c2fb81e89507027c0518f3b01423ee453581770f42006401080290b8a061c80580cf1d9e053c04581df022e0224265835706b609ec1c783890391241e48384de94d729ac04f8a82879f116c1e74a83830606047b34a6b8146027c8294a678f021e72530c0a1245126a63c091a68f4313a427887a10a6d217e4b0885e8f432a0c4d4924f21b613ec27480a30142076c5308e3f1f721f143e081811fb63f8c53589d908fe1b643d086230f39298692789a91506076c0ee81d509e213a429a90db0146006401080a1019e3bf4533881312ce29ac4fe88cb08ae02ec8fe921f14c1299e0518019004202841e489d91402232c22b80bb152a299c90fc15b243e02247674efda1b613ec2748781076e1e84265868d0db21f0477e4a839352493c86d84fb09d2028c04f80190052028479d8f212486076c2fb81dd03aa3db40d487c50f8226b47b38f6f02fa3cac08b841f0dbd27ce17e89f29353)) (q (ReplayFast.packedGroup 6 0x4ede3d79276a76b026c3538907113e22ec9ce532d8a1e4cb29d9d29f038b071406353b1804604729d7c5ff0e994e769ce8160a75b179c46853ab8a52031a9d4c6a7109923fe47988fea74f087c1b153a58d4e23f29d1c6a705320a2a9d0c2df273f1a9c14549838a4a018c4c1539d801e0a2a9cdc39d0f191ed63da845d0fe94e66232833ca72f116c0b95395858e02c29c9c2e922b14e464468906a71f245c26f5323912e4c8a2c1c5830ae212929c6c8f311314e2602e929f17424e229c5c1a524914e260a9927ea70f04dc2b7516f8d4245ba949c26525254e169bd85baa707144c42649838962260c259529f818e4a7c8cd53818a961d329bfc3af06c94df607e937b911a246a9bcc45907a14dde02e925ea53f117c94f53758a8e15b29b9c1a5018d235610780328e5b235439653718d520a2a9b7c52b018d4ac628792b0a6db05d49b5c45d0f6a0f429b4c02504514a9e24c92a6a6cf01b41ca51378a4644da9b2c5ef0b714d8e02180aea6c318fc34c535f8a160b3402580b4a54f1aac953535d8a160b1c059535b8fbe21aa9acc887113104863b58120a6af06a44bb53558ac24d1a9a9c3b304f54d4608b877702314d3e0dd85291fb54d362b092ed26664d1a9a5c52b019227dc7ed5349875a0d8a91fc52b247d4d1e287863909454d1635793438d5a1d32952c78b25494d0608b81190eee0d8a99fc77506d14cf60d9816ea67703840bc877ea673088c113862906c94cde16e86370e054cd614e92d0a66723cc48a53318ac21292968c6a903d64b42997c02902314cb635488fca65723f448f41218762299a08dc1210036046a994c5ab0e9924ce8bd82f3019206e40da89f704c6121c19e4617926624ac30b5327835e4b5a992c459124d4bde0bc92f6a2bf1aac8af5323923e172a990c52523354c7e00584a6a63b01740e581b9036a4c6e5d08088a39f0b048e745d98a8a17642b55319908e211498bc7a90ff54c5622e87b50ff548963119224a62717fc324531189c213bc36e530f818e01941ca530d8a7e15aa985c89b09bd0a1e1438164a61314a42f253078b464c16483889f02c1473e02382690672256c19f82ed239e45760aa915ca5db167c97653038be61e2c6ee53018c4a1b7297fc5cb124223d233dc67d03f219ea97ec76f0fb1216e477885a95071f9c54152fb80c6022a2efc7e70bbd4be6070817d02c104d6098813500654bde0708160a2b303048ac828aa5eb14043e0871b0d954bce0f5828aa5e31d1c31952ef8c7e12ba976c5ed0b754bae8ad80c0a5d3018c01952e79166026435382df11fa004c14552e58d4e07ac4298906a5c7047c08c8775043e0ebc1b152e189c202ba96fc017018d4b6e96d828aa5bb233c04452db9176241a96cc48d03cd4b5e0c79248a5ab1d0c2b652d384ea0cf2968c2e905154b3e27687b901960bbc1e852cd83da00ca965c18f25514b26246833ca58f061c01e80aaa2db063c8b652c58b52259a961c5ff0c594b063f38842a57f05345d052bd8c6e12a2954c04d25514aee4a886f2a56f22542d092b702c14ae644a85a102ca4ade008884ca56b1684959c0e102c94ac631c84a6a503129c379927d92a223da92fc04724bd49ae134833ea4bf09a4044524981ce05ba7f1c4771fc549160a7927ca47f0bcc8cd521f8b4625da8e7cfe3011146860a481510729464e176833ca2f70bcc29580caa2db039c08c42478c82091a89bc63f09652e86130827107292e462928069018d27ce135833e930b146c9244939825624e24c1c05d232525f604b89f292ef00f491f49758ffa299a29ec5750a7925ce28e925292e3149c94049698a4e45b24b3c52716852586295925e8fe3149c3f843c992ce0f223bfc09b248908c63bf823092bf0a4c8e7495d8f062e824abc09f2341253e2c88b9085130274144428f813a0a3a109c77f042518ee3bf863a851b0274146478f813a45ea3bdc77b0f1d1e4e3bd87928f1b1dec3c647918ef61e423f2c77d0fc912a624984a882cf026c0b3415f8136057a0b2c09b02c9058e04d81628947124c25144a78926129a32bc6550cad058604d816086a30d041a8435586820d52060c0990181129624984a4925b110489b40ab812e02aa493c347243d23b6294926a91ab23b446a488191da2202480c96912010dde4b4837691bf25a4496485391be214a45dc8df117522ae46f88aa913f237c44f488d91be223243cc8df10f123f64b988fc91f7249c47d487f924e21fa45ec957117921f64ab887c928f25dc4ba492b92ee24aa450c9771141228e4be88a29247248c4c248dd9246237248ec94f1305243e4a7890e90972584425490d92c22432479c96111e521364b8884c909325c4424490592e2251a481c97112391cb64af872c9203257439644df9206137a47fc90109bd23f647f84de91a3241426f484d91fa137a1bbc8d106ed0056426801490a7214c00a484f909e0052425c84b002921264248014a55f064405784e502dd25e63c08978a45b1e14916497b8a8e25ea751c7831d4548761dd921ca3cb1a048f251e18f0a47828cbc783232d46663c09198a3571e048d54b9d8f022e72141c785050505c6051817082db028c0b64173814605ca0bac0a302e912de24c84b6895f126425740c5814203128a5c0a12295033605080cc8fe71e0c3f943d7868e0f5a1eac34707a9) (q (ReplayFast.packedGroup 6 0x53b615980aaa9d742ec7c282a121d153a607392d70b56539e9a88555023149be00b926ea9cb00948e084b2a953143ca5454e38d5242eaa70c6f312a722ec4a954df8a32131c03184b2a9bb17fc32354db853a42ea933c07924ce03ea42dc85b00f1536627080b0a9af017429d54d580864552a69c05d04e209844fb80c4a9a31f1420254cf89b2004426d94c90786533644e94cb91720a3aa64c3c303060592075c0eb035a05baa63c3ad06c102b60cf80aca98b0d6c11154c381ca052c08e54c18c5218843a652ab818e466c0d282dd255552fe0e78b90a7c713949f154bd8a321332a5dc7c90d4227f2a5cc04d06b608a4016834903da4aa2a5bc4270fb5496e05185ad079a496aa5ac5070a6952ce04d86a705460f0c26f88d1113622e40b2800f284952c628582cf016552be25e94ae92af14244ab54af80aa158497f84a4a95b22544588163051252ae0d293cca8d3157ca3454a980aa129aa53c4c70a69529622982faa947031c0f3806500ce11eaa50c53f293f04dc2b5549d8e66156aa4dc1af172152662638538a92f13942995463a8c602aa1b7c1bb1721051e23e8267067d05060a3836f028152561ce877aa6cf14249b143c580d64d9a17ac3c505e9524e034852509614bbe29192eea92304bc2b6525ba4b605ca9b4c01726d1523e026811d291b00b4114548ba6d202229d8c04527620222a1fc511287d5226070877ea8ff146429a54758a3e031a853c32d0a753dbe28f929e9ecf16343aa877a9eaf1dbc3ea4cf78bae332e23187f8979f3f247fb86111fe92f2e2b5894e87f70fd41fd83e91a7d216642c8c9517960f6c5e74c9590b20f7c1f28cca992351d464a865b1921339616093f699a7339c672866719d12f362b584b690b32f3466483f119a51cae42c947f0e55216642c90a71ece0a8c7ab485990b23dba3adc75b19ee1d74666475b8ec61d6c667548799aa521ca448f5505363d82a44c2a10566420aa43ccd5056a0a8c15c8f4899ab521c66e8ccf07b63352a43d48719a60f9c665548787c20fcc664507d855e0a64155907ca14f0a948535485a04205ec82a4f4d821e3d32a41c1a503c9520625e91008d9712140f2412d825a04a401946c38d861344365547f85622162a3ec6111f0551ee1a78faca8f321b4055527780a6016c75550cd826600ca846c3d324ee079a844c643096d3d363bb836690b3216486682b32111216615682a921191cae7a68f79054e3d52098c13100651136925877d089a506c3958858a8ef016c28880c0a00f0ffc1f28d68991f44a40d490068ce319c46474f4d85620aac1578f4ca7371d5c9cd4c2d8cc630b2a3ac6750cbe371265cc65d0ce619dc65c547389ee13b4a38c7850f061bfa77bc05b00a63bda6fac06b0965377602681169bab039408b4b998c22398a4a7cb99129e37542bd85771bb937566eb85871be9253e2c6894f0b023752a37c68323c151b62828e86a773013408d8119068a4ee2338d46d0ce219dc3348cb48ce351b465d86711c2951b633986790cda32ca647cc8f28da36f43378dc8a8db19ac33a8dbe991f324c64a8667191d14c628e8530a8d7070c9565469834a1782a33c1810b420582a32c1a503cd518e8c785baa8c3018c25853a5813a4e92a2fc05b094d517628480aea8b71ebc1e954598ac217b46ea545780864e52a2ac51f0a6d4f9e0b993e702dd514e28f8532a8a31f8c2e6544f8a3614daa26c89d11720a32a25c01b015d51261dc827e93fb14144fe80aaa88f120419d5445837a06dc5d054438a0e1b72a20c561287f016c252543d83a614e297cc5a903661782116c5a125f102fe2a992ec817b02fc05e822ca87712140f454398a12066aa1bc89f123550d62fb8538a8672194055534182a2121c0f4531b829e011423b8481090e4d0446780e5263550c628f942f835e031aa16c1af255950ae06282eb22b950a60a9942786ae045aa12c6a7051d508e02a84a4a5c3010c9709260a72b142c9ca542180ba48fa371c7f90fe60dec3988a668db71b6c27386e2a83f090c324541d8066281411e8394915b22b423847ab8f561eb427e541b889a1f92a0cc017004a08aaa0bc2f7282b06e4065541385c20a32a08c4c900c644daa07c84510861d945ce540d8f5220b43ea540b8eae1e4293bc45124ed4c8603493208f471e8c3f254098eb60e841f99238a3ef1d542c6814323ee1deaa03c7310e6a174c2b5838b0fed5016222846ca80710bc41854018b0a1dea9ffc77110610f4e0b483d2a7fb11149fdc81707461dec9fcd20108d94fde35586dea7eb1ea43fb53f38a0e14c28e6c59f23994fc629384fca78b124c9e253ef88c61fea9f6c84d27d724ec36349578096255a9f4c6ab0db1232645788c8a72f4e5c92453e788b6249a9f2c1bb03cd4f8e27b86dca7c31e34900846a8bbf149c2ef53df830216842dd53dd89be4f6e48b85b8a7b3063c0d99248a7af1e0434b53438dc61b743d59342a67b16a499e53d5812e0a740f580ab109621a29e9c4a50b0615ec07e53d18a5206ec063538fa5da167c9c753cf8e8e1ac29e6c2dd01954f2e09f80fca793123419f53c781c2168497248ab915625129e2d2b10d4223fa9e1c1eb04014f062d088fca60f038498353bf837645ea984c1bb26114ef63558704a74f1dd49d353bb84da097c10293b981ca0e5295dd2bb11a1) (ReplayFast.packedGroup 6 0x2b344f7835d03d127be4ba8f1913de027c05189f503063d0a4f7d2331656027c05189f51e863dd42168a2f02b627bc8a88aa70ffa04849174f1992ea027c05189f51e862b3621190dc92eb25d4500c09f13ea2804553c5fb1f312806595809f014627d47a18f5d0ffa04845588adf1402107c7ba83c315222a544098a98940329249028a4492eb027c05189f51e8605f40c18acd1e663dd43bb835713ea027c595835d12ea50ec7cc497592ea28045534c8f80e23ab2595c9f5013e3c646478f3301463d0c5958f9902423e54595812113ea027c7cc8f5d1f9a3e5c14c8f6b1e3212045584b2ba1e63c6404f89f51eba3f347cb82991ed6120c647829123d22cac35f90a3161547a678c809f13ea3f347cb90f31eba0a647b58483191e0a4435e86b921462c52879cf19013e27d47ae8fcd1f2e0a647b5848301463d0c6478f33052210bc0be89d50d72274c851cfd7067d3f3678c829109f613a436f87d1024227d404f8f991e32323c799829101463d0c27d84e90dbe3e56906842f02fa293278ccc8f0522027c05189f51e863d7427d84e91eea0a6c15183c31ea23e5c9808f950dbe1b743b892331fae3c648f48a90991f027c4fa8f5d21e63e5c851829109f613a436f920b1eea323c21784231f9a3e62905c4fb09d20a4404f89f51eba43cc7cb86df24661dc436e80a31e860a6c1e18f5115224c0410c8f951e3247a65078675152943ce151829f1ea20d6c7ba50a3813e028c4fa8f43214643760c18f74a14727d404f802900320d740bb811926a20a447ae835b1ea20a7c1498f971ed6120427d84e909e2155419f85350dba1d1c3488630a10351140445011a2a6080a802c75127f53fa623093f49403107c2118a009fc326bc33a89d89faf0eb43ba821906cd3f364e189d5104204844ec4377898a44da02cc76b1e31015e02b805906ed22b61cf88ad04ad3efe1d883649e330ec43cf4edf87621dac1b14ebb885e10b44d84a39885610545174a01947229124fac9f501423fc24fac9f51f7e03440678a01052242d4152829d1d763be478b8edf09023fa275dd0d100320d740108089011613ec274925f2142323c36f84811352428c2178a4da41e2762514c7f70dfd280685a80cf13ea3efc1a68a29149a3b7c01f8a01007e07ac06780d11df2120445488b903fe092419f833d058a0b749cf8f16949b27d406780d11df212047e6835d06b63b1c2d0850326ae25dc78a81a5200928a606890d100320d74010808904923efc1a6925f212207ac01f81ff115228064368503015527d6871835d004202844fa82a105660ab47eb90ab2102033c92f8eec93eb3f347df835d014600640108a4d019e28a486180891dda0f0c4fa91e924661e848e283d503ce0dec39885fb0bee299c78c90dd140127d627484f1137e14dc0e785f721ba27d2514ca29145e0f0c85a4a2981461e848e289ef08b202ec5144a4d9f9a0d740508fd707863aec8618a2f119647a491987a1149a28cc5248805201217ec0f34ebb8146006401080a10112404475d8fe1241601c48798994a417028c50790f3a3d2471422c833ca18713ec274809f075a084416c83630eea1dc436c50058bee079a7f4c4fb09d248ac19f4fcd81464182172c2df05c93efe051818120c12c063a0862a95bf102c8f44acd95be2c042db8acc991f13ec27489eb8fa21b7a1aed523200a028c04f80a1029e0d747df8f43019e3b4a1aec4e909e214dc802809f191e3f340c18f7506ba028479283af0bf617dc0ee8f9914ce3e4c0d489ea9f9b027c0508c8f1e4a40140859243135a17dca8e4c8fa00a042c0a780a1202216842818181248626b42f585fb0bee430c7e689b121ba3aec7f09009006e02ac43589170b7e1f143e08fe9058a323a86ec1a9019e3c52861c0a11fae06a48614fcd853a0a847e6835b1fd206a48794fcd9f9a06a484f501181a2035475d5005aa46028c802901101423efca8f9521075e061c92185fb0bee077490580d1019e41e44e190571da605348eb89e5101620144ec8b3113bd401605090dd1f6254840bc813d069a00f407080fb110e24543ef886b110622547eb951f248617ec2fb81dd201240142d08503256a4b1c8e694c907820a443de84391fd1437686e952383a6490a86ec3af2a46547ca908181135a490c86e81a9241617ec2fb81dd23ae44ac4e189e5101e275286ed51f2a4226b492181a901a217dc86e5523829a5484a918179019e3b1aa91c12b029a547ca9089ad248606a406785f71e29548604f80a31e863ccc0be809f01463d0c0508f252a3e490c2fb81d31f2606a44d6551f83b2490aa8ec1a91f25546e15295198a0a02aa56fd5190b6616d456f5519938e16c44ef55178932126ca4852af835e064495780af0046138406355158ed24672a89c7eb037a17924a6c6f7129a1722a88d19f235202428adc1a90efe456ca3b54138b420f0ca6492912825543e1c782fa9053119c3e28828aa1b07ac3c7550b80965172a56c5a10786532400794ac8e1313d438454d188ce5342a09c6a9282554261dc91b3071e09e2a83c5f70a65541681a822d20cd540e06990d6aa030ebc1b054ff8a7e0472a7ec6a903d60a743798953051553ee031808ca9f3154c88654f780b64ac2970c05d25c2072c06254f581360f0c35492b8a9e7154c2cb54f185e64c82a77c7e32245)))) (q (q (ReplayFast.packedGroup 6 0x28c04f8ea11d4a0f0c75340b983ba0cfa04ac4610ff1015e02b8aab248617dc2fd8095147a1004585409580ae2aac92181d513f607744d085fb0bee02e42748019004213c405094b7162a14d458580d912ea0cbc1998477135e296c50d80890ff2048405d807107923af202bc4e909e214dc05c80a102460bf416e815d08ca028c0158019004217dc2fd809513420e8417f8291065a286c0448b0b00e2111c2038b1102421b8c53d822916320d043be880f08e23af478e8f1f1de63b5c77288e500ae145c0d486e703ea4562223c43f088e1fe458c42ff9342028427484f1147a0bfc11b8535060626a42ee838b16221e842c6858115a64c3457442ff947a268404f802b0032008450d8227011201c417f40958bf617dc2f580b90142048c17e815d08ca074c0ec924d13a61aec51e80a7147a261c27484f10a6a2c2c19f89a90bba2c4404a87a08d771194051809f005600641968a1b1616101c588812112f20ef41148a6705b21cc431ac437089b11641eb4407873e208433a847111ca47fc9cd878d14f61d4458a83a5885a1f6a091c0b902ba119427480a309e2028452d8443080e18d429b853516160cec2fb85fb13520e9458883a3104211c447288e111ce47fc43e81231342547c0e989d313f602ec06b81811f85048e52d8f670b022b4c574853f0ad225742b584ab1632048c52f8b070466113231aca5b2732101e22180b902ba00ac00c8635080e1e7411344078172057492790db080e048458888171016208c58a8b1915ea17dc90844078c6a07cc04f802b003229ec1cc840704560b5c1ec846923be0d4231ac09f1e960b5451e44078e9e1d5c58883bb14cd0576050830506260bf452d40b981722c2c06cc31706520c9c39140b98d7a13a44b986e5130e13c405085370a6a2c2c2fb89750e4e2c5431a89d32a3e076c0e789a1155627ec92683a1103611c447288e111ce231c469924b10fa25543d1872116321aec4658a8d07c21e9447583c702ba26b415e842b080e29ec3ae835106a6010409f80db01b202e49ea49ad9fda06a487c46358dca2c2c3938b150146028431a8121162226b455581d5065e107c56f89fb14b62a3405d815b07da3eea4d6c75110260fe41d1847311ca238447391ff11a621f43c686510cea196c50d8b07065a08441d690c30476296c209827f08862a3403787a501b606044754635962a2c2c53d83ff135e2aac1cc89ad23be18d24d7c09f00560064199848123f126b640d84728c6b2c5453d83ff0eba05dc27d80a3013e13c41a8835303e603cc07c82d915a6120431a843711960f5c4cac4590e091c9e1ae94b70fb62a3455583d9085a10c42208a7b13a60e6423488e511c2231c925899506a61c9c3a788931632203c3f2499581e603e456986351ead25d686d879d13522c444108813155652dc58a479d813e0b5416b802b003208a48e9842b0f3a274a391ca5b1556298450d46bd947a13a44b986e5130e13c429b8535161617ac2fb832108022aac2ee90db0f420cfc4d48b110746025405389d303b2073c4d0924d0b1a16042388ad315d2239c29f89550ad21c8c255865b160d0256051809f012a02847b28f271e8e3e747d186a70b4214540d485010d7a23f49ee891f0aea172a200c321013e076c0ea89d313f6029c4ba84810fb62c5435e84011ef125d6051809f01423c8459b8f3a8bbb28f458583210056006455585dd10423d2c588812104551e8604f8f9921920a9489845dd96162aac19f882113522c42203c4e912e6261c04f84f105220b5416c84810a6e14d45858aab0bee0e9419e82dd080e208440d880f16222c5458c84218eca224a203c0a3013e02847cc90c92262402489590790a0a14542d181a903024ed21d2c1a714f60e6418289a9065a2c4452d87571042110c238920129290d76051841b23950b9602093c6851b1d9c8ce41e3951229c41f98a98834f13ec27480a3013e02841a689f51eba3c947a18b2b034e05dc0f183d907860a3416f828911ae100c203846508ce1ef47cc82e5108e0ec43b5879f1dbe1f247cb86250db10b964fa809f051a078c595834d034e05dc7ae80a31e860f0c0508f2505be0a2446b840308ce2a9a146c09f13ea3d740518f4303c60f0c5958f6b249e3e64090828d05ca232c9198ab885cb28bc5448a95157a202c3b8889315390a3604f89f51eba028c7a181e307860f64595835d0032008456f8a2f132a430c5078089191d0a264588895051a0a2426e800f02c9078e0d38177165627d404f8f7508563aec2108a39149228cc2209005033a29141d8876b0f3e0d9c0f189f31ed5078e59581a7013e27d47ba842b084228cc1948a40834f25d459589b1013e27d471c8e351eba028479280a31e860d744c489ef13be069c7ba841f1386104c4df8441074240144ec83b10ed6299c3fe846d11c2492c0f18f6b05be26d417e86e50f4627544f2832508c248644d741e386ba25d44c48b2b1362027c4fa8e391c6a3d740508f2501463d0c4f789df034e3dd420f89c30742104c4df8441200a27643b583b114ce1ff423688e511220af41b380f31402050c42181e3024e17720d3c0a307b20f0c86189bf135e232c56f91c50f420e944f289c308b226b440289b5034e0b924f7c9751656027c05189f51e863d749198ebb137e0f0c7ba4975813e028c4fa8f4312ea) (q (ReplayFast.packedGroup 6 0x14a40e191a702e94afe4bd8032a5731a9c9e188ab0d914ade350870f27d94166157871b0f86416436352b5801e040294fc0e7032e37728f4c09b23d128ce5c88a3326414a7617086f2a49f028402e80471409493602e80690999235611088d4a49745142628648a47b463c05541c580ca071291dc5a1030216fa2f4c7830f0e06ec2f4523386b60674915c48108794876033929ea4330bbc065520f80d22e440da929ea4171e143c38069096d48160d78170a3fb14fc2aa51f985de06e406251f7a2721d2c8ae5009890e09cc19f4983829e49fa098c13126420bbc1758b910a4a126402e80a1008a402493f8a0502a64e2487c8785096d04c699082ef17221494a10805d04ea09c40988085096612c471f8137229d04c6138827526420bbc1758b910a4a1264a10805d014228144c190f9096e1e148e08130a3e707ac9b84b1989c22c628f4c5a31099477e2cf86a92705474e294805d2765472e1a5834702e5469e01180c6a2eb09b4044516d8b5a4ca28b4c78b0b35459629481bb0195456e00f80310445454e2b685e8a2631dd41b1512b8e621d0431850fb93ee4c3a87cc787026e0e52879c78527ad43760ce91a103bd4326289929c9c3f18e438887e31c3d04c602e80a11742021409850c3917251e2851c76d0c6111f623e833ea113229c10150798a3e402e26594b4a013052c93f500586b60892475c50f11d53fb60c794e89f9b060ca7a4fc3857252ea7d1c03f27a93e5614c92e69ef7026c95c4f7981364ada1aec32506b93dd614a941281b3205c06c4c958a1a52ba1fdc3fb19293d9e2d193569ebb0ea48fb4f4d8ea24ff27a5c09d26593d0e26591748f4b0e743d24f338a12494a795c5f92a253c9e00994ce9e4b1444a204cb989825202648ccb919213c8602294289e3f1d54a004f1985824c02782c4cb22ed296e2858a5a8427194c1094ef3808a530a1a8c39d06a13b96288945e9daf148c8444ebd8a1202ca75dc39d28153a9e29594169d4b140c9634ea183664b12118c65904611bb621186ec9c7320dc4bc4e35875e3d32647c77128052cde097923c92f71e1c4bd4b2b8ece487258cc4ef0dbd2c564a486f496231aa41474b0b89020cfa583c4b90a712bd603184c714792b362628acc95d3146c2fb918695bf146c8c34ad38a32529a566c51929692af638786f29573132c29c4aab84de0242553c59f0b952a7628c84c729692a6614e92da951b17bca284a898fee1c1253dc045029e45b2484c9090dfd02e6265809304ea02e429c47df809a531200ac7df002929c60c983cb036205b2530ca6101164afc0464a6180c2017c8ae8ba10121297e0d985a9032605ba52dc2cf016129263558702948b01148d34a41829e497a51ec04722d128e695694d71467117c17d4a1b808e4592507c625044d28061de8a6693f7146425849f582de13b406349ef914e22d24f2c5132575274e24d91fc936b01449b949b18ed21e624d7c4930b3e143442649ad8bae1fda4d0c4bf2789261e2d493d892eb1f8437f48eb8132016c25d93c491c3167c9c148cb897e4ac243ec6a10e161b1241cc51b2a0d1f960ec85388f9703848ad470788364c92380c70709de1c023d2c35123e64e6a3d0d45d0a3e4b7a3cec0e702d91df624c806d25991bf628693308df31be437e84fc8e4f1d643d286b70f951c863ac87208e471ddc087937e842708cc3758212874f1d4c33783a70f191c8635f87a507d61f2a35dc3a91ecd13ee1d386750f2513c63a8877a888f13ec27880a1167a0bf2200c1370391049e09381428793454c9e1439fa0160604795435d873e19d43ab882127c1069e22c82f882bb1d741a940d987461d441f087a508da48ec3e5405780ae0364588815d09f613a436c88372485057606c8b1106ba069c02b84fb09d2027c015801902421b6436e8b3105a20eec11440d980ae13ec27486d906ba069c05191cb151a028458580d90792436c921883b105a2aac58c83a308821e9c23888e1249605743f28a5b0dca0bf21e4c7fd1042207c4038aab0d762bd21aec1a700ae13ec27483c906ba2c442008b0b0db2036421390db10422aaa200c4fb09d210021aec05709f613a41ae84018fa21b621aec05709f613a436c812114f60f240d38019004200a42188427166225e458589d3022e2aac1dd89a101120ca407a8a1b00e23b020d3c05709f613a40d386dc86a31d5c1a841a780ae13ec27486d900ae0b04162840114360d7454681a715561af458884470dda29ec1f289d303b6490a376c3ab0dc71dc41b146bd90720edc5984447961619d458584e909e214dc29a883b088e201c35dcb1908ae17762fb93f4888f027c05090fb1fda3dec26580cf1e09069e1ae8a8d00ae2c2c16082c50802286c18286b3073e11040d384471622208433a872508d647b44ac44478eca1004232833d09f613a427880a10a6e14d441b8b310f320df41bd86870606101e44986fe834f0f6c53d87711dbe2c441ed83df14f6274c0d3836927fe044c4d0858d15a51006182805709f613a405183c906660cb41628aab14b62c2c36c90c32396110c53d8a8d07320f6c23488e111ce492c4aa815d163213ec02b84e90db22c2c35984f10a6e14d42fb85fb1352484458886e510421c821e4c05709f613a436e43418b220bfe3ab949483eb1d943cc415d8dda203c3d3941a8247) (ReplayFast.packedGroup 6 0x57729aac4bb26a94f0e35494e123e519de334867727855776145800b2561575eaed95d71e9d576e15b95da985318443858cb31c22198c70a4beb98522f140fd8bea92fb18444be52e1a2ba0bac970412f825e15baa15c48100ba47e40d7942b2aed576e14f8f58abb307ac58855d7854a41faaeac2b9056e422aa66c5a302f60f0c0f586a90536533495955d3aba60acc150907eaba7422c14e90aeaba30d3c101447d858a11f2a6cd4d31e5e01047a754d3807e00f480a5011830a0d3c80880aa9ec70a7c9e1426184c209c4021805d23f20e1c1c994d321f60cb4a6c4e5980860174a6a936729ae4ab419681cb0111395e72c8e57072937e629481c49bef1a9c7b14ca5994a37dc33a8df8a147127427184f50dbe428c36e55cf808e55faae6c4b92969572e94892f2ab9354040484597827a165aabbc1af2aed482639a9208a01b062c80655c78ac2128aae2d1310dc61b6aae1c9510de157060ba816f03260f42adfc5d50ad525f615b86a10e1625f2aded16723e5103e0ba816f081e106419f51d98e724762addc7330d6156e62fa8adeab6f06741ad8432992732446e48dc30cc6324aadac7730aaa1d1c31855b38ca63b92ad8c48124d556be215811ca2d317cc8b455ad8bee0792ad5c26704ba0e52580c731160156a647988b493f7018c26389faa83b141c36c8e390d390906a0e8241072956761be959cab4f018c2638a44ab4b0f0c14755a38b1a161c68355a18db61b748bf833f06721ab435e9145a28a1a5aacfc9790d7a07a2acec37b0605566e3b287d889ab039c0c78172851f134c26a816582ca003c147559984ea0b145855343858a1b6c3e99342ab2f062c91e9592ab2b067424081e8ab271f148e65591865a1a5a98dc14f2ab24c6aac7c451067956362659544ab17039c0c78116ab1302247f1833ea8a3145c2d181a928a1561e0908a670ece08a2ac2c4570e09560e2659160aafb0bb4abe551d8696547234dc7850f021a6aac0c483067d55fe1a28349044527ce24189f2a9f7131ca7d552d9c7254b2abec2f1072955ee28e8704aa0f094c9e1547f898a51fa8dbc5eb0a7140161a29506805b01341ad90050fbe00b40f791b7023d55e64778864aa7f54fc96953fb8e5e1ce43c193faaaef064c0ef4b9da632503c5ce87310ff550ce2d784fc97770f440b64b4d977601c45a651dfa3be062ca195575891a0ceaaa5c18f2a9555ce1338487067d55c666c8d171016344a9fec7c327f955be2d192da866b120419a556d89964ab4a1e8092aad718fc9778df50dfe24242b587430fed485621c9215086555a63e093fcaacf137cab2c9170b814c2e04b85a326164ceaab1c7430fa955861348a412abf3f8c19e555d8e7a1552aadc58d0f2155667f1925e8d831a8438686c0aaaf1a8438586c08e031e0c38055558f821f24876555386ae0e52a1dc35b28750076016801d023d55461a283470865553e27684e50a69553621b82d8a6c313149b0554b81ce4aa2a1dd43b0fbd55263868fc2aa871c343509542aa7b17dca9e5547898a50d2aa2c14f0125550e3e1818513f94ff638693fcaa830cf4a9fc33909020b62802c2bd200954be240952eaa2b1e043c18844851b1ef4a8a828d108d54563de85b70b6a211ca8a8dd8aa7b146c0db853703ce139409785e0a4670af4919553b899654d2a9cc561154d54de8b68174aa6b17ec29c5533924e4dac421553182ee520a264c4c929f554be15e833e9f87062c7e1552da9fe1db434e54ff8d3a1a6c2ff8632a99f0f0c0bf82892865464e8d082632325189e27584e30a6d187e313861f0e9952e603484b0a53f0d6c94f537f92f653fc2b5530f833a52e2779d30f0ad21cd429f937f1de606741b1548182f2533ca19524f80ba45d4023934f0932482c9279480aa571214421552987860a22a93c1872a4b1f044fe55238a1a47a2a90c05d1435547e24e81ef006554761a2811caa2719bc614550f84861932253c009094d1b9e37385c8aa0f0eac1ca54f585520a5c84149e58136168c4f240ad809602b2a74c0690a4a12cc957d321048628ca4fac9f5255d533e28991e8a99304fc0be80fca98b03a42aa54c389161b0a4fac017003606bc0c889f4974b32b40388ba4a977031c01181170756077a164c359023502b616480aca9671e1c3c185e2a95f0b8435481eb25b552b647e8948a75302749d454958f92060c2df5481814212642929321172206e44fb941d048625ec25b5175808e05548ba5479846e09eaa2fc453091d513602a86fca88b1a8447054418e364ffaa1dc02d1bb950a6350850f1099506e350850f11f9505e15787c9256d504e22b87f8a817060ca5654038f6e0f52a00c645096d4ffe35382990d8d477e04e91dea0b3119c82c53fd8d421b1a30bc5fd0c2e18ea9fdc7dd107d4fb61938ab2a7c3070c5c8532d82a64cb29ccc00127314f661c5950ea60f026c98353d78e8e18aa9eac5a125b5057ea26815ea78f0d141a48228a76708441d6842b06c14e6647786fca53b18e494e5383868a0d2439b87490c5608a29bfc0450296039408c537384da097c1ca53718d4e47a20cbc19702e54d5e00586fca66304ac1ca532d86b23772994c45b086d4c3e0a580e502754c06353829f25e54b9e2d0818329654b7e22c82faa53b1aa494e52cd805a088a905c52524154b161579284a34f))) (q (ReplayFast.packedGroup 6 0xf0c14488d708054cb611f86070c954bfe14994ae9a0714542b092ff287d31be3de8d031a3626c48f191a9233e466467c8cd118de2dd4688858b2659340e409912d0b1e15f42c485931a16340c67c8b750a7e17dc89c55f18cea4e6aaf7c3b70ece20f4533532d8c1a07ec35b82250db6428294fc39b01ee0d528fcd1f9055a0aa484551f9a1960acc842414b8aae039c99680a32aba50848d18047119e47e4087814b072a4dcc0f6822900661dcc4e951f98aae039c8d19351253e15542a091f8aabb1cbcaae4befa1963dc40688fe490b330d4618880918410fee42c83fb17de2f8c1ee8be497df0fbc1f18beeabdb57b4af78d8b101e3832af7c80d104a367aaf6c821103e201c6c755eb809a0d6c1154f3d87f63cb6796817d1e79182e356860aabd3466c22f80c6878f1e9c1e354f9a9f240d2907c525241d579e284944e8a8f151c09980f0abcb1da45334c71899a553a45dc8bb06520c5c63848bb98ea0c4c6424165913e22ec0b255e183ce078424081a2abb31f5421a55d189d6466aae7c0690a4a12caae5c347069606bc0c7816cab871cdc3a583450696155408f5189808a4622adcc347068a12041628432ab4b16a41a3834b29c15686285819aa963067ca58556f829e5472664c3c3199155b615e8432a9db0d1c1a282c329d955a60c89362a8d70d1c1a282c528d553b62408432a9c306cc0ba4081868e0d2c0d7819302d901ee040807b0065536653f83db152535161f983e11a8952e626e85c0a5d3229c0ff4349813e0d2215fc2bf25d152060f580412ba10d260218348a8d71f4421a542b85824ba613495ce94930bcc2958a4886930d241a5849925d1469e2d491a6a8431cdc3a58554a7fb30041f38beea7ab04641d7811ea3bf0a848ef52bf80d2149424c80a12972539495f53cf800e02aa7e6c8950a020a8cad28fcc832f039c1e68196a71323844325377908e210c3cb87eb07294c8e28282b927f94c7e2b5931d8e864f3a970c0fd001e4e7a95dc2a51dd14a6614194dd2382089a930d5c311ed47e61e88172a11309ac31295a09edf24744a04e598e1a54924f9c2bd13e5232e02a88ca96ef03847d14b1196f21adc5bb49a19f121f8c7c0488b8a1e1584a2687e310b723d449085c88d830a6c36048498e1a1f043f18dcb24223732360c3c32bb1184e02a850f1341183e173911885eb124c2cf88ff28990b9e280956885cb1f0436042518586066475e424b897e0154129885b2561080e95892410d89038e280809d05c9037e1a781eb013a01044458883115222e4424820303fe4c0458880e301be183c309824b04a20b9c17a4ca583121f242e14c298b3e325253ec77106d1279628f916a838b127c65c84bb1e1904c6a1081311d1a0712098c1c5241639d409881c51cd202740e28e691d121aa453e41318d42124c9a781c502623a04a6b89572ada50b416e8e331d0a397c28286390e1627924a5c6a10a1e1bcc4a4894b116623cc98f939e94fb0714a2b8e33241639d428784930f021e143c3813104d2535cab682dd1cf23a1431c8ca50ac23a04a3595b91cbe3a442d087110a064aea0e2c1c502624ddc0a6805d22ea3dba0e2c13104d2011cab6957f05824e0a098d42102620714746467d90a219f20e2c131241639d4a6b8e692ada0b7473287810e761cbc3c28e850c620714719945729aa3a241968c28838b18e4287829d29fa47cc3858711116a3a2474888f32b723a049aa8e78826350840988e8b038922ae45586c4947f168c99192f689a3061c7528261a31e02fa0e2c131284209840e2903684c35084098909904c23e1ca1090bd03d6515c890829f0086010402e94d729aa3d0c16e82c3223a4c048758611116a0d3c8444261a84204c484c94d7255a0b740d290bd053a4d3ca16911720d2168c90f92f709a2572a098c05d014209847318a3f1ce612649908131140a399c16e8e4f008647e47174a3f814201747318749070a508424f84930a1e193c72c8045140a281c27592611cce0b7404e86a903d628fc7179457015e02c47438195052214049ea8e5c947f011473187490e6e0d1414e8f431d0618c431c8a3f14fa2c2419681fb143d39667278e63253239647175299a9ae399c16e91f9853a47cc8e9c8b910da3a922e7c50f0fc617c42b085ce84c307141304ef382fe4a420e2c1c5008a04c402e91f913064a645d08271263a3bca0e2c529038a474c1bd9388a52300fca76426180ba47e4948804304c24b84044426180ba47e41308ba0a52301748fc934f29ae4ab4a1682dd05d606940da915d17420244263942b21fe423c8168f7d20be42cc0f5829d0b464bdc3549291051550ae956934f2ada0694a16942b0a063e0c7978f7f1f023cfc9aa88f1112e08b2a15c50f092650b49a7956d28563e0c7ac8f7f1f02578479f542b8a1e124ca6b82dd285a4d3c04b942b203a4054818900f0d5207ac14e956ea857025c287849300ba47e4a6b82eb22ba4ab40da8ba1012212e40d282dd285a4d3ca1594d90d52538484890932902411aa70c29d29c23a92a6cd0b5216e413c9aa85a3271a4bdaa15d4d92ada50ac84a45c78b8e1bc2af1c87f11d1578604e86a92903168c47f9354a8574d3c88990b90d520a74a4090652856477c8734a99813a1aa40f58a98abbf03c43a38646abbb227c49254e18d5221b443288b911de) (q (ReplayFast.packedGroup 6 0x3a667c181e71c364b642438f8924ae38ee3c585f30e2e381270dcf831e9e18447b4824f0e3232cc11b925c9c331394270947728d250fa6cac7191bc1364e6878d1c9b23011c503807f27053476180804725ba08dc87d82f88cff164433f46f38e1618e4350850f0de534462d085ed0352340a687c3930e7a1e04aae8ed9179533e6af081e7008a336e7f18331011131be29c84cb09720814283850918de3dfc09884e509fe13848868ff1221643f466d859f0b4244248308987036640bc2f08187007a157ca1f88f110ce546c85a4cdb892604c47f8805b0a2239dc73c809705ba4f1488782ed05e2457485a86a7054a4e9496d890710e6001443794772a3606940bb81e098df4344283850909fe31bc66d934f285a260c95681a51efe443415883a899b733447bf4cd3808e022403082f898df14e40438237060231bc17c4cd181a23fc2637c539010e0c04042807f140e08dc26585070a1213fca1692ad036a06948868c6f269e39e488583a926e60e5438c862f21220ecc30881e91a1a067416d4c6f98de38ec7cb937305563d42637c2b105523a649b990a098a712ec9a64c519fe613447914c4fa0aa434c0d48fdc989b03448104c47a8fa3d3a5c5c76d23e218ca5c1c01b004602325b7c18712f92d9e158921e92bb03448684589abd20bea25ac5531e5d10f63a5856c87533dfc8179109243e4182180c45308be079a102c4c70a72081492794df04861e1426384e100c612c4ad385070a1213942fd85f7087a022c023830103b6114c6234301a9be131c2708063096217ec2fb895d09ca142428395a70f0a090c102843d0116011c048924f0aae127c03784b5060218bca8883a918a616245b38b6f18a219b46f04b6f8aae313a5b3c5570cce19cc6d38c4d171516262ab8c6f16de36fc2c48daa875318bc2ab83a916ce31bc4078d7f170635d46c9858b0d724432637cbad1bce37242c58f7f174f443415b909096cf155c70d8e231bde162635c94f887530ea440588211c3237ac2c48dcc87530ea44038d7d1ae636442c4c58916cd0ea66ca8d9b170e35e41d48d8296df155c3348de316de2e9a629d0951f420adc89a4c4f9b522e34626c58d22211d7e5ba8c45237112d603184c70116011c102829107160dec22f84590ebe077a21ec97b052205540ec81dd03a647dc89c816f08c2116439a874314ce1f5421c836507f643b41b084b5188a10f46014c4596ea314a25ac291186a10f60538f3c86c30d848dc8b75189d0d86403880f10023672102d4df0f0a131c27080630962141c27184e906c2286c023925901160234503814d096a114c23084590a7217ec0ec85f72a2225ec89c8205229200cc39a8743040e1f5421e83fb189a43b46258c448fcb1d1c89c436186c2142428384c70fca31ba623c1d5188d31be048832d05a9314e40d8e2696eb20844058b7498a316248884c4f900e1ffc6cc4b75902e38925b7c58b222123ee8208fa12266134489647e586c2537c1218785098e138403184b12b4e141c28481550fca14e42fd85f703ba47dc89c84590e6a1d0c1b387d52a99130e3ff88091b190d86263836109860e2c1bd845308be11643f2875f898e138403184b12b4e141c28484e50116079c00d85fb0bee05d42b581a30e6a1d0c1b395d889870d8492795a70aae131c27080630962537c24f850700de23ec04885390bf6076c2fb83010c5e54443af84c312bb1bec4ae4301848609d431f83008ebf1d7c66d8d1319d2343c4078669223d1d7e3af8b6f19ce34342c98b678cda442a3afcc4b0ebe2da467085930ce644b23afc75f16ce334c2c6912c8ebf19cc2c4912c898733e468b8ceb16ea344468d83a987521d7c2614c4d9a2e33ac68e8d111a36199c6374bb3870e1d2c2b548fb898e1f921b0d24f29be090c3c284c709c2018c25895a7093e01bc47d8bb3034a0d84623943523ed311e031809103be0cc41d98301226e09ea3adc3310766517a1b0c5570a0e0dec229846108b2311c1b081e503be0fec2fd85f7227243b43ed87350eb6299c6228c4b19a233e468d8ceb073a130a625c807101e336a622ccd91a2a201468b48fb89ca23ec22f845902e123ee27291cb01d6493ca6f82430f0a131c1ca915d012209c417c44c38ce61624261879111f625b25d9d24f2b4e537c26384e100c612c42838bb3188a0bf489b86fb0c5e54d429c95110bee311c2008c531896313c62688070cce447a623c37b08ea116490a4c45a9be090c3c284c700c612c405c84812aa2521c178853922ba17dc20081de9767493cad3855729be131c27080630962141c62280b92a6a1f6ca4382f10a7217dc2008c47176616dc628548784860c0c324838b08a6117c3a395ad0ad53116a6f95a7098e090c17e82f9246e1bec1bd845308b23134622953518a60d841fd880f21d9493ea6f82430f0a131c27080630962569c283850909fe4d3ca1692ad026257a40da856b034a493c39a87430e960e548ae809107660eb4a9a85390faa52fc16a83d7290e10dc3958f7120b6409c90f90e4ac0b3df402d8f22ac070adc1589084ac0303447fa55ff8a1655a2afec0451fd9065e2d681968f4b0f9c3d255fb81c2519a0ccc19911d946c60d091b0abf3019c96f80caabef1a84280870f258957d60e185e4a58317e496055f38fa24fda52dc04314b548ee281923aa95f) (ReplayFast.packedGroup 6 0x379a043cdc9029e29145d6805f0afe15bc6fd407d840a141c27284ff09c20b7429c84cb18de259c43a807d1cea021c1768cdb09d24384847818b252221b445c930121650bb6102807d0a0e14e42658c6f12ce21d404386f3219e39cc73a910109ca13fc2708557205a154c4c290e109020bb46ed85ed0be643fc883953d1e562e84a97862f211e18446f042ed890200f40c38e731cea1c5c3859107220a0bb417890b322ba546c96c81e910ca06940c98895045a417a4c2c1870aa60ae43e484d11d4a43fc436886b0bce245c2e185c10be613742d091070d8e417c3858ea122091bce0688fee89d313942708cdb19f1021e102807d0a72132c880887512ce31bc283850909ca13fc270934f285a4ab409890ff20be069486785ed0b3e06041588719184225dc68281cb205a1bcc66d82da80fb21d44b38c6f0a72132c10285070a1201f49a7942d255a06d42b7808709c20174af48131269e139427184e9029e011493f8cdb1a1e1bcc502823705b6575487d83b307760eb40f4894f2346470c8468cd5108e439494585611a01021e098934f0aae021c81990211c3640c2043c1a502624d3c27f8553030e021c37996031d4a13444329063112a57ea379c13100ba13942708d9122ea364a043c087039630445de8c170ac20c9c869407d90ea259c63785390996141c03e86f310ca26147d68ea505220ac415b82b91fba3f24ad88fe4930b391c27284ff09c2336c67c8fe51f9221c60c592908de701f429c84cb1fea391c721887512ce025c63785070a12139427f84e105ba24143798ff910e23f741588719183e334c68e8cf91fca155c7d687c90aa631446f489850fb534767fa8cdb090a155c7d68ffb2356154c686c78b1bcd334e3178bcf1bfe34342f982db090a3fea60fcfdd19a607a460f862f179e37fc68685ed0be60b6c7f98ffb08624b02669c14f010e155c7d68553193e0c8c6be4c1f9c860c046698d9290e30b747fa89050de63fe44588e471c8613fc17682f122ba3f4c3539301135e3f247f9925f04d23f8ca9781e903ce33e40d981a280fb21d44b38c6f0a72132c25c84e709c20b7403e8871116223bc06894771e4a3b9470c81a51d0218dc8698e7d22263a6488b890905da42dc8ae930103ce5564849407d90ca21d44b38c6f0a72132c25c850709ca138c27f84e909c20b7460f8cdb1a3a05340aa807d010e020c5029045225a3a947d190331ca255f474c9036a25b0a445859602a08b2194a978fa305620a948544fa39d4a313268eccdb05ba34740f381e9034a05dc0c9947710e6225c7d190451d4a02ac807800328cd411614882b124d6408411690549f47534c05582b7208e57ec80a4d1d99b6120423f80d11cd640846c996031d49336e0a78045033a0c04687959503d2570c23f8d9328f24b7260fc4b909ca13fc27082dd183e053c0228d0f19f257547d18cdb284255ba66dc045029e336c68e4fa383ce07a40d28177031e51dc0558873000600fc44b9467208d34760a782dd1a3a08dc13d91a5076606940f4947702ee063c43980ab112e0344001803f28ce411268ec14f0602011490392dc99f3053c18084e11b2233e468e8cd384da334a67cc14f0602011452082690046018402f88cf1fc60c0c965835903ce04741df81c92346470c96089b0983f33e415c818b1d4a4a447278c1f202933e68138187007a546c8574c1f808e016c28882dd0572062c75280ab2066394406880051d32408481b826905e20bb48ae901d2b121a9c8ac832f28c921d64b38c6f0a7212e410285070a12138c27f84e909c20b74881887521d2307c7fb8cf9206a3e8c4328ea5054242ea7d1c87111de3c9470c911499f343a40a78045060233e40c780e714f607a49a8811702960eac1b14cf9829e0c047fb8e891d0e419c68891151f4633e47a84fa3808a053c7fb818b1d123a1c16e81a5036e51dc4398867112e4a44a33909700064dcc0558cd30522562260fd0e903163a247439103269e50b4956805d026257a40da91150ade419c0d290d70bda14342b082ad1be628fc60f8cfb064e0ca481a81cd05b64eec64048758a0e0814881896718de14e426584e509fe138443a8ff7269e50b495681b5222a15bc83381a50bda14342b08181147e307c0ce903490eb124c88d84b905ba016c7a8848110ea51dc0d281e703ca053c0438177032640d4a97906701c2425c7d190ba90eb3a24743887310ea225c47994f71e4a50fc89091150abe0bb417885e122ba06940d995952a093d4606890d69e7b15b43a3864a92cf31bc29c84cb0972081428385091f0a3e0c7be8967269e4ab40988f81270e3da470dc5ed0ac21c646f949679f063e1427284ff05ba3c8c2888e1b1d323e1c79e8f690e323d4447888f511f224f4490887928ee069489687bd0f821f247c48f7112ce12147c088430bda167c2b087e10b9144b67c18f851ed21c649ff8f589ea33a647c384e709ca13847928ee5287e3e0431b855f1c321bfc2ef88770fc23e2449187c10f1617cc4134f3d85ba3a647c380471c5e38cc134952f1ee21f2417682f122ba3d6404486a705463f8c0f381a528ee21cc43a893d11e61b24ad986c69d3353dc93e86f29c3738bc7c18e331f0a0b743178f4f0c223cf4a3b81a51c363a640a7814d02aa155c25a957d1bc21c2c7c34f3d85ba21cc45993011eb1))))) (q (q (q (ReplayFast.packedGroup 6 0x419257dcafb2215180e30181f09abf357c1ed8d8ca3af1d1c3a085aea39700eca8351c3aaca25028dcc1eb19d134f635382f58a1a0bd2630cd3d01763182304c03103e21d1c3a08609286546ae3a387330aa94646a07833c996b197c65a4cb389324642658ccb1235632cc32a8cb6a35719bc3318e10996319d432d8667196145161969144a323146427e5175a38a1164ac74607847e181c0f8516f8bea579a8a5c38906f609e24a2c1651289452638286ff0486192a89cc4c522c144de0b28906947f06a451f51338ac244ca89ad333017d44ce11695dd154d44b6070817b01f942b62848838a11b141c2bf50458bee513a7d1c05b01c50bde17b914a9ecf067c1694f4b875a1b8a771c345075a0e52239c461262d11be21682111dbd0dae239836b08dd386e4078e0e87fb1f143e090e887d70ff41f58d3e9a9f12f42b08d4e9bf71d5c910939a9be3202c4078cba9b6b42b47714d4787ba0fdc1f78d4696eb0d848dc8b751b3519f633e88f69b67093412a909486c31f841b044c39016130a1d0c3a128090b9628082e489a3140c2684db18926548a0a3c2bd028d364e121924a9b23482c90740d9888203626c2c4931e95360e149950c83df18840f74d81833e53b268ec50922c1343e073939688971d8c94f43c788960f1a680c0452add120e241946a8bd314a42f444e9826e13a2099c13326e933f628992aa99f302749724ce9813a4b6a4a6c5131299338e01c926699c3143c9e24cdb8f6213f2669ccf7012a032a668cd37012a3822653c19128b931be25e944c9343146428489a0849700ec1254c5d91ea243c2f694f298a3131429c4c498bee579a610c52b01923a9c87d4c1f8d42144c55e42f5897a0bd25d6c4932851182e4c3905a899309bc26441ef83de190c3054b9f8d424eb48b74b97859a1b725c6c2ab04012686265853492cf1bfc484928690eb468c97e45d589de1b622bfc51d0a6d15f63a3949c8a63131429841e183c207941da815689d3175498643a9875213a46c1881b1be113a6400880f1b010ea66f48d7d100a37aa16dc2b129e909c60ee8090840b3384674857519c5021e1a283ad13ed01f60a7819d03bd017e2838509010e44347bf820521a2017c14882b705724244ad890e280bf021c10290d100fa17ec8888507221a1f042fb91090b3e0b6c88587171cee14247bf8e790a5e54442f584ff05da40bc0a78a450122017c7f1832d04e2475cab842ed830e4644752420580fa17dc04385091efe141c886852f09fe0ac4668942d255a017452281a50751021e03e852f0bf60b6ca8882ed0bee0814283850909ca13fc2748131010e15f42b08875097615fc2ab814f148a024402f82690ade18bc6da86671b6121d67418e851f06447c88d870d223a0bc485c8a61054a011426890328aff15842868493097615fc7fd9123287e167c4788593a74a42fa2bfc4bb0ac21c5c3c58ff71b6a36ac688938729f24b5c833457da22a444c38b9118810f17eca8885f7010e155c2c9855310ea15848184087829e15fc043857d0b022e322c9c5fb2a2217dc6d48de70b2612ec2be8f83030e21d2274c5fb2a2217dc27480f30aae1bcc2a98da912ce261625d8f8292cf061c2c946f38de6446c891871d21ad164e60b8da91bce07642c98b9689d3544427486f310ea1584889911920621e2c04346f38de6435438b90da90eb54442bf903320721e2c25d8dc88de71c6c38c911e8aff291402f856f029e021c5cf85931b6513a6a88911b2246435c81a878b0e3a021a16dc07d0a5e17dc283850909fe0b6c7c2910d222a13a486b857f206a291402e80d11fed15fe26880d105523fdca90909689d301f42fb850705b6445488685091f0a0bb429785fb040a139427f80b90afe0a4426842db85da01f429785f70bf6142427284ff05b644448848f7f0b3e143427490d12a8a024c0988275017240bc0ec81d31fe22e0c148816f1ece4182274c0970f8239dc73c849305624adc88786f30122055427446f39cee39e413b84e9a696334216dc2ed00fa17dc2fd85eb040a142427384ff09c20b6c2a984e9030e1bcc88c87c10b86246c4378ea505220ac405c90d28de7134414882b1054a02e485444e99f123e043e0859f0a1a15842dc891111de240c55385c9034a1f844d092ad1f0e581495e86fe85b70bb403e852f0bee17ec10285070a1213942bf82db1f123e047978f690e3615840a7809104de3d3c15584e88aff5514049813104ea40c47278e51207205340aa81d903a604bc5c1856123ae55f40b79037244e1f8c62e42db85da01f429785f7040a141c28484e50afe40847358e6d21a6053c522856101220174030805f04de09dc1ca856f2c06114c22f81df25ae067462782db189115fe03e852f0bee15fc8188a4500ba03447f9457f8562025c176849300fa14bc2fb85fb040a13fc2cf850d0ac215fc81c87c10e364adc81b86f3012207740978d850646329a379ce511c9e09dc9a580d11f5915fe158807d0a5e17dc2fd82050a0e14240a78a450122017413784e90e3603447fd44e9948a017c2b78023008a053c67e8b9f1b660b6c2c9819d010e048408b42ed80fa14bc2fb85fb040a141c28484ff21fa3df488190ff05da13a4268902d148a551402e86f3219d13a614882b10172433a176d10721fa5444880878b0e2e021c2ab902d0aa6) (ReplayFast.packedGroup 6 0x39bc3ee82b9031602ac432886b122e1a6473e95a51cba168473b929f1d1e033c24692c11c863a2c1b78bad1ce51a662418e6f031601fc7148037080e51b474382b9015621ac48b87c90b3e16fc2f68e768907101ca3680971d0e01fc71484830a36146428e8e7d1ce63a2c35082f51ced120e735848100fe38a42418e7d0bee1a640ce81e5037651e234cc07f1c520de41c3815727ca51e2241ce6b09020d1c1a585c5090614dc34c84e51cba064c0b946999cee060403f8e29006e101c74385ed0d321ef491d891b10de546c73346999cd612041a38345086a10dc148819d09a2393a241c4071d0e1d1439b838306f217ec5338e8f0fee1f54a57440780fe38a4735838507060d1c1a28ae91cfa101c717869909060b14adc84811d1e05dc21a833b0a061ef48c180cf239a461c7218911297e23bc73b8c6f1ce51a6634c8e5d1cce101c7178e6f054201fc714803715d239f4283874507063c9c28191df299e3a2c16e851d0d5625cc54446998d32393c2038e2f00fe38a4ae594788d33101c7178e6f1cce0a842038e2f15d239f42688e76880f39ac733943912ae3604163935d1c9e398c7378191080e397233bc6d9058218c232ec09d0d52143c4834407868e0d1414d834f19910d261639310857f1a8428b890680ff01fc3728e6b02620e141c1873f057e2bd4134938309964a3c181865c857f0afc7178e6b0262390c03f86e5070a0e0c39f8e6306923a1c2838e670606101c265827528fe4a3c32ec539067a20f4a354407a66a22d447988a7053a0ba401f85170dca3a0c71f94df1ce618e4a7b867729f90d2603f86e50e921cdc359863306922e647418e3f0e16537c70886391ce50d2639b8e6b099609d4a7f85390bf651aa15fce6b0262390c03f86e50e921cdc1c28383068a0afca2b834929aa50e43198e631d0e193c1618e4f1cce0c0c737834f05d234845cc84cb04ea1a6203fc4070cba01fc34ec4c728691976203949d270501fe2038e6b106a1acc3a48737070a0de4319869d17323a0c3cf864b0cba32c4042807f140e411241ac40715d23a1a34ec73706f2132c13a85390d3a17d453344079cd63a2c2039383099620d2203c4071d1639f428e8bb313f61d141c18d0109723474a9a87f71d39340673581311c5e390c7398e770a1255a46888e5c880f2ecc4fd87490e6e0e14a3084cb0c964e0c3188e8b1cd61cdc3a5851d0aaa3404a6491870d56141c36c86dd0bf6101aa64c0a51cfa39dc7278e631d0e576c26854619cd63a2c41ad16100be20d274ec73706f239aca9a8a670e920e1429a94b509ce017c31994c90e0a192c32b8e9ca70739aca158269270520d68b084e70a3a14e43a4874507061c0c38287f7106a0cf45d9827528c248b2a64c2752a7d222e25e888aa95f1f04a4354a78c724f0aa4ec4cb2869521e1b0875f1b4134ee28e94a69a7307540634d259a4a34ec4058d38a8f3033c72154758a0a487aa35c73706f2299a7b3d3671ece5352a34c43103d14ade24992b6a3130d141a59188a8cb238c1b55383808e4e0a5cccb991d053e8e24985111f45513638187f4a86750cc85482a51ed150ce14c82b11eb150a63ba863097932f245da830b176d2f26187831b1791507e4008c38a803115c3fb51858f6646129b7c5291eed4c2e79f817d1e5d3d2639e85589e7705f479d4db59b6a0aac7a4521d902a200c68d4f4985323d2227cc4f909e600ca16dc2db1b69450e28a930aa0570e4490e500d830205f479c4f7780ce031a1a1c4490685309e037815697872f0ca0f8c2a9787309c5e086551785309e331866f184d1c2627587089e5b012c05746578cae1972794c50b0db1384e27084e50bc9371617c936f05f536ee15094ce8ce704c42664105875e04143394cb780da148ca004c9390b2324640987ff186930ee7a281831eed30de0f68226986730cc0c3900c986736ec7964c2fa056061c7bb4c2d830e409a612c6250d39308e3e2928b21d121666198c37100e30ea33cc8590cf220644008c248cf330dc40f8c228ccb0a8415c90ba8cc319946498c910cc219e465b466d8cda30b45e1865b178930b633a8c2c8cdb2f1c618865f185d19966498c911c3a199465d46578cae19b46e286671b8532d63069143196936fe7b882a31eb136ee6dd818903063ca26ddc185201919ce1b2873501e119766dd865d1c2219cc709465d8cc2197470a4dbb9b7e36ec32d8dbc8cdb19a43368e1ca83f30bc32c8bc6a78b077431351438cde199c5104cb594462ca43358b12996332c48a18e15196a384a9ddcf0d2747033c7fa53978fc6383a9c9c4bd1a210bae0339474818b019c17580c4a6eb062460d534d9ed24c5e79192e981a63aa2972cef50c2f033c7ee42398dd6185a11ac23904694b6e01c855329914b2ea0f84b6a26714440d485ed22654af60a795fca5571b443ed529f8be61f0491d527f8f8247326d7c5691b5d292635580c905e62924a3780cb0e0a454436c527d8f3246643b286d8a4cf147c8c3525f80264e8a92ec2111e95049e2c08126846b08d401948d98ea6199c3c6440383d60f0ca578403061e4ba446c524f8f621fca8c5c0a10a56462a925d3950a160b1c05980170a3e461c913c1cf018d1fae3f5845f0bc948865c880c700ca15ba90ad1a32529483e3549392a40f0ba474c51f7893213328f8d0b90786)) (q (ReplayFast.packedGroup 6 0x37040798dad0af21dcc29f42bb88de37446bc81271b72208c1098ceb0576323c0858dd310823f5c1fb8dc121da1afc20a80d91ad50aee2378dd11af2049c6dc88230746084c67595b3171e079c2c8884502d20dac87688e5085e47fc2788dd282d30fdc0b48dd2824f11bc6e8821319d656cc6bc86b71b82049c0ec81cf171e315c15d83d907de0f741fb8d531ad6374c1d6877106ca063c91842bb824a11141d1846911ca231c448913b1aa60eb40a1818d1e9a374c21793da831b16346d687770ab1050e0798113028616346d64127824e1adc6bc846f1ba2084c67595b3181e0fd4053871f07ea07cc6e088e7117a0aec35c8dcc824f11bc6e8821319d656cc6bc87211aa6049c3bb87711b5a374c40b83f706d623948ff86bb171e16dcadc41278e42354c1d6846f1ba256cc6bc836306ce0f64079819d181e06346b584171ba6205c1b588e51122049c393c5b71b5906361098ceb0e42354c1d6836306ce067460780a701e60f642378dd10d6e37043a98d79074656cc220846911ca238c8ff88911142049c0c68dad02b6315c0e98b8f0b1a556c0a086510caa01bc6e3823b04fd1c8635b8dc11af211bc6e8821319d656cc1f7913b118a238c38f46b79af211bc6e883a3042633acad986b70e3e239446391ff0e42354c3ab835301e61c9c0ec8b8f247236b43b9855924021dea393cd790e42354c2378dd10eae0e8cad9821319d61adc38f88e5118e0d4c60780f91b5a03cc2ab407b877204b403d81568e4311bc6e88d79042633ac35b95b30e3e2394463872111c6228444891ff075a44c47eb80f3033a303c053818d024e36b42db8dd3082e35ac0ad8c5703a62e3c90086ba824f35e41d18e35171e077c09384e91b6d1c860f9821906a2354a38fd20106d51ade1fb86b71ba511be10995b31af21c9c2378ceb0e92374c1fb83bb0d7e1c7c6d695e5237e1ff4328836b1b9a239c4aa87248e3f33ac3a48dd30d7e18341fb8dcd0db6206c874836b11ca238c46389470e3e1c846a98d6b0b6e10546074749877620dc5984727a36e36e20b4c3dd07ea35ac607816908b61d2235bc3d907de354c10c8f4a88df471c6e04213ab6635e46e6883f1ba214e41dd82130ffa206c5988dd2842711bc6e986b706d62394463821300b2354cac7871f8eba0e64a0495d88d6f0eec1ec83f30ed6354a109c68f1b821adc3ac86891b8e194449a88df042644f469581f3046e0cb438f836b07b20fcc76f8d528e3f1adc47388e312aa251c38f86e525be35ac1f0872688df11bc71c88371aa62e3c86d91db16560e6c19686891b8256bc6958dc711ca24d4109483f9b9a56cc6bc83a3104214e441f95b12b5e354c472875723fe23643c68dc10ca2196c10a876d0daa4b0c6e3483f9af2373441083a30f12374c41f875121b60cb469584432b4a55644728dc1118e47fc10a878d0ca2196c6e385ff047619248f08523277a18b43b987751b5a354c1f995e0ab5f5694ad7953eabc31aecaecd14f171e56e60ec8c0eab6735e41948dccab6310b492e55af888211b41ec83db07c2354c92e8dd2ab5b10641e755a58626110c238558fa37e36b2ac4c211298d55c61d98333091d15662c0853f8ab214fc6db556f888611aa900c8211b990dc61b6837108e248041d3476b8ed608441b15559874611c490088d8aa9b08bca9fcd6b0e0e34aaa91c0290032045aa90c3ab083e123aa86c78504860e52a6bc6ff04861c126b3cd731b960f846b3525f8d4e027443688651172497c4264f618d561bfa394c055027e01e230dc2a905263d6230cc6190e52186a7aad0d505be42e26dac0d121a928e6a6b82371471257e16f82e321790b6e14894d51b6a0b6c7b0895f1ea936d616d8db4a92f13b4a4b4a89846e2a22a83ce051c0e205c6c4550581a24152930c7e30a2618e493088ca9c1f1e1c3c284ae9c1b383470788171b1d453e07c8352825704ac231914ea9eb1b3436984fca9e7093c45d54edab5e0462a67c2e114c953261d583b30451530e27a84e3059e51e2a57c4e3003e02c2a4fc775023d51e69f286dea8db1dbc2aa546b90022acaa30c4f509c61b7a9f2c7cd0fa6274a9b2c59f0f824d929edc77106c939be1498e6e8bb7176ca4f425782165402117c22f061a095a9e1c59f0a264f729dbc6ab0a0e49f296dc0e125b54e0e28087c1298649fa680d47f1a014cc615590caa623034c86552c18766460e11b8278a19b146c2d284fc9a43141c3118d210dbd42262a294c09f7f1e2c6e44e9d8a0e45fa73ecc6f26664bb2259c06d0c8a12ca739c6391cdf0b849e1494b8c720b844a544c9808e13223c7c9530f1d38fe2cf850125ea1f042f78e11a7b625026c0c4cb1a39356635382a32509080e350870b0976080a524c51d0a0e499c8be82f326422922690c7cd0e9934061609088976b2ed4193832317f92ed65e2832917712d265da80711691332641593f497670edc3cd483d876e20f4af24b9988ae4a1a544c45f2661281e3b48a00911710bc8f7475f88ca20fc3af90ec906b1dac7df43cf82d20f3a3eec76b07620d9a09cc13921991d2620e93b68e7f493c90886de8d3317c44454483891a4b02203c4071d0e39ac3a287370e960d142418e2f2872255c6c08e4f1cc639bc1a7855b0fba1f246ac85531ced120e03f8e29006e101ca3680971cd63a1c3a287370906) (q (ReplayFast.packedGroup 6 0x3c2488590d106131c74184435d8fa220bc0d18c33229a0fec19f8bb521950d4628e84fc84731ea43c1804d0096006c1a8921127de1fec98a87d1105e54dc11c81a318660fec33690e686a320ac90d837b1d450d0e1c4864b12110c263e686cd0daa086c12a8c6b0442188431281f30da61db41a9834308523214184835d18ea11841b8434387b231dc00f8019178a0d946428411176631ec65d83511186234c1a18cbf08ae0dc61b893f486871e9c4048343195607546204371803e00643c187f5230a4fc21b2cc6b08ca0c242198c7508b20d743fa86f927ea16948ea435d997e1e646f84353a35e035471743418f0e1eb484442ffa3824c4c11442bb823a53b476f42578c620b04315423987121fa432442338a1e4a02117c3b9151108660c38f3a842722242c3859119e9081e536881714d106ae40b880b198506362d485292be905a63b981458a8215520a1c45508a6032a0a0c7552ab5049e1cd80f50eba0ffc44741158ec208cc11c410f876e299a086d32b0b99042e09b95be821337446bc83a3021604346a9810f0212374c9008dcd273625bc8f68329125a55bca9f4109821e04346a98109021637446bc83a3102e4e6c4b791ed022a35ac20c83cf024d045640b939b12de47b41d1844108d9043e6e882bb0cea3732086c109021635e46e8842b021e3734086875e821f0424215810b1ba235e41d18dcd0ebe2084ad88c8f192e2e3c192810f11ca47fc3c986bb031a044c6d6410f874211ac62b844128b635aa084c10b1ba235e41d1810f1ba61d4440b81091aa637343af84131ad6110408a93f90f19045632886750cce196c64b8dc11b8e0eb410c8775047617fc13d82c50c5904266e8810f1ba6303c08581091b9a35e408a8c57088a0d7415d4115822a1c9a096c73527ad045640b875109d236dc09682ff0b020452096c3a312ca23141a980f5022b074c5c7410f981e042c0848dd11af20e8c6e68821021a043c6d681151aa637ec9cd80f512de2e3c8f681d3024f501462b411590420e8cad8842d0e46325c8768b8f064a17e41b588e521c647fc2c088d91b6e3704986837f274d043e086882107461d543c6896512de23148f6914f1aa656c464b832506d50436333810d0eda3702086c6510cea199c32d8c971b82371c10a86d52585042e0848d791ba2042c607810d1ba60f7c6b587071a560fc46a995b1192e0c3422187af07b248040878dcd2ab23702085cdd11af204240868dd307b248040858c8f1aa60f6c6b587070f5e34ac221810f1b82373418a9558821f1b5494b410b9ba235e41ec8109021a374c9008b8f021635ac22083db1aa61dc4ad88c97039e315c092810f01e6044c7ae8dac821f0da40f9821f1b820c8c33783711159042e0868dd324021c1c695810f1aa656c40858c96821f04346e9810f0d760bfc6d685810ede47f46db410f88860e8c4b791ed08e20c546e6410d87b20e8c40b83f907e60f846078d531ad607645c7810b192e0eb4ac4821102260d8c6d687310d760f4c4b68c5710aa043a085c3d90746042c6e08775043e0da40898dad0d7625b44b7885523da0434695814118ae043e092814282170f641d183a712c625bc45191ed02160df41bd810d1a56050462b91c5088a04940ac847103560c1405b82f882170e9c4b791ed12da21541d1810b1a560436221830d08e1042e1ec83a30282116462b83d1024a1cc408a41099ba235e41d1810d1aa604244b588af021e0ebc0938ceb025a0f649d38dc1028a374c1fc83e1181e35ac08588312766095c3988c9703e619bc11793791a5505161d783d9274e37041d18c8f2b621b8c6078c9703e60f7c337954c825b049c675810d1aa6043c6dc812d191e10b460787230b6636b2096c12719d637440868d531af236e44118dd3108243b421585b5181d049e0878dd1021a354c084896f23da35e46dc8823025a0fdc1fa8dd3191e303a087c10f192e36e46bc8b8f1ba216440868d53021225bc8f6896d10aa208c1d18323024d050638395ad1ba60fe4607412788e20dcc8f3410f9b7235e45c78dd1021a354c084896f23da25b442a8823075a043c1088ceb024e04b618e836a824f0e8c1ec83f707ea05a46e98c0f18ae1dc4092811582860d92087c10d1aa60eb46dc8d79171e37442c8810912de47b44b6885510460e8c08783d906c61b8c3bb8dd30b6236b2087c46d06d6158c2218305028a34ac0379182821335e46dc882307462b245638f1f1b5a043c5c785910ef61e4c3a887530ca2374c6e08213192e3f5c1d6821901e6042408a86e3046a0f6413f827b00de0c140a091dd06d5043e6bc83a31b72208c78f8dad15922b1c1d78e35021e049c64b83a71b82083c110812d040e084e27d8dcc821b37446dc8d791046043410982bb824e325a10bc353118a5192109cdd12be23732086cdd11af236e4086882312de47b4ad9836a821b208c1d183ef07e20fcc1ed8ceb181e374c6b587071a5604344b791ed2b4904361a08f1f05fe2e3c6d68579021a1dbc29f42078af2055c6db808d00c62cda093d5b31af22b24563821319d611bc6e883a3024e36e441184151aa60aec60781e903ca0fd41b588e523fe3c7c6d68e35021e086410382171b821d4c3bd878d0af2195403d8db71b8e2e8c0de897a882b208c1d1875707de0dac47288c723fe44ec1a98f1f0ef6) (ReplayFast.packedGroup 6 0x3dfc4bc855511e652a408e86e9096a2b8a393cf610d0e52d2316c62d07a60cbc391c753101e20845a0462d893a12647c39145004e14ec79182e914d2201c537435d89ea138c24e849b004e12643d789d3244a1d9436e87071eb24dac493853b07a60e242288f231f0e193c1748d2514ca1ba4537407789ea138c78c80a90c5a01dc9b5835d0da713d427184eb0db21b4c59a8b2f0ffe1c9c59446d389ea138c36c84eb0da6204c400872716811b4e27a84e30db213ac5a288070e4e2cea336c66d101e206c5a2466d966a2014597407789ea138c78c8027003e3d0c31680a909e6126c3918a930cda1b645978623244a1eec3698ab307c2205c7808b290d1a1a3c5008ac3144201dc4d246d389ea13ac19794b5230e1a0c38185f7282519b627a84e31e3219b4316435d8f7a1aec1488027003e3d0c27a84e31e3213ac8c38ae90bd60d743694753957e201c55b475180ee26aa3a4c7491576204c55b47499042206c59d472389ea138c78c862d015219b439147278d1a52d2391c4f509c61b6431184f3003e126c275802f230e52d42aa868d0e4205dc0b992e308291c863908813103627740ed8ab68e43278c59d81db10422aea336c291004e007c7a184f509c63c6405484eb0f7a461c57485eb0d7619b4369471fa7ea256c34589088da73c2c76e859f007e1b36281923d0b7d1aee279802f02ee062c9f386b78302416a336c5eb06bb00dc01384eb0a0602ac4358917239a48ec831942f06b918b605484f509c6126c36e86df244a1ea4ae98a43149e203c4068807146a28ecaf78a468c2f428c3d494c08b9b0acc87645b589ea138ca3c45a5a44a1b62221c651093a169450f866b0cea2c242218b208b6302248fb45a5893a196c32f86531446110c50e45798cb6197c511456389ea13ac3818b21065a156633a8a1e88871d9c12b43e59516271422183e524ba29ca1eec3dd146a0f8c53943dd87ba0f6c516454189c6007c0588425015d100e27a84e30c4a2e5a007c00f03fd0a2627a84e3058a51e2089c3c303d6100c191831303fe0a2445240a98c4e02a42fb8541093217ac01384eb220e3c4c7c491112232167c64a81a5018e044a2a0c5f70152007c01384eb0932517465381cf018e441c7899111223241ac9c98ffa8a7f067ca2e44f181aa436a089c0cf1ff502a624d84990152189c2fb85692222150429f85570aaa3e447ce84f102261dbc2b0819d03b629dc57890ed07e62a922a0c49b0932189c2fb85690152441c7c491192872158481c8553159511be568846f15b914fea1c855688df126c24c85910af22674a488aca8153138c27585372222126488380a9093a007c24d802703b217dc04580890ad2446426589a9245a158488f8aed15de196c57540a988de029427984e309d600bc31390450a6a132c278900d0aae02a40e9816f09f7061c80940a9893612642b4849d003e009c04489a9245a02a488884fb15de15dc4d344fb8aea16344cf40a9814a2b6c56e8ad5014e02a432d88fa89e3007c24d802f09e111be00f849b005e11bc278c14f29cd11be2ab89cb2222154c81c446d819e3c4a235c0d121b5110e4e28a8b07da2aea10ec29f2571082e105821d006510669fe841387b60fcc5fa43df830a4a421b2c36522550f4e355957a86e3141c16086de86cb18947c143418236531408b430984d2024210dc30904361b4c28c9252861318941e9804709990bde2fd92668473147c929421b8096189411c8f83043608e402386251e19086e11c804d003e006400b86250d9a1b4c3de821b2066447c17b8625008e4eea17bc5030a3e031c9e884fd034a06bc889859d20ca4734a1b92f68437013410d8625030e484ca9780d5204908e617b830906820d9411c80470c4a1b4c29b851f0a3a1464a6e83df0826033c1b8441387363fba1efcf0b1e22387c78343658da6513a1a0c04b08260d94719834086cb1894184823900963e041b2851d0a3253747c38e1f1ef90d9617b86d30a6d0c2602583091f110d0600f80190d9a1b4c1ef430985ee011c3698f13019e14dc28f8ffa85ef1db436a86d30d9a0f4c17b83410f0a013410d801f003214b427e87ab0fb253042d58b0b06ca0c2420ac18724690d9610d876d0da6007c00c83d30a5a1eac3ec86d516160c2410d876d0da6007c00c83d30a5a1eac3ec86d50d9a189417b83411616466427e8785298216ac2ce85eb009a011c01a87bd06ca140c2df89151236221c43780ab082a3c4c77a878b0e3a0c6c65d441581aa408496d905486830f4c023801f0032005c31286cd0da614b427e8341096e13321e9c5390bf60f4a209c04b1c5d0f4e10d83d30032188431286cd0da6458caa78cb30c8e49f433043fb8a3a0fbea6b91e10dfd0f7e866851b0f5653021e9c047009618943698f830a6a147c9dd435d819e3fca1a9c35306ba342c4038d06879f43641d3c95f1ff10e8e76580cf1f690e8687682ad21b50e6e0678f0686e33fcc7fd8e1f1ff10d76406881f1a350d4e6898d17101234121a8c0d1251108e611c82f7808e38a41a9840684731ea43c18221009a011c10d804b003e006400b86210c4a1b3436986d50eda5304866823906a216ac1ae92871732118c23082f7066e4d341b88eb906e7034477a4371a746185c12a88ba8613011c02586251f123e0c75483091ed10d9602386252222)))) (q (q (ReplayFast.packedGroup 6 0xe141be8389048621045328cb50c2e2acc24793e50eba077404489a5061e01c477a42858ed6197c35d80a90ca21c9c3b5865f0af218dc03b84f509d60a1438e865b1cd60cc455b8b1312121c0c1d9848f046e16d43c3c21504f50a1605486510e4e1dac32f85790c6e01dc5878b2915661e2c1d987871cee0a123c3c0a909ea138c27586df165e08543ff912b04f62cd41c4823728991c9e27a84eb106d0a1636a8a430eda13d4275849927ca274c41f875b0f5e0fbc59a8a65050a2a4a2bcc5790e4e2ca232fc65110821d4c1db8ab30cbe284a3b5c65109ea138c93e86170d7719543298b288c2f119403b80a90d76185a3a9c3bb1081185e328849b16521d24589871d0e461b547358e6d0c2d1aee23286510152126c3c488210f16202c3a48b0f166a1b543c187a9214639dca6046778f06198e3d489d2892303dc80a4443816210868fc8f711ed20a9c7a743e985c20f3a103c20714a90cc624c90d90c72433a144d5d30f0e3dc203bc30500ee0a2421084070932127432384f509c60cc436e86d905820b1c24883e908862c3c32a86591652476c51044438ca6110c32d91db16250fa614880a907d20c1420390e7223a42e484a8f830f1a140c0c586eb2b7a4a42248c4f509c60c1403b82890842101c19886dd058e0b0436c849d0932191c2488b1f1612198c873911d217242547c1803f0a06477c57491128cc7110c33391db16410cc627a84e3015201dc21086770dbe428c1f482890936530441f833087d3126424e86471cea3a144158e8c866301dc05484210cee428c19883658062007c8f18b2b04450cc627a84e3015201dc21086770dbe1ebc24c849d0c8e0a241ae83650e461aec1988b41153e207c32d8b0521ce0fa40ed89e88663201c3318a9706620a1453446bb9642201c5924663900e1ba4511865f22390d960548077084219dc1ae84f509c61b7c3d78499093a191c144801f16522c7c59a8a93101620245598af9050a29941988a210162076c33183650d76275a142c2850dde42f233bc499093a191c12b86d50ece1d2444483330ed6158c33b844316522c7c393c663144119de88e90b905d23fd22b1ca6514d2204c5364421851201dc05484f509d61264a3888550ac63a0c21083ef107e19dc3a4873115d25002210c72700ee21542b18e8309320a2487384eb09ea51c405484f309c6127401786dd22be1b6414882c70dc642543de8f830f1a1aec281929110da21ac46e89170ea647341a79113206620343258389124e108420294e123e1203614880a909ea13ac48487030dfe249c197880d0842207c55b472780ee21542b18e830512439c27584f528e202a4271849d09320df4325870325361bfc7fa8677111220fc3b886dd22be0b1c197832d212a3e0c1df878d0e4e0d3c067903302a63c32444c4f509c61b7c19787488cef13d4271849d13a61ea433b86de90ab13d4271927c908313d4271921b0f361d9c36c456389d613d414484e30ac618dc38186ff10aa197c32d865316262104511485589d6158c31b828909ea1bfc38184e3165219543318b0f14422106196883f27ed158e27584f5051201dc05484e3093a12642b18b1f245a192c65a94d710aa2c3a2b1c28900ee13ac27a80a909c6127424c8563245a192c65a94d710822c4c42ac83f06e21d2489590452801158e27584f509c61bfc2b193f7107e45fa420c0a9102619d450e8a25107f1ea48fd428980ee02a427a84eb051220de742883728e23a3241bc4991cea1e14415c6390e222c7a144c305051101de18280a909ea138c78c807710560a262038288905713d427182c50dbe1e043c18e6506ba20ac418c723166a2ca44058ab290570b14271801f085202d4734829d1c65203600f802f0f524dac97e8421023a047c0ec8aa88f4f02a48f78edf0f271ea4391472781521c9c539478d852202a4587878d15661e4c594880b166a1ea49b591ef084229fa3c9cedf0eca29fc4e987af08411e3619986ed144207ec53f47879e9e0a6c7ac477b89ea138c24d86dd06ba1ea491247498e922cbc594881715651dae01384eb065e466a3aec75d15fe2c0c4098af88ebf278c4eb881313b91d763ae8b2f103e2cea3aec819102a2ca23accac1158a206456147558e42275a210c0a907b628c4549880f10422a7c2108a968ea71ef40548a2d081229fc393c80f10422a1c2108a808da71ea4316c723166a202c5944077860a02a400f93950c5a101c03b462d803e4e540138f4309ea138c78c87810f0638cc7158e651ce20acc1ae86d30daa033c87990a71c8d0d765278a43100e291a03bc0a900ee3dc41ae86d326d63d6405484f3005e1f143938a9b07863cfc3aa817286bb01dc7b880a909e600bc1ae8f590ea618b4549872707863cfc9f38755839e05d23a9c07701520d747ac8f7109e6007c01787a923de4bf4393915102ea3cfc0c183c31382068c0ec811c8e4f13ac8c3462d9ee213d42718f191e9e02a4279802f1eb20a6c3168a31149e0f0c407880d1e7e28d451d81db27cd18b627a84e31e323d3c0f58f710536009c00f8f431d5212647be8055015213cc275802f0daa18b476f87271f0e143c3a9853b1e460ba49078a53034a0f0c0ba8f3e8ea713ac05486d50c5a1c9c7c38765004e007c7a18ea909ea138c78c8f4f09323df424d802f05ba47cca5a88b50972) (q (ReplayFast.packedGroup 6 0x1ea436e8625244a398c73582931ccd0dd61ae8a13079e02a455983750c2e1c8a1bac35d079e284cad88a730daa2ab43b08ab3022a0a1435980a9093a12648a38461155e3a8c9fa85fd0dca185449489310c760db41ba853d0c2e2ada29ec5c50936207c55485d3154a14f4a368aa2879f0d741d380a90ac60f3c3a445a59682201459d456386ba1bbc054411586ba02a408a8a130ac6289440d8a208ac702a403b835d022a284c2b1878114161d94510880f062a289c73586628ac7284c511882114410f963d7959a87bb1c8c559420790162cd208ac35d074e02a408a83dd14aa0f941e7820687cb02a41f28a6f0f0613d427593e507063a8c532870310421a2453443e5901e29921eec11506ba0e9c03b80a909ea13ac1ee83e510621e049f287051cd6399c1708e8a87cb01dc01384eb0f060f949f280cd1cd6399c16f8e4287cb13d4275878307ca4f9438183850b690f962318ea287bb0d741d380770152009c27585a5079e065406683dd07ca2cec411880b160633dc5a243e5815215e440b880519ee2d021eec0a915762adc3ff8815157e33dc554411586ba0e9c03b80a9022a16941e782070cbe06521e7c4f509c61a3c36c4195879e06544af82e9215106567e982e11fb9045603b83a7022a13ac0ca89272016452a0cac115015201dc1d3835d07ba138c00f856301623d2c03b80a90dd60654233908507ca2094a6c43e589c6007c057819b039e17748104195956629cc52a8a8b07ca0c5c854908507860d3c82a819520411bae86586eb15660c5c52a46eb8dd60c4c53246eb8152208418a8a690c2f0eec5984563804e13ac0668563219642bc7f282df14aa0ca45324563804e13ac066802f09e605d427a861708ce158c85490550d120f0c3818a8f14a62a4c37583ce8c2f009c27580cd156629544fc831701763f722b1c467215241541e18a9710422a4a210ca471042290a1eec02709d60b44210840328c228d45238f4b1046202c51d8a4f26d6454451880cd07ba2fba08ac3a706ba0a1403b80a909c6007c08a82cd016104562b1862503e61acc27a84e309d61b7492e865f0c2e045434594b48e1342a47ee90d920aa0ba41e18a528c2f09bc30b84670d774b947b44685819e3bd230bd0cb1e0203547b84115956629cc52a8aad022a2aba2dac49d09d61264327868b277a45449f945638c4a0fa627a84e30db10d761d3807709ea13cc271849b0b6a0ecc1ae83e9091e0e341c1845708a2158a1f4c3a70b6a0d74a30807701520b2c30b83e91cc6421483f86850b4a426438a94ce87d3185c01783a70b6a0d74a30840d09e610940b982cb052201dc24c83e91cd6433c854905503d61a142d290d90d76197c7ee46bb8a1e1aa402d82e922b2294c0ad89b68d0b0ecc22986ba87d3185c2da835d28c20b3c16583b300ee0fa47338f5908ea1a1435dc23705f24b049a592628d0b197c0688fd28b4b13d427184eb0e061a1436c43e9874e16d41ae807707d202a22b1c7bb0b490fa627a84e3004e13ac23a83e90db21a3c342875d0e06075411b8dc487d311d427a84e324c6197c1f486d90d1e158a30bc35d28c20b3c03b84eb0f0a0e341c887831cda3d8417d8e330cbe0344723435d8b6a0ecc1d3807706ba123c21384f509c613ac36e86910a69100e27a84e30d1e1b721aec07701520e341c1845708aa11449f2835d24ba185c20186bd005e13cc0ba86270152007c01781dd03b6045c61989d713d2201c4ee461780ee0ecc1c484eb201609e22eec34f14f10d7627a84e30dba1894347835d09c6007c22145b58bba289c2da80a91442201c35e8a228bbb17742da8077003e1e0c22b848f27ca109c7358e672afe398c1498a088bbb16d4054837b076e288c5108807103e289c2ee8a188b6b02a451284f509c6288436c88131032288caf78a18874f02a41d385b50e1211941db83b30d76185c512470981521d243a986ef9442284c40d8a248b6b0e9c2da828500ee43547418e85015213d400f84eb005e4f9487384670d761c5488e86ff0f5247bc97e8709142629cc55183b90dde2662384c01f005e0ecc1da8a0d142a263c377c11d24451aee51083b31565196e40a8aa88af3205c40e8afe874f16d41d380a9050a01dc86a8e831d0a4f9487384672436196c5598ab70e2a1c8c40f911d0f522aa42bc87f725fa174c551910b0aea2a9232dc28521ce01dc86a80a909ea13cc275802f28be123c381845508a244740ba871523e22a4a1d3c5b5050a01dc86a80a909ea138c42086df0db21d743a4865b07121e1c1d3465b850a01dc86a8e831d0a009c275848f03aa530c063865a8cbf009cae8465bac023e0a1d3ca1f004e13ac229845708aa282c5138709019a1bbc1d346179026288a2dac49d093248b4325824314160a1403b802709d63d548cd8ff48ab30df48d64331893a1264557922d14250c3e2e98568850b194427a84e324fa01dc054830f0e3a39ac3288727050a127424c83310e921c8c9f2883f0ab248b465a861715591566590866716110cc6328807701520c3c38e871121b215e43938285093a1264198837d0766192c2ac8b208af313d424e84eb09320d0a198c0771cd602a4279801f005e123c29f93e50b6a3da43ae9521081a109439081dd02e6045c20a430f81521944393828500ee127400f802709322c7c916864b1442) (ReplayFast.packedGroup 6 0x49e183862703aa076c01784f302de100c22b84e3003e02bc0ee8127091e0eac08b810e824f189c0ed802f09e607540b7830708064534271801f015e049c0ee80770816045400f802708220ccc044841f050a27b44c680711d5205fc780428582b6294c4cb82851421107e79f8fbd019e3b42208ca3113e228ac0ad80bb1f79102e31381db005e13cc0ea816f060e100c8a684e3003e02bc0ee8077004e1d6c1978089022a28c44c889f11412056c0388ed088070c1c03b87db0c4e076c01784f303aa05bc271801f015e077418380770152308c59789e3168a30cc4038119107a2cea183c077015213cc017848108160c1c20f8425081a109c0b984030a8210440ee8411021e278c3af89bd1316474441e871b139603dc81a4411821e278c40c89d0860f138c2759179060e007c24d802f0822047ca368402882352bc240807709e600bc228841102e6110c08789b288a30c1ca57840b090201dc054843b0886292c40c88011476293c2fb88cc860f52bc240807708460c1c221d43321ae42ec14b8f84860f02a40908306881701dc279802f08a252bc521856308a6102c0b981f706b6110a2b1c4e309d645e2229d3c5003e00bc08b845288ab05cc0874453a95e13cc27184eb005e110c928816e88a313cc017841f084a1034213817308061504221c10f13ad100e054801f005e045c08f81dd140e1d720fbd5d703ed0dd6229958486db07f484b431989c6007c05743079496291c4098a42850b02ec0388eb884b7175c46641f79f0a536c84b4115a9d636fc1528665215d043e20a930a80ef01dc0878319022a0924271801f004e15fc8b181dd0b6101de087831904b604541248285003e009c03b8ff501a2034c7c18f0d26ce075c0444077804e5744142810f1d063a1418c825b022a092403b845303ee0bec1be855929623e0c18380d51e190c1e00f84eb1fb6074496e41f780ee0bf2093c02709d634e2092c7bb2449043e18c84f509c607dc36c8623021e13d427181f70db2188c312831904b604541b680a90eba04941b181dd060d049627a84e30dbe109420f80a90eba007c24d802f03ba075408b855b064e2ca45978a7f134a275c4ff8adb0b1a0494093436d86320ed41d5847f060f02a43ae84f309c6007c01781db03aa05bc08b80af18661d520fbc115049201dc05484e3003e0dd41b6845103ee0e041bc93e508861dea0fbc3190dda096c08a8077064e290c53f830703ee29947318e65080511461ba811504920db412d832706320edc3c086ed04b6045403b8a4314fe0c1c0fb8a651cc6100e9f2945e86eb0c6435e80770632109c2ac811504921b5414286b30152127427584990d2e0dd432793bd08a6517ca908397076a11542018b1b161e201c5894403893607ec3b08619125e24ac42b896506aa03cc20184510a7b1dbc2ad445594fe2a044038a8688a32b7456d880715c5100e07b85530f22269a1bac11504921b5418c842704b601dc24e801f005e126422b87a9228e54842478375076a4bf408e845106222c3c53f89a508062b6a228c01f005e047452e8a5113262964201c1fb09210fa614a907e86db00c400f8a0e8633096c18c93ed0229096e27a84e307d2100c36c425984b60db412c440387d201dc7368e6b0632045412480a90062007c9f28403155a2acc2289085045247bc3d4812107b911460f981fb0f4e29ca201c0771cd639b49f290cb07d202a4201848f08ae114422a44038062007c1db83ab2992100a22ad0cb09ea13cc01384eb005e123ca2f84550e0a03340ba870887d301dc7368e6b050a43540548625210a0fa49f286d5219642a414d877b0d1a14f451b43e98a7a0fa2237cabb0152126c24c87491566479440c8801155e2aa455f84a1061e2a921f4c0a906320a1403b90d506ba11bc1f4875888df01dc14290d501521a343ae83e9822a092403b84e3003e009c27581d503ba076c0638089015e1aea1aecaa10d1a1d2218cc28500ee02a4232831906ba43541f4853d08de1d2440d868d158914f627595cc88df1d243468ac287d30c641f443e58ea22b121e7c45d24050e9e2bc8b3b10462c0a1aec32302290c66142807701520c647428e8321aa4f9423390e68633045403b80a907ca0d741a2877106320e9c4e987a908ca18b21d3ce6d08ce39c218cc34508ca0924275842d27ca1e141c683910f0639b47b0831905f649ea1aec115049201dc1ba83cf074e092400f802706ba02221d3c3a727ca39b4715824d1cc90d763e983d909c6126c0a7855508de4f941ae8383070a39ac73b8553061a132c8b082fb14b111be1918e6c879f045403b83cf022a09241ba83e500ee02a42338403a10a126c86885f3080651b400f849b005e126408e811f2922076457f846f0aea2b9a201d0d10aae100c81043e5822a092403b80a9003e126c01787810eca2cc4090897906f20dd49f28555023a0f9423390d120424214201c553069e29d21f2c765093615543c090e306ba432c2a9832515b50f3e19190ca874f39ac714824d1cc50dd6018801f0c4a08a21aed0271c9e4f9208ac3cf022a1d943c08375003e126c0178b31024225e41bc83bb131e4f9450683e50aaa284450a811d07b603dc813411586ea0d74054862d079e04542718461208a4fd21bac3cf06ba0e9c03b80a909ea138c24d8a1306ea100c51a83dd0f06))) (q (ReplayFast.packedGroup 6 0x2d400f802f022e01dc054881b01f240d453f80f5134903e601383f9050a4a2a07bc02702ee02d400f802f022e049c4d58a8501ea0fc48138437119a297c11440b58242023e09380a90e92050401380b501ee2a5c0fe802f02ee13cc0b980a9011e4544501815b1cba19dc3b881f881ef05040fe80f7040e03e41a287710ced050609380a90e92049c55b81fd03f601dc054822b0cee1db43b88aad028219bc32a8330840f07f401381770152007c01783070282047c3c5876f1cee19da0fec02f004e05dc27980b502e6049c05481fd156e2afc3ff8abb040e089c15d810e844f02a409381fd040e2adc55f87ff15760c1c18742078632009a0fec0a9024e1c8c10380a9024e1c8c59441f9893651b40fc40b5804e05dc09380770152007c01780b50e46089c18f87af03fa3d5c08f80f91651089e054812707ba02d609380a9093a126c8ea88cd044e02d41d38ab70cb62aea05ac02702ee01dc271801f005e07f43b7811f0fb6106c05a8a5f021d089e013817704b60f3a0fdc0a903f6089a12dc4f3005e05cc12d816e863f169440b880b168907ee32881fb02820c1c18f431982ee0c6218fc02702ee01dc271801f061e0e9405a430f805e009c0bb84f300ee07f422a430780ee009c0bb81270152138c00f87db085a0d6c18380b503ee202c51a4307868a1dc433b84e3003e10b41ad80b503ee293a0a0c1410577009c0bb801f005e047c3b7849b0aa90506013812700ee126c07c8a73073a1d5c3ed83d902822594462914f0a7a2a8a0a0c39d1d76155c55181410aea2664a8b8aa484573a1c559871b080d03e6054849b101614f401380770fb608ac07c8285804e05dc279802f045205cc52f88cc8457009c0bb84e3003e068403b90350fb6009c0bb84f309c6007c01781730796106c80e80b51e5e297c15293f5149d08a60bb84e3003e068207ccae301f22a1a0fec7710f5e105c3eb41fb893651b403b87db0152009c0938ab7011e05dc27984e3003e00bc5948723281a45443b8816f023e07e4087841b016907e60bb801f005e047c0bb84f309c6007c0178173034302bc087408f95fe20944118b2880630d3c8714027850a049c03b80a90062007c013808f15761f6c21784310342088c115876d16561f543c98ab28343049c0478abb00ee1f6c218836d1469023e093807701520684047862f155a1f0488d8ab30ca619ac198408f815201dc0d08355060e308c09382bb011e2ab40fe8a1303f607e411441fd8d121a4c5598aaf1542206440084a115522afc0fe8aa4845328d42158a72834302a43de81270e9202a403b830718461ef40938ab3103220045548abf03fa2a940908127156601dc018801f03421bcc15e8365045506860548031003e06841ae8aa10d2608a20d0c031003e11bc25082290d122aba013c28500ee02a427184eb004e206c61181a108560aec18782bd23a20c8c51089a90a690c3e054807706aa0c1c40e881b0f7a127424c808f0cda2be45878a7f03fa2bb40fd8a2113520c7c561922d061d0d563e09096863f26a43448ac3061f128458f430789321f0488141fd8936126418741a18152206c03b83070576023c5218b0f03421afc0fe8a7e860f02a43de8127060e1d24018801f08150c1e05480771846206c018801f05762cac11591e304d6290c0cf8442857702a43de8227824e1d22013c285024e01dc0548031003e009c11387db085e10c415d822b0eda1b4c3ea42bb80ee1f6c21880a9057607dc21042bb80ee1f6c21894ae844f009c07bc1270e9202a2013c285060e089c01380f708563b7a07bc027150a0e641aa83bb14ce01dc0478b17003e00bc3b48ae1078e26ac18f82bb01ee40d430890330d2640bc2c58ac4878f1da457083bb0936126492b949113521a245788ac5164615cc25090fc86ab2a1403b808f162e1d84054849b093228940fd9097078e0ef45038ae124ae52448488af10ae6154c56283550d0e230c5978b23126208c63868230878f126c18f87690aa90c7e4d5801f005e2b8415d8490811f1274201402780ee02a424e801f0936009c18f821f16561d9c5428a250c561a343368b2f23aa0c9454d83db14020f940478f01057a3bd218fc031003e00bc0908a8504520eec18f8b032bca26a45708ac503b226ac08e80f70b1640ba18fc0a9104a2cba113c30700ee00c400f8a4b078e104458b822b044e478c1358b2f063e1ae486b44118062007c595840b8242088a201c7670c65068676f87dd034207da1e3c307149601dc1b64307850a01dc05487db060e203c21784310062007c3b283c70456290c1b6c4e3003e02c40fb41fda12e07f45214307850a01dc3ed842f086200c400f8765078e08ac3ea87a9149e2a1c1838b1b0d720db21e3c49d0c5618cc347915a860f1d9403b87d50f522cd2142c12700ee02a44e2828513ba0c1c40e881113c627a4199c7650f521f52183c28513ba0c1c09089bc860f274414289dd024e271403b80a909ea138c00f849b09d600bc1a683990666262c08b830713c61f6c3b283d90ab61f54a0689cb24b61ebc4f4876301ee48e421989c1101e40d480788c3052214042d088d30b7e0f1c48c86a712850c1e09389c5060e02a2199c28513ba049c4e280a91c72278c183c81b13ad0a1609389c5015220844eb4127824e189c0ed830700ee02a43ed8c2313c5) (q (ReplayFast.packedGroup 6 0x2db4ad18cee86232064188481f819e3c3227dd00d09f63d1a402ce091c0e20146c4481793b2271c2c68988901b041c00d92cc8fe32f5c5ea880917a10d861b090ec8c7730bc31d81891e6d1fa62a3803288332d2c5fc8bfe864b300c60087ff17fd0c5620c90071a820fb46a84311903e20946ce430d86222ff45e2830d17c10c46192831506222ee2192cbb7064a2f6a3eed36b132a47123ebd5070fae382c4108d8c8faf206c40c88131b151eae40088191b1d10666068bf107ce2f9a1f0c41917c62fb41f08be48f1b3424683881719ad118e23183b8898738342618e0b100a362a190c0e70f190c2e3d58321063a0c2c69347ab8f56331c1898cd88f570ca418b8cc48ccf2a443338a9487e70fcc6af8d6c87e71eac1f983e71ac51eae6a183e11a911e9ea6b82f90e091e4e6a28d6107b635ba3c8cc3b0316060482e445f88c6117c3824457a1da062c22b478da2da05ba3c3cfe113a91ae63f385f9108919aeaf691bd1c0a202c6c4445783063d1a1f1c6b907c619d4a8943e3986219ac61543618316062479c422988ae33541148d4d07c63592094c361290e2dd409488131b3d0cde178833688af11946a38cd4866f4ef422b83368ef70a9c14990ae8eef1ee41e8476ba6d626541e8416782ce32023b4d0e7031240ca3b1c46327e9059e6568805195d03060b3800901811d860d292648ebf0624ac9475d807e154c0ad400f869e0614007475787861d5a23cc2f10fd211e48c8475b809a0d6c0ce81491ba91d66178847706751d5e14a818329a254a446b4755831606047dd4551a25619bc3fb83ee8a9f3bf40f343cf8aa2153c480415b869e0f7c0ad83cf10d116ee9e985ba8ea7060c3bf47518a0616840c094628b1302742c445b1901630d2089c2930225003e00781008297011c0a78a7b031e3fb40d8814a8b1301040f583c30536162407085b08e93061c5bb424784ea45dc049895b0d3605340aa915d2afa091a09cc1390add1c9e0d783e48e4706f43f84721a26a3c9238ec19f26b91c262f9923a8e03069437cc50d0ac217b455346ef8a1a571a376d12b23ae16bc39a86308dd703a407385ae8da71ea441687d88d7f1c0c48482f887d70fac3ec46bba6b208b235ccbc51782199c5e3468f8ede11bc3ec4689804605b233bc4b51efd19be1c491e1121119b60c58ec28ccb0b2c8bf466383023b42330c1e5045e07a232fc1e503d208bc19d433584d20cd2016c2bd005919761ad819d1bb9196e11f864e8cab261c8324653a68a115231dc1872425182e0c58187030243943059026879b1684a4a417183260f340b8462d80365232313c3c3145d1866240807c8c2f503c9e44615a02a411c4c390928bfb03840bd81008bc73c8446745dd834a3de22edc2c5288d10461798411126516dea3381a50bc516d60c595928b6706247b844538c72114a2d8c84f09ba532a2d2cedd0c223c3a2c4c17b01c2026c0f583c310962264959457983224cf22b1c2ab054e43a2164c2c92771156e31b89748a8303acaa5425b8306096a29ec85d110a03fa27ec953219113d62b08ae489e704cc0ba44eb9f9204c484244e38a4e51cc76c4409854e0d3c3e2840889b7026c9e044d7857a5602229c05b08a512ce16287cd27ed082e23785ae803f007c10544a1803e53d203dc01f00f504d600f81348483007c1204139803e04e211ac01f0469127600f918a8937007c46a4499803e1be2248c01f140911be00f87aa88ab007c27e4033803e00ca123c8cf048d114e17486a90465114614d92d08897531cae4442b85d2529a100c01309b622ac100442187e616fa1eac7b907a9107e79392e6822701041a78112882f221c07f44138f8a2e9212dc6a90b420f0c0b2825a88231e14380440b85365202201c457105e4fd21fbc7c1104d0fc60c584d687d71cd42d743e5831e1e721eec42d0dc50f3e44392b4848b1ddc8fa4103a1a2154c81040ff8206000c07f423f803e08fc1228032878f007c23082408773007c9438cdb0fed0e9e33891e10cc10e96249859f25410e7625d8d02871b141443e415d87320572157c38d210a0abc845438d856a4cc21b6c381071a123a1b2cedf033a1f721aec37d075a03e212cc0710896232412c415d87e605721aac06f09990cce2c4919a803f007c2fd862686631f247b8415b8082056a0a0c18302810c7e8c4931a86330fc4209430f826228e2095c3b902550c1e280936485db126c86642bb8a023562142c2c513d5096e249865c8457140493f422987ee0faa094c80f188902d601e80b4820b04a408242278a8a176a103c5230965037e14f80de83fb54549bb41fb8a4655aa0fcc1512975068644a940a82e7027497f415b856640420a0c8b11f99049e01e952681f31a6c94740f78a060bb205ac2b92a8502a63c093fa811f140496240778926506a017d42b239d009e23189ac803f02a407b801f0cda007c07b812701522afca358aba803f023c3b2802f004e05dc03b84f509c6007c27587db0faa496c0d0402f816a023c0138177003e00bc07c40f7816a03da07cc11f140e045a07bc12701f203dc55d808f004e05dc03b80a9093a126c611843723aa1da42db8aa281f3023c03b833281ef023c01380a901ee281c07c881b0b6e2b6a07cc02702ee007c05a802f011e03dc503811f15c216cc581825b045103de07b802702ee) (ReplayFast.packedGroup 6 0x3da251cc13f140d28de7bf84c11d5128d62338f7094631c4495244b18a12027c28c804300c6131cab484b093c7255c9ae9187058e076c19f89e3067528be2848ad28def12ec02d92b111ea248447b89510c72145c38887e30dee173a4d2cf851efe26947914a2da25652d41a482c716321db4a5895350fb128ae2668538944f53348654a2581a2434a122cbd9048a2f72511c1f10065197e24693c92a2a197a510c4832039287ead48450943b432c3e290da94331a9c85e4a158aae37624bfc1a9260d22a65d0833c90f308ac87642b586620ad47b846c38aa6329215ac2b50d8520ee0c4909520ca01043e7c34f0b42038446f46598e5e1cec31990f289070c1403f80450905185e882805b1ff1129e7e4947b1fc90c061808302879f0f3c4bf4483890201f40ce814f037a129c840400f8aa6003a0c2c48109061ae40c285e38f9e46720c2c1850902120c2fc9468894f008c2f143df90760cfa0c2c48d0fce17e430b415b85ba069443c400f87be21a4443886511de21b44548185069e0acc01f815b001e040432c84a6881743b47b28f3908a227bc20549dd93ba41ba1b3c37d06cd284625585de8a4718fc29192ef1bea15aa293c527142107e6063801703f11b9e48186e687970f2c1f244e9833a05441ab934109d2046a373c59f0dce2382509c3030716055c1804a118fce1bfa507c68b067d28361779414851f0f0c151828e941706f41eb43c78f060f1a44cc48d0ec11b063608ef28b1703840d481612bba514207dc0e100820d3c0bd877f1132221c080858b01f50da61b487750d2d282601d80392029281e1298a028fff1ffc40088071a311b068b386c0940b3e6c79a8f531f2604fc1254a0381c205ec1a78ce28333070c8d38199019611641e849ffa75233a4432883f800a54621cfca5f107d086610c839e93f34f6429280692416028417d837d048612dc4bd824093e306bc99392cf0e4d27a60c085a1012e27a2378c93b1d6516de24985a1012e1a8426f889b00ee2524478863919c24d1c37880090abe1f842db49ed8902263a4f5c2a51ef24ed443293ce83fb1ef40fe49e98d520a841e18f27226d1ee687284511ddd1ede35082e9053e07ac674800d22b11bde05d86f68bab1edc3dc43d187a21edc2ea49e3a376485a465c8cb09b623c220bc34f082d20fe0dd93ab004637e429485a9234e57049b58743107d105e20b88b493bb430420f90f08b13124c2c4401d803a57aa3e3c2bd28751efe7de817d1f591cb683d87c70f7e1cb24ebcff726be3f224e9cee9083f0a8c20f43cb879646823dcc7b908a9274615284d093974ea4432951a938b154c4ca47098f8a1c224e0c0e11e4a4e343bf408f8f9221b443585e7122e52e404749bd808e4dcc04442ad855a0a5c85740c18b4606a406049b78f92384404749b383060f824d6d37f096d26ae9a8814502311df665b897b0ef9234e3f188d2934f1f3436f49a585c626424cfd19f024246a48cc948a933b1e2c3088e149333184497a49978fb6381a4cac1870f823a94093886b09ba55924c9c71b1b311fa623f8475072912c625894e50fd1238e3e484930b42136c42688f11222238a4c8c4bb1d31263e0d9819303c9259e0a78966931b16845d6498b81c23dd24c4c03f055202aa4bac4a30dd217224b7c1a525791ade0c58c2c8873062c35b4367886e10e4165836692db23e443cc87928ed25ae15b84d092cf06740f449658e163f0a4b1d20b1ce9257e15582b11e9d255628688ff18dd156e2ad85c892a74e64488494ba74a3d624a3c72f1e91250e291876a9267093c3088b8c8a83343c2a04931a70e4882497cc7718f60f6c642492da70a4b6a35dc6bb25b523ce4bd88f3023d24ae35093889253154c6ed49018b3e14042f6890082cb059447c49018f9216e247dd2db26f602fa479d1c9022d056e0c2815a91cf139c35f48e5a226184484948e3879a160c2e048df820223769bd85c09157140c45548d9863a0fd486547ff9a2a1ffc68947298e52386c6c648d5a49e1fcc3d98454851707ac14e90c30515234e17086f49193027438a85130d520b8446448cf92262602464d4ad2191231643292909187361485446f58d521bd46c144fd8d520ba427e8450917b06a479f48af8d520ba499a86f592a61bd2456c1891e5d22ae01f82b32b2d20ae28b81eb0d520ba414d8ce88427084c415480b9a26202c66c466babda19ac45588231022388a455c66b2bda366c4048d96914735cc6e4880b1b9916c661885b117f922866e48dcd0ffe372a448c0a3034517563bb91c501461152270c4e10ba9223e0ce814f28751f76a0187dc911313b44b3466d830e19b242bc71325390e9e32883a687e314041f8441f8a02107a417c50125cd0d761d8835c85330a64447481b852622223d5d199105d1ca640d87aa8ccb189433245b58a0616d21e6c5010799187625e87288c130e1442b43998c3a3482015c02b0c11085e1cc8216911f1c3c4a548898e2639ca394c0390e5120864109558857f026415f4857871e40aa42ac7891925213e28b920e906b076404841c9826a0722083c62d020e20d2333c3c30ccd212e605880b181d210639987410fb120fe0dd91528ef318b43bc951f270113e627c854a907b18b46ee48378a921d32418c38f0ad632da3d3c3750f4d20be8f191a9044920b628a8a3e9057)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x425484d909314ba2b4c37b908e8407141c2fd9535230e12e42778519050a140c8499015211e1adc39040b58aae18bc43180b50406165c39285570e221e2c2c594f9206a379c067951106d5162e3e0899d0c2207d470b40b58a06145c04c909b2126425c80a85f30f8202d42cf86a1030e154c9ee908b0b1627240c9904690c717eca9a88630407080c2cbd033223625ac88942038406131c2cb42038a06080c0c3855312fa4454629910290c7424c84a9097202a17b438589288cfb534c2ab8ae90bee19f443187250be6218488d94f90e22376a430c70d10c11c96392912290c7426c84b90150aa629da430c6a10f820adc7e189fd024e409c4f6810e8e4b447c5b790388cfb146c2fb8ae9091a5454a9e904509ca3cac27e8a5d0b2f033c7628f0d16de3c3a27ec05f115111ce4228473108d0dae2a98a6d06d6134415b8ef086d7140c78d8f1d056e1c344ca42b5830e1c8206dc305080e3d3c06d82b515d2141c33e836b0a322b348c385fb1f023aa43728f891f061c443c587e304a613f439f8e23235232fa27ec2c51ee213f47ac436b9e9e0ad433e87250b2e167c1b548498d323e22392c50715d217ec8c384ef050a3e047548f7d1ee23d6450f8c6e8cfb2ba4ac6814f2b4e26147c18f810b3e17b433e8f890fc63df433fc5171496158442d467d8bda167c2fd92d9034a340c7be455d8f1619f215acf4f056a157433f87251f0a19fc28b85010d42212425c95351f0631442f58f811f121c343f187c10ae6576c36345738b3e24ec4a08903122e17242b9830690933e0c26295350ec31b947c088491f111c96328862f1f0a28dc328947d0e163aa4129824b1f023e242f685fb1bfd19fe4c385f718a23e0c3178f85146e1404a3e870b1d52014c01d8253161a37fc392885d126e19fc03c424b8e161e2c125455d8aba3aa47be8f85013214043508a748abb28ec4c385f70a3615747c190451efa3db427284ff09261d844788619287e0b742af85e1036e06f413195408ec33e14392c5170d42136c79f461990e623c470c455d8ca20afe2669434856b3d3cac695a7130a0afc7c18f811efa17b42cf8d03056a102e0d28618857f569c0a7958d1e9e17dcaca8f7d1f060ad652588f11f0a24f4308870b0569092e2ae82e481b73d3c15f840b096a155c12580db159a3e0a06dc5970b3e036c1b5cf891d521a647be40db8bda141c35983050ffa17ec24691871af6376c2778725050a25648f6888106d6036c797813f069e2e4ca808d548b2f2ba47c0424b896a3d3c51b824b0a32461c2f585fb1d52014c01d82530b2a04fc797459580f22184487859b0f163e22125cae90ca222342cf85ed049616542a98f311e721a6474f45958ca2293c93b85951d563cc47c8803b04a604fc3c580790b36243c43045959496158447a88f9121e218c2ca878b1d6a3ce4129861c849717b42cf8651149e141c2fd848d230e13bc14285970aa63cc474f8d030ec2092a2cbc5ed0b3e194452792770b2e3aac7988f730076094c09f8189069e14f629e80788b2f292c2b08d0311ea0694487859703cd22367578a051f15102e15f850715d23d3c37284b50aae223444c8f832016132c05c959904ea13bc0498539283a077430686d525a6102c04a83a8913354ec7c1488d95a61b9432889851f0217b44468f890e221f8c6ed8ad71b5237ac29688d4911b17ec2f6859f0ca226147978f7d111a226468142bf91fe29847c182bf098a3144a3f9535286a13fc7c285eb0aae12d404c86a11f023e2438687c115b24f0a15fcf850aae12d47a780990a021a8415f8ea914f229cc38685f30f822b649e18f8094f317dc7c48a778e1a17cc6ed42bf8d4249dc04c8ea9057e3df42808a7585ea3e0215fc48d0bf6146c82284e50bca3df415f8f2e8bcb06cc4c792f90bca04ce099936c857f38b471886a10a02145c04c810f1e7e3e8c47182be94e73e4417a8f9c8e5b124c39644f3a5f213cc2f24a619f06132c13a949d0a72553c0498b83106a07740e992d302de017c5698f7d1f023cbc8998f3e91ff3d3c25a85571f0a194431786110e163782446ca4b10e3158462e472d8f824f0a364c04514c1170e28188708b0717042c185be8b7b145c04c849311fe292a267c6a10076145c04c86110e16094c36482012759125e8c78448892b0b649e444498b86133c2de42bf8d4214042a9851725b616844418887111a0afc7bd8f79122a125c24a84490e5a1702537c67b1d4929b614e91d3266919ee388878b0cf5296686a8a5921ad29a6388899c94cb478c4d8811a93471c343f189a294bf033c7624a5d819e3b7252cc2b70c220e3449d90cf11de292a101c203056e40d2101d02d206a1414308805b0405295615c951893833b1c069902281f741544e09085204203ec869429989760a6240dc50f1035294e85d899121652806135804715ea3c142658f43155614e403085f501f2561c3ca8a00845304a411490ec930b26147be49a3934623545d84a51946e3e0a279c7b509e5293e5278eab09823e32527c4bd09763ac23f2c7e52281292e25d94f68857145c385829f0855291e9b384cb04ea20d429c4a438a3213148b54a3f9efe28ee75484bd1ef925b67838f091e163b4479281a912d9270686890d320424154a4289c1219d1dfe0698f6882f703840bd912d26b21dfa51acf89146a) (ReplayFast.packedGroup 6 0x6cc97c856703c2064c25a8f831f0a3d647548f2f1ee21c2c1748039027e0862016c51701322ba42fb86e51c663e147ac8f3f0d42168420f8f710902135c0ce9595005a07949a0825d1271135e15e84b50a9655d426b865f84ba197a2a5c5011f063e243d585f30f821e2c57e93dc857f0afc7b4851704d617dc28d8ae9208a54bc099854b1f0a124c28b86f59eb23dc44178f3e826713940d992f90266384a34dc69d001e1b9434d8a011ed1152e2a58f8e8d372ba44c28f831efa3d649038f848cff1c2c2db467d88de1f5232fd59d142516e646a8e1e88a712ec22945978a060aca2b9c5030d421c2c15c92848abb17ec32f42038aa604fc101454b9ee63d6c20f8f4089e706cc2d484f287ef06a435d41718b5a05c210cc2bb03120a8c49d893f1162221c97042038a021f240c485c1122224544268887002203f2007c00f04320fdc06882031e9e4d34a9d82e30a2e3e047c487150fc61bd47ac43f7801e08647b4868504063da4842953b21b617cc28190d30b3e1f8c1fb90cf2b4e2b34810896b21ad0fde86985170ac21724461891e8407080c2cb820301a20b8c7a78f831f021c4c2cf85ed07ee27eca6f84c70abe18dca9a894d0fc63e221fbcf830e260b8c3728f7d0aba18e42fd8e032a1e34da101c54b1ed2435484290d307ee080c86795a7204229b485442038bda145c2b0820314950fde869908514b2435cad382b709a2408210cc3f7043252742cb421987ee003ca4e854a836f155c69680bb18b206dc0de81b32526086404881cb18250fde1fb85730b2f0344974457381a215ccad38ae90b2d15764c28f831efa3e241278a4b0c7215722cbcf7d134a3e0a2b9cae90aae12d41718f4f0c5e3e0c4d28f851efa51f42638d2f00be20e21fbc00f07ee152e3428f6887ef3da457490850d3a2962101c59f11e223d443389210b86172486587e10fc6436c2fd87d12a55080618385c90aea209a092c2ab1c7d036e389824f0a2e026428082ab0c222e7c0038200816b168496d937b0b71003e182840701b6003c05a8124825f017c5694125860a101c37282030172185406785ed0b3e2b3428185171e0e15840928f130fc6172448f8d851dd104965668f0700b6145c04c953509720e943548ee881732b34ac6900b099602e4a9d959904ea024c5c1855709da13bc29c88350d3607740e9941d025e4b4c0b786d50a9602548ba812484070fdc2cb8a5d0c2a033c2f685030a2e1b9478782b70c1e3c1ca3f8c51098a13942fd82031e264b5c3f1870d05ce33dc2b98dcc8c1f1a842cf85170132016c5d683a5127612e417395351e25165e1fb8a5d0c2a033c787896b1d890fde281958d099602e4a9d827501262e0ca6985392a9e0a4441a81d30bd605bc20a80ab10da21ac2f3891707ee167c26885bf206a1f0481c43f78c1e44520add01509a2424a05ac00f0bee5274628815b130e29741cd949d15d202d40678203807e3c3c78986630d420adc72c415b8bee527462894d314ba0e6ca4e85f715d202d40678f0f10c23c4a05ad435097217dc8228f6d09ca13fc628949d0a362ba404c848d1e5654f4131833d05ba179406786191da23c3c2d08076801f003c10180b507ee165c889881f0bda167c28b95a70cfa440488f85610fc622ac2e490e7124a12042ed815b00f9165e1fb85970cfe0dac06785171e261c443f188af1dd119fe28b95a70cfa19fc88387110fc622bc859467f8bda167c25d8d110cfe340c3f186c5834a4af4835467dab4e053c2f6859f0a06145c2fd848d2a6a4b644b381e9097206940c78d0320be43844f490b28b2f165c30ac0cf1e15165e1fb95a721fe292c47888b3266a42da1fbd09521260b9452e436b8bf654d4a5e918685cb17b42cf95a7211e12ec6888d0312de411a05ac0b50a060b9488d9113056e165c2cf86a10a2e026402d8bad074a24ec25c82e72a6a447a172c50306d617b4172861507ee19ee0678f0e87ef17b428182b70c221c2c43e80cf12823c4c48e878b0fc60fda30ac62f0bf6033c78785a50e1637fa172c5ed0b3e00fc28195a70c2a19ec88191070c221c2c3c587e30f820b947b788268cf723aca77867e8c2b569c0a785ed0b3e17eca9a92d92b2a12e40d28d030cf50dae88a86a1056e184438586c5019e24ec78588ef2b4e292c87f40b58a06425484990970b3e02d2101c00f0b8a2ba43178203007e140c574898701320dac88d9065056e16840c080ab10ca2eb42cbd1012b4e207a1b5c5f715d217142cb9045286a3db425c836b090656548cf80cf1e1e29a4789436b807e182c1b595a70c2a19ee881896521c1185601f8503149618e447888f710ce21442e180ab0cf643b22cbc5030a3617dc57489870a2e1234a8a953d208a139479584fd06d606740f281a5019e3ba47878ed10b421eda1b5c03f019e3c3c4b28f008407140c0799095212e18542d080b591d6423cad38a5c801f19f405a8203001e0dac8198a6d21710dae28b836b207240c438887e3115e40721b5c507019e29b41b590b315a63ba21b5c553030e140c52586390976314c47888f72232219c4288a6e801f141c2fd9535230e12e42778519050a003a159c187017d003e28186b7001e40cc88987212201003e28b800f205a409c52595790b85003e2818553001e134462982b321c1003e28190ff001e4392101c5070406)) (q (ReplayFast.packedGroup 6 0x14647998133098241941fb9032843b133465c9101211e54d410e43f58aae424c872903111ca154c09f834f172a54046ab426b8a021a847858f011d8a3b743e48856814f0034053867b1f09029e13580a70d0909ae05380b7001a4d32053c0a7016e003c006826b2a5e0fd4067860e8cbf4394aa491188c1f14140168f0b1e021cb415c85fb0c1e314478343f5816e003c053826b2a5e1a84006802d01323e047548f710a020bd43e48f7d098a54d43b08f890fb61c3403a8cbc814f0034053833184961dfc75440a7816e003c006802d0dca0cc41fa865f0c2a033c053401d8f5e1f543b7876d0039029e2f685011e1a3c4c38587c10fc61e2c4138981122624f48e680a705cd197e15e8305080e17ecaba855d2a5e067432f43f58662003401686150bda0fd4067872d9e263c042da848b26450fd604c80cf1e1a3c0438587c907e90cc628086a1016e003c016851701321b947c08f830b3e17b43858331057a1cb47c487ab0f821f8c3c58827130223f459c9211167d1cb62f68305080e17ec2ae8af702ee067425a938e86631c2c0168f810bda167c28086a10a2e02641988f7107ea3e243ed87e30f16209c4c08b2d11f90fd62cf85010d4217ec2468d8915ee238449d89110d8e0fd42df4685801a092e0688684801b00b40068509287255a4125885113421cb2428c24b001a1424ab49439005a1b94258872da22a40d483391332205092e006936702ee010c29f85092ad250e4016851701321a84430953b1342291c428859f0bda1cb443990e1205a154c12548738b3e140435085170132124c4d78521122221e2428c09921fe418c42890e490c30034021853f0a1255a4a1c802d0dca12c428086a129aa0a449b381770a2e0264430859f0bda22bc3e485bf123224442f389af0d8e1c2c4ee4861a1fe418c872825b216d003600688611ea23e12431c4cb1555218605b800f008e1b94430826f2a76132c2648a1b22e22202396c5010d42433c081872d21b5218605b800f008e00b437288610fcb131c03189fb29be53ec3f2808a90c3140400680b7005a2184512859f10e521867be8f83134a3da2006c0b7001e00b43728af50ae600347c291152206446c281859f29c616f22b9c26915ea011ca9d84cb1111003644685010d4202dc007826915ea00b428b80990ae60cd415e82dd111e218c2ab8553030e226400680bf10c224440c989c911c1226687f8991222515ce44685010d4202dc0078af5005a145c04c88990b3e17b445783f111522464488814b0bce26bc2b989dc915f438447590e6915317b42cf850105720fc42688911135e40b244cd0e521fe444c25d94f7248215ca446c5010d4202dc007826915ea011c01680990dca3e047be96050b3e23ac1d28f83097254ec444cf431e0a220692c80612b0e03e2439c0d121aa23ac8674863a05a26448194861a0be264483248578bda167c2a9818900820d3c9e1801111bd00360d4914326760034975425d8aa64b6c9bd8448847b08f4181424b8a0257dc3e491c2805b312401640eba87217dc0d985a9032203ac0f041338a0204cc10e90e720661f242a9883a843b1844129824b21da41ac51c903882671404845909b208e40543e485f30aa602d201dc6110076094c10e402d816e00b40688132836f1a8455e413395d206dc05b800f005a097434280b7005a17dc28d800f036e1714135952f208a31443058133019e145c04c8f0f1e0e3c0476886a110a3016c42841b7816e31240db4779a78e1de2428c50111c5213628089b6873f4f841cf408f8a02023a41ac49312a920be3ad930e8fa300e49e546c38a021b0a3dbc50313d11d76023899e8183145406047258a1a54e226bc18709ad102623384088def467c532469b89ee222219bc51d066d199628788568c13141caf945e58a0e1992259c507096516de28e8f608b1f0df430445678a0e33922a5c50727ed1506283915e8a67141c953449d8a0e12721d2c50d07491486280941687330e64a2144d78a061d72229c6a11bed10260c48408857f063c2a0425d8d0a207c12e898715d2033c15f4301930e0af42409233033a56dc3d78a0b03c90afe28b8f0f1dd23b44331870b054a107c78082bd033a2f4a12ec81f15d2033c2ab8f0f1d8a3ba4385803d0aa60a947e18f01057a33ca0dbc02d01a2003c203825d0dca17dc28d8a01099654ec73685331556436c02f814f0be6040c0db425d880e003c016850304ba261cad382bf21aa415486785a10b7a1aa485442bf829e569c4c385f70a06145c372826915d22904aca809100c212e41808453057e42e483289e921cd114e744955e857f140c28b870b057e114c82f89e921c10afe3858503216616dc827425d84ba408434e90d5219e292c47888671d4a2ba4221425d8a3617dc281809915ea2ba415f825d220240cc85c803d030e0a94a8d886d10ca179c5d682e70b3a168488f9065091a179215fcae915ea09a42ab851b0bee53e481a90bb030e4114a9782e900be04cc0d18bdc84bb2bd4134870b04ba114c816803d12ca54bc870425da03a294c01e82dd12ca0cd4857402d801e00b498b82e3008e17dc28d825d04de132ca9d8aab22e249642999587029e017c25a85571a5234b42c78d3084bb1a7410ccf831efa3d643898452805b003c203869b057e551c15f8f690a4217dc574802d130e) (q (ReplayFast.packedGroup 6 0xd04011955d0ede26f423a932900f907ee262841728fe54d427381fa848f132c1234851833a509a3e3c19d0f8d209e15581eb1ec627bc9d045d98d4e209a257c51d0c7e131425786ff1bea1762427c5091a7501b628e863f06ee51fc03688e6909b141c89c482780b60e92060c0a3018212823f3c4e7099d1f9638b812687f71aac28e9471244a0fea3dcc775274e095c1bf87470ad63b5a223c44707a51ebe4e389cd0aea27623d5c2d10a951dfe28386ab1d3a10c436c47718a3a1aac34285510596152a3b0c76d0bfe18c2371c68322c5082e10584548d870cec19f82f12b551a161f7866f27e9183ea00832f07a50cde28e86ab0d221a0c19b8a288bfb13140fd43718a3a141c35583710aa21b622efd4010f4d174e0068f868b7b1aac28e94710a0e0a1416293430d36152c3b693ae8b331ef407b458b898e4bea2c4c4e50fce17d42ef8e13245204dc96a44e1a33e26c408e44cf8bea133c29c44178a3a105a267c51d0fce17d44b486ff09ca2842264c11f27aa1b8a258c7710235122e87590690b1242f21f3cb5316ae0f9c5aa44358f161454099c56102650a7e308829f2395105e262863f22c24bbc27386ff0ba631421fac7171c0a07d4703438da02a40cc10c903886933d3c317834886e714743f385f512d2384c29c84e509ce535c2ef84c70dfe04dc79e43499f0608647c442a78e2e343210cc7170b1504ce25288f5121e166207dd1570719036e16289a6818316ac2d694c127c500b6361848b0575003e48984350f7a1122006c0c1019e003406080db06e5003607d859f016e0304052800f001a00b437280a7047a034406d80c10a0642a486a90cf0d5216f2080c0d1020503ee06080db005a289206dc0c1019e003405b80c1014a003c160802d0dca141c06f826b06d61eac39f8f0d1e2628c478540c1801a036c8d780c102661dfa06dc0c10266003405b800f287252c406d819101a6155c37290cb02060bf40ca80fb2041036e06080d3020217b405b800f2872155c3728133001a0bf4a5880c1005a432c08180db05d234b42fd90db0fc61f1469a92111a65040609980c1005a1a1206dd01b07ee4132060c00d018246bc75480c1001a46bc099802d0dca029c11e82191ed10306099800d016e1b9400794392962040417e80db0182064477482e90aae3c04762855301f706245ee40c18202036c3728133016e003400782fd296250e407d8ee91dba030478042459d9a3afc8998eea81f73b6c7608ee7144e3b3a06dc6e5026602dc006800f05fa52c4a1c80db2bfe03ec1a4811301824384813913320b503066c188b910ee22dc44d82e30aae091480783c3018109166c188b711b617b42a994cd081234b42fd906a8227423c8239133202903ee01680fb2195040600680b7001e52c4a1c8133005a1b9487282fd02263b847648efb1dde1ee40f5855300820d3c0c482e3054e22d445b888711b617f408084091daa002478e8191109e17ec1229482822704cc05b800d001e52c401690e528724d9caff8177216e40c484990d30226418a099c00d005a1b94099806f0a0e0fd44ab82c104d60dac3d5873f1f023e0c5188f8887eb0034099802d016e1b9400794390e3a4d7416382af0322290c80495c50aae014c181834907ea40b49c9900e87eb154c1fb904720b60d3c14d8ccc869342cc80e9133209d0c0e87f90e52062424c85b858920c50abea2b89e3069252f45164133801a00b405b82af12ae3aa40998f80855f003401680b7001e50e4a2b871d26ba3c2c7628edd1e02064477494cd1da109ae2838d0081bf0b041348b0b24d60ce4243847701be29040308302847b54ec265862504de52d492c8c2516621382099c6e5014e141c02382c1285609a42b993c9253249aca9783390e7e121c23b80df14823f8c73a8e851c3e3a4206fc2690582011c11e933881b7268425840a7808e13243f2400d805a003405385092872036c7879115206a53e409f83f720ce329c0c8804b0166425c06990d7058642ec87484510312105a06dc0b7014e50e4284800d005a145c37286a10a02155c06d80df026602b40cf80b305220bf40ca82af04d6154c52b80d321a64214854859f23710abe2ab8f0b1dea3b1476e8ee90b3e154c52b8172826702dca1c802d01321b9409986850b3e17b430786a10a2e0264504826b04064c42135c0d3204104ce3508f0b1e023bd4762859f0bda1c3c1fa40df948608744ab85010d4250e40168517013209ac50480df0b3e0bd487082032059037e0298957287200b473f8e7b21ca40c484990ff0aa604fc0c4834f092603fc06f90b681b702dc05394390aae003401686e502660abc056827d05fa065406d80d3210a040c86a825318e5036e7858f0d1dea3b742cf80da855f02dca1c802d01321b9426786850b3e17b4157860faa1605dc17e81952622167c2ab85010d421f242df89191222179c47095f70206295a157c2af0c1e4c42342c0d321a5133e3508f0b1e1a3c0477a8ec50b3e17b438983f58aa62132099c0a7001a255c3178133043b067c1618ebc8267255c28086a1287200b404c826b07ea167c17a813303223af4148821d0a323ccc307908b21ce43b43e084ce8c1f282428086a10a2e02643e48203202a133c819421d8a024384880908f0f92133a099c099005a50e44ab826b0d42140417a8053043a) (ReplayFast.packedGroup 6 0x17b42b0850300b612ec2528d11074a23c447a90670d3e244c49085c90fc2452406791ab1e1e29ec159903480fb018c05a8207197201f40e28f0680fb147425c916109ce51c4182840704fe053c364809108ee1d6422f826900fa0b6213fc27f0976444c81989d1217109fe87f902d13a242ca103c20708da28aa103c51d025604d41039101222634442cf85ed20ca25bc6814207829e07d488c85f30f161c5c3e0820722321d748cc8219212507d60a785ed03ea1e2c38b87c104fe081e1a48e050a5e081a13fc75d233208641724207964e38843ed846f0faa06747ab84b083eb17b42cf91071a221b1468141358a0a04d48809113056a40ca09ac557026a40c488c85530f161c5c3e081f4826b155c2828099025e1e2c38b87c103ea154c816805b074a1a9c80e412fa20e0ad481c412b860a101c2fd89732a6a123423c805f2a2a13f4964814d010a0c14203851d0bf625cc24692d908f2490c273805f09fa1c0c996813480c702d409581fb00c63d44031824b00c612e44fd897b0abe569c28e8ad32a6a14e4aa784e700be1bcc2f58705119a465ca038175281a04bc3e08c6080c712e4a9a80cf040e3c3c88d91232b4e018c51e95110f16155ca7c862f1bce19a46f142078972553ca9a851d1c1e081c13f8f0b1e1a3c4c28a8523057e18bc10c8edc857f0c142038595057e0a9e774858b1e0109fe29c85eb22c2139c18284072a6a147470795a700c627eca6f8a3d2a22017c2ab855f12f6190c3178705071a23348cb94070aa654dc09782a7080104ae05a81fb0256133c125412b899e11b4095881f0cf6033c789857f042f1f043c583f48257133c40f851d099e11b429b84e709ca14c433d80cf08f212343fe9471016e3c2c2bf85150b3e04ac02c827f0c5e3b742d28d871aba085c78084d58b860fce8c783f0842f03cc18283d92b2a085c3a7919c84ff123418284070b2a1354780953307e504ae2469471060a101c422884709aa18bc2d28dff1c0219d46fe8ca90c8a512413f812b0a9d135618284070b2a3ba44938f0109aa162e20f8ed08a6319ec29880cf0aff17b478545318a3a14dc27f80cf0aae02647858ec50a2a154c0c384d11bb62b3c35a938e88db207c2fd85230cf611b42988717069226c48cc91a9233e01640678dbd291e1692298c52f0bf6148c28e846d019e14c44d891992352467c02c8219291e3b72298c7c11c561c5c3c58305080e2c9c71087db08de1f542ca876d133a3b72291c67b08da1e2c38b80cf0aae3b143e0855303eb37a40fa8de6899f569c26389fb12f6157c2ab851d2a6a458429c954f2a22139c02f85eb0e0a23348cb8175025e10041a4878b29f236aa200d113206620b4832412f825e44621a4c7171f7d04be81c882d20d502eea818f0e816b3e1405a80bb025e02dc2008f85016a02ec0978f69016e4d347c28f830e3217dc23a8f831f121e2c2f98f8506921d747024401a93a4d32097cf7d0a2202dcb02851d1f0215840978a3b130a54ecac18f8909ce017c2f987030e0a167c31b87e110b612a2097cf7d1f0202dc7b48f2511ea24842f68d110e4a3cfc0d2812f08022ae49a644019f0217b47be85611f061c6420092bd25ae13342d58dae880317b42ab84b51bb504be7c085ed1efa3c9447a89210e4a069405b8d111e7e23c448985fb1f120c1c25a92bd269902ee05a8f691f0a147409785f7017612e4200863f0a62139c54186ff1f121fb438d85f30f82381c3ea87650eda1a52200c4b90bee29447c195a708ea155c25a8f892a224c0a05dc12f016a02dc05d934c83531f9c2bf40bb9ed202ec23a85f31f1104be05a8f691f0204bc25c81a90802504429144019f0a257c2f68a51188e18bcad38f2f096a1d6c71f85fb1f1106a609784b9040e3e1428080b51ed202dc9a68f810b3e17b428a8e331c5e569ca0889fb008e3cbc7c1855f12f6162c38c915d1eb23e54016891f1ee2172c53888bc825f3e042f680b51ed202dc9a680bbab4e131c2ab84b5025e369405d831318aa07546b840b59c6638bc7c285010d723aa402981a91efa28ec249851111123e042fb9435208a13342738527016a3cbc4c386f5040717dc82284e50e461204aca953d232502d67c28f890f8217cc28080f30aa602d42ab8ddf1e7e27b43ed41a99c5e3e140fd8f83035217dc82284e7099e3e241a487170be61f044398996835307ec7c186b914a23aa47198e2f1f0a147405b8f810bda080c7a78349188e18bc12985fb12e6123423c8ca909ca139ca07875b1e5e04ac79f81a918be3bf42008cb704fd04ae0c792490cc207a409587028eb703cc2a98a1484073e0428a81fb1f0638cc717851d1eb21a9c1018f2f009a16547b8841f1e7e028c0c780e70efa0afc27284f70b5a26ac29b894303a605b22cac481057a1d6c36142038b3e17b428a80531c5e026409f80390aa60fdc1018f3f1ee20af4a978193049215742ca46b99f0a140471780b7048e3e0c35c8f7d2c0a26144448f810bee11d47c483490eba38ea444c099074a22063538f588d733e142638af52a6a0d22293c48d0a4e1a1c35c4877891a1622291c85710c2148a439c5f709c6120415e953d0d85218639a92f090af1314103863f26c245cc34a465d8a3a411402f870288eb54ec1b9412f898e155c0978d28882f053c026819d0eb60d6c32e95c30236)))) (q (q (ReplayFast.packedGroup 6 0x2dc101863b06c21e2c1048113096908266bf8def101e379a101c3e3212a2fac10182a70745080e2ab84b51f422fdc4078c1c81db141c8b084ab0c860c1420393b70aae1aac28e94710daa1db43b0821b018203b48fd81a318661ebc23740ed8d561474a3884b301d906c654e850722c21474355854b0db2159c162804f22564cfc05a89430c1e1fdc09494d70dfe0d848768603095a0f840b5c1a3014611540b580328227033c33640638a3a1aac1b885511d3a0b14031405380a600b2076c3052a5e101c0a38759041256ac3a683c501da159427c40bba2da0d1c0b6406d8146068c3ee8c3313be27544df89d913721e1c40987a480c721048a4834327e9014e2838972806b51c422a877d0d7e12b40198491106d00b60318c49006a018c2848973287200b4029806d017643a488a90352246435c833909701c210249348752817701b401680632872067c9b3811280db018c284956900a600b405d405380c614244b9851d287200b468e84b900da014c089cf0f222a40d41fb906680a750e42ab94f900a6448a036c509145e55a483391151a22440a029c5090a6e027c653819104a206c400d87db07a20ee41d481d502d900d601680630a1225cc4ab80ad0096329c87490d720ce42ec16f8757224500b6031850912e61474a1c80350fb6014c036802d0226018ca1c8245040601041cd420381a63b12016c0630a1225cc01a87db0a3a50e401680539b0245842628c490a6e12e42ab809907aa014c10c87c10566080c2a9813f060e07645cd42038a024074816820320610c1e2a993748567140485790e10406439210cc501217e44641019106805b018c2848973006a1f6ca1c855700da147404f862f060e41140898537016a0e342f583b90aa600b415987c104320ea43b481db18350ace28090bf21da447c1598f12805b4254845909b005a41fa183c62f0fb6155c0818a1d210a43543088de48227018ca6a829126ce05dc51785092ad225cc0369439006a18bc2809045071a154c08983070f82086441d90e6860f41ac85f80bd21d9044e0899092806b018c0368509033e14fc9b38035060e0e6c8b084c5189212e406983d58a0202647748f070bb23c2a1cdc24501a63ba478685a5049e209a183c0630a12067c05982c326ce140403689730132436c3e0830722c2131462484b91dee42a4867820321a50c1e28090851dea42a401d90d4848b034c76e41b18a1255a40c8838b06f611dc0d891b303bd00b638b802c80db018c05b830701a6018c62480b700c60c1ca1c804b0aae14240568ca712e61f6ca858177236a0a444ab839b0f920f5405e83f51b0201b41228eee87eb3ba485c901d217e1d743c585531bd90f5603194390a1225cc056804b194e542c0bb80b7060e0e6c4ab83d51b023b421ead04f201e418c379906b0be200b21cdc50121ca43b411587c10e3624642f393ff215d0ce6a0183d508a90c1ea1c804b0aae14244b980ad0fb6542c653895721b6287408185f31bbe17dc0e78c4f18b50b962a988dd25b50afe2a987ce817b02f420f42b58aa62402159c7c900750aae9ad92da854f061c2a984971d4909fe39a956284d30aac4cc42078e2e4e0a101c6a7074904be0c0803d0aa63a94070886510d221ac4778887122e16ea080c1b101ce053c182840725464b7419f885105b102d68dd895a80fb15846034063816a04bc125812f016a19ec03185f70a7212e4822812f016a147403e81fb040e080c1528100840f0e6c43288ef10ce139c30c93371dc9080e2fb84e3060a101c0678ea51e0e3b14288898704060a9a03ec063030a17dc09780b5019e3c3403e8f12830b411427385f70a7212342938185038b06a42c4412f816a018ca4e8475025e1bcc2fb9435208a12e426384e70cba18dc0e28ee511e2219c2218ea5189a081c68285f308d5081e16a841705ad04be03184750bee02d429c84e3208a12e426384e700be197431b812f2206448c77288f110ce244c1039035042e3a92103c9870906419c38490e8825f018c2fb8539098e527482284e70cba18dc02f84ff0972138c23a80b5025e124c2888ee511e2219c48982171d4a09a410385f3207242fc4c386a709b641aa134d11f20664a7c32a4207927a244c43382171d4a081c9d283f1144242ba103c4dd0b42081c4c3848320d61f6c1fe87171c0d085e14881f704d20ce2103cea520721c5c3e086c6825f4404883807d8be6085a031c0b5025e092c09780b5144a145403e958309ce147402f87050fc21c0c31b84cb0a7217ac0978063016a071402d8561095223d4490859f0b9104be03e8063016a0c142038247025e12e4a9a91610a72553c27f85eb04fe081c88184bd1e1d09fe78584bd21fd081e28a839b00b612f478987c1040e3ba42cf8493274a4ea4478891f1222160c39281772716198a103cec525761342097c07d060a101c12380b50cf601f41828407048e018c05a86150a2a14141cd84931e4a23c42cf93a50203033c774407d816a01f47a8807d00c602d408081c5097636d2080c07d016a092c03e8063016a0404512859f0bda07146888d03034a4af4a824101944a141404c85150b3e17b40e2805b074a3c942b088f111ea244c490869f0b921f84103812f02020c1a103c51d12e6017c38241c581a2433a03ec063016a147404c807d222a446c88185150b3e) (q (ReplayFast.packedGroup 6 0x1a6c32091630d161a0c74e805708de1bac03591ef023e0134168406b805a014c01a85fb0a0e1aac28e8455040600bc34d864122c61a2c3418e9d00ae18f423786eb0bd612bc2ce958328e21f4c213842d0236074c05d806b176a02dc0e4406b816e433c77a90d3189e325202bc51d0a0e11bc3559471060a0b144ad8407241247bc8d0820b031e046a01ac02d211a00bc01685070d561b6428e84550bf61b8c34d402f805a141c822802d211a014c016851d0a0e1aac2fd80b5031e06740ec80351d3a1b649048875041600a400c811d005e0084ad89245066100be01a802d0d56141c28e8053016a063c36c85fb033a48241058057005e15043ee806b019e3c4c7808f0b11563b72035cf711eb23e0c3338f3e806b02d40ed81cf03b2014c0ce818f005a17ec0358035225647ec3d54035805a014c05a818f033a07640e781db00d617ec28e85070d5602dc01a868515a606c201ac02d0a3a014c05a818f033a141c3ee86210c5207640e781db00d6458c2fd86ab016e152c10f820d042a00d40b4845500422ac492290db21da078c1a880d3024500d61df804d28e202dc9d8951d023a133401480e50efa00d41ca87ef025203b2035d1630bf60c140178407099a01ac89595b50dda47ec299854b0052008400c87b9023901ae8b186ab0a3a51c431486210582159c369833f0d861bfc89f80e500d604ea05ac02d0bf6014c28e85070d5605ac1ba81dd02b602d474e86d92a42109c43a811a816b1474355837528e2069c89595b52802535c37f85ff0169056e28386ab02b63a7436c832f08060f4a0add163005e13340ee85fb034e056c895940084071dbc0a2416b805a141c35580b700a605ac36c81490bf6147410181df08be1d8c104cb3d07a5080e01680530292053c19841c9a69a033c33141a78a3a141c026862906820d6c10f854b23f6468c997846e82d705242fd86ab0a3a51c48b1816b099a069c0ef845f039244acada802729ae1bfc32180b483931474355845f0bf651c402686292b860d0410f820f0a9603049fa84470391069e8b1816b099a05242fd851d0d56074c101912b2b6a069c46687f707ca242437686430a6618c40148019293d069e355851d07a6535c37f86430ec218c42a58775034e10dc168420383a6458c0b584cd029217ec355851d28e2141c02681ef0c52570c1908209119a080c369854b251a087c10688f3196e46843f780351562436c22b8bb484130134ae181d303de1aac28e94710c520c848b185fb0a0e0f4ca6b86ff0956069c10182090daa47ec237821923461eba10cc4570f2248bc3c588d9156908262a58129043e43b422b83e084070b2cadb416b8bf6147428386ab2b4e053c2a8877107de19bc34281df0296009c1dc8ab108ae468c40b41498bf6147428386ab22c200bc266814903be05ac74e86d90a820b1410195230d1e046a101d1ef07ba3ee4237416b8a0e458401784cd0bf6056c01387630ace44aa0a4c305080e1aac28e947102920544abe870306760cf432282c12891056e18284070bf61aac28e947107a6535c37f82f12342190c05a91a30ee656d43a685670b2a482205ac2c92852046a017c5fb0d561474a3895a7005e018a029c02d0a0e411401680b500a603668b1851d0a0e1aac343868d0b6e242466486d880a700b48b1805302b600b405a80b701b242340ed80b7005a014c05a815b01b2141cac1816b066103b607690da82d7147428386ab02d61c7c36c416b8a3a141c35586830d221a6c19f8455058a224206cc6ab0bfa155c28e850701b250041ba8743077215a4051810f0f5d036646685072b06147435580d90226152c36c86250c461a0c0b5870312120b441b382f882274fd43b1811282d7147428386ab0d061a4434d8909067e11549fa82c515620d8206cc6ab0bfa155c28e85070d66036432086fb28de1a2c19e830d0db2040c9fa8c1517ee306460b843f10410366466869b121211549fa89df137e276406c89c282b700b48b1802d0a0e1aac05a815b02d605dc36c87bd1d3a0a442db86372b06014c2fe84b9211a17ac10484b51efa11249998ee482130424451880f100e35d20b5c0b7005a02d41e986ab0a3a535c0ad816b04061adc2d98f2e840700b428e91870bd6141c35580b500a617f40ad86d9016e0f4ca6b816b241215a43de8e9d0522560c1018209854e297a101c557096a3df47c08561182105ae28386ab0db23a74ac182c502d5056e05a802d0dc616da05ac02d0a0e1aac02993b7016a01b436c820927ea0dec1c48e9d0a3a2424325873311262104165827b0efe118420187630522458c84681df097217ac09e82030432061c0ad902129e640ca104c02d00a64edc05a85070d5601b436c8e9d0a3a452442082c5084e08241e994d7016e48dc3bf9163211a077c25c85eb027a034410cc0b71efa3e0c7c49605086a3e02104c55721b6040c104878b21a9080e1f18bb521a901b628e85070d5615443b883ef0cde1a140f983b90a96087c10a806c82d71dfc213816a816b00b405a850715a60cc20d8c24b269905ae91b82f902270e2c1bd815703bd03b61a880d31d6902d60168053276e2a740d880ed0f521fdc3ac82c1016903b60168053276e06c43de851d230e17ac54e850722c21aac1e986ff095a03b474e854105220b14197832d009e181c0b58a7d0aae) (ReplayFast.packedGroup 6 0x16848888057221a2ba403140578a061c5c9d487c10de1009e28e802d001a028c0c780e701d6015c01380d1019e437c77c86ab0a0e01140a789ab08a9009e075802d060a01fc203802680af03ac01680e7031e028ca1c851d001a38dc7cb86ab0a0e11540138f6b01a63ab4022814f1355009e4c386ab0a3a028c283845512e61a6c8b185ab0b5a16f4013806300a6535c1fd868b0db221d402b40278d561474051850708aa16b44c3918712e6009c46683e481d7036c006895d01b6003473c86b3005a063ca1c80cf1e12011495e831f0296040206dc02d287203660068f7e817b0a3c20f406d8a1246c2029ce9d23f6152a016c053019e02f402980cf001a00b405b802f1efd014e0168507208a00b428386ab001a3c24817910900a63dfc569958312e649f4846806d0bd63a7436c859f05221662029c02d016e00be283851d0d56027c0178f3308aa014c8b1869b0d0e4eda031c51d0d56018c1b886850a8100b6016807f801a4432016c02d019e01fc05ec00d18923dfa03fc07f005a003405d800d2216029c2848973222208744ab83fd212242d4280803a80ff0034817802d001a442403f80bb819e3dfa03fc515001a14742848f3328fe444487e849300fe029e06990d080ff167c280821d216a438c9d489110ebd00d61588034805b0084006910d00fe00344ae802d001a43f47bf85110086142429f956921c6418420f90b480ff0034886830500fe00b400680a7205e091c095910b2222024c85a40a7801a43f48178f7f0a12255cab490b521223e8c83040938d4e0a943f2402d8042024c016800d221a131ca08800d221640bc8488afb056e061ca9a94352222081c8844093801a3c240068a2f1efd00d638d8994805b00d4016806b801a257201ac035001a3c5c756804b28ba329c05681771da645547818291017a3bb201ac00d109e3dfa016caf500433c24006c035019e00d4010800d012600340108f87287240dc2a98035027e00b4a5890eb235e2824574935d222e06440bd9068806b00840068f110042003401a80bb014d00d601a95a7005a00840068ae92b1a44748829117097601aa053c0352872029a01ac021001a03647888021001a00d405d8021001a40dc0168021001a02dc54e80a72bfe296c30b91050916426201ac02d004200341828ae9153a515c20380b90ba603ac01a80da81d70084006903681b7140c0168ae9004200340c391050e42445a06cc021001a3c4401691af004202dc06f80d9014d00d608f9104805b0084006802d224250e481b80351e22154c0498501287240dc788813f12ae087484c90eb0f9206241a780ff110e245415a85c1222e168407590688127034c86c4035804200342848043145e55a429f910520d243ac2888112805b029c01a800d004200b201ac0a70042003401a80ba80d7008400685ed0b3e34440918d02806b0034010806b220a3a2c74680350126036c0a7958d223a04bc88b85f709061f6c24692d9208a54f40de84fc812712e425d911d0a7215cc13a952d0125036e0068021206e029c0c3806b220a144405b86172242141439091170bee441489085051d163a3482280db00be03b4834406b801a008405380d9098e50d4035412f804200342f6859f1a220e74091c96f20d1047e25d911c81b3008400680ba816b053c4314035801a0084053802d014e003401080bb004200d405a80a7001a44848828b070a22141405b86171d163a3406c9117208a017c06d906901da40dc24190eb0227107c85e40ed8b42085c09740dba08a139428d81b309e64b642468f2b029a13f206cc5050042003404c8a19074902d601a8021001a526401680a6806b00d4010800d0bee17ec05380b50177034486c40b58042003404c9121222e449488285150f82124c05d802d001a00848829125224202d4aa29511223a12ec1a440bb8a02155c81b81870aa613449c786b51bd102d60068021222e448425c852d099604d40fa911c814f00842e94035806a003401085f7014e3e1c010800d01a2033c77f40a780420034ad380a71f0e448488b960309a240da01ac00d004217dc01a806bab4e2bd47c390372242445c4b59098806b3e1c016c0cf1e210086016851d0a0e1aac05b8021013e1154846802f0db200d4029402fa96214747998c492872027c28386ab08de48248fd876b04163a7465381912bfe0b1c00d802f02da044c22f820880a7141c355851d013e11546248f330d3652c48469163235e50e4a38854b0db20b1c99f85ff0d0618c489585510dda1cd439b85df128628bc4188ca703224a3400d816d08be074c0d683bf07290086010802d211a141c35585f70bf6036493e40358a0e1aac2fb85fb24fa1a0434d4021805a141c822802d00424232017c4030f4d0086016802f22c602ec2fd806b006a00a40298019033a21d40ec811d11161ea41e982dd097200841bb80a30a0e560c05a406b805a014c01780350bf602ec8b180db097200841bb80a30a0e560c125806a81b7141c3558f1901da0b1406d83371d3903b600c802910ea132205dc02f005a141c35586d9006a00841bb80a32b0614748b184b90d061c0c16e80b580d6033c4b64035805a00d4846406b9e7e3e046888f7c806b00b428e8507006a11bc355845500a617ec035818f033a0faa035c02d00a600d42fd85070d56147422a8203005e))) (q (ReplayFast.packedGroup 6 0xaccafb893b0642050419b43a3874609d2031c0df05660cdc12b84930a1e018a1e7d43905e10f2e3558f18878b1314a9a425185620a94128408f8566182c04743a3897a037a1cec6a9135d0e6e01f951a82c31a9c15d85a11289004600884d902c1003600684a6871b00344eb438b801a1efa1bac00d0ea90dc600684ea86cf00345e74361801a391a06bc00d01ad0d7e0068ff686a30034722434f801a390a1a5c00d1f650d260068fa4868700347d5433b801a400219bc00d1f790cc60068fb6865f00347e0432d801a3f42190c00d1fa50c7e0068fae861f00347244309801a3f22183c00d1f890be60068fc685e300347d342e9801a3c8a171c00d1f590b7e0068fb085a300347f342c9801a3faa159c00d1fc90a9e0068ff0851f00347fd4283801a3fe213ac00d1d71095e0068fdc84a300347e7424b801a3f52123c00d1f5109160068ffc843f00347ef421b801a3ffa10cc00d2005085e0068eb6842b00347ec420f801a3fd2106c00d1f9508260068e40840f144c38a88d284071cd4316835f01e107d60fa8b6b19fe163467641f583ea2da42c08cf483eb15dc2ba8b7083c7116406541c98046005c08b41bd812e1404055850d0ac214042f6859f10ca21ac48189af122e1c942e486a30d4a4bb411585bf089e0f3c3d141b3913a226c45c886b107e50920d8c00d175a3fba0a6c00d1fe5037e0068fee81a704c406f40b7a6ba4e5400b9226814f247c4a485cf295603ba04cc5f10ac2216c37e407f852e1e3c332406ba55a01749b3804303960c3c044405b8a3e49e2013c67d08de56ea010c5a70f621152006c021029a009c006910d00d650e400691af159a52c4624805b00fe42d400682e9013243bc81490e502fa1f2a04cc2e9001a060c04c9017213e1f2c84e40998306003422888b7113640bca44910880ff0034830405b80d652c437294390a12003405b956903224d7417e807f215642c480f82e300b501fe0359439001a0ba403f89c100b7062402d407f801a438a02dc06b2872155c0068bdd0392040a010c021001a442a013c14d00d6003401380d300b614fc0218f0880b7009c03f805b01a6145c280802100d6003404c8f0321ea5354517953b052243bcaaa92b680b7009c0358021001a16842cf80d30a12016a03fc02700d60084284800d01a601fc2d0859f00b7016cab480cf1e2901feafb893b01a601ac280800d01322eb47848a2f21f9016e8398ed320e2132c41c40278a2e01ac006802700b6255c848405b80b6438c843804b194e42ac20f905680b708740569086804f01ac006802721c6087486840278a021f2401386a10a2e01aca1c8501004200348308183221640bc52190fd1892124c4bf9108804f0f640f9806b287214240068191019e4424817859f03120d3c85a80e51055008603f80a700b61444035800d0132053401084b9097e42b4784910926ce05dc0cf81b121c50086013806b00b6127c280800d256223c449e81bd0f92438c0d98020837b1c2c35086512aae1b1c14891b515f5009e035805b0a221404284800d01324d9cab4819f004e33842d09060804f009c006907721ee107c86340a780fe003487e806b001a28bc0de80a7004106f603585190d66003410e90e31e661f6c359865100d6255c317800d15f61f240a6870b1c2d01fe0a6800d00fe4434372865100d6003405b91af055e42d486886390a2e00343898e6f212101fe03f81bd00d6003487e8a2f0393034c78441bd8dca1944035800d016e43444ab82ae836701ac10e80ad01a642a4842842b219d06c631c859f0a021a8438587c9175a01dc48888f1129216fc2e384a882cb124c7834119919e20a206cc5c50fc617bc38a8cd080d701ac06c40ef8d420592072c9e114fa26ea068c11902360394aa940cf8322512c2bc406b819e00840a680ef0d520ba4068806b0a2e0034ac6814f2b4e442c87e805b0c7206c4888871129fa08cc84884b9061106c60a785fb091a259c0f490e3031e1edc83040ef801a42d2068c0d1001a40ba014c34b005203bc8b68652834f167c546417b8b3e36120b5c2c51616485c2ed41698b9a426a0b2c70d2191034606780d082b721e487241278d421c2c93040d1801a02dc0938021004e05340ad84b90996131c87e910b29ee23c445980d121a242d499a80df2121056e0a681270042009c283800d107254d4569853509de03440ad81692a22442c0b294dd050619c20b4c407017243420b2d109222243f470f910a82b7101c28387f30e7e484439887410db2434405c8256824f009c093800d221d049e006910d02b60034784800d024e132c263910b21fa481c85a41278d420034a9a91110e1a049a0adc4b902b5049e09390b482b7003403f814d2a6a444485a870d0d42049e1528126829b0034013910e82931564a52413b807e03ea09ac79f1785044e0c5811281f70adc30880fb015503160d780c513e2063c24083cb03bd04be2d1816518dd04ae2d18834824704fc25e887118dd047e8b293d105de008c1cf411387e62952080c637183d03b66c19167131103ae28193de81b7093450140bb8a4a01a41b793211722475c11392ca80c7026c2d08520805b1a9c9d493ea804f0034013802d2b4e50e405d8f0880af461c0ad8148804f036c013802d001a034406790fd20c242d48688f0909261444ac6910b0256) (q (ReplayFast.packedGroup 6 0x140038bfb1dd20c4c67440e38a021a840538ef504ea24144d78f072642573c16e810080ef3c0400180411e16167c2898f0f0a02029c77a86e504ea02b476e8ee929d205940b94041808242b475440419e1e14040538ef50e1e1a8437282750a3e025c2fb9497031a3b442d0916506de4c2416e8f070fc2143c03b8b1480073c3c00180410bee3c2a020c5c50271000e7878f0104ea038c78580031da206bc009cf0b0972140435082750a3e2e440638f0700a23c24910857f09ea0e92001c4b90a021a8413a851f0136000c0d28b91018e3c1c02883a51e11000e0ac809b0b3e144c28086a1014e3bd40098ea90562198c7bc88652a32000c00393048027144c28086a1014e3bd4056806d1dba3b14020817d260e3de40098493114a3c1c49984c51e19038e0538f0f0dca09d428f818d1da207f475481bb00da3b1413a80ad1dba147c5c880c71e0e0144249850f01c63ba20c6d1a70386063422e80cb26de0bea0fec0a71dea0ac404b82751bf214047158e290b4206ec1b7936f1e0e1fa45d681e510ca06747528ec4838f3ba41038f12814f09d40538ee9038e047c76841c784ea0b342d080a722de3aa40c082c90a722b7c78785010a3e163c7158e291bf2122435081c7054a07f43858f0d098a098c783833d0926143c16e89fe83fb029c166916f1d5209d41648adf1e1e0a940c085010a3e163c7158e291bf2122435081c7072a058478081471dba00fc09d89fd03fa3c32166c275014e0b2456f8f0f0a3e1b9478982cd1da23c2477485370e1a1a8427f85091d524a7c15287c114d50b368d387b503190b262fb80a79e16144c13a86e50a3e029c78782f7296a461c1638f1309723ba43f18f09013a1aa405b8ea90a060b240288069074a3c1a164c5030b3e17ac28f9431018e198c0d281cf13ce0432053c0a704ea515409cc6a11e16144c37282750a3e02842f585fb1e120b1c78987e30e1a167c2808cfd002e009403481391e0e124c2b08af30591029e785851304ea147c27f85090a0e3aa478780970d42167c1668f0700ee0b442fd8f09014e3c4a168c5071e1e13fc785859f0a123aa404b85130d420b347838bad122201dc48f82d11e261cb40d3822b090254c2168c5071e1e13fc785859f0a123aa404b85130d420b347838077123e23c4a9a84b91e0e3c2c2cf851304ea147c78489310ac215fc4ba8df2859b09d49908b9129360b740d28ee91da2198c4f541c7838e48620ccc5090a3e0662119c51f0b52070c5a1407f854a1a9c75989fd1276001445893cd273d002e03f800b046505063fa81c702810b2699585c8858f147c66942bf8c121dc474e42af8f82264a149c0970c2505861e18160807300e409f853c848f43648688ef50d32433a10bc28306ce21f4107412f88c20ee2017c00d0a16027c01786af0a3e11bc0978f28835732240d58799198104be006802f025e46bc895851f296a1a3402d86af0a16027c22a87b308de0bdc876812903b607543d0412f8d5e1d143a187390a160b3c3e686e1235e0e6489540cd889a0f5c22d80cc805f3124006802f09de52c435581952b4204ba10acc9521c106569f787fb02831184065412f801a13bc2ab805b0282073c0ed82f7018e43b400b91550da204ba0a0c00d09de155c02d850b015e02cc00b86d1018e0bdc0ea90ed025f0ea4035d0270aa6438a017c00d0a3e46bc01787350e8e52c4035812f0c623ca47999208825f0034064850b0a3e14d404f845505da2b340a092090d3651bc36c406b8a16003428f809f08aa00bc17694b1025e14d402d854500d603942668195002e5174799920921da1fcc0ed86d90d1a04a20cac7350a3e57a406383330ff60df417b81d5241243b4533812881cb01a4072412f8a16027c006851f08aa04c49ae9187025e52fc6384141801a147c799412f801a016c28f94b50a160b1ca2186df0d220f7c8fd406b80d60032072d2af096d00be006850b013e147c22a802f189216ba017c9f5001b00bc0068282805f3124017400d801a4d740bb94572872255c37280e515d206441578a43025e0acc1848337029a5334190412f842e0bc41a1824706920d2c16f831f05361aa41e1812e81cb1c7400640499912200c643400d801a535413a800d01ca01248aa40e58dca0bf48d78257001a535428482e3032a0c8418482a70526093409f8c632a122d92006c257059a0b3c025800d057e06441c6400d801a50e40a08f330a3203920a0c2cf28720c846c188b705660b8c14788db081103961908d83116a217c13a82e3054e037c126861c801b50e437282fd059a0b3c9b3814109962ae4a9d844b03b60394006832d08ce0852006c2e1001a112c1948d22857f0b2417c4141abfe28bc16682cf02820afc164c307079e262c19842bf945e083c190881b01bd050617c832d0592206c16840e5801a352c18b8d1e8097050428085090d4250e46538191019e012c15f821d07aa0534159800d0642144c2cf87c90312027407283dd2acd0afe0a08ca7009614240678501061205342cf851304ae1c3c37282fd0642065453181728283050412b8957061250e41718141066e0afc159821d04ad0f762a982a6828305041ead43905c505060a083d506120acc19b82bf82fa010428087c9057e0a9a1eac6e5060a0bf4a1c819f05c60e2c2ab8195054e154c5ee4141815a) (ReplayFast.packedGroup 6 0xb8c2ab803d031a0cd419082b3012625941478877050506362a9818706e218bc1b382b71bca135c6788c1508620aca0c2c2a715ea569c263862f06ce0b8c2ab85531b4d05e625c95352a220a9c107828f09761f042f9878b01be382c57a95a717160d9c3ad82e282e704ec2fb8005157209d209dcae90bee00142e2813b02e6411429c8c5109fe142425c82e9006e0d7c15380df0566182c3e48a5510ca21ac477891702f2056419b41798bee146c002898725f20b8c2af85532846134c2e041738bee00140b995e705d105ce0028ae9006e04ec2e2820f0566182c1af89650506056419b89871d420b8c147809306410566574800506be2954432889510da22e405ec0bd064104ee002821d05d200dc28180970bee12044c78ae9054e0d7c19b85a1030204ec06f817306120adc055886510d62eb448b8283253e0614147413b800a087417485f70902263c19b818115d20d7c01b850318a2083c0ac828302760c240b9c005043a0ba42fb8481131e0cdc0c08ae906be0a9c01b83210602546c15582e282b3001410e82e90bee12044c7833703022ba41af8305080e0614439828f03ee0c8438b815882d31684172416598920ba203dc037008100166fc85f706de01ec00281bb0a5241142728e130bc24b540a0407b80f6101c182838302d101ee0dd85f90a520dbc6fc916500f61fac230927480f717e40dd8df929660bac29494a322ca4f4400b8023014209048d083bd00f6059208fcc7d18f20f6c643407ba7a2009401180a1002e01ec6fc836f023e00149a7856d0e8e196c17b9535099a218434b411f837617e4a598529014205941b793d105d637e48b28023002e10f4a51847b03ca49cc9848f2b078e46840b491a51e6654bc08f81a282d345940dd82eb000a0bea0b2c5f9037614a42f084e528a9001600284e5208904e619183271af900168b280a10bee4c2424c84ff27a2008c753839f0376016c16e85290bc217a44b0849d00ca019c03493bf269e001409c84f11d4e15b43a58c2101aa00dc86b90a920aa43443e08dbb030217cc12e90cb00fe40820acc6a72a4904e67538f891f0a3da47178f3f1eb21f0438d8c210b421d5c9ff8f71128201fc48b810f1e5e17042a98f7e82331d1c0748a2281c70edc610407d8c22448a03bd11103e6446481c80771f1201f40bb80e320d6040628188fa81c7064c0b484d080fb0a3c260865100de038c83581af030e01f2071c4c10ca201bc0bc80a700fb0a3c28f911917224884266807d220d01de147903913ea41ac03b87a1014f069435d4077851e27d4835851f027e13040cf90ed140e26d435d404989ee13bca1881af0046032c0ba84592b81004e024881d1022330a001ce291c5609d40018f11000a3c2c00983d90082292424e802f1dea3aa47538c21019211fc7748f09052e1344762819d23420d5cabb9215023501060098275008201b476280771da23c3c28f8f33043a067c7898f090aae3bd40be871b0aa6305a020cf0f0026001478580031e2209d47158e291d524aec7538c210192010403fc47f033a468400385fb03d101de13a89f51dd23c3c00980051e16000c78882751c5638a475482a51d4e30840d780c908fe4374020cec509a23c22009cf01000a3c2c00984ff09ca14242838ea91e1e062c15c80411e0e143403b89d31da101de0028f0b0b3e000c78882750a3e06bc99380cb22f63b1416e8ef51d4a497c774404180063c4413a806929e20ddc7748ef51e1a1c640b094311da1004e0018f1104ea3ba428f853509723c040028f0b0142004c7878a49093a3bd40208f070a1a25cc7538f1307721a6c78483d30c6e158416e84a30eae23c4768891313ea16d475440419e023ba413a932105ba2e440018f1100263c3c5248ef512e606bc78987571da1004e13a851f0a6e17ac15180411e0e2e4400982bb127606840d78ed08083140435380051e16167c04e82750a1a26bc20f89111da227d41f88ea88027000c788827529e251fc77a87191e19001e23f851f033a46841ab9577023607248d1919b1eae18d2002c0031e2209d400289711e25001613a80031e224efc5748f0f1dea1c6c13a8df900063c4406480051e022ba4787851f1c5638a40dd93d10bee3a9c3f48017131e43743e08ee90a7e043c03f8ea8800b3ba40028ed107862ba478782a307b2000c78882750a3e1f240d0818302c2235c4888405079a11942f588250a6e0714789400595d23c3c77486a700063c4413a851f038608cc78980cb11da469c28082f302ee0f0482c8ef4800709d40538ef500060014754800703323b4477482e10eae45bc7894007800a3aa428482750006029c77a8f0b0a26001c78786a10a0257dc49d813913ea514c768801303061772003cf0b04ea001475480a71dea46bc76e805b0bf6071a002c0a71dea09d40028f0f000e1c5417b8f12800f00147878003014e3bd413a82f71e262ba478585b50bde1f8c08c40058a06025c00180a71dea09d438795f71f8624ec003803d288a3b14785898706de3b444c68f068007000c0178ae91d5209d417b850704ea147c785859f0a06029c77a86e501423c4c46a87150fc62ccc4648ee880073c040538ef504ea3c3c35085010006010478585130b3e01dc7548097056204e4a4b80e3127621941738ea51e263b142429327033a198c78480ab0afe))))) (q (q (q (ReplayFast.packedGroup 6 0x167c2818097135e137c488892107e21c9420582b2816b0d7c05a80cf054e02f401e804504a2053c0e18361069e0d4410482570612037c2cf85ed09aa0acc0ce810503020cdc05180e714e20374790823525b90416249803f0a06025c4c4892b0379037601e819d029e011407392bd2b1629c479081ad1dc64b7205ed5a7007902d615380b5019e105c01e40b586be00f406795a7016a02f410785a103860acc06f85ed02260f3425d8952819f071c00140bd807a052c19b409f8b3a167c2d0845501460cba01ec0050079012e082835e807b0a9c0a682e30b3e00f4141802d00960ba404b8503030e134405f8911013e0d7c15882b70362037412b409f829a17b4289859f00960ba42818187017e2444481809f0b921f8c14788ef0a0e2b4c06f95352a7612e49a3820e813f157c2b089fb01bd00f6171814d054e033c0cb86b30a0200f41748509013e05dc0c480b31e5a4d9c159897305860c240018321051e095c092809d0d4e18341b382f510ae037a04fc2a7029a0b8c0cb803d05d214042ab80cf017e246448885e71172225428485010d6625cc14787c1013e0acc3ed8c1b032202f419b409f843a095ca208320807b14040c38261007a027a0cbc2a705c6033c1af908d0bf605341af800d05d2140c0c39163032e083c25c80bf122a243426882910a963a7435585070a3a0a3c342916915a604fc0014197898a132c06f8e7d000504163e0828e81bb2bd4184409faa360c82030c12915620ee200cc01900c208ec9224019803206ec0cb823b048601841c4837d070a0e441c78091098e00142b78089137a010c107809f129e17ec06781c301be0a3c2b0878b1bad027e92b879f0bf61ccc3b386470a3a4b244b9908d09ce0d9c382883305b60b54185810319e1006604f80190a71033e2a982e2803300640bb9367019e0ba200cc019010608fc06e84c7000a04f40cb838f020a07141748509194e25ccaef410586fa065c92b8019010608fc06e8005071e131c2b7813d037608ec121806107220714174800d0a124d8c29f8ca703ae1f6c08280f10e6a1d0c2a491eb0ef20cf47b341c585c605342818553007a4df405f409f8476090c0ee81d926ce0ba419e80cf061a095a00cc1970476027c0518019248617ec0ee81d9233e0a3c0878a4c803300641c4837d070a0e4496e41bb847601849228556832f065c265823b04862ae4138833c832f018411d84cb048629140488b830a72553c0ec81dd03a605bc12b838b061900b60e181bb05d2000c06a828302d606ec174800304ae144c2cf86a10a06025c15385ed005a21b4432886b1246240c4708917032e071414787c10e1a1f8c10041c58b3e00dc15385ed02260acc4f9820f0e1617ec57b4197812e1a84281802d10da179c2cf82a7106a037c3598309056e0b9c10b83c5051d00b62cf8037054e17b408982b3012e1a84281883501be0d3c28985c50d6612040e2801d06120adca8c8181066e039c0cb832114e21fec016828f2a6a17ec2628843108a178caca402d8a26167c3e0870d0fc62ccc016401d833a120415e835b2b6e48cc2ae801c838b0a9c2f68503012e155c17181870aa604fc9c789c9159e07644cd416b800606ec17481c706be078c162828303860714107816b0bb62c2c1b5846123520a9c518828e83c706ec174835f038a070c00183210a0600dc159818b054202ac43589170b6a0dac14741c781aa095a0e2c1c300060a0c0dd82e906be071456680de838b0c8428180970d520bd415341c3800a05320ddc28300970034025835e833350e4174418f8a3e0664ae581af031e07e461041a9833a17ec24281e517f607a40dc8323062646845df823717bd03266108ea7019201fa0ccc51f0e4e50c40d795f883271cc4add418d898a53a20c2c5f5035228aa0bcc2a5007e18441e4839a82e717541eb413b8a0604ea0b2d5ab067d002e38986a905c218e400541599a160c746c740fb899a45f205bd24d22f9023e28981a680c711bc8c6405f8142147c22a404187a207040f14035816e499a002cae900be001412b805f000a018c4c3804105d2140c01a8165011e0ac417182a70de62714147408f80c600d40028165011e0a9a067c18705c5023e002804105d20ac44c385f70b8a0b8c1078ea50aa61c640478485131d00d6002806300820ba401a835e8083142406740358a02018c4c3800505c60a9c2a98035051e54ec06a804080c7018c002833680c700140ac943905d2035400282a7000a0564a1c82e902ca060402f82752b4e5274107871901f60c2420b82b300c61f241418475051e1d743ed878b1c4103ee2818005007e03ec4c4828310da11d42f38269051d0596002835e82b300141af8159000a03540b24159800a0b8c280800502b205e42a98275041e54ec2658173051d05e600282a682e742b401a82e882b3001415380050e3205f428085a10aa605642e089190bce4ffc1904159800a1f040ac8275051e11d414182990d3a037a0acc0050641017e02f90448277143c33f405f82760c142038ae90bee146c00284e51eda01041af805f02e61f243e082b3051e1204795953d09f9017e002850905d22ba409d80410bee3db4182898709060dd419b82b300be0dc401f815880bf017c18284072ac105ce0028ae902e604ec28482e900820d7c2fb8179030a083c153805f060a) (ReplayFast.packedGroup 6 0x17b42cf80a0803300040628019000a147c06f80b50b1e0c142039431035e17ec24680cb019e0302069ce57072a3a6c0918e92819f11cca8a9270818b000428f80c48033000428f8019018b0bcc0d780ca813f027469e4099800201a498f84b6803302640008005003202d43fc809f01a6031406791190262000ca4d9123220e140463788f1224a05ec85f40cf8002147c06f8131019e13940009431035e4c9c011816f02ae075c0ec83bd0cd5033e000800d000a147c06f809f016a45f429b81dd286206bc0ec8023019605bc0b68777019e098c4d4872f0cfa0182067c0010b1e0cfca9787070cb204a41de90fa818b033c0738005016a1fe4069810500020e0404f8487018a55dc2ab87db29f20ea2082c001000a026406780e70702027c05a87f90032034c0828487018a55dc2ab87db0752154c81b410580021c3435080fb0702027c0988003035e402424380c503be0a44abb855702ee1f6c1d484b5006e0ff44fe40f98002147c3f189a30e1a01c465f40cf819e026604f8098819f001400c911901ce027c89180f9098a033c88340fb93ea0002067c0010262000c63788f10a1a124c2808001016a147ca1881af090e008c0f3852f019e16742c940f9800204c4001809f0032001488c82730ca2147c2c7830513ca14e4aa785eb264e50c40d7949b2012155c01180512442103c1ae80f90f120b640f99107097a14342b08d4f0266368c12c8c8c81cf000405a80d30a3e037c2c783951d22000428f80df0b1e027c00280b50ff2034c1ca87810e7a1cbc8ec9431035e1f542aa8099004604a45e5848103b62eea06fc00100ca06fc06340d3860a101a00cc00101a6147c05e80c70b1e2e4432680b5000a1fe400c80b6819f00340ba85d52b810066000851f018e03040658023172202d4272852f02ea05bcae093270032076c39887990cae04a406740d38002147c05e80c70046027c05a80d309ca2c04ae040d3800202f45c8813101f5033e00080052232027c0988003013241040919126818300049268538817b06bc000409f800206bc000851f016a027c5c880b98ce652d205ac0010a3e0bbc0e080ca813f000404f94308147062c050409f860a027c20380a2813f000439c80230a3e52d40d795c1013e0b14585869127c5027e00087390a3e012404f81af05ee1e043978017272a008c00292670a0e01044f887d902da1b7c0ed829100c2446472d84d11c79028e00080650046147c93385070b1e0e54131847d00820bdc0d7848702ea05b427b85ab0b5a076491286d923de1f643b283be814300dc366409f800227d47bf80012862141c05b80010a3e06bc06582dd29362924002826b216a443c88490fd2122144c281859f09262a6204cd10d00020c1420381af013245ec8874099800227d43508f7f0002526c2808005012e442485a8e7921fa26bc15280c510ca3a94817407d8a0a272a02dd11f00b601f4852405b8c22426a02cc05b0001015e94d8000807b1e4c18c8b10807715c45af402d805a2e041918b62805b0ca41938b5a80331074992400d8142000601d850700020034ac181c30076000400c8257001a0a0c11e953b06120a3c1038320803300f4000958d001b00b40008057000600ec00682e90032127c15383a300aa141c28e83cb061252d40e180b50a1a0a3c2cf88ab01320acc3f082c50902283c2db40198076000c00681c705d10006002820f00ae006415384bb017a00ec00682e90a061aac28e849f0a0e053404f8059122200042a582bf0f7a4604159400180ae006428e803b0d56083c15380bd09760534283809f00b224442868561001a0ba4281849f007a0a4400088f512421c942e481a50fc20f4c1f786d90f7a1c1c2df923b02ee1e7419b400180ae147401d86ab054e02f40a68507013e0164432800d05d2140c37e86ef000218dc05587030dfe060484683370bf6028c09740598a1a158447789030ab61bba00cc20f00ae00ec359803d05060a9c31c816b0032030405c80d30612033c0a6851b0bea52d4147878b0e2238744d889a900b2467c9d840cf817a00ec00682e90a06015c28782a70926025c283859f0ac24d5447888f510ce23f449085c30d3e172415987e3050a0a3a060c0bd00761acc0b5800d05d2140c02b82830c72143c1538493012e141c70187110e260a3c12b80d3230e2b7c18484ef029a0a142b082b30dce062c46240bd854e17b40e140b980ae0a0c31c82570e262c7415384bb1b8600ec283852d000a17ec14785b90385006602b849f0032193202bc0b900ae083a05cc0df0076213402b80bd043600ec359816b06760c3c00280b9047a54ec122821f041a0864103824a817b00ec35980bd02d5015e06782830ca200ec00682e90a0e00f428e80df017a000c00281c301820c2405a80d5051e095c4558057033a0aca060c0bd000600ec00682e903de071c1a7851d00761aaca38800d05d2141c01e89730a82159c16085950642482406082b30fba018c19b82a10c4d03765698002819f00f406795a701bd033e372802c816b25cc016404b898e000a01dc03d03320a9c05a80cf005a000c01b835f060a101c2818097007a070c2cf85ed02260acc240801d06120c8435382f501be07ec107836704a600ec0bc804b0bf60a34aca40cf816a0d7c06786a70641033e0e1803d2b4e037c28684930bda)) (q (ReplayFast.packedGroup 6 0x147c00c801b28aa14d400f837f0702121c0b9809904c6039c19e943912ae08740bc80c5007a01ac0ec87a0818b0ec41b4406b801a000400d94550bf61acc28f8535003e0dfc04c80e7043a01ac8768019287244443ed800500ae121c18284070702098c19e817912ae05cc1cb8cd30262000c01e83bf01ae1a3443d887f118e23a406280e916fe01c409f8c83190a3224374904280d7003400086b3003651542fd851f0a6a007c1bf809901ce08743ed94390aae00640028057090e0c14203838104c60cf40bc817319a60ea40308121077a1a3403580010262000c18287c3023e035c038887b175e2ea45d58935046103a62228470818b0f9c038813f188630f40ae8c3e807b000435994550bf61f6c243851f0a6a0dfc04c947f00ae001466985eb0262000c0d281d3039e0efc34680f901d243b4062811f00e200f207cc01920c226cc87140e980020064098800301d20154614830281d3441407c90fe8133000402b80050a3e0064098924d099a14ec05d81790132017a073c0010036147c29a801f090e0e041bf94550bf61acc02b800519a60c14203858f003240241318f8901ce044439a874704fe1ac4030805f02420ef4346814501d20ea2073c00d00020e04a2a85fb000a147c8d1846f0752018433b8121077a1a340734111801a00041c094550bf6001428f85af00be064c01386b10aaa018430083a902420ef4074c67701cf523c067c07f05b1007e00086b300ae0c1420380050a3e163c00c90fb0e721cec39e85af0d62017a00dc001060a101c28f858f0a12006c87d83930321006e02b8005090e006c00f85fb26321e5c060401f800204c400180050a12039c00d80691ee228fc24386b300ae00643ed87f9003e0cfc16c91c5019e3e24094812126d21a343e181331ad20f6c6a840cf80021acc3ed850900d204c451f84ff00ae00649268f711ace065c38b8f88803f00040348131147e09cc1dd924d02d63e2200dc0e70a12033c00080190a3e471407480c70a76121c3598057000a006c0e781a30222013416c833f07762e7400f401b800200648e280e90a76121c1c0837f0d66015c1828407000a04c400d82d9009e0cfc2ae86f7075a007e3ed80950451006e006801b0032471418284072b56013419f8c330aae19dc00f8be917e62fdc1ed8f7081d3003400d8487072e1acc00c830520120b6400f804d1866068c2ab867717d22fcc5fb844107b611a4af180d6819f000400c80e70a3e4714063838106fe142427384e50d66015c1828407000a163c0988003019e17ec0e981cf19a614bc3ed87bb0332402413182d9029630cc954812701d2187a0ccc0010702142427f8057000a147c2c7801902624afc51f8f71062a065c1d88087074d033e000851f018e14ec073848707020dfc2848057060a101c002858f026214e40cc81ad1996033c26641ad8002142435980570a3e14ec073848706fe0c1420380050b1e06b406787db035d06c604d812a835f00147c4814d0bde4a0a0d6c0010ce614e20ccc00d00021acc02b8305080e001428f858f003231440cc84b72382192401987470e661d0492a91ab01e2065442191a10f32253c3358f98833300340008c510a72147c3598057060a101c002858f12f612ac2b580330e6a1d0c3a381950c5607c491495ab0f3219ac084ccb11f41039e000800d090e0e041bf85090d66015c1828407000a147c2c780190262051c03f804f0212062c0ca81990066181c0f887470e6615f40d68bcd01cd06b628486b30bf619dc3ea81ac83330004084851f0032163c1bf81470d660e04182840700fe04c4284804f0316015c0028195090e03c42a181990bf619dc13f81ad87523e220ccc00106fe1acc1c0851f0b1e0c14203807f003203c43a38547021214ec02b853901ce364c25b418b801a1d0c3a080f11445039e243850900ae00140c5833f07764c64073418b80021424084853b000214e435983810a3e163c182840700fe121c1bf8057000a04c42ab8677099a033c04a8f890cd60ea4218959e8213000435983810a3e163c182840700fe121c1bf850900ae001400c813100d2114c0c58b0b067a066406183bd147e155c33b810903c24c6421881571f1104260008509000a147c2fd81d919a614bc602810909f5066600080690a1204c4001833d0186079c2978a3f0aae19dc5c480711915062e00080690a1213fc02b82730331039e3fc866b1f11015e000923f060a101c753841129e2001428f858f016e139c02b818b0c961d0407387f68333000400c813100063e1c7be8f3f1f06124c28788ca832f3e7c7af8f451f1a0a8c12d4191800238bc28f858f1c660e520c5c00105e61c120bdc07116f22dec1ed8b84807b00f45c241798002364c30291d700bd05860c182a302c105d600086a100d214943f1870d0be233f20b7cb91000105b6990800082d722840b58dd3100e373a0b5c801102637420abc7d70622055c40e88151b2d055e1888d99104638820a6c7291009049ead5835910790496604807316a1024e0008131000604140a68125024e42dc0499030824f00dc249859f024e143403e90bc829b04148168f7d012642ca0a5cb4d00e601d45a34133990e01d46bb41259efa3e040938f86820b00042808131000644642cf8f89220e0a4c89240e78bf60302062c3e107f20ffc1f68d3e816b) (q (ReplayFast.packedGroup 6 0x28416e81a5217a1a9c06b40998002044402b801b003a00d40c38131000600dc053951b016a219404c9104814f006c28290bd0d42029a05ac0010222007418284070a3e163c00f800500ae006c09390fb077a00d405085130d42061c28281310006034c05a40a78002006c04b8131000642d409590b28143000428986a101c2006c0c385a3027a14140988003006e4c845c882dd034a072c0e980d7260e042c85a89cf13b6220c2c280fc806b000418284070a3e163c00f80050036049c87d83af02a2121c2828131000600dc00c911720c640c4350818701c202849908b91216e0b740d281cb054a03e40af8dbb21260f04ab690e4803b00040888057000a04c40018019003a00d4884911720c640c405080a71721028635080050032006c83191090a0a43fc249850f0002006c04b8131000616849c892da806b000400e8305080e147c2c7801f0222001402b801b024e43ec2828131000600dc00c803504e6402414884150156219404c80a120be40b405ac10121f902860008131000613140b1814a81330004477801b0a0a00640988003092631bc286906126e242d2049d06b21da54a485f40358002007418284070a3e163c00f8111000a015c00d812721f6121c1bf80a5003204c405a809303d2079c0d28035173a4f240a380c10862013c421818b032900d600081110036006420a80570262000c01a932105ba02648359111020240e204cc0010b3e006c09880030bde08ac3e089190142254415280ef217900d6088801b00ae141400c8035122223bc04c86a10a26240c0d38f7920d5026600081310006443c6379104806b044400d8057000a029401a822b0209024e00080b50222006c00e8019082a015c002851f0262000c01b80a50bf60264a5f81cf01960b74049951b019e041488f40938036006420a80a5012642e2067c0010262000c436886512a223bc0ae80ef18de443a04cc0010132001402b85fb058e044400d801d0032105418284070a3e163c00f812721f6121c05281310006051c0a5804f0c5e0eec95f81251262016c57d8cb91096106205ac0010222006c00e8019082a0c14203851f0b1e007c0028057024e43ec24380a50262000c0d181e90bf602640a582670c5e5754092805b15f60ff405a409980020c14203851f0b1e007c088800500ae049c87d837f0a5e026200ec001060a101c28f858f003e044400280570036049c87d85050262000c01b80a500320074083807f019e575421c84cd015654d44358133122e00d40ad85b50209049e000801b0a0a025c00c8131000639e47408e8d1cbe258c350812a819f000428f801f060a101c2c7801b014a0e040679008820f000400e801f060a101c28f858f003602949058d9100fe041c16c9008820f0004002801f00ae007408387f9060a101c6c8848700360294905851f0b1e006403f87db05b2471419f83bb075a08a2083c001060a101c6c884872416015c00f80050a3e163c00d80a50bf62e7403f8494803b0004088801b00ae007c1828407000a147c2c785050262000c01b80a50032013400e8439022a02ac43288ef024e43ec1bf826706b2059408382ff0bf654d406089ad099905960008305080e147c2c7801f000a006c0988003006e141400c843901562194477812721f6121c1df886d12a21e543cb833d06820b740a28163026631bc0ae4163800252fc628415da20e03bc88241458032418485a952921c504ce00081310006006c01b865f222d049e0008131000639e47408c6f12c5041e026848704ce1f1c1df91990dee041c27041118002044485d801920ce01a491f9121221a2e440d285252bd2163c905801b0262000c1828005080e445409985130d761edc2fd9035024e43a2099c001060a101c0888d91000a2e440d2852500d257a491f858f2416006c00c8131000644348909067222a42ec28986bb0f6e40d400390e88223044400291148223443402b8110824f4684aca4111a242440c0008131000631bc47881110b46049c27f8d852175049e0008131000604442d18699007a448a088c01920cd042e44a801123d104260bf83c30366058a07cc0010262000c00d80370515035e00081310006006c01b82a52a3621b443288b9112a4e72069c00101c2006c0c385a30262000c02a8493006e025c6d8890710ca227c4298287258d03163a4801a806b444c88d822b223d006e02b800d0002035c00d9439018a087401a84870a12001428f8f3311aa1f6c2ab94f90752448a01ac001003e0c14203803501ae001406294390036147c2c7813100063644069839321f5035e06b801b1f09035e00280d681d3215442c941f186102e628f80b881af000406b850728fe0bdc7be8001006a04c40018f8101cf167c4248f8681af000428f94b502621334000851f296a499c2c7801900d2482c5c893212bd201ac71784b7026e25ec98690f90216121c39a82f7297e1e6406b82c102c9035e006800124ce147c00c81d305ee1d1c39a858f1c5e57a487c84870a0e04c401586310066013c274811b2412021c0308108806b00d406b80051f25035e06280350036001489440c5a496000201ac0010a3e3dfc01a801b225e3dfca1c801b12ae006485090c520ea40f4a66821d21d101ae2838178807b08e4000401b8036007e000851f1419006e00680010d66015c1828407000a) (ReplayFast.packedGroup 6 0x3403142338012091a010c00d0041009e00680268463499c000422b9262000205dc0bb0001052600481488453003419c420b801a082a10fc009146908760049484843700244fc8000843300249a94217801a235210ac00906d9083e3938000841b002422142098012498a100c0090ab107f600483a083f30bdc00041f3801a12820f8d455000107be00495208287050c00041e3801a09020f0cf770001071ea188000838b127400041c3a44200020e0c2eb000106fe00490ca837b002486d4087810e00020ddc0090de506e661080008207002408141b5ab9e0002040c081000106ceaf48000835f55dc00041ada92600020d3d20b000106860048a330001066687d8000832f003424d4195930600020c9d24d0001064690280008317003424c4185a0f200020bfc7a1000105e6993800082eb514c000416b834200020b2d4bf0001058ea16800082bf0034248415d801a11ba0adcea70001052e4fb8000828f4ab400041459fb60002099d19b0001019e033800080cb019400041318a560002097c00921ad04ae0048f68824f00248684125801239b208ec00921a5044600490208217002486c410780120bea082c00920a9030e061800081ff002424740fd8012435207cc00905ad035e00482d281a7002416a40cf801242a2065c009219d031e004827a818b002414040c1801209e202ec05d000102e6004827c816b00248424033801a00ca053c0cb000102860638000813314ec0004093836a000203cc1b9000101d6294800080d7149400040698a3e0002027c069000100f65ad807516f900ee01d803d009e326a030c19d0d95013e2bb8ca280570004004802a807700ec5b0403d8b0e15ec64c403b80762d7201cc0090e5500ae61b926f0665007e0008067046e14ea00ec00d0002118c09780ca8037130c00d88151012208c6d0401b8036204440e8e26803736744018d9e80330dcc0c2400f8002001424e8ea7250e03a2004c009216a00040048305080e001400d85030262000c01b8019001e4c840158d91028e0b748308dbb21c5003e00490fd003a003c00f826b0072143c3548009000a006c28180610032427c0699048801f0004098800300aa124c00480050036140c0308019053a03147529071001e219201cc00100120074524910e803f013c000400f8002002400d8503003a292404b801920da41dc1ce905080130034000851f00320074283801f02e6006c030818701e652d425c91870bd604c40018037014a04fc2a980090346073c0ed82c5018e2c2c028824900f200e442e834d001d002600080610aa604c4001813f003e0c14203801b030e03cc00e851f296a12e42c79187006e024c3e880090132217c03c8249007a246c4378ea505220cfc24381dd21f6251c5a7403d801a000400e851f296a12e403085530262000c09f91870bd60264486859b000a141c524803d11aa006c281818725da01ac2244099800201840988003027e154c00d8187012603fc1a6801d0a0e00f400285030a3e461c2f58869122a3a949768449052244643de87c524564392049c00d000201842a98131000604fc002801d0a0e147c524803d11aa006c2818187296a12e48c385eb110e221448a890b25da11242cd806b99224462030c00500020c14203851f0b1e007428394b5003e01ac03082c51616402434890fb0dba1a7c000801b0a06025c09880031cf23a0417a896280c30004035801d0132292400d801901420184281901d202a40dc81386c1201d0186000801d0a0e147c2438273067a0b74804829107020c14203802b007a007c2c791a100c2077c0d280010036140c0988003006e006421c80ab10da219445c81450126029c83f90b7115642ba053c001003a292400c80a7208e47cc83440a78002147c00e91870bd604c400181a10b42085487240618002006400e85070a3e52d4524848704e60cf40bc9009052200f400f9187003605dc0e780c70046005c05383650d2e1b540309119220e449487690bf20d614343db40a780020074139833d05ba147ca5a91870bd6141c0988003003600dc00c83bf023a1a342a688750db21a7c2818751209e03e482340a1801a0004035801d0a0e147c524803d11aa006400f817301320c14203858f230e006c87d87850e5e1ce439e87812aba1f641b185af08aa028405a811b039e076c05340b5801a000428f8019003a141c00f8173007a461c0ee81d3014f08a406586cf2b21028672a8e5b1c9622ac726406b80020c1420380990056013e05c801c80570004006851f0b1e00742838019005600f400f94b5230e292400d80a5026201a4a3f8d91297e4c845c880bb06fe121c03581d308aa12dc35686af12f64c342b580330e6a013c318879909d2046c3ec934900c232c488f409980020c14203801d05820264ab98d908133000400e826b0171015e8be8000806b0544428401d8222015c00e80350132167c0008019003641a43509061006a0c14203851f0b1e007c002812721f60ef42438505012e04c4001883520be2e440ba81d3263241aa04cc0010222015c00e8035060a101c28f858f003e001400d812721f60ef40a884870a0a025c09880030b46026481790370d4204ac8168b9102ea074c98c9038813300040888057003a00d42d18305080e147c2c7801f000a006c09390fb077a061c04c93211722)))) (q (q (ReplayFast.packedGroup 6 0x1b203dc0e51c6501b635393a519d223c49ab405ba16a418408490e280ab053c04b40158a12066c07d805b00d200540368055002e010c05081a5203a42d435d904e80ab142402a406d8a12066c07d8005017201b480e90b5216e140406e401581f6001402d850901a2005479680ad02ee03ac03d809d0b3e1684831409d8a0200dc353809d2aaa02c42df871b122244644d7910681631404aaa905327fd005602d80d10a12066c07d8005002a010c02ac0b10a7e035a00aca09002a423c80a90910246424a00ac6a7013a07ac28080152212418481790fd0b3e0384249850d00aa33e200ac0152062403c0d8902c802b037483190ff01c24b6c2498055002903762a981230bda167c82f817d12590346284819b01f603f40b6816f01ba0b740d280b901764c0445a88a7053e40cc88586bb20c902ee80a90470d76424205cc5091e5a059402c408b8412072c044406d8a123cb4034805d00da028202dd0bb0a12066c81a805b01f6022c874806902f6443483392db02d6220a059c147012f0514044408b80d20174050804328ba01b60e7805880b7016c021853e80b701b40568a09006e1424034817b000a53e42ab818b0a7e067c07d817f002e02cc0d28079013206140b982dd049a07ac02d80fd0456022c00f8209017205a48b0897308fe0164345801d086e17ac06887bd0d3e4bcc45a88b7114e245c0ff844901ea40d2045cbbd1932022c09f817d20e9022e81e903f0ac240ea02dc09301f61424045807319160d5402d8097017615ac98e805e80b718bc64e850900d225cc00e805b00b2327c65081d5101e31fa0c5c06d0aae53e401b80ad031603f40b7808b1b662d740e98058831701b40029035221a44540919102830b406485086bb209505ee10682910a1246d4059803702f6067c83e417b841a0a4401b8509016605ec14a819f21d105ee1068291006e142405991b52106067c2b1417180ba0282006c00d019905a61d682110171059e0e7945c82c7007c11c4155991201c45c34117809606b201cc117009a00e208bc11b022e0d043b98203007303e401c8b4882570df41bd8106811b011c0958127011904ce034805d026500ae104802a82a708bc5da40c580ba0114050813301830234117800280df01bc06240b980de0302045c06f0171000e0458002811b023400140898112000a048c0910005053e0aa8002828f054c001414584da000a0a0c277000504c61328002825f097c001412b84de000a042c0850005020e0418002824f132c0014125829e000a021c043000501160228002808f011c001405d80ba000a08fc7fd035501fe1c0807e801f1ff400740d98dca036208ec1310d09009e277802682130a94084411382fa05a2088c1312291023e0be825c8043008410b407580ea023a085c5ed1851038e3c080e2808301041144105855a00da081c77b006d040630d803681fb07ec0c640eb80d23cca072c0d5006d034609886fe81170174045408d80ba0232044c05d0111033e0c28002819702f40b840bf84aa00da035c04f00d612da05ac1a71ce9025e03480e4804300840a0409582f6047a047c5d10bae062c053407d99960254053407b8bd6016201bc00500f6240c477811d024e17b401b80cb18de1c9400181a5028d00de08e81270bda02d4095812500fa000408281810a06025c2cf807b112a101c0b795a7034a000c0088037011e04bca228113021603240df407d816a04ac08e859f00f622540348111030e01f408292f7034a05140018101024d01f608e807b11de058c0e38003009e01f205ac11d00f623bc44a8069287203ec0888105045a06940a2816f000601f60658c6f024d01ee4888865024a101c09380bf0256140c03d8005023a17b42cb811103f200040de81050b6a060407581bf0a9a01f400180370156034402680b5053a033a068c407024a244409380bf0256001408e8597022201ec0fc81bd0b6a06fc2f68001020a03ac2a6807d033a167c0688023009e4f540dc823281a3101c0928911024e02fc0958005023a165c088807b03f206f42da81bf0bda000408280eb0a9a01f40018069014202640d981a51852032c0b3821a80fb0674034805d032a053c02281b3003e034203dc18f017e04ac09389110b2e0444097859f0bda0fc40df8125080e0004064819d020a042c0c0929f0a2606f424285fb12ce273c03d807d019d02fe0938911020604bc2808005023a08740df806d022202fc0be80fc843b001408e82b528720442081c103031f001408e4103805e24440fc81270bda06f407d87c528720874081844882cf013c488886502ce04ac01b8503038e041406781812476546c05587bd025e0a442a54167824e220ca1c80fb02224b6c082408f80d2023c095802f235e033c05a829b02d603f607d8104811f240c093889502de069456680fd009e17142838125080e01a40fc81c7037a0074082878b045a0604088808f021606e40e2908d276e054411381d5039e10642d8880f1871004e009816680130b740534001800200240c741a983520002003c0070001038e071800081cb00240728000801b00342ea4173801a05ca020c041000105060a08000831b00240c6800084730024199800080bf017c000407f80fe0002064c0c9000104660068118819b033400040498092000205bc0b7000108d64f2800080c7) (q (ReplayFast.packedGroup 6 0x1c61938329190d018e3fe81210e6200b40f8807100ae001407287c11f0a018c566809c80c700147c08f7f0f0202041aa8f7d00c6039a038c06900ba04cc05081c7039e18d2016c7670e621ff40908781006e020402b89a9005a0ff4020871b0e2a06ec89080638f2a06e2020c1091b3100b60f880050ffa01a400e8037013a4fa436c80cf159a0124020802d012a074c0ec8bb502fe0512016d0e520b6438c2d180dc800f1ff402f80370062299c3cc83bd0776001c0168057024e1a3403193e9025601c445d4063802a03e2003c7fd14ce0ef40d78031007a0dec1be879902421e040028069003a017c04081f100ae049c3468063000e01fc1d480e50ced018e1bd93e902e604ac07a843680bf00c404087fd00c61e043b2897916620eec03a80830a0e017c0f8408386f60df401b87db000e10c40d7810f176901d6034803d0a1205743ec406380621ff4034800500c61ef43358139007a10c420d842d0262017c36b852f04fe01d4047946d0105023e01b808100d21ff402e8085014206cc08780930b622ed405681ba8107039408988811f09017e3fe81390862106c098842d007a17ac034800500c61ef401b808102ba015c01387d505961b44105805f0e7a1d1c94a808301ca3dfc79f8f811eb23d3c04782071e5e3e1c08d81510371020e01b806900ba04cc067804b010606cc088810f04122ed2013c1390862106c098842d007a1ef4002808100d21cbc39a876f0fa6082c34f811301a604340134113800a03947bf8f3f1f023e14280811303623cbc7be811b03a605ba09cc00500d21f6c95592090a0e082c0ae80fb038e1f64027805d0e5e03940008f7f1f023df40918f2e812b00dc016807108ce0254497880102a903f611887da80eb1cbc39c87d480e726a429c40639fd21d8c053403d859e0052018c0690062455475e8073002e035c07e4031806e0014031808100d21ff401880fd00ea1e0c03e801d02b606e4283852f0fee0dfc185874323461bec2b581b502720eec01e4139827203947bf8f7d097a081209cc00500d20174042814f0142071c0fa81a501a2443203ac075006d03f601b800500c601a43fe80fd02b601f403a40fd806e0014031808100d21ff407e815919ae1e0c03e93f5064606e43c683bb18d103f607e881d1032336201ec3bd007903f601b800500c61ff403a93f519ba0ca468a407599be0ca468b4031800a020403487fd028601d423f83b707660eac1da80fd027204fc01893f506a500c66368b73199e3464038859100aa026c0189090827f001403487fd243a0ff4283801c827300dc63483271a0903f60ed81d5027e028203ac0690286001403180810ffa01d47198f81033206e42f781c100fa0754685407580d2050c002806301021ff4072805d0142071c0ea81d1039a01d40cc81b9003e01f407e8bd680eb1e043c181391cbd018e03a80630ffd051e00280811c663e040dc87e31f0d051621c8f3f03063dc209fc14300ca019c02e80e51c6606643f4900507660ed47b881c9115a2d22039c06922aa3af400b81cd0141018e034807302861ff403181cd0852076c0f080a70fb64234083413983021fc2031c07500d201cc0a180810ffa04e43ed80ff042a080490488410a0e0ecc0318e9d047206843278697016d04e603a806900e6050c3f0847f00f607541a9407b810201a405081e102fe019402e807b072903f604d80890086043a03ac06900e6050c04087fd0f020edc07f819900ce070404c81c7039a0edc35e812114ce10ec398844c80e701cc03a8c6b19b20c8c01b407580e6203c6328327006d01ce03a8781010201a400f83bb00e601740a580a080e701d41dd80730d2601ba03acc4b101501ce0728037046a015c2838f851efe1c6c67384c1097a3e0c07e8f7c807b024401b807300e20c8c01e407396b201cc6334021803a01a4010807503e104c605e8689032202f427680a0821b01540dc4109864632f207ac1cf014d03be077814d103a204471240ef829a366c4018d9881c301647c2400d801a10ea06ed0ed21ca43ac34c90e0806300c481740d19efe41848849475205d02b60988141072902760348057003a064c0948099276e04ac92b409b808a0494044408b80d2017405081b30266010c045945c810b011409280028107011409280890236007c1d680c680ff0204034955d0aae01fc0cc40098d421f8c289809b0b4623440868951034a002407740818102020c04e943901590206034808101a202b402e80a102be508420381cf039a14e409c8085193e0ca463f40d181020e141c1806900b200540e780d1014e071408340d7839e0282068c7450e96001407d85ae817346bc00a40b18d66005204ec05d008a057a041ce770aa6393a040c0812872570c056804481030de41c380690102309c02e815f0142020ca1e40818e6e0de4040879f14ce54d407580ad024d02060029421080e1d2c1c3809d010202c40d280b900b207c45e584ff0a0e3dfc74b8e531d2a2d9c73040b9800a1d143a580810b5e1cdc1a383450bf60754aa884370faa141c368805e816301a40bf80a100ba02b60728e2e813b00141c18379013a17ec05680ff03bd02b63a28737070617ec0ea87f70fb204a4747409da8421d2c1c38bcb1ced01be00f806e812f025c7344055808e015204bc0b51d0239e4249806d8a1a) (ReplayFast.packedGroup 6 0x4432003c06908ca001ca1c850901f6003400781750972004400981e703ca028409e819f00a202e40758003006e40e483590ed01b6426a009c1a5000650e407d800f002203ac81c91110d7641aa008c015211a022a007c00300d200142fd90392222446483591070456155c0be81230ac2154c02e80d71821003600180fb0a1250e40b781a500b217ec0b29039222241ac05786bb0085001e0018037010200147c48e331f0207e42fd80e1000e013c0b781c7034a3cfc7bf85ed001a3e1c0fd8f832a6a3d6438c804b02c21aec7b880c91e5d00360b781a502da0b74280859f006e020423285130d42003c191800c801f144c48f89490b9606dc2af863700d5003644b84db0022285c0bb8660800f000c7c485fb03f203847be800d1e5e001c7bf80031c66000479f80051f023e242f68c6f021623c40d2891300c20f347b84007800600347978f7d1f1217ec0fc80e10a0200147c0859f1c6601a4232805d0266049404d8f7f000e028411581e9046e021c2f68561123e05dc0ce8d5b122610847b8400d80063df47c485fb000a3e0403480f31efe08ac2ab867728b1001e02e8f7f0e020282001c003000e00dc0bd801d296200bc08183e8800f001c007800305221b6c0bd400780060a448da800f00d21ff40bd85070a9618a431280070042004c00b80470442026405082390256008c10081cd038e0032011c037001e000c06a831b028e047a010c7fd000605ec2838007001e0a442a58069003e491c11c805d00de0ecc094401380d2003c001829102f6152c3128507002602dc11c401380d2003c001829102f61ff428380070c42189431491b500ce0e441be81c103da0264019879b044600a4009810f0252073407440138ffa000c0bd8507000e003c148854b236a0d6c40681450292041410f8324801f000c0078013003b00dc080907f052e3d3a009c7fd0006003c0098005052201a400e81c7017a032c027802300ce029c0bd804914e2041c2f2811d1d3900763fe8003001e004c002829100d205ec28387cd003a02840668021004a07cc0f885af03aa15240cb8432804b000c148800f02f6007404c8069014206cc01080371d3a00ac104804d044a043c9068bb48043141c0e781f0803b1ff4001800f002605ec3e685070522009c010801d085e506431280b680430174012801700461f7caf580350041009e02e842308fe506493680218c4a01ba00ec10f00ba019c01b8003052201a400e807901860f5c5e48433010e0354719401d80ba019405381df089a309c1d7843280270a4403487db0512141c0ae91ef23f6014c112941902c5003e1488069287246d48aa80fb1d7a005c021819f0142069408180ba800f01a40104003806201a43fe80050006050c0038557001e10940e681d703b603fcab880a1038603f41db805d129e442487185ef0825003e0038557000600dc002803101021ff401c8009002600b400e8f7f0cee1c6c38a85f31826006c7c3850701c6071400787ad084e009c3ec403982fe075402c402d800e155c00180050012004c33b8c17003b3cbc0408069021e06240e380df1ee2019c3f44013800a001c0048003006e00c4040850300264424817859f0bde061c07b87c50f82438c00d847f059606e484890b501da443a009c0070aae000c01b800500d217cc0099031030e154c60980d503aa05c2009c5f30a0600140038009000600dc018808109a2004c81a801d08fe103416581b90262405480e9037021e03b200ec59f000e01a400181430ffa03fc81387c5014622ac02a9014802713442f98005000e002400180310ffa1acc3e094b7002611fc07c401380d2050c00280810ffa06640dc81c100fa40dc0ea939680133a047198e5109a239e2003c00300621ff4034814303de50e400380090d6652dc009801d081a083c01687810f0638cc72f81810cf100b623f943900d2050c0408199003e07040e880d3023620bc026877306810076a1c81ef01fe0854ab8837f076a000404d81450071004ea1c842501f100263fe8069028607bc0038013084a073410a8009014d004e3fe8069028607bc003801303a20ed403d401382360724aae809900130b74a1c8037000a02043fe81f10a0e445406c9121019203e2003c1db03aa07740e480a0800700c402f800709fe13942838509003a000c00985eb005a05e400480e51f09002601b8005010201a43fe871b01ca38cc7c0821f1e7e1f040648b2d00123e1a016c0070062017c00185090a0e001400d80e5006e1c6c2ab86770f8237a200dcf85222a44342689034802700c402f80070006141c00980e501c1004e04087fd000a01a401b805f003a004c03e87830372001c28480310a0e056c3fb8743234603e406580c902ae0ef40f381a500e60dfc2b580d1064600ea009c7fd0025000e2838005000600b2009c01b064601cc009402d8ffa14e4020802c800701a402e80a10a12141c001401d800e1424283805f006201a400e805d014200f4001c52f03a6000c02380d2807b017c003801d006e001401e87fd02ae00b40398070807b017c0038507003a1ff401e85391b12010609381ba807b017c0028819005b01a402e81b30ffa055c29c80ef024e1fdc3988798803b1424283803701ca0abc7c2400780be001403487fd003a04a43fe805f006e00c4003802d007a015c4d480630082))) (q (ReplayFast.packedGroup 5 0x4c7be84930a1a1be44a5891e8027005c00780390002000c0088e33022e012c0da8137294215ac02b805300821cd43a380470cee18cc00981410f2e53fa009c0111f0a00dc7c18c471b2900460fc8003801e000400b80030026010c05c8021005a015c0938027009600cc01d8015004a206c01581672119000e00b8001001e00b401d800300420234023802700ae12e4025803300aa0114015800b0049000e026800100760aa4281803f005202ac4328903000a0044001802f00621be4042804b006500a60038181038e00a2026c1a5002d012616e800e8073001c01c4017800e005a007c0010265001e02e8001800a00dc06a8007001e0002003c037000e1acc06a80151efd000600080070a023e047be809f1eb1000601b804f038e0014026816f034a05b416e80d5034e001c359800f1efe004c7c18f811e7e1aec05f87190bda3cbc00081151ee2008c45f83cc800317ec242819d00920002026c0d5000e1acc2629535002a004a007c0b1000f001c072800f03f2004a007c00f009a2b3402c85fb006501368d781f90042009c00294390099015e04080c080a701a404080c480a302040d4400380064462026c00300ed01260408660808b02040dc40418102543201ec08103c500ee00181bc807301a40d940358102052a000c001190100ce00191068063000c81c402f80064442016c0031d2100ae00191248053000c83540278006447a012c003217d008e000832a8043000c84d401780d20282009c0031f11003e00181f922220014a1c9119024640e2003c0e5002a3e12000c003006e001c00780170002004c81c400180063a44002911900d2000483591110302008c48180e500ba0214050804b0041008e281803712224bb42a680d500d20174092809b0142046c00f8086802f000c0078e91000e020403480172072067400090ed004621942e180e52136017404d80550142007c0a54023800641ac87681fd00d205ac85f4021834a1be48834017800e003c01b8013863a0046001800522321344888400f800e029401b846503f2003c008817b002e0c8c009401783f201a402e80a102f6072c0d281c70bf602940028085033a012c1158017003a41842d0805a803b01a40028085009608ac04d801f008a017405085fb03f20204054814b00aa0eec08c894f28da211a00bd115221a0034881856101f233ea009c05d038e068c2ab80690142072c0d285fb03f20204002800900360344009801f02960eec1098431108d004e03480910076012c115401180d2003c02e80a1038e04cc2fd8007014a00dc040800508ca07a4092810f063a00240a9400f81ca001a006d1150bda) (q (ReplayFast.packedGroup 4 0x240058021000a1414007400580220054000800303ee00dc002801b001a005a007c011009a004c00a80010006002c0fb8037000a0024010800f2126411c90f85ed202a005e028809b024a007c00b400f802201240098015001607dc01b898910da230445c9301001e42e200bc2190039003e0248719049e008a004c00b07020e44063800100220054002809b03ee0022005c013009200840058505004a009c00780b51cbe12ec2d080970006004c05a85f5003204ec746400f801e00e40008015002e004401380470126015401a803d008204bc04d808901e2043c0e58735025a04d2013c00f002e012400080130042002c0128505008e3a1483280570b4212e402590b92202124c036800522250096008817a801700440bd8011223600447448037002e01340078001002600440238057009612e483391030a0616844bb9035016642ec005804522410086008910b004a4434008817b002e003c0008013009a01242828047006e39e483080570302168425c804b21fa124c85a800b276a443c2868021221100960248013221600940138505006e42448308719007e093c0c08023232a02aa013c011221900960098011174d004e00280128043000400185f50a72049c00c4013802a004c7c0401580220052009c011009a3e14280859f1efe) (ReplayFast.packedGroup 1 0x8007038d00060018001000a049ca9a40058002000c00a85fb000a05dc0a2810f090a04940f440058026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39200 : (runProg 6 (evenMask 217) (s39200,get4 s39200 0) p39200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h46 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3266,Z7143,(R u1 Z3 1)⟩,⟨Z906,Z4242,Z906,Z906⟩,⟨Z1520,Z5146,Z1520,Z1520⟩,⟨(R u121 Z2519 121),Z5840,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z181,Z3399,(R (R Z7494 u85 85) u108 108),Z181⟩,⟨Z1040,Z4460,Z1040,Z1040⟩,⟨(R u80 Z1646 80),Z5366,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2675,(R (R Z6552 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z484,Z3665,(R (R Z7737 u34 34) u98 98),Z484⟩,⟨Z1199,Z4666,Z1199,Z1199⟩,⟨(R u46 (R u37 Z1913 37) 46),Z5486,(R u46 (R u37 Z1913 37) 46),(R u46 (R u37 Z1913 37) 46)⟩,⟨(R Z2854 u120 120),(R (R Z6829 u34 34) u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u46 Z680 46),Z3888,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1382 91),(R Z5008 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2233,Z5723,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6996 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3282,(R (R Z7228 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z929,(R Z4300 u120 120),Z929,Z929⟩,⟨Z1538,(R Z5174 u120 120),Z1538,Z1538⟩,⟨Z2574,(R Z5869 u120 120),Z2574,Z2574⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3452,(R Z7549 u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1103,Z4516,Z1103,Z1103⟩,⟨Z1773,Z5389,Z1773,Z1773⟩,⟨(R u37 Z2703 37),Z6715,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z511,Z3754,(R (R Z7766 u34 34) u98 98),Z511⟩,⟨(R u8 Z1217 8),Z4700,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1995 101),Z5515,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2883 u40 40),Z6889,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z714,Z4098,Z714,Z714⟩,⟨(R u27 Z1400 27),Z5033,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5752,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3103 u108 108),Z7033,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,Z7289,(R u1 Z43 1)⟩,⟨(R u91 Z979 91),(R Z4354 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1554 27),(R Z5204 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,(R (R Z6129 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨Z326,Z3550,(R Z7601 u85 85),Z326⟩,⟨Z1134,Z4564,Z1134,Z1134⟩,⟨Z1838,Z5416,Z1838,Z1838⟩,⟨Z2774,Z6752,Z2774,Z2774⟩⟩,⟨⟨(R Z587 u16 16),Z3814,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4728,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),Z5588,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),Z6923,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z764,Z4144,Z764,Z764⟩,⟨Z1447,Z5082,Z1447,Z1447⟩,⟨(R u46 Z2354 46),Z5778,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u46 Z3172 46),Z7063,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3355,(R (R (R Z7355 u34 34) u98 98) u108 108),(R u65 Z117 65)⟩,⟨Z1021,(R Z4406 u120 120),Z1021,Z1021⟩,⟨(R u91 Z1597 91),(R Z5308 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2655,(R Z6266 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z411 1),Z3614,(R (R Z7688 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z1152,Z4616,Z1152,Z1152⟩,⟨(R u101 Z1889 101),Z5464,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2804,Z6801,Z2804,Z2804⟩⟩,⟨⟨Z640,Z3854,Z640,Z640⟩,⟨Z1354,Z4945,Z1354,Z1354⟩,⟨Z2175,(R Z5648 u120 120),Z2175,Z2175⟩,⟨(R u57 Z2955 57),(R Z6968 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4183,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1504,(R Z5111 u120 120),Z1504,Z1504⟩,⟨Z2430,(R Z5803 u120 120),Z2430,Z2430⟩,⟨Z3211,(R Z7111 u108 108),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3270,(R Z7157 u108 108),(R u1 Z9 1)⟩,⟨Z913,Z4256,Z913,Z913⟩,⟨Z1526,Z5151,Z1526,Z1526⟩,⟨(R u121 Z2532 121),(R Z5849 u120 120),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z188 u72 72),Z3417,Z7509,(R Z188 u72 72)⟩,⟨Z1063,Z4470,Z1063,Z1063⟩,⟨Z1650,Z5372,Z1650,Z1650⟩,⟨Z2682,(R (R Z6560 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z495,Z3716,(R (R (R Z7749 u34 34) u98 98) u108 108),Z495⟩,⟨Z1203,Z4676,Z1203,Z1203⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5492,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2858,(R (R (R Z6841 u34 34) u98 98) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u46 Z690 46),Z4050,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1387 91),Z5012,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2237,(R Z5734 u120 120),Z2237,Z2237⟩,⟨Z3052,(R (R Z7000 u34 34) u98 98),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3288,(R Z7241 u108 108),(R u65 Z28 65)⟩,⟨Z933,Z4314,Z933,Z933⟩,⟨Z1542,(R Z5179 u120 120),Z1542,Z1542⟩,⟨Z2585,(R (R Z5990 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R u8 Z262 8),Z3495,(R (R (R Z7568 u34 34) u85 85) u98 98),(R u8 Z262 8)⟩,⟨Z1107,Z4528,Z1107,Z1107⟩,⟨Z1791,Z5397,Z1791,Z1791⟩,⟨(R u37 Z2716 37),(R (R Z6721 u34 34) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3775,(R Z7824 u108 108),(R u91 Z541 91)⟩,⟨(R u8 Z1221 8),(R Z4712 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z1999 101),Z5542,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2916 57),Z6901,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,Z4114,Z739,Z739⟩,⟨(R u27 Z1404 27),Z5045,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),(R Z5757 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),(R Z7040 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R Z7313 u108 108),(R u65 Z66 65)⟩,⟨Z989,Z4362,Z989,Z989⟩,⟨(R u27 Z1565 27),Z5214,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2642,Z6134,Z2642,Z2642⟩⟩,⟨⟨(R Z349 u72 72),Z3568,(R (R Z7617 u85 85) u108 108),(R Z349 u72 72)⟩,⟨Z1138,Z4588,Z1138,Z1138⟩,⟨Z1854,Z5431,Z1854,Z1854⟩,⟨Z2778,Z6759,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z592 80),Z3820,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4906,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2109 121),Z5601,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2943 121),(R Z6946 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z776,Z4155,Z776,Z776⟩,⟨Z1470,Z5088,Z1470,Z1470⟩,⟨Z2403,(R Z5783 u120 120),Z2403,Z2403⟩,⟨(R u46 Z3178 46),(R (R Z7085 u34 34) u98 98),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R (R Z7360 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1027,Z4412,Z1027,Z1027⟩,⟨(R Z1627 u16 16),Z5320,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2659,(R (R (R Z6412 u34 34) u85 85) u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z441 65),Z3618,(R (R Z7694 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1164,Z4626,Z1164,Z1164⟩,⟨(R u101 Z1893 101),Z5470,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2811,(R (R (R Z6808 u34 34) u85 85) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z647,Z3861,Z647,Z647⟩,⟨Z1358,Z4957,Z1358,Z1358⟩,⟨(R Z2217 u108 108),Z5670,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z6972 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4188,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1508,Z5118,Z1508,Z1508⟩,⟨Z2434,(R Z5812 u120 120),Z2434,Z2434⟩,⟨Z3246,(R Z7121 u108 108),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3274,(R Z7181 u108 108),(R u1 Z16 1)⟩,⟨Z920,Z4268,Z920,Z920⟩,⟨Z1530,Z5157,Z1530,Z1530⟩,⟨Z2554,(R Z5853 u120 120),Z2554,Z2554⟩⟩,⟨⟨(R Z192 u72 72),Z3434,(R (R (R Z7524 u34 34) u98 98) u108 108),(R Z192 u72 72)⟩,⟨Z1095,(R Z4498 u120 120),Z1095,Z1095⟩,⟨Z1659,Z5377,Z1659,Z1659⟩,⟨Z2689,(R (R Z6568 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨Z502,Z3742,(R (R (R Z7753 u34 34) u98 98) u108 108),Z502⟩,⟨Z1208,Z4682,Z1208,Z1208⟩,⟨(R u37 Z1971 37),Z5498,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2864,(R (R Z6846 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u80 Z699 80),Z4064,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1391 91),Z5021,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,(R Z5739 u120 120),Z2242,Z2242⟩,⟨Z3076,Z7008,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3296,(R (R Z7252 u34 34) u98 98),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z4324,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1546,(R Z5187 u120 120),Z1546,Z1546⟩,⟨(R Z2591 u98 98),(R (R Z6063 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z296 u72 72),Z3517,(R (R Z7581 u85 85) u108 108),(R Z296 u72 72)⟩,⟨Z1111,(R Z4538 u120 120),Z1111,Z1111⟩,⟨Z1813,Z5403,Z1813,Z1813⟩,⟨(R Z2748 u85 85),Z6727,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z550 91),Z3784,(R Z7831 u108 108),(R u91 Z550 91)⟩,⟨Z1232,(R Z4718 u120 120),Z1232,Z1232⟩,⟨(R (R u104 Z2058 104) u120 120),Z5556,(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨(R u121 Z2931 121),Z6908,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4130,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1424 91),(R Z5053 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2341 46),Z5762,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3142 121),(R Z7046 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z88,Z3326,(R (R Z7325 u85 85) u108 108),Z88⟩,⟨Z1003,Z4372,Z1003,Z1003⟩,⟨(R u91 Z1580 91),Z5220,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2647,(R (R Z6196 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z356 8),Z3575,(R (R (R Z7645 u34 34) u98 98) u108 108),(R u8 Z356 8)⟩,⟨(R Z1142 u85 85),Z4596,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1876 37),Z5442,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2788,(R (R Z6769 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u80 Z603 80),Z3824,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1329,Z4915,Z1329,Z1329⟩,⟨(R u46 Z2129 46),Z5615,(R u46 Z2129 46),(R u46 Z2129 46)⟩,⟨(R u57 Z2947 57),(R Z6952 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z809 80),Z4164,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1495 u85 85),Z5095,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2411,Z5787,Z2411,Z2411⟩,⟨Z3199,(R Z7096 u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3382,(R Z7378 u108 108),(R u8 Z158 8)⟩,⟨Z1032,Z4422,Z1032,Z1032⟩,⟨(R Z1631 u16 16),Z5329,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2663,(R (R Z6496 u34 34) u98 98),Z2663,Z2663⟩⟩,⟨⟨Z455,Z3644,Z7701,Z455⟩,⟨Z1183,Z4644,Z1183,Z1183⟩,⟨(R u101 Z1897 101),Z5475,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2827,(R Z6815 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z668,Z3866,Z668,Z668⟩,⟨(R u27 Z1371 27),Z4963,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2224,Z5708,Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R (R Z6982 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4196,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1512,Z5128,Z1512,Z1512⟩,⟨Z2441,Z5816,Z2441,Z2441⟩,⟨Z3257,(R (R (R Z7130 u34 34) u98 98) u108 108),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3278,Z7212,(R u65 Z20 65)⟩,⟨Z924,Z4288,Z924,Z924⟩,⟨Z1534,Z5162,Z1534,Z1534⟩,⟨(R Z2564 u34 34),(R Z5859 u120 120),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3445,(R (R Z7529 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1099,Z4506,Z1099,Z1099⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5382,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2696 u120 120),(R Z6644 u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z507,Z3747,(R (R Z7762 u34 34) u98 98),Z507⟩,⟨Z1212,Z4690,Z1212,Z1212⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5506,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2872,(R Z6868 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,⟨(R u27 Z1395 27),Z5026,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2248,(R Z5748 u120 120),Z2248,Z2248⟩,⟨(R Z3099 u108 108),(R Z7021 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3303,(R (R Z7256 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u91 Z970 91),Z4342,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1550,Z5191,Z1550,Z1550⟩,⟨Z2600,(R Z6075 u108 108),Z2600,Z2600⟩⟩,⟨⟨(R u8 Z305 8),Z3524,(R (R (R Z7593 u34 34) u85 85) u98 98),(R u8 Z305 8)⟩,⟨Z1115,Z4546,Z1115,Z1115⟩,⟨Z1818,Z5409,Z1818,Z1818⟩,⟨Z2766,(R (R Z6738 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z558 91),Z3799,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4723,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z5578,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨(R u121 Z2935 121),Z6916,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4138,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1428 91),Z5077,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2350 46),Z5773,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3150 121),Z7056,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,Z7338,(R u1 Z100 1)⟩,⟨Z1012,Z4388,Z1012,Z1012⟩,⟨(R u91 Z1590 91),Z5278,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,Z6224,Z2651,Z2651⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3601,(R (R Z7650 u34 34) u98 98),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1146 u85 85),(R Z4607 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1882 37),(R Z5460 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2800 u120 120),(R Z6793 u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z618,Z3832,Z618,Z618⟩,⟨Z1347,Z4937,Z1347,Z1347⟩,⟨(R (R Z2166 u108 108) u110 110),Z5623,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 Z2951 57),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z816 80),Z4178,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1500,Z5102,Z1500,Z1500⟩,⟨Z2420,Z5796,Z2420,Z2420⟩,⟨(R Z3207 u110 110),(R Z7106 u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z165,Z3390,(R Z7382 u108 108),Z165⟩,⟨Z1036,Z4444,Z1036,Z1036⟩,⟨Z1641,Z5350,Z1641,Z1641⟩,⟨Z2667,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z478,Z3651,Z7726,Z478⟩,⟨(R Z1195 u85 85),(R Z4660 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1902 101),Z5480,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2847,(R Z6822 u108 108),Z2847,Z2847⟩⟩,⟨⟨Z676,Z3879,Z676,Z676⟩,⟨(R u91 Z1378 91),Z4989,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2229,Z5716,Z2229,Z2229⟩,⟨Z2998,Z6989,Z2998,Z2998⟩⟩,⟨⟨Z896,Z4212,Z896,Z896⟩,⟨Z1516,Z5140,Z1516,Z1516⟩,⟨(R u80 Z2471 80),Z5829,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3262,(R (R Z7135 u34 34) u98 98),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3267,Z7144,(R u1 Z5 1)⟩,⟨Z908,Z4244,Z908,Z908⟩,⟨Z1521,Z5147,Z1521,Z1521⟩,⟨(R u121 Z2523 121),(R Z5843 u120 120),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z182,Z3412,(R Z7498 u85 85),Z182⟩,⟨Z1041,Z4462,Z1041,Z1041⟩,⟨Z1647,Z5368,Z1647,Z1647⟩,⟨Z2676,(R (R Z6554 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z485,Z3666,(R (R Z7738 u34 34) u98 98),Z485⟩,⟨(R Z1200 u85 85),Z4668,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 (R u37 Z1914 37) 46),Z5487,(R u46 (R u37 Z1914 37) 46),(R u46 (R u37 Z1914 37) 46)⟩,⟨(R Z2855 u120 120),(R Z6832 u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u46 Z681 46),Z3890,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1383 91),Z5009,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2234,Z5724,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6997 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3283,(R Z7231 u108 108),(R u65 Z25 65)⟩,⟨Z930,Z4304,Z930,Z930⟩,⟨Z1539,Z5176,Z1539,Z1539⟩,⟨Z2578,(R Z5870 u120 120),Z2578,Z2578⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3460,(R Z7551 u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1104,Z4520,Z1104,Z1104⟩,⟨Z1786,Z5390,Z1786,Z1786⟩,⟨(R u37 Z2706 37),Z6717,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z512,Z3756,(R (R Z7767 u34 34) u98 98),Z512⟩,⟨(R u8 Z1218 8),Z4704,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1996 101),(R Z5517 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2884 u40 40),(R (R Z6891 u34 34) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4106 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1401 27),Z5039,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z5753,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z7035,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3314 u120 120),Z7292,(R u65 Z62 65)⟩,⟨(R u91 Z980 91),(R Z4356 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1558 27),Z5206,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,(R (R Z6130 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨Z343,Z3563,(R (R Z7613 u85 85) u108 108),Z343⟩,⟨Z1135,(R Z4576 u120 120),Z1135,Z1135⟩,⟨(R Z1843 u40 40),Z5417,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2775,Z6753,Z2775,Z2775⟩⟩,⟨⟨(R Z588 u16 16),Z3816,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4730,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2100 121),Z5591,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),(R Z6925 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z765,Z4146,Z765,Z765⟩,⟨Z1455,Z5083,Z1455,Z1455⟩,⟨(R u46 Z2355 46),(R Z5779 u120 120),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3173,Z7067,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,(R (R Z7357 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1022,(R Z4407 u120 120),Z1022,Z1022⟩,⟨(R u91 Z1598 91),Z5313,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R (R Z6362 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z415 1),Z3615,(R (R (R Z7690 u34 34) u98 98) u108 108),(R u1 Z415 1)⟩,⟨Z1158,Z4620,Z1158,Z1158⟩,⟨(R u101 Z1890 101),Z5465,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2805 u120 120),Z6803,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z642,Z3858,Z642,Z642⟩,⟨Z1355,(R Z4948 u120 120),Z1355,Z1355⟩,⟨Z2193,Z5656,Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R Z6969 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z826 80),Z4184,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1505,Z5115,Z1505,Z1505⟩,⟨Z2431,Z5804,Z2431,Z2431⟩,⟨Z3219,Z7115,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3271,Z7176,(R u1 Z10 1)⟩,⟨Z914,Z4260,Z914,Z914⟩,⟨Z1527,Z5154,Z1527,Z1527⟩,⟨Z2537,Z5850,Z2537,Z2537⟩⟩,⟨⟨(R Z189 u72 72),Z3418,(R (R Z7512 u34 34) u98 98),(R Z189 u72 72)⟩,⟨Z1065,Z4472,Z1065,Z1065⟩,⟨(R u80 Z1651 80),Z5373,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2683,(R (R Z6562 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨Z497,Z3726,(R (R (R Z7750 u34 34) u98 98) u108 108),Z497⟩,⟨(R u8 Z1204 8),(R Z4678 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1941 101),Z5493,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2860,(R (R Z6843 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u46 Z691 46),Z4052,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1388 91),Z5015,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2238,Z5735,Z2238,Z2238⟩,⟨Z3069,Z7004,Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3291,Z7244,(R u65 Z29 65)⟩,⟨Z934,Z4316,Z934,Z934⟩,⟨Z1543,Z5180,Z1543,Z1543⟩,⟨(R Z2588 u98 98),(R (R Z5992 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z272,Z3496,(R (R Z7571 u85 85) u108 108),Z272⟩,⟨Z1108,Z4530,Z1108,Z1108⟩,⟨Z1799,(R Z5399 u120 120),Z1799,Z1799⟩,⟨(R u101 Z2729 101),Z6722,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3776,(R Z7826 u108 108),(R u91 Z544 91)⟩,⟨Z1223,(R Z4714 u120 120),Z1223,Z1223⟩,⟨(R u101 Z2000 101),Z5550,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2925 57),Z6905,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z745 u16 16),Z4116,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1421 91),Z5049,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z5758,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),Z7042,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,Z7317,(R u65 Z67 65)⟩,⟨Z992,Z4364,Z992,Z992⟩,⟨(R u27 Z1566 27),Z5216,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2644,Z6180,Z2644,Z2644⟩⟩,⟨⟨(R Z350 u72 72),Z3570,(R (R Z7633 u34 34) u98 98),(R Z350 u72 72)⟩,⟨Z1139,Z4592,Z1139,Z1139⟩,⟨(R u104 Z1863 104),Z5432,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2779,Z6760,Z2779,Z2779⟩⟩,⟨⟨Z593,Z3821,Z593,Z593⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4910,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2112,(R Z5604 u120 120),Z2112,Z2112⟩,⟨(R u121 Z2944 121),Z6947,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4156,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1476,Z5089,Z1476,Z1476⟩,⟨Z2404,(R Z5784 u120 120),Z2404,Z2404⟩,⟨Z3180,Z7086,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3376,(R (R Z7361 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z1028,Z4414,Z1028,Z1028⟩,⟨Z1628,(R Z5323 u120 120),Z1628,Z1628⟩,⟨Z2660,(R (R Z6454 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z443 65),Z3619,(R (R Z7695 u34 34) u98 98),(R u65 Z443 65)⟩,⟨Z1180,Z4632,Z1180,Z1180⟩,⟨(R u101 Z1894 101),Z5472,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2813,(R Z6809 u85 85),Z2813,Z2813⟩⟩,⟨⟨Z651,Z3862,Z651,Z651⟩,⟨(R u27 Z1363 27),Z4958,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2219 u108 108),Z5671,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),(R Z6975 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4190,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1509,(R Z5123 u120 120),Z1509,Z1509⟩,⟨Z2435,(R Z5813 u120 120),Z2435,Z2435⟩,⟨Z3247,Z7124,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3275,Z7187,(R u1 Z17 1)⟩,⟨Z921,Z4272,Z921,Z921⟩,⟨Z1531,Z5158,Z1531,Z1531⟩,⟨Z2559,Z5854,Z2559,Z2559⟩⟩,⟨⟨(R Z193 u72 72),Z3437,(R (R Z7526 u34 34) u98 98),(R Z193 u72 72)⟩,⟨Z1096,(R Z4500 u120 120),Z1096,Z1096⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5378 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2693,Z6592,Z2693,Z2693⟩⟩,⟨⟨Z504,Z3743,(R (R Z7759 u34 34) u98 98),Z504⟩,⟨(R u8 Z1209 8),Z4684,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1972 37),(R Z5503 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2866,(R (R Z6847 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u80 Z700 80),Z4068,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1392 91),Z5022,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2243,Z5740,Z2243,Z2243⟩,⟨Z3077,(R Z7017 u108 108),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3297,(R (R Z7253 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4326,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1547,(R Z5188 u120 120),Z1547,Z1547⟩,⟨(R Z2592 u98 98),(R (R Z6064 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z297 u72 72),Z3519,(R (R (R Z7588 u34 34) u85 85) u98 98),(R Z297 u72 72)⟩,⟨Z1112,(R Z4540 u120 120),Z1112,Z1112⟩,⟨Z1814,(R Z5404 u120 120),Z1814,Z1814⟩,⟨Z2753,Z6728,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z554 91),Z3786,Z7845,(R u91 Z554 91)⟩,⟨Z1238,(R Z4719 u120 120),Z1238,Z1238⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5557,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2932 121),(R Z6910 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4132,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1425 91),Z5058,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2342 46),(R Z5764 u120 120),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3143 121),Z7048,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3327,Z7332,(R u1 Z89 1)⟩,⟨Z1005,Z4376,Z1005,Z1005⟩,⟨(R u91 Z1584 91),Z5221,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2648,(R Z6206 u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z359 8),Z3589,(R (R Z7647 u34 34) u98 98),(R u8 Z359 8)⟩,⟨(R Z1143 u85 85),Z4598,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1879 37),Z5443,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2796,(R Z6772 u108 108),Z2796,Z2796⟩⟩,⟨⟨Z605,Z3825,Z605,Z605⟩,⟨Z1330,Z4924,Z1330,Z1330⟩,⟨(R u46 Z2130 46),Z5616,(R u46 Z2130 46),(R u46 Z2130 46)⟩,⟨(R u57 Z2948 57),Z6954,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z810 80),Z4166,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1496,(R Z5098 u120 120),Z1496,Z1496⟩,⟨Z2414,Z5788,Z2414,Z2414⟩,⟨Z3202,(R (R (R Z7097 u34 34) u85 85) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3384,(R Z7379 u108 108),(R u8 Z159 8)⟩,⟨Z1033,Z4428,Z1033,Z1033⟩,⟨(R Z1632 u16 16),Z5331,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2664,(R (R Z6534 u34 34) u98 98),Z2664,Z2664⟩⟩,⟨⟨Z459,Z3645,(R Z7713 u108 108),Z459⟩,⟨Z1184,Z4645,Z1184,Z1184⟩,⟨(R u101 Z1898 101),(R Z5477 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2829,(R Z6817 u85 85),Z2829,Z2829⟩⟩,⟨⟨Z669,Z3868,Z669,Z669⟩,⟨(R u27 Z1372 27),Z4964,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2225,(R Z5713 u120 120),Z2225,Z2225⟩,⟨(R u121 Z2980 121),Z6983,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z883,Z4198,Z883,Z883⟩,⟨Z1513,Z5129,Z1513,Z1513⟩,⟨(R u46 Z2447 46),(R Z5819 u120 120),(R u46 Z2447 46),(R u46 Z2447 46)⟩,⟨Z3258,(R (R Z7132 u34 34) u98 98),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3279,(R Z7215 u85 85),(R u65 Z21 65)⟩,⟨Z925,Z4290,Z925,Z925⟩,⟨Z1535,Z5163,Z1535,Z1535⟩,⟨(R Z2567 u34 34),Z5861,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3446,(R (R Z7530 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1100,Z4508,Z1100,Z1100⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5383,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2698 u120 120),Z6680,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z508,Z3749,(R (R Z7763 u34 34) u98 98),Z508⟩,⟨(R u8 Z1213 8),Z4692,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5507,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2874,Z6875,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z708 80),Z4087,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u27 Z1397 27),Z5027,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2249,(R Z5749 u120 120),Z2249,Z2249⟩,⟨Z3100,Z7027,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3306,Z7262,(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z4344,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1551,Z5192,Z1551,Z1551⟩,⟨Z2616,(R Z6076 u108 108),Z2616,Z2616⟩⟩,⟨⟨(R u8 Z308 8),Z3525,(R (R (R Z7594 u34 34) u85 85) u98 98),(R u8 Z308 8)⟩,⟨Z1121,Z4548,Z1121,Z1121⟩,⟨Z1826,(R Z5412 u120 120),Z1826,Z1826⟩,⟨Z2767,(R Z6741 u108 108),Z2767,Z2767⟩⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,⟨(R (R Z1251 u72 72) u120 120),Z4724,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z5580,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R u121 Z2936 121),Z6920,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4139,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1429 91),Z5078,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2351 46),Z5774,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3155,Z7057,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R (R Z7343 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z1015,Z4398,Z1015,Z1015⟩,⟨(R u91 Z1591 91),Z5283,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2652,Z6232,Z2652,Z2652⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3602,(R (R Z7651 u34 34) u98 98),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1147,(R Z4608 u120 120),Z1147,Z1147⟩,⟨(R u37 Z1883 37),Z5461,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2801 u120 120),Z6794,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z621,Z3835,Z621,Z621⟩,⟨Z1350,Z4941,Z1350,Z1350⟩,⟨(R (R Z2168 u98 98) u110 110),Z5625,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 Z2952 57),(R Z6962 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z819 80),Z4179,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1501,Z5104,Z1501,Z1501⟩,⟨Z2421,(R Z5798 u120 120),Z2421,Z2421⟩,⟨(R Z3208 u110 110),Z7107,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨Z175,Z3394,(R Z7489 u85 85),Z175⟩,⟨Z1037,Z4446,Z1037,Z1037⟩,⟨(R u80 Z1642 80),(R Z5359 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2668,(R (R Z6549 u34 34) u98 98),Z2668,Z2668⟩⟩,⟨⟨Z480,Z3658,Z7729,Z480⟩,⟨(R Z1196 u85 85),Z4662,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1903 101),Z5481,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,Z6824,Z2850,Z2850⟩⟩,⟨⟨Z677,Z3880,Z677,Z677⟩,⟨(R u91 Z1379 91),Z5000,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2230,Z5718,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6991,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z898,Z4230,Z898,Z898⟩,⟨Z1517,Z5141,Z1517,Z1517⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z5832 u120 120),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3263,(R (R Z7136 u34 34) u98 98),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3268,(R Z7153 u108 108),(R u1 Z6 1)⟩,⟨Z910,Z4246,Z910,Z910⟩,⟨Z1524,Z5148,Z1524,Z1524⟩,⟨(R u121 Z2525 121),(R Z5847 u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z183,Z3413,(R (R Z7502 u34 34) u98 98),Z183⟩,⟨Z1044,Z4464,Z1044,Z1044⟩,⟨(R u80 Z1648 80),(R Z5369 u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2677,(R (R Z6556 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨Z488,Z3668,(R (R Z7739 u34 34) u98 98),Z488⟩,⟨Z1201,Z4672,Z1201,Z1201⟩,⟨(R u37 Z1915 37),(R Z5490 u120 120),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2856 u120 120),Z6838,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z688,Z3891,Z688,Z688⟩,⟨(R u91 Z1384 91),Z5010,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2235,(R Z5728 u120 120),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6998 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3284,Z7234,(R u65 Z26 65)⟩,⟨Z931,Z4308,Z931,Z931⟩,⟨Z1540,Z5177,Z1540,Z1540⟩,⟨Z2580,(R Z5871 u120 120),Z2580,Z2580⟩⟩,⟨⟨Z247,Z3488,Z7565,Z247⟩,⟨Z1105,Z4524,Z1105,Z1105⟩,⟨Z1787,Z5392,Z1787,Z1787⟩,⟨(R u37 Z2708 37),(R Z6718 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3757,(R (R Z7768 u34 34) u98 98),(R u27 Z518 27)⟩,⟨Z1219,Z4708,Z1219,Z1219⟩,⟨(R u101 Z1997 101),Z5537,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2885 u40 40),(R Z6894 u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z724,(R Z4108 u120 120),Z724,Z724⟩,⟨(R u27 Z1402 27),Z5040,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z5754,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),Z7037,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3315 u120 120),Z7308,(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4358,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1559 27),Z5211,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,(R (R Z6131 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R Z347 u72 72),Z3564,(R (R Z7615 u85 85) u108 108),(R Z347 u72 72)⟩,⟨Z1136,Z4584,Z1136,Z1136⟩,⟨(R u104 Z1850 104),Z5420,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2776,(R (R Z6754 u34 34) u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z590 u16 16),Z3817,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4732,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2102 121),(R Z5594 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),Z6928,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z768,Z4148,Z768,Z768⟩,⟨Z1456,(R Z5084 u120 120),Z1456,Z1456⟩,⟨Z2382,Z5780,Z2382,Z2382⟩,⟨(R u46 Z3174 46),(R Z7082 u85 85),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3372,(R (R Z7358 u34 34) u98 98),(R u65 Z125 65)⟩,⟨Z1025,(R Z4408 u120 120),Z1025,Z1025⟩,⟨Z1606,Z5316,Z1606,Z1606⟩,⟨Z2657,(R (R Z6364 u34 34) u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R (R Z7692 u34 34) u98 98),(R u65 Z434 65)⟩,⟨Z1160,Z4621,Z1160,Z1160⟩,⟨(R u101 Z1891 101),Z5467,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2806,Z6805,Z2806,Z2806⟩⟩,⟨⟨Z643,Z3859,Z643,Z643⟩,⟨Z1356,Z4952,Z1356,Z1356⟩,⟨Z2211,Z5661,Z2211,Z2211⟩,⟨(R u121 Z2973 121),(R Z6970 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4186,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1506,Z5116,Z1506,Z1506⟩,⟨Z2432,Z5805,Z2432,Z2432⟩,⟨Z3233,(R (R Z7118 u34 34) u98 98),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3272,Z7177,(R u1 Z11 1)⟩,⟨Z916,Z4264,Z916,Z916⟩,⟨Z1528,Z5155,Z1528,Z1528⟩,⟨Z2541,Z5851,Z2541,Z2541⟩⟩,⟨⟨(R Z190 u72 72),Z3420,Z7519,(R Z190 u72 72)⟩,⟨Z1066,Z4490,Z1066,Z1066⟩,⟨(R u80 Z1652 80),Z5374,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2687,(R (R Z6564 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨Z498,Z3727,(R (R (R Z7751 u34 34) u98 98) u108 108),Z498⟩,⟨Z1206,(R Z4679 u120 120),Z1206,Z1206⟩,⟨(R u37 Z1969 37),(R Z5495 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2861,(R (R Z6844 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R Z692 u16 16),Z4056,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u91 Z1389 91),(R Z5017 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2239,Z5736,Z2239,Z2239⟩,⟨Z3074,Z7005,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3293,(R (R Z7248 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z935,Z4320,Z935,Z935⟩,⟨Z1544,(R Z5183 u120 120),Z1544,Z1544⟩,⟨Z2589,(R (R Z6061 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨(R Z294 u72 72),Z3510,(R Z7575 u85 85),(R Z294 u72 72)⟩,⟨Z1109,Z4532,Z1109,Z1109⟩,⟨Z1801,Z5401,Z1801,Z1801⟩,⟨(R u101 Z2732 101),(R Z6724 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3778,(R Z7829 u108 108),(R u91 Z546 91)⟩,⟨Z1228,(R Z4715 u120 120),Z1228,Z1228⟩,⟨(R u104 Z2042 104),Z5552,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u57 Z2929 57),Z6906,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4122,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1422 91),(R Z5051 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z5760,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R (R Z7043 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R Z7320 u85 85),(R u65 Z69 65)⟩,⟨Z1001,Z4366,Z1001,Z1001⟩,⟨(R u27 Z1571 27),(R Z5218 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2645,Z6192,Z2645,Z2645⟩⟩,⟨⟨Z352,Z3572,Z7640,Z352⟩,⟨Z1140,Z4594,Z1140,Z1140⟩,⟨(R (R Z1868 u98 98) u108 108),Z5434,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2784,(R Z6766 u85 85),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z596 80),Z3822,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1307,Z4911,Z1307,Z1307⟩,⟨Z2117,Z5606,Z2117,Z2117⟩,⟨(R u121 Z2945 121),Z6948,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4158,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1483,Z5090,Z1483,Z1483⟩,⟨Z2406,(R Z5785 u120 120),Z2406,Z2406⟩,⟨Z3193,(R Z7088 u108 108),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R Z7363 u108 108),(R u65 Z130 65)⟩,⟨Z1029,Z4416,Z1029,Z1029⟩,⟨(R Z1629 u16 16),Z5325,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2661,(R (R Z6456 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R (R Z7696 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1181,(R Z4636 u120 120),Z1181,Z1181⟩,⟨(R u101 Z1895 101),Z5473,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2815,(R (R Z6811 u85 85) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z665,Z3863,Z665,Z665⟩,⟨(R u27 Z1364 27),Z4959,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2220 u108 108),Z5691,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),Z6977,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4192,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1510,Z5125,Z1510,Z1510⟩,⟨(R u46 Z2436 46),Z5814,(R u46 Z2436 46),(R u46 Z2436 46)⟩,⟨Z3251,Z7127,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3276,(R (R Z7205 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z922,Z4280,Z922,Z922⟩,⟨Z1532,Z5159,Z1532,Z1532⟩,⟨(R Z2562 u34 34),(R Z5857 u120 120),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨Z194,Z3441,(R (R Z7527 u34 34) u98 98),Z194⟩,⟨Z1097,Z4502,Z1097,Z1097⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5379,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2694 u120 120),(R Z6634 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z505,Z3745,(R (R Z7760 u34 34) u98 98),Z505⟩,⟨Z1210,Z4686,Z1210,Z1210⟩,⟨(R u37 Z1973 37),(R Z5504 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2868,(R Z6864 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z702,Z4074,Z702,Z702⟩,⟨(R u91 Z1393 91),Z5023,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2244,Z5742,Z2244,Z2244⟩,⟨Z3093,(R Z7018 u108 108),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,Z3300,(R (R Z7254 u34 34) u98 98),Z35⟩,⟨(R u91 Z964 91),Z4328,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1548,(R Z5189 u120 120),Z1548,Z1548⟩,⟨(R Z2593 u98 98),(R Z6073 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z298,Z3521,(R (R (R (R Z7590 u34 34) u85 85) u98 98) u108 108),Z298⟩,⟨Z1113,Z4542,Z1113,Z1113⟩,⟨Z1815,Z5405,Z1815,Z1815⟩,⟨Z2757,Z6730,Z2757,Z2757⟩⟩,⟨⟨(R u91 Z555 91),Z3787,Z7850,(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),(R Z4720 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z5558,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨(R u121 Z2933 121),Z6912,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4134,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1426 91),Z5073,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2345 46),Z5765,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z3144 121),Z7049,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R (R Z7333 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1008,Z4380,Z1008,Z1008⟩,⟨(R u91 Z1585 91),Z5268,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z6216,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z365 8),Z3596,(R (R Z7648 u34 34) u98 98),(R u8 Z365 8)⟩,⟨(R Z1144 u85 85),Z4604,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1880 37),Z5452,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,Z6774,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z608 80),Z3829,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1331,Z4925,Z1331,Z1331⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5618,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2949 57),Z6956,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4174 u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1498 u85 85),Z5099,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,Z5789,Z2415,Z2415⟩,⟨(R Z3205 u110 110),(R Z7098 u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3385,(R Z7380 u108 108),(R u8 Z160 8)⟩,⟨Z1034,Z4436,Z1034,Z1034⟩,⟨(R u80 Z1635 80),(R Z5336 u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2665,(R (R Z6536 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z471,Z3647,(R Z7714 u108 108),Z471⟩,⟨Z1193,Z4650,Z1193,Z1193⟩,⟨(R u101 Z1899 101),Z5478,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2830,(R (R Z6819 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨Z670,Z3874,Z670,Z670⟩,⟨(R u27 Z1374 27),Z4965,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2226,Z5714,Z2226,Z2226⟩,⟨(R u121 Z2981 121),(R Z6985 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z885,Z4206,Z885,Z885⟩,⟨Z1514,Z5136,Z1514,Z1514⟩,⟨(R u104 Z2469 104),Z5820,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3259,(R (R Z7133 u34 34) u98 98),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3280,(R (R (R Z7217 u34 34) u85 85) u98 98),(R u65 Z22 65)⟩,⟨Z926,Z4292,Z926,Z926⟩,⟨Z1536,Z5164,Z1536,Z1536⟩,⟨Z2568,(R Z5863 u120 120),Z2568,Z2568⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3447,(R Z7532 u108 108),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1101,Z4510,Z1101,Z1101⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5384,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2699 u120 120),Z6694,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z509,Z3750,(R (R Z7764 u34 34) u98 98),Z509⟩,⟨(R u8 Z1215 8),(R Z4694 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5508,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2877,Z6877,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z709 80),Z4088,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1398 27),Z5029,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z5750,Z2276,Z2276⟩,⟨(R Z3101 u108 108),Z7030,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3309,(R Z7275 u108 108),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),Z4346,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1552,Z5195,Z1552,Z1552⟩,⟨Z2621,Z6100,Z2621,Z2621⟩⟩,⟨⟨(R u8 Z309 8),Z3531,(R (R (R Z7595 u34 34) u85 85) u98 98),(R u8 Z309 8)⟩,⟨Z1132,Z4550,Z1132,Z1132⟩,⟨Z1827,(R Z5413 u120 120),Z1827,Z1827⟩,⟨Z2768,Z6747,Z2768,Z2768⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨(R (R Z1252 u72 72) u120 120),Z4726,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u57 Z2067 57),(R Z5582 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2937 121),Z6921,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4140,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1430 91),Z5079,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2352 46),(R Z5775 u120 120),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3158,(R (R Z7058 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,Z7349,(R u65 Z115 65)⟩,⟨Z1016,Z4400,Z1016,Z1016⟩,⟨(R u91 Z1592 91),Z5291,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2653,(R (R Z6254 u34 34) u98 98),Z2653,Z2653⟩⟩,⟨⟨Z406,Z3603,(R Z7668 u108 108),Z406⟩,⟨Z1148,Z4612,Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z5462,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2802 u120 120),(R (R Z6796 u34 34) u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z630,Z3837,Z630,Z630⟩,⟨Z1352,Z4943,Z1352,Z1352⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z5632,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2953 57),(R (R Z6964 u85 85) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z822 80),Z4180,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1502,Z5106,Z1502,Z1502⟩,⟨Z2427,Z5799,Z2427,Z2427⟩,⟨(R Z3209 u110 110),(R (R Z7108 u34 34) u98 98),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨Z176,Z3395,(R Z7490 u85 85),Z176⟩,⟨Z1038,Z4452,Z1038,Z1038⟩,⟨Z1643,Z5361,Z1643,Z1643⟩,⟨Z2672,(R (R Z6550 u34 34) u98 98),Z2672,Z2672⟩⟩,⟨⟨Z481,Z3661,(R (R (R Z7734 u34 34) u98 98) u108 108),Z481⟩,⟨(R Z1197 u85 85),Z4663,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1904 101),(R Z5484 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2852,Z6826,Z2852,Z2852⟩⟩,⟨⟨(R u46 Z678 46),Z3881,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1380 91),Z5002,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2231,(R Z5721 u120 120),Z2231,Z2231⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6992 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z901,(R Z4238 u120 120),Z901,Z901⟩,⟨Z1518,(R Z5144 u120 120),Z1518,Z1518⟩,⟨(R u57 Z2490 57),Z5838,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,Z7140,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3269,(R Z7155 u108 108),(R u1 Z7 1)⟩,⟨Z911,Z4250,Z911,Z911⟩,⟨Z1525,Z5149,Z1525,Z1525⟩,⟨(R u121 Z2529 121),(R Z5848 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z187,Z3415,(R Z7505 u108 108),Z187⟩,⟨Z1047,Z4468,Z1047,Z1047⟩,⟨(R u80 Z1649 80),Z5371,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2681,(R (R Z6558 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨Z491,Z3670,(R (R Z7740 u34 34) u98 98),Z491⟩,⟨Z1202,Z4674,Z1202,Z1202⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5491,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2857 u120 120),(R (R Z6839 u34 34) u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u46 Z689 46),Z3951,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1385 91),Z5011,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2236,Z5732,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6999 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3285,(R (R Z7238 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z932,Z4312,Z932,Z932⟩,⟨Z1541,Z5178,Z1541,Z1541⟩,⟨Z2582,Z5872,Z2582,Z2582⟩⟩,⟨⟨(R u8 Z261 8),Z3491,(R Z7567 u85 85),(R u8 Z261 8)⟩,⟨Z1106,Z4526,Z1106,Z1106⟩,⟨Z1788,(R Z5393 u120 120),Z1788,Z1788⟩,⟨(R u37 Z2710 37),Z6720,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3763,Z7793,(R u27 Z522 27)⟩,⟨(R u8 Z1220 8),(R Z4710 u120 120),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z1998 101),(R Z5538 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2915 57),Z6900,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,⟨(R u27 Z1403 27),Z5044,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z5755,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3118 57),Z7039,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3316 u120 120),(R (R Z7310 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z985,Z4360,Z985,Z985⟩,⟨(R u27 Z1560 27),Z5213,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,(R (R Z6132 u34 34) u98 98),Z2641,Z2641⟩⟩,⟨⟨(R Z348 u72 72),Z3566,(R (R Z7616 u85 85) u108 108),(R Z348 u72 72)⟩,⟨Z1137,Z4586,Z1137,Z1137⟩,⟨(R u104 Z1851 104),(R Z5427 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2777,(R Z6757 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R Z591 u16 16),Z3818,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4905,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),Z5596,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),Z6931,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,⟨Z1469,Z5085,Z1469,Z1469⟩,⟨Z2388,Z5782,Z2388,Z2388⟩,⟨(R u46 Z3175 46),Z7084,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,(R (R Z7359 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1026,Z4410,Z1026,Z1026⟩,⟨Z1621,Z5317,Z1621,Z1621⟩,⟨Z2658,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z437 65),Z3617,(R (R Z7693 u34 34) u98 98),(R u65 Z437 65)⟩,⟨Z1163,Z4624,Z1163,Z1163⟩,⟨(R u101 Z1892 101),(R Z5469 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2808,(R Z6806 u85 85),Z2808,Z2808⟩⟩,⟨⟨Z644,Z3860,Z644,Z644⟩,⟨Z1357,Z4956,Z1357,Z1357⟩,⟨Z2214,(R Z5668 u120 120),Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z6971,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4187,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1507,Z5117,Z1507,Z1507⟩,⟨Z2433,(R Z5811 u120 120),Z2433,Z2433⟩,⟨Z3245,Z7119,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3273,(R (R Z7178 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z918,Z4266,Z918,Z918⟩,⟨Z1529,Z5156,Z1529,Z1529⟩,⟨Z2548,Z5852,Z2548,Z2548⟩⟩,⟨⟨Z191,Z3433,(R (R Z7522 u34 34) u98 98),Z191⟩,⟨Z1067,Z4496,Z1067,Z1067⟩,⟨Z1654,Z5376,Z1654,Z1654⟩,⟨Z2688,(R (R Z6566 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z501,Z3729,(R (R (R Z7752 u34 34) u98 98) u108 108),Z501⟩,⟨(R u8 Z1207 8),(R Z4680 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1970 37),Z5496,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2863,(R (R Z6845 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u80 Z698 80),Z4060,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1390 91),Z5020,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2240,Z5737,Z2240,Z2240⟩,⟨Z3075,Z7006,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3294,(R (R (R Z7250 u34 34) u98 98) u108 108),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4322,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1545,Z5184,Z1545,Z1545⟩,⟨(R Z2590 u98 98),(R (R Z6062 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z295 u72 72),Z3512,(R (R (R Z7578 u34 34) u85 85) u98 98),(R Z295 u72 72)⟩,⟨Z1110,Z4536,Z1110,Z1110⟩,⟨Z1812,Z5402,Z1812,Z1812⟩,⟨(R u101 Z2734 101),Z6726,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3783,(R Z7830 u108 108),(R u91 Z548 91)⟩,⟨Z1229,(R Z4716 u120 120),Z1229,Z1229⟩,⟨(R u104 Z2048 104),Z5553,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2930 121),(R (R Z6907 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4126,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1423 91),(R Z5052 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2325 u110 110),Z5761,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3138 121),Z7044,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3325,(R (R (R Z7322 u34 34) u85 85) u98 98),(R Z87 u98 98)⟩,⟨Z1002,Z4368,Z1002,Z1002⟩,⟨(R u27 Z1572 27),Z5219,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,(R (R Z6194 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R u8 Z354 8),Z3574,(R (R Z7643 u34 34) u98 98),(R u8 Z354 8)⟩,⟨Z1141,Z4595,Z1141,Z1141⟩,⟨(R u37 Z1875 37),Z5441,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2786,Z6767,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z602 80),Z3823,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1324,Z4912,Z1324,Z1324⟩,⟨(R u46 Z2118 46),Z5609,(R u46 Z2118 46),(R u46 Z2118 46)⟩,⟨Z2946,(R (R Z6949 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z807 80),Z4163,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1494 u85 85),Z5091,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2407,Z5786,Z2407,Z2407⟩,⟨Z3197,(R Z7095 u85 85),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z7366,Z141⟩,⟨Z1031,Z4420,Z1031,Z1031⟩,⟨(R Z1630 u16 16),Z5326,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2662,(R (R Z6494 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z450 65),Z3642,(R Z7698 u108 108),(R u65 Z450 65)⟩,⟨Z1182,Z4640,Z1182,Z1182⟩,⟨(R u101 Z1896 101),Z5474,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,(R Z6813 u85 85),Z2824,Z2824⟩⟩,⟨⟨Z666,Z3864,Z666,Z666⟩,⟨(R u27 Z1365 27),(R Z4962 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2221 u108 108),(R Z5703 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),Z6979,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4194,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1511,Z5127,Z1511,Z1511⟩,⟨(R u46 Z2438 46),Z5815,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3252,(R (R Z7128 u34 34) u98 98),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3277,(R Z7208 u108 108),(R u65 Z19 65)⟩,⟨Z923,Z4287,Z923,Z923⟩,⟨Z1533,(R Z5161 u120 120),Z1533,Z1533⟩,⟨Z2563,(R Z5858 u120 120),Z2563,Z2563⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3443,(R (R Z7528 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1098,Z4504,Z1098,Z1098⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5381,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2695 u120 120),(R Z6642 u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z506,Z3746,(R (R Z7761 u34 34) u98 98),Z506⟩,⟨(R u8 Z1211 8),Z4688,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1974 37),(R Z5505 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2870,(R Z6866 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z703,Z4076,Z703,Z703⟩,⟨Z1394,(R Z5025 u120 120),Z1394,Z1394⟩,⟨Z2245,(R Z5747 u120 120),Z2245,Z2245⟩,⟨Z3096,(R Z7019 u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3302,(R (R Z7255 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z4332,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1549,Z5190,Z1549,Z1549⟩,⟨Z2594,(R Z6074 u108 108),Z2594,Z2594⟩⟩,⟨⟨Z300,Z3522,(R (R (R Z7592 u34 34) u85 85) u98 98),Z300⟩,⟨Z1114,Z4544,Z1114,Z1114⟩,⟨Z1817,(R Z5408 u120 120),Z1817,Z1817⟩,⟨Z2764,Z6731,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3794,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1249 u120 120),Z4722,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),(R Z5568 u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨(R u121 Z2934 121),Z6913,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4136,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1427 91),Z5074,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2348 46),Z5767,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3149 121),Z7054,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,(R Z7336 u108 108),(R u1 Z99 1)⟩,⟨Z1011,Z4387,Z1011,Z1011⟩,⟨(R u91 Z1586 91),Z5276,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2650,Z6222,Z2650,Z2650⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3598,(R (R Z7649 u34 34) u98 98),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R Z1145 u85 85),(R Z4606 u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1881 37),Z5457,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2799,Z6778,Z2799,Z2799⟩⟩,⟨⟨(R Z615 u108 108),Z3830,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1345,Z4935,Z1345,Z1345⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z5619,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2950 57),(R Z6959 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z815 80),(R Z4176 u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1499 u85 85),Z5101,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,Z5793,Z2418,Z2418⟩,⟨Z3206,(R (R Z7100 u85 85) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z161,Z3388,(R Z7381 u108 108),Z161⟩,⟨Z1035,Z4440,Z1035,Z1035⟩,⟨(R u80 Z1640 80),(R Z5348 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2666,(R (R (R Z6542 u34 34) u98 98) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z475,Z3649,(R Z7716 u108 108),Z475⟩,⟨Z1194,(R Z4659 u120 120),Z1194,Z1194⟩,⟨(R u101 Z1901 101),Z5479,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2831,Z6820,Z2831,Z2831⟩⟩,⟨⟨Z671,Z3875,Z671,Z671⟩,⟨(R u27 Z1377 27),Z4985,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2227,Z5715,Z2227,Z2227⟩,⟨(R u121 Z2982 121),Z6988,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z894,Z4210,Z894,Z894⟩,⟨Z1515,Z5139,Z1515,Z1515⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z5828 u120 120),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3260,(R (R Z7134 u34 34) u98 98),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3281,(R (R Z7220 u85 85) u108 108),(R u65 Z23 65)⟩,⟨Z927,Z4296,Z927,Z927⟩,⟨Z1537,Z5165,Z1537,Z1537⟩,⟨Z2571,(R Z5865 u120 120),Z2571,Z2571⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3449,(R Z7547 u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1102,Z4512,Z1102,Z1102⟩,⟨Z1765,(R Z5386 u120 120),Z1765,Z1765⟩,⟨Z2700,Z6714,Z2700,Z2700⟩⟩,⟨⟨Z510,Z3752,(R (R Z7765 u34 34) u98 98),Z510⟩,⟨Z1216,(R Z4696 u120 120),Z1216,Z1216⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5510,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2881,Z6883,Z2881,Z2881⟩⟩,⟨⟨(R u80 Z711 80),Z4092,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1399 27),(R Z5032 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5751,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R Z3102 u108 108),Z7032,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3312 u120 120),Z7284,(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z4352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1553,Z5197,Z1553,Z1553⟩,⟨Z2626,Z6124,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z310 8),Z3546,(R (R (R Z7596 u34 34) u85 85) u98 98),(R u8 Z310 8)⟩,⟨Z1133,Z4552,Z1133,Z1133⟩,⟨Z1828,(R Z5414 u120 120),Z1828,Z1828⟩,⟨Z2771,(R Z6751 u85 85),Z2771,Z2771⟩⟩,⟨⟨Z580,Z3813,Z580,Z580⟩,⟨(R (R Z1253 u72 72) u120 120),Z4727,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u121 Z2093 121),Z5587,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),(R (R Z6922 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z761,Z4142,Z761,Z761⟩,⟨Z1446,Z5081,Z1446,Z1446⟩,⟨(R u46 Z2353 46),Z5776,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u46 Z3166 46),(R Z7061 u108 108),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,(R (R Z7353 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z1018,Z4402,Z1018,Z1018⟩,⟨(R u91 Z1596 91),Z5292,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2654,(R (R Z6256 u34 34) u98 98),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z408 1),Z3613,(R Z7670 u108 108),(R u1 Z408 1)⟩,⟨Z1151,Z4614,Z1151,Z1151⟩,⟨(R u37 Z1888 37),Z5463,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R Z2803 u120 120),(R Z6799 u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z639,Z3841,Z639,Z639⟩,⟨Z1353,Z4944,Z1353,Z1353⟩,⟨Z2170,Z5636,Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R Z6967 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4182,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1503,Z5108,Z1503,Z1503⟩,⟨Z2429,Z5800,Z2429,Z2429⟩,⟨(R Z3210 u110 110),Z7109,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨Z177,Z3397,(R (R (R Z7491 u34 34) u85 85) u98 98),Z177⟩,⟨Z1039,(R Z4456 u120 120),Z1039,Z1039⟩,⟨(R u80 Z1644 80),Z5364,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2673,(R (R Z6551 u34 34) u98 98),Z2673,Z2673⟩⟩,⟨⟨Z482,Z3663,(R (R Z7736 u34 34) u98 98),Z482⟩,⟨(R Z1198 u85 85),Z4664,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1905,Z5485,Z1905,Z1905⟩,⟨(R Z2853 u120 120),Z6827,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z679,Z3883,Z679,Z679⟩,⟨(R u91 Z1381 91),Z5006,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2232,Z5722,Z2232,Z2232⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6994 u34 34) u98 98) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z904,(R Z4240 u120 120),Z904,Z904⟩,⟨Z1519,Z5145,Z1519,Z1519⟩,⟨(R u121 Z2516 121),(R Z5839 u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7141,Z3265,Z3265⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39200 ok39200)
