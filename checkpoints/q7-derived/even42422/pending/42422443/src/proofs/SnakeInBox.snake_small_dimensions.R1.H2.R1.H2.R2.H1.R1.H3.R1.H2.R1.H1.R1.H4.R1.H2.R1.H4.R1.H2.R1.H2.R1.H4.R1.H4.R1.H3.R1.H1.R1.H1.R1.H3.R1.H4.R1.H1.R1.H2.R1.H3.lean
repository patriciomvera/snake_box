import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s14857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 666607517949919240) (lf 57349) (lf 57349)) (lf 130304007577741) (lf 136905372803241) (lf 86871887822876)) (node (node (lf 10403111059) (lf 120956211920916) (lf 10403111059) (lf 10403111059)) (lf 12416622761) (lf 1859795) (lf 9150593950447406153752)) (node (node (lf 121506840682651) (lf 17180917854) (lf 121506840682651) (lf 121506840682651)) (lf 581641) (lf 70927023743041) (lf 9298275998224501112872)) (node (lf 8412526040113556504708) (lf 12913153249393756520478) (lf 3547567) (lf 9372081032898448162936))) (node (node (node (lf 872488965) (lf 1062924286098653192) (lf 872488965) (lf 872488965)) (lf 62125695688745) (lf 13429734148749317144620) (lf 126454441230366)) (node (node (lf 10671562903) (lf 127553684439066) (lf 10671562903) (lf 10671562903)) (lf 16845856923) (lf 16980549813) (lf 8855274910680699322396)) (node (lf 8117288054694580748428) (lf 134154714497172) (lf 3416479) (lf 9371972904725949218860)) (node (lf 57727649128485) (lf 141302345474209) (lf 3293535) (lf 2023438))) (node (node (node (lf 4764852231) (lf 127552744914956) (lf 4764852231) (lf 4764852231)) (lf 1482931) (lf 1974385) (lf 123157785346106)) (node (node (lf 101715094446217) (lf 140748226822176) (lf 101715094446217) (lf 101715094446217)) (lf 8523358271) (lf 1121531563521933496) (lf 9372080982320913285148)) (node (lf 1318945) (lf 794709) (lf 3195157) (lf 9298239979323086733370)) (node (lf 6789194545579406164104) (lf 1099008067021611234) (lf 3424627) (lf 16577232932))) (node (node (node (lf 1206988891270258698) (lf 15838576654) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1515671) (lf 17248952553) (lf 125359358771296)) (node (node (lf 102265051635858) (lf 11812061232) (lf 102265051635858) (lf 102265051635858)) (lf 11806492703664705503264) (lf 17249050845) (lf 9297942731852075089960)) (node (lf 1351843) (lf 68725718556701) (lf 3178801) (lf 9372081013107238862932)) (node (lf 59926403915789) (lf 66528037642343) (lf 3359103) (lf 1466478)))) (node (node (node (node (lf 548871) (lf 6493974564656153624584) (lf 548871) (lf 548871)) (lf 15906218125) (lf 1117020816129425576) (lf 105563585773596)) (node (node (lf 83418980732527781374738436) (lf 9933013012) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953526425) (lf 8121131109) (lf 9371657643955939688476)) (node (node (lf 121506572230797) (lf 15838593132) (lf 121506572230797) (lf 121506572230797)) (lf 1974497) (lf 116061638510497148659695712) (lf 8412499018511429255212)) (node (lf 6912548903) (lf 1843297) (lf 3260747) (lf 16577003528))) (node (node (node (lf 2483134469) (lf 9395355660) (lf 2483134469) (lf 2483134469)) (lf 11216124826914795126824) (lf 138554573168868) (lf 95669054717996)) (node (node (lf 14429642899) (lf 8560280126788628873242) (lf 14429642899) (lf 14429642899)) (lf 16980123835) (lf 991351) (lf 9150539909450900865052)) (node (lf 18144022421519) (lf 135254360342678) (lf 3195149) (lf 9298239972726016966702)) (node (lf 97318121824421) (lf 15504023779) (lf 3178861) (lf 9933086740))) (node (node (node (lf 9740061028098481635332) (lf 8560280119092047478796) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11363716797751741530148) (lf 70926084202601) (lf 136352327729216)) (node (node (lf 828746454143238280) (lf 11006427172) (lf 828746454143238280) (lf 828746454143238280)) (lf 8523341871) (lf 8523833403) (lf 8264916051025648255006)) (node (lf 10625756967207516225564) (lf 8120868889) (lf 3195163) (lf 9372080998813587701818)) (node (lf 8560118009301034123400) (lf 1099008066820260004) (lf 3408249) (lf 1112510066051481648))) (node (node (node (lf 11543879812) (lf 84672327663636) (lf 11543879812) (lf 11543879812)) (lf 1564823) (lf 1153054011597586608) (lf 126459138850916)) (node (node (lf 18143888236557) (lf 15570108486) (lf 18143888236557) (lf 18143888236557)) (lf 17248559295) (lf 9445872513900345131228) (lf 8855392010868080934952)) (node (lf 55528894308389) (lf 12839492372788973043740) (lf 3391797) (lf 8855473108646722584676)) (node (lf 15906250925) (lf 66527500754985) (lf 3539327) (lf 1062970466325332060)))) (node (node (node (node (lf 1106053) (lf 96766150443016) (lf 1106053) (lf 1106053)) (lf 61027123585039) (lf 7315742819) (lf 125354795368476)) (node (node (lf 99516071190661) (lf 87971265249306) (lf 99516071190661) (lf 99516071190661)) (lf 1531963) (lf 8389566549) (lf 8855193845887406506012)) (node (lf 121506840682645) (lf 14430134419) (lf 141304224751857) (lf 9150539918246993887276)) (node (lf 15503532199) (lf 8657838175) (lf 3244381) (lf 1044909888327450632))) (node (node (node (lf 11074084997) (lf 6493974566855176880140) (lf 11074084997) (lf 11074084997)) (lf 864788446912544936) (lf 138554371768492) (lf 123156845821996)) (node (node (lf 18143619751945) (lf 8117306070738196004896) (lf 18143619751945) (lf 18143619751945)) (lf 16980074653) (lf 2089207) (lf 9371954881531346681884)) (node (lf 88521357615255) (lf 712789) (lf 3326221) (lf 8855392020763685584954)) (node (lf 101716705222821) (lf 59930430971941) (lf 3342701) (lf 1112485875721568288))) (node (node (node (lf 92369178402950) (lf 10334978062) (lf 92369178402950) (lf 92369178402950)) (lf 12416622741) (lf 70926084186161) (lf 126458065109076)) (node (node (lf 32437673631771) (lf 129753378816036) (lf 32437673631771) (lf 32437673631771)) (lf 17114341567) (lf 70926889492573) (lf 9150539910550412492830)) (node (lf 123705863938201) (lf 6376104027) (lf 3211553) (lf 8855473099850629562452)) (node (lf 11678351522) (lf 108203214755541699262988326) (lf 3187075) (lf 14764703795))) (node (node (node (lf 1215997189164187654) (lf 87970862596116) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1515577) (lf 2056437) (lf 136355548954736)) (node (node (lf 51129237069837) (lf 14764720220) (lf 51129237069837) (lf 51129237069837)) (lf 17248559265) (lf 140754603163894) (lf 8486529186987256873000)) (node (lf 125905424130211) (lf 138553499295900) (lf 3473719) (lf 9150666050922397696102)) (node (lf 1417357) (lf 7047258153) (lf 954848888547205148) (lf 76974940848136)))) (node (node (node (node (lf 1335431) (lf 127552476479496) (lf 1335431) (lf 1335431)) (lf 104465417232550) (lf 68727060930661) (lf 138548935098396)) (node (node (lf 7822230220957885309074) (lf 96767358402586) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819325083) (lf 16712114389) (lf 7895981168451274506268)) (node (lf 10537312397) (lf 121510330785941) (lf 141303956119745) (lf 9371909854331165917228)) (node (lf 15503581351) (lf 70925010313249) (lf 3162463) (lf 1112510063635562508))) (node (node (node (lf 1105927) (lf 96766418878476) (lf 1105927) (lf 1105927)) (lf 1080969475564880040) (lf 69826438291503) (lf 139649520484396)) (node (node (lf 88520954929301) (lf 10738188320) (lf 88520954929301) (lf 88520954929301)) (lf 16980123821) (lf 113643749955258445950943288) (lf 9150666010240467468316)) (node (lf 855771900802187414) (lf 8120967255) (lf 3260687) (lf 8855473085556978401338)) (node (lf 128104447385737) (lf 130307497681061) (lf 3309935) (lf 16577200160))) (node (node (node (lf 221195) (lf 573454) (lf 221195) (lf 221195)) (lf 93696104730989123072213014) (lf 132507057856689) (lf 123159664394326)) (node (node (lf 85232590957988797898440714) (lf 120958090969136) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 17114325151) (lf 14020102025499227553884) (lf 9298239963929923944478)) (node (lf 1008911880453079196) (lf 1810525) (lf 3309861) (lf 9298239993616737894484)) (node (lf 1417261) (lf 135255434215590) (lf 3416479) (lf 15570108467))) (node (node (node (lf 1812111379) (lf 90169885884436) (lf 1812111379) (lf 1812111379)) (lf 4362543145) (lf 2023651) (lf 139654620758136)) (node (node (lf 51129237020685) (lf 140752253354076) (lf 51129237020685) (lf 51129237020685)) (lf 680003) (lf 70927023841393) (lf 9150620980841263448104)) (node (lf 6641602578041397330052) (lf 69825498701855) (lf 3522875) (lf 9372081023002843512934)) (node (lf 97318390243469) (lf 8121032745) (lf 85772107743256) (lf 9126920200))))) (node (node (node (node (node (lf 155653) (lf 666607519023661064) (lf 155653) (lf 155653)) (lf 11611185293) (lf 1117024664621465828) (lf 92369446043676)) (node (node (lf 14161240211) (lf 9932881940) (lf 14161240211) (lf 14161240211)) (lf 12416622745) (lf 1859763) (lf 6641539521041959993372)) (node (node (lf 10537361557) (lf 129757942218856) (lf 10537361557) (lf 10537361557)) (lf 860169) (lf 70926889590897) (lf 9372062974519473537064)) (node (lf 8412526040113757855876) (lf 105785658228184424664186910) (lf 3227975) (lf 9127223304))) (node (node (node (lf 1409359877) (lf 1152996279988240392) (lf 1409359877) (lf 1409359877)) (lf 35737416605737) (lf 13429788193594314407980) (lf 136350046027806)) (node (node (lf 10268893319) (lf 129752707727386) (lf 10268893319) (lf 10268893319)) (lf 12953542837) (lf 16443547861) (lf 9150422815860589019164)) (node (lf 1302559) (lf 134155184283796) (lf 3178761) (lf 9297996778346138517550)) (node (lf 89464347826477860678582308) (lf 17248821409) (lf 3318163) (lf 1112477078823108628))) (node (node (node (lf 10134560903) (lf 129751768203276) (lf 10134560903) (lf 10134560903)) (lf 1532083) (lf 62129856946281) (lf 136351925076026)) (node (node (lf 101715631349897) (lf 8560280130087163756576) (lf 101715631349897) (lf 101715631349897)) (lf 4228341807) (lf 1153058410315186360) (lf 9150341752166807830558)) (node (lf 35736342749213) (lf 8120967253) (lf 3227925) (lf 9372026955618059157562)) (node (lf 8560118009301034123428) (lf 9003074085041039229092) (lf 3539315) (lf 1112510065246175268))) (node (node (node (lf 9887652997285959254020) (lf 901134) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1564851) (lf 141303419314353) (lf 126458870415456)) (node (node (lf 102265185853586) (lf 140749300564016) (lf 102265185853586) (lf 102265185853586)) (lf 11806492703664302850080) (lf 16980549869) (lf 7822257249148155150376)) (node (lf 1368227) (lf 12839492374438441861204) (lf 3211569) (lf 9150593984532266614870)) (node (lf 11879686309) (lf 7584161895) (lf 3383707) (lf 2023534)))) (node (node (node (node (lf 155659) (lf 87970057289736) (lf 155659) (lf 155659)) (lf 1433647) (lf 1117024664621465768) (lf 116558702215196)) (node (node (lf 83418980840616371656237074) (lf 140747421515796) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 16711688377) (lf 8121131093) (lf 6862945485923151052828)) (node (node (lf 14832345243) (lf 140753327095916) (lf 14832345243) (lf 14832345243)) (lf 1966304) (lf 141304359002353) (lf 7822257251347178405932)) (node (lf 11342766243) (lf 6510338141) (lf 3342667) (lf 74773099339784))) (node (node (node (lf 2483200005) (lf 81373255860236) (lf 2483200005) (lf 2483200005)) (lf 11216124835161333678124) (lf 1135039063399366828) (lf 102266124582956)) (node (node (lf 10671546503) (lf 8707854079378573721626) (lf 10671546503) (lf 10671546503)) (lf 16980074677) (lf 1040503) (lf 9298113862040845713436)) (node (lf 34636831121423) (lf 135254360342678) (lf 3244301) (lf 9298276001523035996206)) (node (lf 92919941079177) (lf 15369789603) (lf 3195245) (lf 1112485875318915098))) (node (node (node (lf 756688309476966532) (lf 76973196689420) (lf 756688309476966532) (lf 756688309476966532)) (lf 11363716797751741530132) (lf 62129856913457) (lf 139650862661696)) (node (node (lf 828750302635278472) (lf 120957285662756) (lf 828750302635278472) (lf 828750302635278472)) (lf 8523341855) (lf 17114833147) (lf 9371720695450234617886)) (node (lf 10625756967207516209176) (lf 991329) (lf 3277083) (lf 8855401042256591503444)) (node (lf 8560118009301034107016) (lf 1099008067021611172) (lf 3424633) (lf 573491))) (node (node (node (lf 11544002701) (lf 8117261028144852451348) (lf 11544002701) (lf 11544002701)) (lf 1368215) (lf 1007733) (lf 131956697071716)) (node (node (lf 51129505521691) (lf 15838576710) (lf 51129505521691) (lf 51129505521691)) (lf 141300197744817) (lf 2089087) (lf 9150539916047970631720)) (node (lf 55528894341157) (lf 12839492374438441811996) (lf 3473717) (lf 9150621013826612281444)) (node (lf 1417381) (lf 7047274537) (lf 3277185) (lf 135805256138846)))) (node (node (node (node (lf 1204357) (lf 9127378952) (lf 1204357) (lf 1204357)) (lf 11142328850567662002214) (lf 8255283307) (lf 126454307012636)) (node (node (lf 117110136316053) (lf 8117288053041151606810) (lf 117110136316053) (lf 117110136316053)) (lf 1414164371814629402) (lf 7852564533) (lf 9150341751067296202780)) (node (lf 10805813389) (lf 6241820755) (lf 141304224751841) (lf 9298113870836938735660)) (node (lf 11745419427) (lf 6510338081) (lf 3277149) (lf 1112477078286237708))) (node (node (node (lf 10000375941) (lf 87970325725196) (lf 10000375941) (lf 10000375941)) (lf 8855301943827497320616) (lf 69826572574823) (lf 131952938975276)) (node (node (lf 2214797333) (lf 96767761055776) (lf 2214797333) (lf 2214797333)) (lf 12953493677) (lf 2023655) (lf 8855473069064303984668)) (node (lf 105014166282395) (lf 8120885333) (lf 3162383) (lf 9150539925943575281722)) (node (lf 97318121808009) (lf 64328745918501) (lf 3162479) (lf 10737836064))) (node (node (node (lf 92369178402948) (lf 10737680398) (lf 92369178402948) (lf 92369178402948)) (lf 12148056213) (lf 111225898279995991999184944) (lf 131955623329876)) (node (node (lf 85231410240267290920763402) (lf 11006754852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12819325103) (lf 68727329366109) (lf 9298113863140357341214)) (node (lf 123708011454617) (lf 6241869851) (lf 3277089) (lf 9150621005030519259220)) (node (lf 12483674284) (lf 135255501365474) (lf 3219847) (lf 14764925020))) (node (node (node (lf 1215997190170861578) (lf 8117288049742616723476) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 4362543157) (lf 2007267) (lf 138554572243056)) (node (node (lf 18143888187405) (lf 127558113624156) (lf 18143888187405) (lf 18143888187405)) (lf 141300197630113) (lf 1153061709118619838) (lf 8855464068462118993960)) (node (lf 125906229469349) (lf 138553297895580) (lf 3359035) (lf 9298240003512342544486)) (node (lf 1941677) (lf 8121098345) (lf 1080949679992627228) (lf 630578720930889736)))) (node (node (node (node (lf 1335443) (lf 129751499767816) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 68727060930605) (lf 139648446742556)) (node (node (lf 7822230220957683957892) (lf 10335338522) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1532059) (lf 16712114357) (lf 9150359765465805717532)) (node (lf 121506572181645) (lf 134155184283858) (lf 141303419248833) (lf 9371954890327439704108)) (node (lf 15503515783) (lf 8657838113) (lf 3211615) (lf 417806))) (node (node (node (lf 1006706695) (lf 9395814412) (lf 1006706695) (lf 1006706695)) (lf 1080969475564863656) (lf 13503521126143666995246) (lf 116559910174766)) (node (node (lf 84122774184073) (lf 127554087092256) (lf 84122774184073) (lf 84122774184073)) (lf 864793395117523100) (lf 1153058410315284712) (lf 9298239962830412316700)) (node (lf 104464343359642) (lf 991319) (lf 3293455) (lf 9150620990736868098106)) (node (lf 101716705222793) (lf 130307766132901) (lf 3342703) (lf 11006271524))) (node (node (node (lf 1155085) (lf 14764703758) (lf 1155085) (lf 1155085)) (lf 1515699) (lf 17248952557) (lf 131955757547606)) (node (node (lf 837756402579759250) (lf 11811930160) (lf 837756402579759250) (lf 837756402579759250)) (lf 1581121) (lf 14020102025498824900700) (lf 9372080983420424912926)) (node (lf 1008911880453079192) (lf 68725987057749) (lf 3375401) (lf 9372026969911710318676)) (node (lf 26941055082509) (lf 1908841) (lf 3441021) (lf 15570722920))) (node (node (node (lf 10134659219) (lf 8117306064141126238228) (lf 10134659219) (lf 10134659219)) (lf 8120705081) (lf 2023635) (lf 6346382606463792283672)) (node (node (lf 88521223397525) (lf 15570108510) (lf 88521223397525) (lf 88521223397525)) (lf 811075) (lf 70927023841345) (lf 9150666016837537234984)) (node (lf 8412526040113757855906) (lf 69825364451359) (lf 3350935) (lf 9298276037806919712880)) (node (lf 130304007577765) (lf 128108608659625) (lf 86871619387416) (lf 74773099036680))))) (node (node (node (node (node (lf 155655) (lf 84671522357256) (lf 155655) (lf 155655)) (lf 15906218149) (lf 9150666052579048063144) (lf 94568469331996)) (node (node (lf 1220629) (lf 127553281785876) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 9224480056518695862450) (lf 7895918118056491204636)) (node (node (lf 121506572230805) (lf 15570157672) (lf 121506572230805) (lf 121506572230805)) (lf 876635) (lf 70926889590881) (lf 7895990184446622285868)) (node (lf 1368103) (lf 12913288357932669026334) (lf 3162443) (lf 12013600776))) (node (node (node (lf 2483101701) (lf 8707908112678497615880) (lf 2483101701) (lf 2483101701)) (lf 62125695672361) (lf 139104396091621) (lf 138549069316126)) (node (node (lf 14429659287) (lf 10335666202) (lf 14429659287) (lf 14429659287)) (lf 12953542829) (lf 16443547829) (lf 9297996768450533867548)) (node (lf 18144022454287) (lf 6376054855) (lf 3227913) (lf 8855392014166615818286)) (node (lf 89464347826474012186542088) (lf 140752589652128) (lf 3342687) (lf 1112485874916261908))) (node (node (node (lf 11208302727) (lf 9396142092) (lf 11208302727) (lf 11208302727)) (lf 1466531) (lf 70926084202605) (lf 138550948364346)) (node (node (lf 720660063086346376) (lf 8707854082677108604960) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228341791) (lf 8523849851) (lf 6420241643651337650206)) (node (lf 10625612834976808796184) (lf 991317) (lf 3326229) (lf 9298276008120105762874)) (node (lf 8560081976655523119240) (lf 1062977070778040484) (lf 3252619) (lf 12013928496))) (node (node (node (lf 94568470126724) (lf 17180917774) (lf 94568470126724) (lf 94568470126724)) (lf 1466535) (lf 16175145137) (lf 138553498501216)) (node (node (lf 1286173) (lf 14764703814) (lf 1286173) (lf 1286173)) (lf 12953575601) (lf 16980549853) (lf 9150422822457658785832)) (node (lf 1859747) (lf 12839366271999406669852) (lf 3309873) (lf 9371954913417183887446)) (node (lf 1450157) (lf 62129454243881) (lf 3408255) (lf 17181335680)))) (node (node (node (node (lf 548883) (lf 8707583853505326350344) (lf 548883) (lf 548883)) (lf 61026184060943) (lf 1117024664621449384) (lf 117658213859356)) (node (node (lf 83418980840616371656237060) (lf 8707854076080038838292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 16711622825) (lf 8121131061) (lf 7822176177757792567324)) (node (node (lf 88521223348365) (lf 17180917870) (lf 88521223348365) (lf 88521223348365)) (lf 14430150867) (lf 141304359002305) (lf 8412580083304722071596)) (node (lf 11745435815) (lf 70925010329693) (lf 3178845) (lf 74774777413640))) (node (node (node (lf 9463472261) (lf 84671790792716) (lf 9463472261) (lf 9463472261)) (lf 132504104607919) (lf 131957302001836) (lf 116559775957036)) (node (node (lf 14429708439) (lf 84669778083866) (lf 14429708439) (lf 14429708439)) (lf 12550774941) (lf 974951) (lf 8265105201110486532124)) (node (lf 52229017165839) (lf 16510541974) (lf 3260685) (lf 9372080992216517935150)) (node (lf 97318121824393) (lf 15504007331) (lf 3260781) (lf 16577151002))) (node (node (node (lf 83572078723204) (lf 1152998479011495948) (lf 83572078723204) (lf 83572078723204)) (lf 93091568007182266614972436) (lf 70926084202545) (lf 123159530176596)) (node (node (lf 828750302635262088) (lf 11006623780) (lf 828750302635262088) (lf 828750302635262088)) (lf 12953575599) (lf 2072701) (lf 9297942726354516951070)) (node (lf 106113677910169) (lf 794649) (lf 3326235) (lf 8855464092651374805076)) (node (lf 12550791341) (lf 1892455) (lf 3449251) (lf 1466438))) (node (node (node (lf 94568470126724) (lf 6051252713483388846100) (lf 94568470126724) (lf 94568470126724)) (lf 2023591) (lf 111830139851395718072385586) (lf 136354743648356)) (node (node (lf 15944730714125) (lf 901190) (lf 15944730714125) (lf 15944730714125)) (lf 12953460897) (lf 70927023726687) (lf 9298113868637915480104)) (node (lf 88253503491431971867082756) (lf 139103322218709) (lf 3359031) (lf 9150666049822886068324)) (node (lf 11611185293) (lf 7584161893) (lf 10201096216) (lf 140754065293406)))) (node (node (node (node (lf 1335429) (lf 120955406614536) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 1941613) (lf 131951865233436)) (node (node (lf 6641530511650192507012) (lf 8707583863400931000346) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1414197357364863026) (lf 16980582645) (lf 9297915703657241051164)) (node (lf 121506840682637) (lf 7852499029) (lf 141304224751809) (lf 9371900847131911159852)) (node (lf 15503515811) (lf 8657838173) (lf 3293533) (lf 12013633548))) (node (node (node (lf 11074117765) (lf 8560009903114404757516) (lf 11074117765) (lf 11074117765)) (lf 1080961229026328744) (lf 69826572574767) (lf 136350985551916)) (node (node (lf 1677893641) (lf 10737991712) (lf 1677893641) (lf 1677893641)) (lf 12953493661) (lf 2023639) (lf 9150620974244193681436)) (node (lf 855771900802187414) (lf 5839167513) (lf 3211535) (lf 9298113878533520130106)) (node (lf 128104984289445) (lf 130307766132963) (lf 3211631) (lf 12013797408))) (node (node (node (lf 106507) (lf 11006148622) (lf 106507) (lf 106507)) (lf 9002839869819446395028) (lf 141303419347177) (lf 138552693194836)) (node (node (lf 85232590831888008332066826) (lf 140748495257636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12819226783) (lf 14020102025499227619436) (lf 9298194927933650157598)) (node (lf 864779649745649816) (lf 6376087579) (lf 3195173) (lf 9298194957620464107604)) (node (lf 12483657890) (lf 1108013067185963174) (lf 3375485) (lf 770099))) (node (node (node (lf 9961448981879698046982) (lf 8707583860102396117012) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 3825639465) (lf 2007251) (lf 139654083887216)) (node (node (lf 51129505521685) (lf 129757136912476) (lf 51129505521685) (lf 51129505521685)) (lf 9445602264933327044768) (lf 140754603131070) (lf 9150611973642008690728)) (node (lf 125905424130181) (lf 69825498701911) (lf 3391803) (lf 9372026979807314968678)) (node (lf 15906218125) (lf 66528037642281) (lf 1080980466318344259) (lf 8559919828922833928200)))) (node (node (node (node (lf 89070240841860) (lf 9127706632) (lf 89070240841860) (lf 89070240841860)) (lf 62125695688749) (lf 68726792429613) (lf 117658348077086)) (node (node (lf 7822230220957885309060) (lf 120956614574106) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 2056379) (lf 16980549861) (lf 9297933718055750565916)) (node (lf 14832345237) (lf 120960574963860) (lf 9482770506747171700960) (lf 8486529189186280128556)) (node (lf 1384489) (lf 17248821469) (lf 3244383) (lf 1466382))) (node (node (node (lf 1543626759) (lf 120955675049996) (lf 1543626759) (lf 1543626759)) (lf 434227) (lf 13503584177088541573166) (lf 123156980039726)) (node (node (lf 88520954929289) (lf 129753110380576) (lf 88520954929289) (lf 88520954929289)) (lf 1135012671697289372) (lf 9445854497302812360888) (lf 9298275991627431346204)) (node (lf 104464343359638) (lf 712729) (lf 3326223) (lf 9298194943326812946490)) (node (lf 128104984289417) (lf 134705812644005) (lf 3457393) (lf 12013830180))) (node (node (node (lf 1206980094170578948) (lf 770062) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1564857) (lf 141303419347121) (lf 138552827412566)) (node (node (lf 86871888846994) (lf 127555160834096) (lf 86871888846994) (lf 86871888846994)) (lf 70922862469153) (lf 141304224653533) (lf 7822194198753371848744)) (node (lf 1008911880453062808) (lf 53332555767837) (lf 3457321) (lf 9298276022413756923988)) (node (lf 59926672416805) (lf 7047274597) (lf 3473789) (lf 15570231400))) (node (node (node (lf 10403094675) (lf 96766955749396) (lf 10403094675) (lf 10403094675)) (lf 8120639529) (lf 2023603) (lf 8265105198911463276568)) (node (node (lf 88521223397517) (lf 15838576734) (lf 88521223397517) (lf 88521223397517)) (lf 12027736550504384708614) (lf 70927023808625) (lf 9298239969427482083368)) (node (lf 8412490009117514285188) (lf 69825364418591) (lf 3408193) (lf 9372063014101892137072)) (node (lf 11879686285) (lf 132506789388457) (lf 116558433779736) (lf 5903624711100845686792))))) (node (node (node (node (node (lf 286727) (lf 8707556831907562078216) (lf 286727) (lf 286727)) (lf 130303739076749) (lf 1080992019110461608) (lf 98966515908636)) (node (node (lf 83417800140907063963435012) (lf 129752305074196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953526441) (lf 8389599349) (lf 8264852999531353325596)) (node (node (lf 10537361549) (lf 140753058660456) (lf 10537361549) (lf 10537361549)) (lf 1486246157188874250) (lf 70926621089857) (lf 8264925065921484406828)) (node (lf 3154452519) (lf 12913288357932668993566) (lf 3195211) (lf 9127780360))) (node (node (node (lf 1409392645) (lf 9445795890026731372552) (lf 1409392645) (lf 1409392645)) (lf 62126769446957) (lf 139104396091565) (lf 139648580960286)) (node (node (lf 10671546515) (lf 140747824168986) (lf 10671546515) (lf 10671546515)) (lf 12953542813) (lf 16443416757) (lf 8855392004271011168284)) (node (lf 52229017165851) (lf 16510542034) (lf 3178765) (lf 9150539919346505515054)) (node (lf 89464347826477860678582280) (lf 6913040483) (lf 3457383) (lf 9932529684))) (node (node (node (lf 1122313) (lf 140746884644876) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 62129856946225) (lf 131954281152576)) (node (node (lf 828750302635278484) (lf 96768029491236) (lf 828750302635278484) (lf 828750302635278484)) (lf 8523341883) (lf 8389615675) (lf 7895981169550786134046)) (node (lf 10625756950164884652056) (lf 696345) (lf 3162395) (lf 9372062984415078187066)) (node (lf 8560118005452542083208) (lf 1099005867797004452) (lf 3375481) (lf 16577331248))) (node (node (node (lf 10470137988) (lf 5903651739295679725588) (lf 10470137988) (lf 10470137988)) (lf 1564839) (lf 17248952497) (lf 139653010145376)) (node (node (lf 18143888236565) (lf 770118) (lf 18143888236565) (lf 18143888236565)) (lf 12953575585) (lf 16980484317) (lf 8486457129393218813992)) (node (lf 1351717) (lf 12839492374438441861148) (lf 3326257) (lf 9372081014206750490710)) (node (lf 11879686285) (lf 8121032807) (lf 3441023) (lf 1062970465587003443)))) (node (node (node (node (lf 548899) (lf 90169080578056) (lf 548899) (lf 548899)) (lf 61026049777679) (lf 7449976939) (lf 123155772080156)) (node (node (lf 99516071190675) (lf 6051252716781923729434) (lf 99516071190675) (lf 99516071190675)) (lf 16711622809) (lf 8389566565) (lf 8486258964412544385052)) (node (lf 10805813397) (lf 14295916691) (lf 141304358772929) (lf 8486457131592242069548)) (node (lf 11342766215) (lf 53332690051105) (lf 3195229) (lf 1044909887320383496))) (node (node (node (lf 10000343173) (lf 693631315811188748) (lf 10000343173) (lf 10000343173)) (lf 132504104607913) (lf 138554573168812) (lf 117659287601196)) (node (node (lf 1253401) (lf 90170691190816) (lf 1253401) (lf 1253401)) (lf 16980074669) (lf 2040055) (lf 9371909845535072895004)) (node (lf 52228882915343) (lf 6510272597) (lf 3293453) (lf 7896161328929044070458)) (node (lf 128104447402121) (lf 1876069) (lf 3309933) (lf 135800021565466))) (node (node (node (lf 92368171745412) (lf 9932275726) (lf 92368171745412) (lf 92368171745412)) (lf 12416622757) (lf 62129722695729) (lf 125358553464916)) (node (node (lf 1269787) (lf 127554355527716) (lf 1269787) (lf 1269787)) (lf 12953575583) (lf 68727732019293) (lf 8855392005370522796062)) (node (lf 123705863954585) (lf 991257) (lf 3178785) (lf 9150611997831264501844)) (node (lf 102266259734690) (lf 61029942616135) (lf 3473785) (lf 974918))) (node (node (node (lf 1215988393071165446) (lf 6493974571253223391252) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 9076653869361316282518) (lf 2023669) (lf 138553901154406)) (node (node (lf 51129237069845) (lf 17180917830) (lf 51129237069845) (lf 51129237069845)) (lf 17248559281) (lf 115457138711704186634747966) (lf 9371900844932887904296)) (node (lf 88255274378863047984037892) (lf 123160135106716) (lf 3408183) (lf 9298240002412830916708)) (node (lf 15906218149) (lf 8121032805) (lf 12885450816) (lf 5903588682303826657288)))) (node (node (node (node (lf 1204359) (lf 9127575560) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 62129722712109) (lf 136349911810076)) (node (node (lf 7822122132367603810436) (lf 90170288537626) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11585104751532957909018) (lf 16712114405) (lf 9371702679952213475356)) (node (lf 14832378013) (lf 6241820693) (lf 141304224686273) (lf 8265105209906579554348)) (node (lf 11745419399) (lf 6510321697) (lf 3342685) (lf 16577036300))) (node (node (node (lf 11074183301) (lf 90169349013516) (lf 11074183301) (lf 11074183301)) (lf 1080969475564880044) (lf 61030076833839) (lf 138550008840236)) (node (node (lf 2214797321) (lf 120957017227296) (lf 2214797321) (lf 2214797321)) (lf 16980123829) (lf 8658034793) (lf 9298194926834138529820)) (node (lf 87971601793174) (lf 794711) (lf 3244303) (lf 9371900854828492554298)) (node (lf 101716168319113) (lf 128108474425509) (lf 3285391) (lf 10738393120))) (node (node (node (lf 122891) (lf 11811553294) (lf 122891) (lf 122891)) (lf 516153) (lf 16175177961) (lf 139652204838996)) (node (node (lf 85232590957989897477251082) (lf 11811733552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 17114325167) (lf 14020102025499227619420) (lf 9150666011339979096094)) (node (lf 1008894837821505688) (lf 8255135771) (lf 3227941) (lf 9150666041026793046100)) (node (lf 12483674274) (lf 135255501365414) (lf 3391869) (lf 974942))) (node (node (node (lf 1204243) (lf 720657311621971988) (lf 1204243) (lf 1204243)) (lf 8120639541) (lf 2007219) (lf 138555109113976)) (node (node (lf 51129505521677) (lf 14764851292) (lf 51129505521677) (lf 51129505521677)) (lf 581699) (lf 2105473) (lf 8855473075661373751336)) (node (lf 125906229436549) (lf 53332690001951) (lf 3440955) (lf 9298276032309361573990)) (node (lf 11879686309) (lf 7584161833) (lf 1080987063388209219) (lf 9445363544462503018504)))) (node (node (node (node (lf 1089541) (lf 140746616209416) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 13429788193594314408036) (lf 123155906297886)) (node (node (lf 10268893331) (lf 10335535130) (lf 10268893331) (lf 10268893331)) (lf 16845856923) (lf 16980549845) (lf 8855220867485170778140)) (node (lf 14832345229) (lf 1098999269653364884) (lf 9482770506746634698944) (lf 9150611975841031946284)) (node (lf 26940786647049) (lf 15101304993) (lf 3277151) (lf 974862))) (node (node (node (lf 2617368583) (lf 9396011020) (lf 2617368583) (lf 2617368583)) (lf 483379) (lf 13503584177088541540398) (lf 131953073193006)) (node (node (lf 88520954912905) (lf 10738319392) (lf 88520954912905) (lf 88520954912905)) (lf 1135012671294636188) (lf 1153058410315284664) (lf 9372062967922403770396)) (node (lf 104464276209814) (lf 8120885273) (lf 3178773) (lf 9150666026733141884986)) (node (lf 128105521160329) (lf 134706081079461) (lf 3482023) (lf 11006828580))) (node (node (node (lf 1206988890263601156) (lf 15570108430) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1515687) (lf 16175177905) (lf 139652339056726)) (node (node (lf 102265185861787) (lf 129754184122416) (lf 102265185861787) (lf 102265185861787)) (lf 11806492703664705568800) (lf 17249050861) (lf 7822203205952626606120)) (node (lf 11208532131) (lf 68725987057693) (lf 3359023) (lf 9372062998708729348180)) (node (lf 59926672416781) (lf 57731273498665) (lf 3539325) (lf 15839158380))) (node (node (node (lf 14161191059) (lf 9932685332) (lf 14161191059) (lf 14161191059)) (lf 12953526453) (lf 2056371) (lf 9150548914451132366872)) (node (node (lf 10805813403) (lf 901214) (lf 10805813403) (lf 10805813403)) (lf 860231) (lf 70927023808577) (lf 9372026945722454507560)) (node (lf 8412526037914533249156) (lf 12913288357932669026390) (lf 3522881) (lf 9372081028500401651824)) (node (lf 15906250925) (lf 136904835899561) (lf 131951596797976) (lf 81372987424776))))))
set_option maxRecDepth 524288 in
private def p14857 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15e619a814681870e3c061446d8af211b24eec12706aa03522a3c353024a03542a3814693470d4c09289a301a9276e06088a893070c5c4c149d9825a0e4c4ebc9cd13ab051c4e9c5530a712746092806e939f01e404449cd825a01ba4e5c0411393049407489c780de247c02e499b82c2266a4e2c2830195270e0e881d5031a0b4c10c438d871a0d8a4e0c1db00bd027624d809c8b0304bc2c04215842a07424dfc12f00e526f604a84a7012d26ee1d08370933312dc4cc49b980f203b425c416582ca0f1a4dbc45d09ba10ba150c2a101c126d60f4842c8a4725842918048813b0a1425f4099813a004c04c49b383de10b24d8c02d03ea01a24d7c91f124526b629380628b4f0ea41ea42598b4e09622a5c54b060d03661a980d881870d441b240bd818602f24b9c35112e526ae298805c935311641dd842c934f082c1ff49a580f203bc06a40ab814e02ac00e49a38a9614e403749a180f203524cfc017009925ce1c5836492cf246403a496389a21144211404b9152012a4b0c03b126121ce07d894c8bd706f405f80508bd3085c13745e38af217a22ecc0f9004e018a2e9c91b06a6174c06a45d792360d4c06c85d3801a15c22e8c35300f203622e6c03b00dd17160ef89748b8700ec03845c1825e12e4002806e8377103c106843c835b06b40dd826e8b5f00ec293891d00e1161e02a85ae8b03009c4b044b980b2258a1e8c0ed10e50a4e25683d0847f08fc14944a9895212e2277c4ab09dd0bf617b82fc81a7016406940d980b2036206bc05901ad035602c80d480e7015c0394249847a0922126c23d049901d602b807480df015c037405d80aa0172030c05500c1018e02a80628af316042bc457b8b9a161a2a6c57b0a9915162bd85448a7b15ec29e45858ba616122aac5d30aa916de2ec85d68aeb17642ba455f8bc6157a2d9c5b70bd5160e2e285828ae317442b845998ba216ca2c4c5d10b3111b62e1846c8b0f170423643078b120c1a2c2c587060d15c62c2830684b315c412c456f8ade0962491c057124514ce257896686230b2429940a9862202a24a9c4b112a50f5e25983d6927f12bc49f493b895e24ea261c4af098524f6259893c839712cc0e544f1896213c2279c4b109e5130625784c0897b12bc25e44bb895e12ea27ac4b109e912fe25784be922712cc48943d989660f621e9c4b307a5243e249890e922312cc48843d589660f52193c4b5064d0cb625a832c88fb11f44b9495b8a22256a1ffc1ef129d0f161ff83c48b3f16dc2cf496180aa03b403c896100c526760f1894e9337078c0be499989da1df24cbc4b70ce116e605f802f0099168e2d185b8932b13b421e48a9808622a24c9c1e700d522a6022826e830704544bf4053837a0146028801100a505ee0c1801502f506fe0df826e8a93174c2a4458f9152163a4c8c40d08160ea41ec45298ba614a24c7c3a3061526361cc8366865712d4195498b82c207522b3c57b0acd262600c817c8a83174c2a049878a5a26162a9814a930702cc04445438b8a150a2a3c5470ba2153a4c0c031018606dc0294979806a25e24bfc02d00cd25f60b0817892f70e341b3494583da2512298c57b0a6125e60f6806c8aa716dc2a949778ba6163a4bac02100bd25ce132848307a9037e14d80de8a9716dc2a54939834224e24b8c1eb02c205f24b7c96b00bd25b60fb8230848f091c122801c92d7245c21145658b4615924b4c055004e03cc02e45af804e018c48b84208653168c2d740a981520ca2299c4c5095613e421a84ee8a4714cc2e88522925b098412e813e8b17162c18345258b8a14922d5c5d30b5515f6257892c849715f41254967851e24b214bc23f01a20a5a4b2c23f052d17862f185e0851b12bc14684bc92c70d5409780d492c303542efc91b0a4d15fe2bf85810bbd15ce2f1857292bf03c4434495d90e220ac074886892b712bc1468495080212f22b6c2590ada156a125c23d0495132e25884cb09e114862908575052916fe4ad81a68abb16fc2ae45cb8b9a172a4adc55d0b7e173a09dc5690b9104de09b82690275230e0a385291153174c2a848499152212407488c28b4f16fc2d34959895e126c14284bc8afb15f42b4c5d90ad10f5e0cc83d68b7b16fc2de486781ee219a4abc4a504a921ce07880e910e50956120825492ab131c14ac23f0529254e26584f292a304440ae494f82c207424a0c30d06410f2e25a80a5061a0ca21e2c4af092e25021d6c4b3032a0eb41ea40cd878a11cc1e540c5819a0984062494d80fa03724a5c4a30781252606580c9021b04344a3c03300cd081e1038945806a01a24a1c0330236019a261c28b09850c8e257828d09850c7618e8475064507e60fc8068839706441eb41c5838a097c0e54941851a130249fc28f098524f60cc83a907a924ee24b84ba927300a40ed805f126f08a429485d30ac524d629685938b6e164a2acc5a30ab10a6614c813301b524ce0208931841a01c22abc0290aae017e02a805e925f115c216492d892a12fa038c05700e124ae0f380689253006400a8927837a013a492c447084115b62f1856c9247010403849218372013a48fc527123b174429940bd817a09ba48dc5d10a8d24662a485d30a69245e2d785a30a5d155e0b7852b0b8a155a48ac4b3032209ba489c19907b124460c883d4921f09cc11e816b0491) (q (ReplayFast.packedGroup 6 0xcbe1978578954703a40a34a87871e2a1a550c0f909a225aa49bc93714692a7e13f826e924300c44904089816a03bc0444a9d837e02f402842a583ae074415282ad02b9143628689528adf103c53e45218a4215ba54dc01b14512a66207857094cf103c2c24a3b833a224a211c40f084527861a889e09463000c51d407b805e02ec03d80969343040c07048b1864a0e02449c16103d62532435c1eb1461219e07389a086cb0d4c1b2458f8296163c1b5436581d60d921c0c12706aa0e02335c1f114cd121602c88b0857b0a6c15e43bd877a12121e8c3d10cd603cc07c88928cd70f44433886a8cd319a433583e10cd92a5e186831a948707fc1eb40c381ee030a458c3550ae1035e1aa812701ad223e45880f1111d28c601b82531461101625984049347075451e816481a703b406944fb8142031a160c4fb0581175e07589a28a8f03ac2a345d380b2175a2c0c0590ba515fe0788a4288430d542c0427783c210820ddc447037504ee13b813a8a07140c2bf40a38606028a058c023016109460178250951707bc545429387be0a4a51bc1eb146d28361638a0c8ba303bc2e8467d850619f2054c4b501512a56176823a952704041b84a91888e10ea547c1b900a129161a88380922312941e044f580a611940de84f506150fee1d483fb1221253601b8a44820b04144a64a8d8a2614ca14cc0ff0531154615482b102a9150600285510a8202224f0c39313c12a2e01881b902c20eec0be4473897e11cc24b83d987b2101a544c08f00392a1e1a88366935307ec4d449ef81ce27ba4e7c0e7139d2a1624c84ba95070bdc53e4a53825a0e3c1a88a52950311941854a7f861a0c9a53ec3510ae129ee0ed80628973083425c4249858e132414a85e309dd04ee124813b0d65123603e80da8583131424682c089af131c26b4a7984fa12a22bfc48707ea12a2246c57f09a9092624682488a2b1454145857c94ef125425d4a5d8bc2142a27ac15304750b5e16b84f494b3135c52bc5b70b91290e1a98a430bbe0182331c4e106e1095614084a502e60952142c49b050a130231ec20b047114de26f842e87af139c217430994ae237c22083091212218447e88eb041a24cc020853b0a6e168c2c18a5d08c2240c52c843f05fa0dd431e83d70cc5297643088eb0082295c46f89091266083447e8441121613b421e83050722297249fc93f0646014252ec3250a72167c1bf82ff1206118452e890894a7294c1c04a758a7a169225cc12f0972246439c4a7386a22782538c0f700c129be18b888694db00c412781b702f108ae1148279045529ae08f8978938300a44e040df8216037a278c10309e129a607488a294cf041c0354203806a080c083806c94cb258410689fb93f608a2531c11f14c307c40354a5f8166051a21ec43d00e12976276890a931300f4094806e802300444c4443d8a76168c21e4a5b8062266a52cc3cf11d5295e2328a5094ab0ea41e94a538b4a14f40374a519206293e17f88ea949b073c00d80e080d300b40344a4b8606240a524c0e30036073a523c10912fd29161298178948703c406a4a41840a28da1d3c28301260322149c189074e0a4a51fc29b03a528f60f7898a841308240354a3b86a603ac06a4a39805a07c40344a3782c20a6c0ea4a3583be017a2b5c2dd0ad526ae1b389ab0b2d287e50f80629467287c0304a3182c206022b5c39b029509362b5824c945f006c0bf4a2d816617f2515c12f0b9927c608a806a8e0f215443083b110bd1c1608f806c8d8b1b1438283770e0d19f6049867c81470c04474409f8146027c00e476391520072329c3b11081170648d891d0b8117fe46d812f10ad0d262ff8653069219c2340c2ff107519fe19383368cfb129c12a433d898a142c26b85b70bc90cde19b833d0cfa0d2c33f433d869e0d343b14337866e0cec19e86808e73010403a46b3891a27c21f4c3e90d650fde1f4873887e715cc2ea43e387c60fcc1fb86f8945300dc04a4a2780f60252512c3b10f79248e11589fb12451bce3798a2507ee0fb437a4a258de61bec1f8876c8de70fcc1fc83ef0de5288e0ef84470845288607c8a0f143f24d41b24a1d8456158c2b08529123a017c000807493cf08344f34a1b81d2077c030438589da0e124c9c11f132525ae4b5806294330bb411b49a586a6269250bc31712e50946060825101292856297853b00be00040374a1381c2284600d81d4941f009c07c805c816302c40738079011214fc48e89e489e301f4238c29b01c10f5627a84f104ba11c425f424783320f520c9c01d048e064c137442180520ec42104a0d89922592505c49106c2135a285c4c509dd0b7e28582d712a50b0627d82c105bd25ee1a8897a941300a40f0805e940f133421741f9806a07e22b5c55d0ad52816080836e940700844f5c0f700b90d8e2668370860f0c1c2c98362880b12bc202491792e60d444f544218842245c02f4a0186a616124ffc02700bd050e0a1822a93fb08a403989fb923a15824fcc53d0b1527de020806e93c702dc4f149f5841a01ca4f9c02d12550e66268839906d527c613b84a893df01e44ee49ed840201a24ebc12d071e275a4f5c593060d27a606189cd0a7a165a4f3c12500e610ec2d1853a93cb04942e649e3807627624f0c325070102b6056832c924b103c49241bf835e06fa4efc5450b2d) (ReplayFast.packedGroup 6 0x27120d5c2b5056e0dc20afc1ab02bd01b6016806c87e30a0c04980c6802306e4008892086fb2a7c167c4af096a0b3c3d787ed07e20df2218cae3116d0d6e42488a101d603c441a418f831e0d6a1f8c3f10862034430785050c3110c632285050c810fc630f85050c490df630b864301a2188a1bcc2b7056610c21bbc395071621321bac1530a360bd214bc2c5052d0d7e24584910d79075e1fa8a788037006c0eb418f81ca0d7c0c742cf86fa0b3c31383750c390b3e1bb83790cbd04e60a682cf0271065e1668197153d05f60a683f082bf057c0be464d819606b60d689da86fb199c32c837d0c3d0fa61dd840c87c719341f183e707f21bda1f0c65507d21a3c1f0869087d30fd41f446558d261ae41f286b487e30b3c1f844b189620b4454f4199859a12cc0cc8a9e8c9b0f8c3b883eb0df50fc6070813487db054c06543dd87da0f741f883ef0df10fb61f683e707d61bd21f6c6f107f21daa0cdc66907ba0fb41f78770831706540cd818a86bf0d841af864c86bb0d7432a86ad06fa1ac232ac37906ee1aba1aec6870d0a0dd4344435b831e183c1ad860a831f186432a835d0cc9062e0488a888113063c0c5402380460c5c044461387222a322fcc1250b8227722a7c91b0a9e275a2a0c4d112f512ee09689d90a82275a254c91f1399122625d893b092a10a21fdca0301ee261a1a7c12d13e90c3630b830d0c2212241f784a8861b185c18686070d660d3c1fc8602869f185c18686070d660f9c1fd8612861b185c186834f06db185c1a2860a8317062c00e430d894a185c0b986030d9a12a4243848b0c32182c2fc833b06961834307830d06da0c7a366c3f90c2d0d3e33e834e8bf3024c1a7c34f0bf102b605680a901c512660c6821885170a2c24c46cb804a0122019c03312551b2636c86cd086a1b6a26dc4c909dd1366051881888d704644a343f3825a275a171c01b01c50b8626384d507e62592140c4d908d6136a137c241050209ba12bc2e304ae0b82363c6c70e2e1b241be871a8d8f1c6436383750d951c661bb83790e3126b601389ac84630794118448585ee1212558c1611561140e13e8502961314d429489c094670e5c5194b07923e280a582c057123a15c400489cc95330bdc54c45d781e204942c0852713d6000400185d6930703d44c1416f83ba05ba0f6c1ed00d1288e2078a229273112c1068938935f08344d74af383c211142078af2931f11844c7499f8026267a4c5c1eb1315055605f815496070374210889c82ab043c0aa4b0183ca08ea340c68110812bfe43e831711b117fe2ff889895fb194c41b40178026005c0274afb803200540274af981f2161a569c32d066d298641e83171055056e16682d502b5297e16981d493f720ec020882893d327ec03849d78726297a4d2c0f513ad246609789a5123227da4ddca0f01f22b4a2cbc0c301ee27a42cb80010a6227aa4c6c4dd137503f607e897e8ce7044c530445188a219ca4b1c1df14e214bc29683290b26258c182898c95ef065400e4af584d6097c0644af389a225ba578c1e3039d0826089820895df0764576c24504860752575c245048607a40ea4ae983c62a960d98aa4934303a44d049dd8a9e051a4d0c91b090a00344ee429f80fa0a7c4d04ae794fa149a572c0f5107929360f28a4c94ab24d41b541cb839629541d6817c95c703a444e45b38b6616b2570c07d13412b7e2118900956713445594add83ca28fa56dc27d034529360858a4c95b30c044054ad781460bfc40c4381870227ba56ac0f90bb22b4e49a8a16884f109c1b84381870215362a685a495a316042c64acf910a2b0e17f887e8b0f0ec42c340a5814a0cb255ec029004e21e2552c031158522ae07b88aa911f03dc4474a8d89da199a069c07901a5252e2738aa48b0f078420784430b0d0ab62708aa4854f038c06e82a7055a08ea489c4af096611bc23c8abc812f0c6403f80968637128c18d8481078d1d3e4a584810641116625b874e835306c40d4826e885b09ac12f80c6876b116411a842d085e0ed454689130815293614d8a4c959b045c14d8a128a6703c42e045158a6614540ae4acb83d210ba4dac1bd08b207fc54a49a3873e0c2a462c45f13691d96192839109da1d92239c30b158a0e74239899089c70a6c21784e3134522ae07488aa81f701f407d8094912b2314078889494871164521442d88b210b2119c20b033a08ca1c2c0990556075400d8aca86ab0d5409783849597005404b4ac989ce10c2563c12d13ed276e017804f13b6014224bc28f018d05fe04e84bf092e05fa562c4b3095e102a561c241048a05e2118c21705ca08c21d4ca8d075111c608584708a3f0e7428f44998afa12fc24c8372953f090454f446388c60bbc1194ac1848609140eb4abf85e6119c11b496d85da25b2211c4d108452af61e484089577006400a804c9573164c1b4454b80aa0d542a589b8956f13b421e4ab5836a224a52dc1b314b52ace2078445083d2a6e1cf8370929b094c4a6467389a219ca4a6ca9b12992ac60f181d4955f0ebc4b84423888a108a554c2ed15512ab6031891f00e902860ae80a102b12aae233898e92a302fc4a84aa983ee08ea1d4c3a9093a10321d4c40d08160ea41e44aa78b86082c0f18232931b03dc268898c954b042c1b849ad81da0172458c0ed090a26b22bcc3931161))) (q (ReplayFast.packedGroup 6 0x69c0c28189153e12cc3aa4139856e0a8c09c849b068a1d1209cc50f05d2126c15b81390f02057c54f84b506661d9a0afc2b30546188a09cc0cf026a143c28d82e909ee04e42e3824909360adc21a843302be0de439581990eed057e15b82830cde09040cc89150dc104e62b985e107f1033e09a80d10a1e146c27b815307e2126c15182b70316057c2e385730bc2033c1b0877f07f21d02067c75b0e6213245068297019e04e4367418b8ef60d843ab415f826a0344287851b05d213dc0a983f105460adc141824102be062c0c883610dd2063454f84b506761d2a0c8c51b068a1d620c5c19106c21bf4394877f0e8224540c5877283231ba4392875b0e6224543a8818b887209220afc2b702a60fc428d815f09ee0cf20afc48b090e1d6209ac2b50936054c1f8836c81a3146c27b849b056a0a8c15b81910382034409a86a10d4a1a8c345841b032e140a09ac2e905660a8c0ca815f0aee172c06881c10a3613dc0a983f109360ad41f081350d721a9c348848b14f1057e06881c10a3613dc0a983f109360ad415b815f0d721a9c35d86910916131c26b818b0bb61a7c2e5819907c229e20afc2e905660a8c0ca813581a2070428784f702a60fc424d82b5056e04d4349868f0d1a1a5c34a848b0c4d04d6068850f09ee054c1f8849b056a0adc09a835f0d520dd43554135826a075c2e385c90bc216dc26b86b70d8210cc16384da826b1ad435e86270d7d03460e0819105d20bbc27b82b305460c7c14080d1092204d426384d70bb617542e58573052e057c0c98225074d064e287851b0936064c36b81ab0ef9064e0cc851b09ee126c1f18a7883170b0c14a415f85660a8c0e941358502034418f81910a1e146c17484f702a6126c1518283026a062c06341358922057c3a38743026a106c0cb415f8922131450585db0bba172c2de81350e761cfc1f28433044a106c22941358a060fdc53c40d185020c7c0c8850f0a3613dc24d82a3056e0a0c06887410e8a1d2411283f504fa0de42e385cf0abe157409a872303321cf40c481a7008e0fb209ac225086a061c164821281a30a0418f850f0a360ba427b815309360adc1f785730bc20fe43c083790b9e15740af872d058608fc06780d1026a1b6a0afc49b056e143c3c0851b0efe0fd40c8822505de004414181990ef2062456d816712ae024404781930f92057a1fcc2b7058e132414b8a0d09de033c09c86c90db2066421986d487df0a0418f81910a3613dc24d82b70b8e0de43bd822505660ba417782a3074f064c3e4862486f3122c19e4281863e0644287851b05d20bbc0a983f109360a8c15b828305021d6439a87610eba08941fa827d0336156c0658193008e1f240d38185153d066e2648573052e28340cd86d285030c7c287851b09ee054c1f8849b05460a0439987310e6e121c28184c514b10a0618f81910a1e146c27b815307e2126c26383750eae1d7c20d82810baa15cc14b8a0d03361b421bac4f7090e135c2ed85cb067b0fe453c431f8382143c28d84f702a60fc424d82a3056e0c7c37586ef0dd21b8c37682c7090e0cf421984350dce066436f41c183220ba4177801105660ad4151828302e6064c0e0806d0c462a7c3e187c903b61e6218fc2b70546126c1ba831f068a1b921bac3450e010c7e28784f70922131c26b85d50ae60a5c1a287030d8606ae506819b819e04e20cbca57050106460a982830322031a0c9c15307e20adc30f4191811e0244287851b02a60fc424d82b305460adc14184f90c6a18b40af8333096a18ba0c7c4311079057e16681970325024e1a5883315ca20aa032c82d107a03bc415401180220e9c15980110cfa024c25381ab0506090403280c705ce02f423d831e80cb00c40af40118806024415982b500ca0fbc00882b7032220cc0a9818e83230044201809105660ad4032879707de0adc14182410282063c1bc82ef05d2146428d8375153e032c42089db0322066a1bcc283056e0a8c15a82b306f20044201825301220fbc032879702820904570840d05ca1932206c837105a210c423883901d60774268869c88070a0c06382b5056e054c0c783ef802206ac15982b500d620f20cac4b303322a7c0ca81ce86970d2c44080f3116d0d2e07b80f910e10d0e455889480230a0c1a1815301960adc15a82b3069610341a181530712126c1bc82db015e100c2578605002218a430c86110c2e10741f789028c5303dc07c886f03be21d2302cabd0c0a03dc07c886d03c221d2302c6190c22017420e852d130a22f2257c2b7056a0acc1a5840d0686054c24d81ab06f20a8c047825302fa12341b680f7111e078444a440d8c6e18141b0862c8807054c0d582ef07490dd61ba840286970a0c159849b06860d2c0a981ab018e094c20681e1119510360d5837911e90d2e31a83450c590d0e24d82b3081a0ad415b818f093606ac1bc82b711ea0d0c20e8665069619da1a1c661068619b224dc49b095e0a0c1208285097e0bc417480c701962a7c0d789da8c4f0b1c219833c8c4b188c54f43438686193a0e0c62303810df6258837c8c47058c0ea440d8c6218d41a1862c831712cc0c58a9e8807103448a84028c3f0ad41b944f989f218a4161862a89f318a431986370c6a18e421a848709f20cf20d5c2b7056a06ac0a983f106e5187601687048c1f0b340e9450582a6) (q (ReplayFast.packedGroup 6 0x5960e8894f02c9087607b821c848b0c94122424786022052122c04114a5090e1698a3c82bf09d40af4195822e06520c3c279030d0536144814c84830b44286423f83e6138a117c027116108b60138aa0844f2b144c8422585ee299a111c12f112101960ba8064843f0b644a9421d825a271a109c2b103a9075e021832a83a70a6c0f982e303a9073e14d81f3142506461dd884082eb06444af8880806b10940ba8035039e075c28981d307c5075e01a8175077610940e9848907c5074e1ff83b90776091a01ac1cf09ce00dc01a801f077613344798389108223ec442835101f226aa0e7c4250615006e00d80e08393111c0ef801d041a000449b41c782c207ac53641b789461d3a0bcc1b70062014457d828302f1070e125825683832574076883301ce20b20d7c079097106b6102842a835707cc21741a788be0c2a0cac3a10cc503b607c819501da22720d2c91d081e15c40048930832b03cc0768891073e03940d2898f032a2a6a0d2c0ed0347226c17f88a08337115c185419983e60f5a0cbc1f308ae0f5a0cac4cb113e229430988a6832728d448f8930832303b407c889c831b04644bc418b86a213441c64187830e087c0d1418586a20c1a0c0c977140e0d9a0b9c40f02e503660ef89250b5216c448e85311262000451a40cf83ba067c0c2406d83be01b445e407f853a262a03bc07f006e04741298319013501b60ec806d03b622bc4a783bb146e22e444888bb116a214c09b88bf127a04bc1e7862080db01b40ed88ae80db07640ed8ac900b6086c4a7816110d628f452083d1024201dc0bd8181031a00c406782a901b20b7c4ad806d039209c430886090c2e181c30d890f09fe15a42e4830c81b31854113860880db0f6c16f895b0c0e186c304806d0c2d033e0c6842b057e0a1c0678455039101de02d81d903be2b244358a410242224451e829d129e0b4c1e88aed0436093c15582a3085601dc30886190c12123c1118603031a072422a840109e6185c30d827b058101de51e829102c200c445b887100ee177c4d640778ba203643d180770ec506162238a6482fb027c063417783c225d20b9c44304ed05a60dc8892829b053427d4011813e00420afc49302d209340d24153899610ba09dc3db09ee112427684cb0eea0f9c1f5877d051a1bfa05ec0bd008a010c54e40bd809a013c0d780bc8273023c3c283010f9904d6207858a811f1f1457487c5011e2bac3ef408f8fc200642418477082a0f2409a808f0fb611f42218769079e1f3209ac48308ee0f243e28019090609940de83d8804701e401140db81d2049430040d18bee161200ccaef003101b627f813a80331f84036848308fe11dc131825b0032119422f846708fa13cc25e80d1154a0f0c18487e5011e1c74390871f087213fc384822d0e1903460f2806c819716bc4ba401981960064036824504861e143ca879d12ea00ec293891d00e2082c578401984ca01b4232825b038e11f423b8467097a117c24183c30031032e036846500da120c23b826504b611f43ed845f08ce07e41e084bd038e0f72048c38f1489023e51287da80db098c13282191581007610689e880330f743ed401180220a0c06582f105ce0534008806d05660ad415182b705060324246862306f90046008806d00320bc405f828312ae05dc12a82e7029a0ad415182b70482013c00b80451152036c25882ce80330a0c09a80d105d20bbc15982a3003a00640228219039d0076008828312ae023c048801d075612941e380110506255c0478091003a01b4068849b05660a8c15b81390a3a188c258413987fa2bea068c28301a204d612980c681a304d457d82830546034415980cf039d0346141801112ae023c048813509360acc151824102720b94068840b158a2a7c4548af681a30a8c15a82830022255c04782b3093601b409a813902fa0b944ab824101a209b40d640d1894a0acc15a82a309622a7c25a84b301a20d741f187ea8273183c17a413580220a0c0b98135061601b615a82b702a60fc40368373074904d611783fd05ea099c0e140d1896611e456283e308d60f0c57083d706b5033e166822d05e901b60a983f109360acc15184f705de143c0688135019e04e41b0806d02be12cc0c286dd0e2a1c44385870f0a060b1c2198a5d0b8d06161b082a303221ec40c980f50f562b843d2415f80da034409a813906c2033c28782e905de13dc0a983f109360acc1518a9f030a1414023815f083606440c9818b0dc61ccc281827d07ea16fa0c5c195090e1d7c0c58a0d0ea615d40cc85e506221c9a0cac4c709aa0b842ed82c70b961d7c28186ee832703ac07880ef106211ac4374191844a087437786e30dbe066412484330dcd057e36e87150e221c2c281827d07ea131424382c70b8e173c2e485e10aba16dc27781a7088e1352036c1530506032c14182e904822454068813502720d840a983f10ca20ad4159801104aa023c04882e901a204d409c80cf0a1e13dc0a983f109360a8c0368089153d01b60368361096a057c32b818b0e5e0cec399418b858e10cc50685e30a15057e07580f10f2504e6067850f05d213dc0a983f105460adc141824102721cd43b0815f0dda24543aa84330491057e15b815307e204d409c82a30e6a143c3b0819b0ab6126c3ae82b30e26033c1748283044a09f41fa80cb008e) (ReplayFast.packedGroup 6 0xc7c014839f02b223740ed88e912661f7444285350342092e294894b049506863ec805f120505661cf811704fe083422582ff0342076c00389fd11d6048c273898d03e60aa40ac88e6857b0b3415e831f91760b8e17f88b4859b0ae4070835900260b3448188851142078421088fa859b2b0c0768587149d0ae612088ce855b298c00e4025804a00ec0cf8522816302dc15680b0855f0e4c17142ad86820cf2147c3930bf10a1617f8303102509fe17f88d684830bfc464417d825a0d3c4e989d6803b20f4016817d003908d60a9837a83bb1fcc3fa815302f60de43fb41c79072210c41f8241108d05f60be836083870a141e2897c82fb20a43408a8b02fa0834421840f088e20fc1a7853b0a72168c2cf8995107615e4423882d036f0e74156417d907206cc0d7817d08be07ec11d8235136e130c0e18191118905f60be81af836600c42328927151e01140c1417d8436023c0d9803103c6045618f847915622674169804e8183014457d81c702f9004610d808f036600c40f18161063e25f411d823508f209fc00882cd009500761b0802d018220a4340819710721a0441b88431076111c0ee840f041a0104491843d05b60b74275884709c20452003c1a108960774003800100390666421882d081e279a003c1a1041a112c0ee800681830664017868108ca06f44938051008a03042394199805a05043408465037a01442168183844e0a3c23940e188be0662016c013116e06dc009802d01c2216c4a288cb0306082446c8815019e23d20c1c0fd131e23c4472804111b2227447c820d07220b0a070c1b7002600b4070815d902a0c0447240e188ca25fc0de813f061500b641e8013836e004c419802d01c2214a08ac4610a3d0386050894312fe291c0728891116a22cc43881af117100b6419802d01432b6445a402d88ca00cc01681bd124e0144033c0450086125c113401382ba060c08a839f00ce27c40098a9b055e038415c80a082bb05740db43618fe20b5e180883a82bb20fc1cf898f022e0dbc10f8a7f108e1d9441d41598d8a0b5c36340a182b20574050892d12910906106840f156d087e1cf8a9b043e09040ac41b7836e22dc0db88f306c206dc1b94361836e20f4089c11312fd07162248996836f06dc41981f106d906de1cf8681021a060c08a897913260714185836f06e20d8426c81b7093e11a4190851109020f4c1ee438190820df618187f081370e4415f4007803a08a4003809b0ac50dee0bd8379889226621bac8f306e70c0c40a436d90160c0c45d436193e204541cf84270615090e121889286bf0bb44a8409b8aaa026a1aec46f08f20f24202435b91da010443142ab8556179a1a1c12515450b96105812305c90a361a184f105190d561d682150b4d0d163c687fb0f160c54400416f923a05ba11bc0b7016a21da0a4c4ab095a10fa03fc0730292082c16d823680ef01fc43580770779035603c812f01aa15341aa433d824a27544f2432b81d2229a191c4dd08ba2b2a18fc99b122225f2053c0df08e2085c05342bd83ca2b32053c0a702790aee2948549146227aa150c0ff05da079414d82bd0576128415084e8852f02dc14b42bd81fe0af218cc36513be273a141c95509a6133c23642818246037212ac35116090756464817311d1074e0f9825482c707cc140829b03aa058c10c82d503a507360878282815b07340564315807a0b42189caaf01b10a0e05f828285432844150405f83be00f402f42bf857e26fa01ec52f007a149a188c1f313850c3625b83b10ed90bd607c84d10bb208b4296830515710a0e1298282853f0a7c274400381e215fc00182b085b302fc16c42c985ee0b22178c02914f50ba643188ff1112108445242e58a7a1ce2171c32507010b86335889885bf078456a42d9821e057201ec5650b46247401e42d183be27fa167c1dd03be20da164c2c9126505be0b781a4852f02d443a40c38042030a0b7c1bb06f627d204dc1a1076205ba04ac0a9012a026a149c40f15cd09661a88296812b0f2c04a422b94ea291201ec1df088e103c10680d9039224c40dd893313ea08ac21d8189052600f41658258859314f409a42c78cea0b5c31f42c3825e0d5453a8074839f03fc0e742c194560afe53a8354856f13c444b42b583de10ba121c3ff04861262126c10f017e25320e1c3db049905ee49d817a834b015c0d2417984e6070a09ac057026904fe0a88050815702ac09f404f8062013c0bc88a885070a0c51442b38566217445c8125113d0ace1118853024e21420bdc959064605ea10ec21d0566141c2808678856719c427f8674843b191c32484fd0c95030e01d821c812314b42c985530a4e162407b812d0122030a158c005138d02461978090817300dc129810f0172289a155c315062615ea154ca7f06e50a761a980f1143d088e0968222852f03dc519429581e22012148c1b312d90a3607b80f311190a260918125020a228a0d6c4e703590a1e0d98aa88507004c517428183e628fa13ec1ff143109ee192865a84f3048c4394277862e182a13ac005130509c60d9889284cf07cc56442658216073a0f8c1f10c39098e0f2829b1491096e335889684af0d444fc8ac6830f09e42b6818684ab137c22a842e80b30164500424f83ca118a046c12f01e2271a045c08d0006022a126c3e3127a1bca125c0ed00c5)))) (q (q (ReplayFast.packedGroup 6 0x416007831e81bb23140f48354813713c444840759066003e009800f020a01d409f8159041a026c099802903b62704065852702ae205c29980dc8267203c466803b004202341a081cf112d026e106898f01362704293891d126624c401c85b911ce26ec43f409b919a1f043de88d51376026c43c8897005e21cc09980bc82b3232c014820d0fa21f4c02f88f508ae23c44c788f9089a13b4163413f820a00744c78377107e211c276801d06a2083441d89fb064a0b0c1bf882d0b42168c0dd81cf108501d6009800f020a23644c788e3072a236c1a884ed11ae236c02b82f700820c941bf859b0b3a169411285850b0614f446f82fd086e073c2ff8074820b09fc34082b912722704293891d126623a206ac461061502d60f9862c801f004c0c280d5033e003c4da80b5027e00a40a881050076023418081cf113504161c5835108ca204c1928aab103e13b41bf859b03fe04140c04151902e053e18088e6827f056440740b5936a0c7405a813f13760afa09fc7ff1026246406ec1cf1009003e23280dd027e02140a7802902a205d401d808d001e13c4451400f8052086c02b840f03c205dc57980cb0a5e149c176820b0ab229f411c800f0bde06742ab816d076605e20bac38b1036078454083a30316207a0a8c02911fa205c0f080cb15e6082c48081e5157d053e466828b101d04fe06e831d157a085405a89bb110e2a0457983a3111502d640b888301f20c5c05a860b0bfa054454040dd88ca17ac27a898f037a014c00b8abd0616076409f814f071203740ba80630a5e14b4194859303a20d4456a8367110e134444541d195be23f20cfc0d511e2232c0cf88e5136a091a0cfc8f503c2067c40a81770196149c105891d0b9a28ac09182631139067e23285eb037a014c00b8881061604fc0a78b0281ab03540cf81d1050600a414288fb04fa206401d808d039e228213ec38b06a2117c15088e9120e0c94276837f0b4a0bb413e82e502a90a16142845f017e0a52150c3a305e60b6214ac10f03fe2314565831b07090a0e467845f119a2aac14188d483a30ae414a890311f60784474835100ae2a642d481d0852b0a541c58aab05fe23ac47783b1088612dc27684d1156616cc284429585fe239a145c03b0042023415b4283889212dc276867107aa19d20e8c4231556241a06ac31d033e0744555845f0506221447d890701f20d441c580d5114208fe11f88c48507117c141888b1106112425b84ed03fe054c54a88c5078a1df2141c31705fe117c4778449096e231449d8756842b23344dd887883a3067c55e831d019a2aac1458215052a0a0c10a8395063a112425b82a114de221c3ab8303127e0742150c4d1061a0ec453b876e852b1104184840f03c213444b582a100c90a2e02b88d5119a234443c839509a20d4420780f9062e0c1c06a85f101fe225a141c88512060b7c47d419f85062aac22f88f311e2067c47c4283919623d40b988f2842b242c4838af91115074607c831703a20d4456a81e1104e0a8406a880683a3208441181e1088a0bd20cfc4b7089213b446281e91276054c3be418b89da062c2114185830a067c1b0418b86a216a42d685890b260dfc198818a833f17ac340418586c206144da8680830b004c00e819f108211945408aab10860e2418e8a6100ae103c41f8847088a13442fa8184826b0bdc09a419f86fa0f6c530831d155624fc1ed80cd10862bf422c8846826b13440c2410589e20a52076c03b00920d1c1a6836a819f07a40e882150bd102b6207831700460d4c29f85430a8a04d42e985810b220bec17c82c505060da2009c0ad01da04140678359002622bc014819706d9041606783590026067c45781050a4e05dc07088bc820b24742e68123020a0aca0cfc183019e202a0c1c465005e249c0de804503060142067c3590026044415e828b019e056412581db033e2994180844d131a23ba067c35900260af414582cd06b2004c19b80cf068b0c04475433791be05dc293891d0b9a048c08285fe859b00841a0428b809a203c408881303af2c24499415790221e0c3c3805f103501361cf8111005e02fc4a8898f009a025c14581d7066d03b618f80ad06b2004c07680a302ae0b341cf8111005e02fc04cc097131a026433f4157857200a40ab8811068a1e443c7805f10490d16003881a86770bfc4094157873e044405f895102ae0b6c091827f041a076c50e84470896240a13fc27f11b903b605180ed059b2b5c40940ed873e0d7a04cc959150a0262056c0ed015a1ffc15fc30110fd02b615f80ad016a0564012824b8602235a0acc301119102b61ac8013157a0afc07681590496202419d80ad1019092e55e880f073e2044166881b1026076c499824b0a690b3651a852f0a4e168c0b78344857f03b40ac82bd014103b60ac835900260b340768871073e0c2c22b8abd10fa1e9c3d4805f061103b61ac801302b20b34076819706dd02b61ac801300da083422b830b07120e7445c88b511820afc192844d112218cc32d80ad0c7d0dbe013836d916622f419dc7b70f66017a076c39f131e03b2187c8db0eca235a076c11715360dbc272851512820c84187847101da185c19d860c86831efc3dd88c700be2342166c159055306f415442bd873e2a02154c46500a20c2c0c1839f0859069e1cf81a682b30d6400982bd0572) (q (ReplayFast.packedGroup 6 0x1e2045c183055101e646780790552203a03cc183101d00fe0798527123a262429685530a56150c48d8029024a01e44e8886700e605140698087007e0d5c10882730a41013e027800f0066117c04582ff0482239401480f713d62b2c29688e7099a164c543408b87b6013c22f88c501ba0c8c565849d05fe239c09d88ee80d7103c0b988cb0bae225a027ca4f07b6003c17f81d480670024019800f1176016c0098ab50012013c02380a0809f00cc007805b002600244058045117500ce00482e2801f00cc0458201001e013c03580e513c6053a038c397016e00ec18b80f50b1e0dac16d858d0b222474292807104661b2a027c033013600564f68015040201ac22f8213159500ce00780470012022c01980c5009e0a5c04f835914de0c742fe409f855a23d2027c009001e011c0458033018a00ec207809f016e17b40558359009e0c742fe83170cd621a2055c00f013e022c01982ad03ce01ac0728881016219ac44e409f8012003c045802d015607f4035810711221ecc3db809e815700cc0048870813f03bc056409b801220ca045c2d7001d01d64ea85cc80cb03ac19e4045836600c4022400f801e00cc03287f10f2a1e5c0de803480cf0bdc02b825680cb003c019868080b303ac0928ad106c9013e02c853513a100d611889da801f003c0fc80350fe10116232892700ce2a3a01ac009036600c4060400f8012003c1ac8035018a0c7440587ff062e28b201ac9f3006a117c34081bd0616014401cc1ff076900d6009882b016620dc1ac8a61063a210c01a884708ce0bbc01c81bd160100e64218837019a210432984430e9900d607a840f088a13441cc85950b220ca42a18423083e05ac045400f803a0ab44f98814801300d40a0803900b6003c02283590012269c02780210b8614d4294805d0486016c0b18064809f01d402781410072016c01a800f008a00244dd82430ffd01d60048141022600e2027c1410072016c0078009102e027c0974035801201140a0803900b6003c01a804f13522aac010803b08be07ec0bd8075011a086c09c83ff042e28dc44980b90f5a06a203ac8fb038a2402027c009028200e402d800f03f6117c04d89a9155605ec0a98819103e0de440b40358012050401c805b001e026c01a403980ea00240f7820700720c0c0c8892f108100e603a8009040e01d43f88009009e002408b804700ea07e44d48380806b117c51e83ff02c2231410b82b5006a0a6c55480ab0072154208bc00908be01d40fc81fb1352026c55581dc80eb00240a0820900e901160a0802d00b6003c0048135008a0eec4354045822e011209ac117028200b409a815d0282016c007800902a30eec22b81ac826b00240a0802d00b6003c08b813502a20dd41cf8a3d07fe0b4c10c826b04be2bd413383bf09822b4a0a8c1fb08be26a40d38aab11e608d447c413582a2045e0048141005a044e02d800f01a3026c027c20515da28f41ff816113860b4c10c826d009d027e4c78457077606e44c083e90afa10a204dc45f050d0026339800901360d1440d409b8282003c004811701a2026c064803b004204d404681710225026e0688117013605040078009013e008409a813f032a055c0b8c20d03be032a0abc141001e238c51b83910582226209fc7d10fa6017c46c41358fae1f5402f88da813f1e1440a878900ee027a068c1170136103c0a0800900ae00b441f87f110720d441c5803b12c2111c0e385350746118406841178136050400781b508ca2aa2089ca371131032609f8810813f055c01387fe81370024022cad70146204a004c1130282003c0648009108623f44dd8887017e2a3c5284009801203240a0800f0062015c207809f0372263c547892115f6260405f804502fe089c220811702e20d441c581350592026a09ac40f06b2235c57f813511c505c646d89011106077c1164117881e0d6441f883b14c2211c1bb8134813f00240a0800f013e1a02004c141001e03fc00480118612004207fc1b30062045a004c0c902e2103c0a0800f03660d6402b829103ee082c1268acf063a0c5c07c812f0012285c0d1858d01fe17c453e412f825e239a0b8c141001e06cc018883b05fe210408bc98f124e24a42328981008a05fc11340c982ea05c40a0802d001e00c406481b9131e2a3c052831311b2238c1cf8117043e0c3a064c141001e00b40b8809f84fe03640e480c9013d05c60b8817591ea0c244d141718282003c0d9802d081e05c414881f7041613d41268acf001228dc0d141718282003c47888e7035e04be17f88fa801304bc2a589b90012259a011c3170046277c1b5416d88ae0eec4d94159881e2a4209fc21b1036055c0e48027033a224c3ff41058fba068203bc077076e21aa071c02915e5033e57580ce81930ebc0ce81cc813f105404d82ff0fba221401381a081371f3c3e5831510fd00e60d88171013e0322009c00f00ea22bc00988b503ae22ca009c00f014204140098457037a2b1401c401380ea003c457802906da004c0078075116e22bc45c802901c622f409f880b0076023404d413f83c22b5443840e3820a06f44898039801e004c082846506160e940de8051002e086c09c8075115e00a445b88b9027e00bc4ed892705d600e411c823b04160b5416981d901c6224411180f1155904fe21682270a322c02099c19d049d) (ReplayFast.packedGroup 6 0x1c0048093007a007444087d30fa20c5447a403d8092001c027817d00ba00f4421405d804e283c293852b123a150c13a8930807b00f441f404f910e00f44154049800e003c41c887d004e03cc02e852d0aa60fcc46d404786b20c5c18e863b004a17f2000c31701ea02cc4d28001016612ea012c42d043209a412e80c6800f11ac003800f0486011c00e80250092011c00e8025069e14d429c85290b3e270446484f10af2225a024c8e7119a24cc01481db0a6a14a403180e909e2227a023c007001e090c012804713f620ec49885390b3e20fc09689e0808f009407b8047008b03dc1cb812d069e165c02285390aa60cba023c8cd11ce26bc1784045825a08ac1a7400788d60094008800f0012001c0238049008a206a024c047003a28ec0e44047803a011c47a88d1051200a40ed89f50a6a14a42788a6900c5011e00e820d088e0b3c06c81c90082056402383df119e00a40824047803a011c0e4820d088e0b3c020815903120f340ce80d9075e02141ed84070812057c230809d023a13c41598137143a1a0c16e832a808f04fc01488ca808316d42dd85a30a52159c50a814300c1001e008800f000e010402381690d01011e0078011004a001c020803d008b224c0dc8a50807b077c01e404181921fc2003c0250082001c42188d11272240a003c2cf007a20dc003884080830094020884311a2270404888fc8083083422382cf007a01042d48561124a108c11483af108e06742308407079a13c40cc40418b3205bc41f403d888e0834538852f0a4e168c48e814912661f2c01e403993622042012c0250022003c4088035823225fa012c00f004a00d446c819704fd00d60078839004a003c121800f118e00a44f5809111b500960078025003a00d446c827f0f8e1f1403b403591be231c504852709e2226407485c111b500960078839001e00d451b8024806b237c44c840f0bad009600788df118e103c504852704aa236a008c0470012028401a8011004a063453589790406220407280b11139009600880b7006a0e5c0328979040603944f1889e802300e405b8025006a004401988cb072e019412d4039806a02dc008800f006623641cb806505c100d61808011107500ce1ac82ac802300cc05b8011004200ec1808035032623ac01288c902a2028a01ac00f049500460088033808e005e00480a080230c0447280c311cd003e01c800f0066004401a80170ffe205c01fc0f312d204b4296855313ad005e0088035002e2ad440c403980220cec01ac303007e003c010803b006600d44e488a0806b00e4181803f006602dc00780210076005c0b387d90fba23cc07b8397140600d403a85270a5604ac094891d0a4a170c024820f030d00fe00b800f001200fc0208465036a086c15980210076016c4e3813903822b1403b4041807200fe0078033002e06d4232803f11e2003c00b805b006600244f18ab5012500fe50180350a4e0b6c48e8aa6806b02dc1cb83fa802f005c01a803f00820384525403f807e00d400b800f0066010452188a301d2278c47e4041801e005c01f803300120acc010803b0b9a271c29a80e90a5205dc44b403f806a00e6004803e806b00cc00b800f006a00e40f280411496117c462842f093a059410585c30a6a0c0c2948a0311e501060078017004200ec019800900d601044e38125114100e601a8033002e02dc00780090082278c022803903a62404159839b00e90116010803b138e017409285270a56225c44e891d0a4a038c2e18049114e082c099404180b603dc0c74039816e23d401c88a2806b005c02080351496117c11f403589e2005c0198035001d010627880090066005c00784650696278c0f28035110623f447888cd140e01c201ac03504162b7201fc0a7149900e61cb8064806b170c58385c3019614d40f0852912d221ea008c047002e00d4004801104e20112008c0310366078c4be81cb0022240c22f8a3d054608ea008c1e314b600c40e181b30022117c1f140358012105410d808f036600c40f18271008a045200bc041009e003c0198079002e205407b881908ca203c01489eb0a5a164c40d8acb099a2a1c40b4017801e00cc02d8009007203dc1cb803f005227ac296855300e611940de8051002e2b140578035028e052c18e812305b60a9c11d812103d229bc3054073805227ac29685530a4e24741cb80f700e6240c0f4807f025a23ea039c45f120500fe1cb80f7119e11940de8051002e2b140578035157a027c09282b10a8d00e600780330012232c4798465037a014400b8ac5061600d401c80af00521f9c3f4828d111a017401f8527123a01ca03cc041009e003c019840f00f2026c4078a090a4e095440b409b809e010440a8079881e1054007803300b6002403c80f7072e175c04d8465037a0d740288017015e00d418e8abd13d614b42a9814702460a9c090827710d100d60de821b011e00d204fc39701ee2af44f5852d0aa6051c09182a7112d026e0078033081e01e44678a090a4e095447d40798436023c20a88cb1412149c296891d0aa623cc23281bd06ba0c2c0288017071202bc1a1803500e722741538123029a18f4039404180f2026c070808b001e00cc409881b102e01042548a088137003c019804f00f200a404d84f1110a23a407980b30082276447d409b9142272c4744079809e))) (q (q (ReplayFast.packedGroup 6 0x36006803a80b300b40194057800a0c5c01f4053807a258c0084039800e076c02240358076003e001800d0021002e4b1838f024e286c12c82bb0afe003c293859b1236002c06b8249066a0e0a016c2ff002500860108038804b049c012402383be14a42d58063144603941b1401594e224d45434003802a07d4034803908d60c0c0fa8209007e00cc00c8457085e1334001816309ce00f40238005072a039c011400d801a007e0298038801b00d4006800512fe0394207801f0026005c01f8019142e03f42c68485008d007e006800512fe007c0f68044803f00fc00f8107008d00364bf805b06b2046c084802d0026005c01f82af008d002e006800b0add014e180801280030004383404f80021e82024c0010f3d011e0008850808b000442a4041800220a201fc001109d00f6000886480770004431403980021fe2019c00110bd00c6000879c805700043cd40258a9e27ba00fc397016600ac18b8318803b0154031832507160d44293852d0b122a0c2c98a7306fe104420989730a820d9c16582ab0a15006e19680a5064e29fc1308475097e0d22004c007000a1104004830a80330004429401780022172009c00110b10046000886080131134000839d10c9001e0008856800b000442d400388b607cc29b400180020014000881d002e001c00480010026000c00888d311c20d6c4e08527123a01bc0918873114a14cc47f4003800e00bc00480bf0006000447b839f0222013404c40138012001c000803880230024003810d0025001e0008007002e20741ac831d0006000400c801b1112234c470801103b602d200dc003000226c442240198006002400089b50079005e000881d001203440014007800223dc004839f000600040cd803c800700243398001002e133400980070006242440e88f70032238400d888911fe171401285268037171429685930a5614940ef8021000203e400880ed06d20c14065822112dd006600980030002005c003881d004200ec47b800906062aac482890d08ca0bb447f84cb1376023410e8889114a125414f4003800e004c00b800900021f8c3f0890911ee23b400c88e103be006c05f802f05fe267c48280bd05320b9c45281550246000a00dc1df000223dc2668889003e0e24023830a803300044768009002e0bfc4828465150203fc0de83a900a5001e00080070026005c0048001121223b400d88e100620444026802f0032007448288ff089e09ea018c00100120e7c444804105a228140808527093e0c8448e8083050227da00dc00111da022c000803280330e7c4a8804d0a2e11a200bc00111da006c00b803100260c2400088ed007e238400c8045008e1f8c00480bf05fe16e40288abb120a010c0df815b0549011e00088f703be1104444801105ea24342308032808b0024549804102222a6a020c1df00020ba201fc465000200f601988ec8063005c1854025923a002400085330b9a09e4452401780120004012839f0746004c47b830911fe243447684d1064a26ec32e888901520cb4180810f002e2072012c00900020e8c1cf8013004a00241cf800100ae23dc48488ff121a23b426882f70062006c0008009007323b42f5803385fe2412018c8f7063a222407c801115aa245c20b8758804b238447b890908a2243200fc0f9062e29542ec40098002002445f401b86022072004c0090036000447f824511d9006e00088f680230c5c47b40098022250c00d8011023e25fc0628001001204dc01285fa803719ac008c011003604dc000811d108a036c452401b89e20046000801b111200040088001003e02cc417828f10950096092812d1159007e07980e7105d006e08580df053611c4040813d05aa006a00ec327014a025a00bc02f017601ec4de8a96802700044224011807e23fa007c8c300c1002611b80b31005001e40e8005860223b2000c00f00020014016805b0026001c0048a8b063d003e0078001000a00b402d801e801f0004002802d00b6004c00488b7063e1ee43da8076800b007400240078002005a002c0010026001c007800902c200140f783ff14be270c5768025043209b412f80310012003c0088001000e004c00283ff004a00cc1ac81ef063a1fbc3fe806d062e18b2019c3ff02c207bc52f821904be09b457689c3101200c6018804a803f003c004887106de20ca003c007003b000400880091472202a003c0010026003c1218005801200040028007112220cc1a9806d01e2018429381a51179001e0008a37002500160048001001e22ca000c00500b600cc0088007000a007400f800113621ffa00fc01d000a00440078038803b001402d8033003a007c000c0b3041a00140038011001e0024000897f01ca011c01e4001902a000440b401f800e221c440840f10fe019c441401d800a0044007881111be07c40078005000e0044408897f081e236457f839700b2041c44c4005800a007c00e804900820114079817d032e04ba022c007008200140cb8ace8083012400f80070012024c440803d82fa23c200fc01f007a000402e883e807b007c003882b008a220a00fc007001e20e443e89bb11b500160038049007a0d6400e801f016603cc0be88fd01e6009c106844703be0b440c980410a5600140a48543010e08f418a401f8f4e221c3d480d900be07241d7801f157a06744b8403d8092) (ReplayFast.packedGroup 4 0x103c27880471342005a000c0050022016c00f8001000e00342f58058800f0044003801f000209c400640078032011401480f703c2018c293805500260bdc01d856f002d00060008011001e007c006802f0016006405f8017009e00c4024802b000e0114009810f003a03c4023807d0532008412880890095007617b802900aa0bc4149801c8043003408780bf005e01f443980fb05320944098826f0095003e0008019001a00dc008800b021e21ac1298a37112607ac04a83c5008e03c434c869b067e0ccc19c867b053a02fc010400b83be001a000c007004603dc02a800d0022014c022803905e214bc293852d0652164c007800108c2005c1a88a87001600ec20c80470ade040c2f94023800e00440ef8a710a5e0ca4006886b075e003e011803a801b0034002800d00ae00fc01d801707160d440078026806b0c94009402794420102011c1df12490036011800d00320e7c54080588047003400c839f004600440cd8058804700fc0068017006a010400c80590076001c20781df004e0e7c4c7803d00260e4401184ed05ee0c942cd8387045e048c06f8046804b0e7406a400d801a00fc008801700060104079802504ca011a006c03f002e00b401980b3003e022c003800d008203cc0138a35004a14b40238553036e15ac01e405b8082)) (q (ReplayFast.packedGroup 2 0xec22b8003000a0024012801b0cb5000e00080590032001c001804108ae03dc0058039002a13340d5400b800205b402c40078002003402c8031009e007c0178927125206f402189db04ba033a000c001001a001c4a18040800f00b401980110002007c0278031001a013403b803b008a28242938019001a) (ReplayFast.packedGroup 0 0xb8001001a001c00f8003017e014455d83108007000402c8035000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14857 : (runProg 6 (evenMask 217) (s14857,get4 s14857 0) p14857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  intro h8 h34 h36 h38 h44 h72 h85 h94 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6759 u111 111),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1137,Z2691,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R (R Z7251 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1422 91),(R u121 Z2942 121),Z5039⟩,⟨⟨Z701,(R (R (R Z7762 u34 34) u98 98) u111 111),Z701,Z701⟩,(R u44 (R u36 Z1827 36) 44),Z3273,Z5415⟩,⟨Z934,(R Z2404 u39 39),Z3620,Z5872⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6875 u111 111),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1208,(R Z2776 u38 38),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R Z7358 u34 34) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1493 85),(R u121 Z2979 121),Z5134⟩,⟨Z719,(R (R Z2167 u98 98) u108 108),Z3331,Z5498⟩,⟨Z1002,Z2477,Z3755,(R (R (R Z6132 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6997 u34 34) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 (R u91 Z1284 91) 121),Z2859,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z605,(R (R Z7452 u34 34) u98 98),Z605,Z605⟩,(R u27 Z1560 27),(R Z3102 u108 108),Z5192⟩,⟨Z777,(R u44 (R u36 Z2234 36) 44),Z3413,Z5703⟩,⟨Z1036,(R Z2588 u98 98),Z3837,(R (R Z6364 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z7134 u34 34) u71 71) u98 98),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1381 91),(R u104 Z2902 104),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z7650 u34 34) u98 98) u119 119),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R Z1630 u30 30),(R u94 Z3200 94),Z5338⟩,⟨(R u85 (R u65 Z862 65) 85),Z2348,Z3545,Z5816⟩,⟨Z1114,Z2652,Z3880,(R (R (R Z6562 u34 34) u98 98) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6781,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u94 Z1141 94),(R Z2697 u100 100),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z481,(R (R (R Z7255 u34 34) u98 98) u119 119),Z481,Z481⟩,(R u91 Z1426 91),(R u57 Z2948 57),Z5072⟩,⟨⟨Z706,(R (R (R Z7766 u34 34) u98 98) u119 119),Z706,Z706⟩,(R u104 (R u103 Z2045 103) 104),Z3285,Z5425⟩,⟨(R u27 Z945 27),Z2435,Z3666,(R (R Z5992 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1224 u8 8),(R (R Z2800 u102 102) u117 117),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),Z7384,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u94 Z1530 94),(R u57 (R u27 Z3003 27) 57),Z5162⟩,⟨Z729,(R (R Z2219 u108 108) u111 111),Z3373,Z5582⟩,⟨Z1016,(R u121 Z2516 121),Z3810,(R (R Z6195 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z7023,(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1329 u30 30),Z2864,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z7522 u34 34) u98 98) u99 99),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u27 Z1571 27),(R u57 Z3118 57),Z5215⟩,⟨(R Z801 u8 8),(R u44 Z2239 44),Z3443,Z5707⟩,⟨Z1040,(R Z2592 u98 98),Z3859,Z6472⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z7178 u34 34) u98 98),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1388 91),(R Z2907 u119 119),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z673,(R (R (R Z7737 u34 34) u98 98) u99 99),Z673,Z673⟩,(R u94 Z1636 94),Z3205,Z5386⟩,⟨Z898,(R Z2354 u38 38),Z3564,Z5853⟩,⟨(R u85 Z1125 85),Z2656,Z3886,Z6663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6819 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1168,(R u37 Z2706 37),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z499,(R (R Z7297 u34 34) u98 98),Z499,Z499⟩,Z1447,(R u57 Z2952 57),Z5084⟩,⟨Z710,(R u121 Z2106 121),Z3301,Z5478⟩,⟨(R u91 Z971 91),(R u44 Z2441 44),Z3745,Z6015⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6934,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1248 u72 72),(R (R Z2804 u102 102) u117 117),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z576,Z7405,Z576,Z576⟩,(R u94 Z1536 94),(R u121 (R u91 Z3038 91) 121),Z5177⟩,⟨Z751,(R u44 (R u36 Z2225 36) 44),Z3380,Z5676⟩,⟨Z1026,Z2554,Z3817,Z6304⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R (R Z7058 u34 34) u71 71) u98 98),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,(R u94 Z1345 94),Z2874,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨Z621,(R (R Z7528 u34 34) u98 98),Z621,Z621⟩,(R u91 Z1586 91),Z3172,Z5282⟩,⟨Z816,(R u37 Z2278 37),Z3470,Z5807⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z2618,Z3866,(R (R Z6545 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z7192 u34 34) u98 98),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1394,(R u121 Z2931 121),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z680,(R (R (R Z7754 u34 34) u98 98) u111 111),Z680,Z680⟩,(R u94 Z1648 94),(R (R Z3258 u111 111) u119 119),Z5403⟩,⟨Z913,(R (R Z2379 u102 102) u109 109),Z3577,Z5863⟩,⟨(R u94 (R u85 Z1129 85) 94),(R u36 Z2663 36),Z4155,(R (R Z6721 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6844 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1199 u71 71) u119 119),Z2764,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z508,(R (R Z7333 u34 34) u98 98),Z508,Z508⟩,(R u94 Z1476 94),(R u121 Z2975 121),Z5094⟩,⟨(R u94 Z714 94),Z2150,Z3309,Z5487⟩,⟨(R u91 Z980 91),Z2451,Z3750,Z6080⟩⟩,⟨⟨⟨Z88,(R (R Z6972 u34 34) u98 98),Z88,Z88⟩,(R Z1252 u72 72),Z2824,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z592,(R (R (R Z7448 u34 34) u98 98) u111 111),Z592,Z592⟩,(R u94 Z1541 94),Z3074,Z5187⟩,⟨(R Z773 u111 111),(R u44 Z2229 44),Z3386,Z5698⟩,⟨Z1031,Z2574,Z3824,(R (R Z6312 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R (R Z7128 u34 34) u71 71) u98 98) u99 99),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1377 27),Z2898,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z643,(R (R Z7646 u34 34) u98 98),Z643,Z643⟩,(R u91 Z1598 91),(R Z3182 u30 30),Z5308⟩,⟨(R Z827 u72 72),Z2329,Z3495,Z5812⟩,⟨Z1095,(R (R Z2646 u99 99) u119 119),Z3875,(R (R Z6553 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7205 u34 34) u98 98),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1399 27),(R u121 Z2936 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z689,(R (R Z7758 u34 34) u98 98),Z689,Z689⟩,(R u37 (R u1 Z1677 1) 37),Z3266,Z5409⟩,⟨Z930,Z2392,Z3596,Z5868⟩,⟨Z1133,(R u36 Z2667 36),(R (R Z4733 u8 8) u72 72),(R (R (R Z6738 u34 34) u71 71) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6762 u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u94 Z1138 94),(R Z2694 u100 100),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7252 u34 34) u98 98) u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1423 91),(R u121 Z2943 121),Z5060⟩,⟨⟨(R u94 Z703 94),(R (R Z7763 u34 34) u98 98),(R u94 Z703 94),(R u94 Z703 94)⟩,(R u44 (R u36 Z1838 36) 44),Z3275,Z5416⟩,⟨Z935,Z2405,Z3645,(R (R Z5989 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6877 u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1212,(R Z2777 u38 38),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R (R Z7359 u34 34) u98 98),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u94 Z1527 94),(R u121 Z2980 121),Z5135⟩,⟨Z724,(R (R Z2169 u98 98) u108 108),Z3351,Z5530⟩,⟨Z1011,(R u104 Z2481 104),Z3756,Z6176⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6998 u34 34) u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 (R u91 Z1293 91) 121),Z2860,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z608,Z7475,Z608,Z608⟩,(R u27 Z1564 27),(R Z3103 u108 108),Z5205⟩,⟨Z780,(R u44 Z2235 44),Z3415,Z5704⟩,⟨Z1037,Z2589,Z3841,Z6380⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R (R Z7135 u34 34) u71 71) u98 98) u119 119),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1383 91),Z2903,(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7651 u34 34) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R Z1632 u30 30),(R u94 Z3202 94),Z5354⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2350 u38 38),Z3546,Z5820⟩,⟨(R u85 Z1122 85),(R u36 Z2653 36),Z3881,(R (R (R Z6564 u34 34) u98 98) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6783 u34 34) u98 98),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1148,(R Z2698 u100 100),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z482,(R (R Z7256 u34 34) u98 98),Z482,Z482⟩,(R u91 Z1427 91),(R u57 Z2949 57),Z5076⟩,⟨⟨(R u94 Z707 94),(R (R Z7767 u34 34) u98 98),(R u94 Z707 94),(R u94 Z707 94)⟩,(R u104 (R (R (R Z2063 u72 72) u100 100) u102 102) 104),Z3292,Z5445⟩,⟨(R u91 Z964 91),(R u44 Z2436 44),Z3670,(R Z6009 u111 111)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6907 u34 34) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1225 u8 8),(R Z2801 u117 117),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),Z7385,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u94 Z1533 94),(R u57 (R u27 Z3012 27) 57),Z5163⟩,⟨Z732,(R (R Z2220 u99 99) u108 108),Z3375,Z5584⟩,⟨Z1018,(R u121 Z2523 121),Z3811,Z6248⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z7029 u111 111) u119 119),(R Z188 u72 72),(R Z188 u72 72)⟩,(R Z1330 u30 30),Z2866,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),(R (R Z7525 u34 34) u98 98),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u27 Z1572 27),(R u121 Z3132 121),Z5221⟩,⟨(R Z803 u8 8),(R u44 (R u36 Z2240 36) 44),Z3446,Z5792⟩,⟨Z1041,(R Z2593 u98 98),Z3860,(R (R (R Z6533 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7182,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u91 Z1390 91),(R u57 Z2915 57),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z675,(R (R (R Z7738 u34 34) u98 98) u99 99),Z675,Z675⟩,Z1641,Z3211,Z5387⟩,⟨Z901,(R Z2355 u38 38),Z3568,Z5854⟩,⟨(R u94 (R u85 Z1126 85) 94),(R u36 Z2657 36),Z3890,(R Z6676 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6839 u34 34) u98 98) u99 99),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1170 u21 21),(R u37 Z2708 37),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z501,Z7301,Z501,Z501⟩,(R (R Z1468 u21 21) u30 30),(R u57 Z2955 57),Z5085⟩,⟨(R u94 Z711 94),(R u44 Z2118 44),Z3302,Z5479⟩,⟨(R u91 Z973 91),(R u44 Z2442 44),Z3746,Z6044⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6936 u34 34) u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1249,Z2811,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u44 Z578 44),(R (R Z7424 u34 34) u98 98),(R u44 Z578 44),(R u44 Z578 44)⟩,(R u94 Z1537 94),(R u121 (R u91 Z3040 91) 121),Z5183⟩,⟨Z753,(R u44 Z2226 44),Z3382,Z5677⟩,⟨Z1027,Z2559,Z3818,(R (R Z6309 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R (R Z7072 u34 34) u71 71) u98 98),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,(R u94 Z1350 94),Z2881,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z639,(R (R (R Z7529 u34 34) u98 98) u119 119),Z639,Z639⟩,(R u91 Z1590 91),Z3175,Z5283⟩,⟨Z822,(R u37 Z2285 37),Z3472,Z5808⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z2641 u99 99) u119 119),Z3868,(R (R Z6547 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z7196,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R u27 Z1395 27),(R u121 Z2932 121),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z682,(R (R Z7755 u34 34) u98 98),Z682,Z682⟩,Z1652,(R Z3259 u119 119),Z5404⟩,⟨Z924,(R (R Z2380 u102 102) u109 109),Z3589,Z5864⟩,⟨(R u94 (R u85 Z1130 85) 94),(R u36 Z2664 36),Z4175,(R Z6726 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6845 u34 34) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1201,Z2768,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z510,(R (R (R Z7353 u34 34) u98 98) u99 99),Z510,Z510⟩,(R u94 (R u85 Z1481 85) 94),(R u121 Z2976 121),Z5099⟩,⟨Z715,(R (R Z2164 u98 98) u108 108),Z3310,Z5493⟩,⟨(R u91 Z982 91),(R u44 Z2454 44),Z3752,(R (R (R Z6129 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6992 u34 34) u98 98) u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1253 u72 72),(R Z2829 u39 39),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z593,(R (R Z7449 u34 34) u98 98),Z593,Z593⟩,(R u94 Z1547 94),(R Z3099 u108 108),Z5188⟩,⟨(R (R Z774 u71 71) u111 111),(R u44 (R u36 Z2231 36) 44),Z3388,Z5699⟩,⟨Z1032,Z2580,Z3825,(R (R Z6361 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7131 u34 34) u71 71) u98 98),Z247,Z247⟩,(R u91 Z1378 91),(R u104 Z2899 104),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),(R (R (R Z7647 u34 34) u98 98) u111 111),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1606,(R Z3184 u30 30),Z5312⟩,⟨(R Z828 u72 72),Z2341,Z3508,Z5813⟩,⟨Z1107,Z2647,Z3876,(R (R Z6554 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z7209,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1401 27),(R u121 Z2937 121),Z4906⟩,⟨⟨Z698,(R (R (R Z7759 u34 34) u98 98) u111 111),Z698,Z698⟩,(R u37 (R u1 Z1678 1) 37),Z3268,Z5412⟩,⟨Z931,Z2398,Z3613,Z5869⟩,⟨Z1134,Z2677,(R (R Z4734 u8 8) u72 72),(R (R Z6743 u71 71) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6769 u34 34) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u94 Z1139 94),Z2695,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z459,(R (R Z7253 u34 34) u98 98),Z459,Z459⟩,(R u91 Z1424 91),(R u121 Z2945 121),Z5065⟩,⟨⟨Z704,(R (R (R Z7764 u34 34) u98 98) u119 119),Z704,Z704⟩,(R u37 Z1885 37),Z3276,Z5423⟩,⟨Z936,(R Z2406 u39 39),Z3661,(R (R Z5990 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6878,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1214,Z2790,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u94 Z1528 94),(R u121 Z2981 121),Z5136⟩,⟨Z726,(R u44 Z2175 44),Z3353,Z5555⟩,⟨Z1013,(R (R Z2484 u108 108) u111 111),Z3757,Z6188⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z6999 u34 34) u98 98) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1295 91) 121),Z2861,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R Z613 u108 108),Z7476,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u27 Z1565 27),(R u57 Z3106 57),Z5208⟩,⟨(R Z798 u8 8),(R u44 (R u36 Z2237 36) 44),Z3420,Z5705⟩,⟨Z1038,(R Z2590 u98 98),Z3854,(R (R Z6454 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z7136 u34 34) u71 71) u98 98),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1384 91),(R u104 Z2904 104),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z671,(R (R (R Z7735 u34 34) u98 98) u99 99),Z671,Z671⟩,(R u94 Z1634 94),(R u94 Z3203 94),Z5360⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2351 u38 38),Z3550,Z5822⟩,⟨(R u94 (R u85 Z1123 85) 94),Z2654,Z3882,(R (R Z6566 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6790,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1158,(R Z2699 u100 100),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z485,Z7280,Z485,Z485⟩,(R u91 Z1429 91),(R u57 Z2950 57),Z5079⟩,⟨⟨Z708,(R (R (R Z7768 u34 34) u98 98) u119 119),Z708,Z708⟩,(R u121 Z2093 121),Z3294,Z5458⟩,⟨(R u91 Z967 91),Z2438,Z3742,(R Z6011 u111 111)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6922 u34 34) u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1236,(R (R Z2802 u102 102) u117 117),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7390 u111 111) u119 119),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u94 Z1534 94),(R u57 (R u27 Z3014 27) 57),Z5165⟩,⟨Z733,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3376,Z5586⟩,⟨Z1021,(R u121 Z2529 121),Z3814,(R (R Z6256 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z7030 u111 111),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1331,Z2868,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R Z617 u108 108),(R (R (R Z7526 u34 34) u98 98) u111 111),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u91 Z1584 91),Z3158,Z5233⟩,⟨Z809,(R u44 (R u36 Z2241 36) 44),Z3449,Z5803⟩,⟨(R u85 Z1070 85),Z2594,Z3861,(R (R (R Z6534 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7188,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1391 91),(R u57 Z2929 57),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z676,(R (R (R (R Z7739 u34 34) u98 98) u99 99) u119 119),Z676,Z676⟩,(R u94 Z1646 94),Z3219,Z5388⟩,⟨Z904,Z2367,Z3572,Z5857⟩,⟨(R u85 Z1127 85),(R u36 Z2659 36),(R (R Z3975 u8 8) u72 72),(R Z6688 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6842 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1175 85),Z2753,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z506,Z7304,Z506,Z506⟩,(R (R Z1469 u21 21) u30 30),(R u121 Z2973 121),Z5086⟩,⟨Z712,(R u44 Z2129 44),Z3303,Z5480⟩,⟨(R u91 Z977 91),(R u44 Z2447 44),Z3747,(R (R Z6062 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6942,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1250 u72 72),Z2815,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u44 Z580 44),(R (R (R Z7444 u34 34) u98 98) u99 99),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u94 Z1538 94),(R u121 (R u91 Z3041 91) 121),Z5184⟩,⟨(R Z771 u71 71),(R u44 Z2227 44),Z3384,Z5678⟩,⟨Z1028,Z2568,Z3820,(R (R Z6310 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z7085 u34 34) u71 71) u98 98),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1357,Z2896,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z640,(R (R Z7530 u34 34) u98 98),Z640,Z640⟩,(R u91 Z1596 91),(R Z3180 u30 30),Z5305⟩,⟨(R Z824 u72 72),(R u37 Z2291 37),Z3489,Z5809⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z2642 u119 119),Z3873,(R (R (R Z6549 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R Z326 u39 39),Z7199,(R Z326 u39 39),(R Z326 u39 39)⟩,(R u27 Z1396 27),(R u121 Z2933 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z684,(R (R Z7756 u34 34) u98 98),Z684,Z684⟩,Z1657,(R (R Z3262 u111 111) u119 119),Z5405⟩,⟨Z925,Z2388,Z3591,Z5865⟩,⟨(R u85 Z1131 85),Z2665,Z4607,Z6727⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z6846 u34 34) u98 98) u119 119),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1205,Z2771,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z511,(R (R Z7356 u34 34) u98 98),Z511,Z511⟩,(R u94 (R u85 Z1482 85) 94),(R u121 Z2977 121),Z5100⟩,⟨(R u94 Z716 94),(R (R Z2165 u98 98) u108 108),Z3311,Z5494⟩,⟨Z989,(R u104 Z2475 104),Z3753,(R (R (R Z6130 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6995 u34 34) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 (R u27 Z1258 27) 57),(R Z2830 u39 39),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z596,(R (R Z7450 u34 34) u98 98),Z596,Z596⟩,(R u94 Z1550 94),Z3100,Z5190⟩,⟨(R (R Z775 u71 71) u111 111),(R u44 (R u36 Z2232 36) 44),Z3390,Z5700⟩,⟨Z1034,Z2582,Z3829,(R (R Z6362 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R (R Z7132 u34 34) u71 71) u98 98) u111 111),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1379 91),Z2900,(R (R Z4881 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7648 u34 34) u98 98),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1626,Z3198,Z5318⟩,⟨(R Z829 u72 72),Z2342,Z3512,Z5814⟩,⟨Z1108,(R u36 Z2650 36),Z3877,(R (R Z6555 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z7228 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1403 27),(R u121 Z2938 121),Z5029⟩,⟨⟨Z699,(R (R (R Z7760 u34 34) u98 98) u111 111),Z699,Z699⟩,(R Z1791 u39 39),Z3269,Z5413⟩,⟨Z932,Z2401,Z3615,Z5870⟩,⟨(R u94 Z1135 94),Z2686,(R (R Z4742 u8 8) u72 72),Z6749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6776,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1140,(R Z2696 u100 100),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z480,(R (R Z7254 u34 34) u98 98),Z480,Z480⟩,(R u91 Z1425 91),(R u57 Z2947 57),Z5066⟩,⟨⟨(R u94 Z705 94),(R (R Z7765 u34 34) u98 98),(R u94 Z705 94),(R u94 Z705 94)⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3282,Z5424⟩,⟨(R u27 Z941 27),(R Z2407 u39 39),Z3663,(R (R Z5991 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6882,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1216,Z2794,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R (R Z7361 u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u94 Z1529 94),(R u121 Z2982 121),Z5161⟩,⟨Z728,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3372,Z5556⟩,⟨Z1014,(R u57 Z2490 57),Z3789,(R (R Z6193 u34 34) u98 98)⟩⟩,⟨⟨⟨Z141,(R (R Z7000 u34 34) u98 98),Z141,Z141⟩,(R u121 (R u91 Z1296 91) 121),Z2863,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R Z614 u108 108),(R (R Z7502 u34 34) u98 98),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u27 Z1566 27),(R u57 Z3112 57),Z5214⟩,⟨(R Z799 u8 8),(R u44 (R u36 Z2238 36) 44),Z3441,Z5706⟩,⟨Z1039,(R Z2591 u98 98),Z3858,(R (R Z6456 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z7173,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1387 91),(R u104 Z2905 104),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z672,(R (R (R (R Z7736 u34 34) u98 98) u99 99) u111 111),Z672,Z672⟩,(R u94 Z1635 94),(R u94 Z3204 94),Z5385⟩,⟨Z883,(R Z2353 u38 38),Z3551,Z5837⟩,⟨(R u85 Z1124 85),(R u36 Z2655 36),Z3883,Z6661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6796 u34 34) u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1167,(R u37 Z2703 37),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z488,Z7293,Z488,Z488⟩,(R u91 Z1430 91),(R u57 Z2951 57),Z5083⟩,⟨(R u94 Z709 94),(R u121 Z2100 121),Z3300,Z5476⟩,⟨(R u91 Z970 91),Z2439,Z3743,Z6013⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6930 u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1245,(R (R Z2803 u102 102) u117 117),(R (R Z4805 u8 8) u72 72)⟩,⟨⟨Z565,(R (R Z7401 u34 34) u98 98),Z565,Z565⟩,(R u94 Z1535 94),(R u121 (R u91 Z3029 91) 121),Z5171⟩,⟨Z739,(R u44 Z2224 44),Z3378,Z5672⟩,⟨Z1025,Z2541,Z3816,(R Z6276 u111 111)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z7043 u34 34) u71 71) u98 98),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R u94 Z1344 94),Z2872,(R (R Z4870 u8 8) u72 72)⟩,⟨⟨Z618,(R (R Z7527 u34 34) u98 98),Z618,Z618⟩,(R u91 Z1585 91),Z3166,Z5281⟩,⟨Z810,(R u44 (R u36 Z2243 36) 44),Z3469,Z5804⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2600,Z3862,(R (R (R Z6535 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z7190,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u91 Z1393 91),(R u121 Z2930 121),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z678,(R (R (R Z7740 u34 34) u98 98) u99 99),Z678,Z678⟩,(R u94 Z1647 94),Z3233,Z5389⟩,⟨Z906,(R (R Z2377 u102 102) u109 109),Z3574,Z5858⟩,⟨(R u85 Z1128 85),(R u36 Z2661 36),(R (R Z4007 u8 8) u72 72),Z6716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6843 u34 34) u98 98) u111 111),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1176 85),Z2757,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z507,(R (R Z7310 u34 34) u98 98),Z507,Z507⟩,(R Z1470 u30 30),(R u121 Z2974 121),Z5087⟩,⟨(R u94 Z713 94),(R u44 Z2130 44),Z3305,Z5481⟩,⟨(R u91 Z979 91),(R u44 Z2448 44),Z3749,(R (R Z6064 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6949 u34 34) u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1251 u72 72),Z2819,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),(R (R Z7447 u34 34) u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u94 Z1539 94),(R u44 Z3069 44),Z5185⟩,⟨(R (R Z772 u71 71) u111 111),(R u44 (R u36 Z2228 36) 44),Z3385,Z5679⟩,⟨Z1029,Z2571,Z3823,(R (R Z6311 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z7108 u34 34) u71 71) u98 98),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u27 Z1363 27),(R u104 Z2897 104),(R (R Z4875 u8 8) u72 72)⟩,⟨⟨Z642,(R (R (R Z7643 u34 34) u98 98) u99 99),Z642,Z642⟩,(R u91 Z1597 91),(R Z3181 u30 30),Z5307⟩,⟨(R Z825 u72 72),(R u37 Z2296 37),Z3491,Z5811⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z2645 u99 99) u119 119),Z3874,(R (R (R Z6551 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨Z406,(R Z7200 u119 119),Z406,Z406⟩,(R u27 Z1398 27),(R u121 Z2934 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z686,(R (R (R Z7757 u34 34) u98 98) u119 119),Z686,Z686⟩,(R u37 (R u1 Z1672 1) 37),Z3264,Z5408⟩,⟨Z929,Z2389,Z3593,Z5866⟩,⟨(R u94 Z1132 94),(R u36 Z2666 36),Z4659,Z6730⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6847 u34 34) u98 98),Z35,Z35⟩,Z1206,(R Z2774 u38 38),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z7357 u34 34) u98 98) u111 111),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u94 Z1483 94),(R u121 Z2978 121),Z5111⟩,⟨(R u94 Z717 94),(R Z2166 u108 108),Z3314,Z5496⟩,⟨Z1001,(R u104 Z2476 104),Z3754,(R (R (R Z6131 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6996 u34 34) u98 98) u111 111),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 (R u27 Z1267 27) 57),(R Z2831 u39 39),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z602,(R (R (R Z7451 u34 34) u98 98) u119 119),Z602,Z602⟩,(R u94 Z1552 94),(R Z3101 u108 108),Z5191⟩,⟨(R (R Z776 u71 71) u111 111),(R u44 Z2233 44),Z3412,Z5702⟩,⟨Z1035,Z2585,Z3830,(R (R Z6363 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z7133 u34 34) u71 71) u98 98),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1380 91),(R u104 Z2901 104),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7649 u34 34) u98 98),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R Z1629 u30 30),(R u94 Z3199 94),Z5331⟩,⟨(R u65 Z859 65),Z2345,Z3536,Z5815⟩,⟨Z1111,Z2651,Z3879,(R (R Z6558 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z7248 u34 34) u98 98) u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1421 91),(R u121 Z2941 121),Z5033⟩,⟨⟨(R u94 Z700 94),(R (R (R (R Z7761 u34 34) u98 98) u111 111) u119 119),(R u94 Z700 94),(R u94 Z700 94)⟩,(R u44 (R u36 Z1826 36) 44),Z3271,Z5414⟩,⟨Z933,(R Z2403 u39 39),Z3619,Z5871⟩,⟨(R u94 Z1136 94),Z2688,(R (R Z4747 u8 8) u72 72),(R (R Z6754 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14857 ok14857)
