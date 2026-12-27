import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s38116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700960) (lf 1071933684510851084) (lf 57349)) (node (lf 1335331) (lf 1080987065200279648) (lf 792726999079977002) (lf 1335331)) (node (lf 103916399583387) (lf 9298275991627431346204) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676963) (lf 98416223518740) (lf 15906676963) (lf 15906676963))) (node (node (lf 900812294652502148) (lf 3309867) (lf 1071960072789655566) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 1153051255569743960) (lf 6789194545579406164104)) (node (lf 8523341883) (lf 9150611973642008690728) (lf 8523341883) (lf 8523341883)) (node (lf 132507057823917) (lf 135805658841176) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429708439) (lf 3162479) (lf 8781650059574266019860) (lf 14429708439)) (node (lf 6936768500368374268044) (lf 125358553464916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646729) (lf 9298276008120105762874) (lf 1646729) (lf 1646729)) (node (lf 2056371) (lf 8191075019440519381000) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397517) (lf 954848892238331932) (lf 8191120068630932701216) (lf 88521223397517)) (node (lf 1482931) (lf 8855401009271242670104) (lf 1482931) (lf 1482931)) (node (lf 103971162662587912732344344) (lf 9372081032898448162936) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224719085) (lf 6493920523659648335884) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1071938082556772366) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 102264782405656) (lf 1071950177185267754) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 8855473070163815612446) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365720846502) (lf 1112518861070893088) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1215997190170861574) (lf 3522875) (lf 5903651739295679725588) (lf 1215997190170861574)) (node (lf 102816082649251) (lf 136350985551916) (lf 102816082649251) (lf 102816082649251)) (node (lf 70922862567473) (lf 7084387488397454164012) (lf 70922862567473) (lf 70922862567473)) (node (lf 1648386740300070958) (lf 1153052358504087662) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 738675007458410522) (lf 6789122479188201341064)) (node (lf 105015240155307) (lf 138553766936676) (lf 105015240155307) (lf 105015240155307)) (node (lf 16175079631) (lf 9298276011418640646208) (lf 16175079631) (lf 16175079631)) (node (lf 16980549861) (lf 8191120055436793167880) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 963857191004717086) (lf 87967104958496) (lf 18144022454287)) (node (lf 6936804533563976614036) (lf 9297870667660967264284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690001951) (lf 98415686041612) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887615) (lf 8781343810401557757964) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 87967104499726) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 105563585773596) (lf 1153018270220746800) (lf 6641602578041397330052)) (node (lf 95509714830349899919622172) (lf 9297942731852075089960) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6778593321) (lf 93466475036714) (lf 6778593321) (lf 6778593321))) (node (node (lf 83418980840616371656237074) (lf 3293511) (lf 738671708923527188) (lf 83418980840616371656237074)) (node (lf 59927477723179) (lf 125356405981236) (lf 59927477723179) (lf 59927477723179)) (node (lf 106115557171361) (lf 9371981911925203976236) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856946225) (lf 693629111150690312) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102814874558611) (lf 11678081070) (lf 8781442897289941483546) (lf 102814874558611)) (node (lf 35737416622121) (lf 7379400274593406222360) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 9298194951023394340936) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 9445579717244617195528) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999903581552459926) (lf 963864887586111532) (lf 765702102780821540) (lf 999903581552459926)) (node (lf 1564823) (lf 7822194192156302082076) (lf 1564823) (lf 1564823)) (node (lf 8265145767599913156766) (lf 76971719942156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808577) (lf 738667310877016076) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205143286557491204) (lf 3178785) (lf 93464394285070) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 116558836432926) (lf 1062952873400959036) (lf 11745419399)) (node (lf 103915996946589) (lf 9298059825442386935848) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040943787) (lf 1153019922709741616) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 3244383) (lf 846758099712180244) (lf 6641530511650192507012)) (node (lf 103915460059301) (lf 125357211287616) (lf 103915460059301) (lf 103915460059301)) (node (lf 15302557896) (lf 7084387492795500675124) (lf 15302557896) (lf 15302557896)) (node (lf 141303419347121) (lf 8781316786604770230280) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51129237069845) (lf 774702708119928856) (lf 8707863086577828479002) (lf 51129237069845)) (node (lf 106114751783081) (lf 8264925054926368129048) (lf 106114751783081) (lf 106114751783081)) (node (lf 48934106603545) (lf 9371981940512506298464) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114816699) (lf 693631310173945868) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357631641) (lf 1080966174479351866) (lf 9445579732637779984420) (lf 88521357631641)) (node (lf 12416622745) (lf 8486403079600620503068) (lf 12416622745) (lf 12416622745)) (node (lf 106390194929471084095537184) (lf 98417699536910) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304359002337) (lf 8707655913298387664908) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 286727) (lf 9482770504547611443392) (lf 9445732841830971326476) (lf 286727)) (node (lf 15235063971) (lf 1117024658312331376) (lf 846770194340085802) (lf 15235063971)) (node (lf 138001528610987) (lf 7084306415907579953182) (lf 138001528610987) (lf 138001528610987)) (node (lf 134706081079461) (lf 98416626204698) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1155085) (lf 3211569) (lf 129749620555790) (lf 1155085)) (node (lf 828759099802173576) (lf 136350717116456) (lf 1153043558988234844) (lf 828759099802173576)) (node (lf 12953575599) (lf 9372026945722454507560) (lf 12953575599) (lf 12953575599)) (node (lf 1080994218402152620) (lf 122057803939932) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 18143619751945) (lf 3309935) (lf 6051252716781923729434) (lf 18143619751945)) (node (lf 8707709974640019669132) (lf 139652204838996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925339) (lf 9150485886046581620800) (lf 1925339) (lf 1925339)) (node (lf 9224480056518695862450) (lf 6272631650169745866760) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386186381) (lf 1080949681804935196) (lf 6936768493214165762080) (lf 103914386186381)) (node (lf 1482805) (lf 8855464059666025971736) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 806232303356608520) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131196) (lf 8191020978444014092300) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 765696601867108366) (lf 1409359877)) (node (lf 125905424130211) (lf 123155503644696) (lf 9445732858323645743146) (lf 125905424130211)) (node (lf 68723570860061) (lf 8486276985408123666472) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040425) (lf 806241101328810020) (lf 6913040425) (lf 6913040425))) (node (node (lf 1812127763) (lf 3326269) (lf 693635712649740308) (lf 1812127763)) (node (lf 8633913991695816810634) (lf 102266258800686) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 96718788228421268288241712) (lf 8855337969871575646252) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735759) (lf 5903588682303826657288) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 828750302635278472) (lf 3359103) (lf 6494019610548032061466) (lf 828750302635278472)) (node (lf 131403384971431) (lf 138553901154406) (lf 131403384971431) (lf 131403384971431)) (node (lf 16107815112) (lf 8486466154184659615816) (lf 16107815112) (lf 16107815112)) (node (lf 16443547829) (lf 6936768480020026228744) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572064459407374) (lf 1116979578335592478) (lf 1153009474127724576) (lf 86441664369572064459407374)) (node (lf 9002857884217955877012) (lf 7379454319987958022172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1576312652513853470) (lf 806232303625043980) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 9445881521099734106334) (lf 6493974566855176880140) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 1153009474127265806) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 123155772080156) (lf 1153018270220779568) (lf 8412526040113556504708)) (node (lf 106115557187741) (lf 9297969753449839362088) (lf 106115557187741) (lf 106115557187741)) (node (lf 8120770601) (lf 1071955129014272042) (lf 8120770601) (lf 8120770601))) (node (node (lf 99516071190675) (lf 3211609) (lf 765693306419363860) (lf 99516071190675)) (node (lf 59926672416805) (lf 138550545711156) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115288670369) (lf 8412616113201252728878) (lf 106115288670369) (lf 106115288670369)) (node (lf 8657969261) (lf 792708304429236232) (lf 8657969261) (lf 8657969261))) (node (node (lf 6862900449933387776138) (lf 13422911560) (lf 8707709964190497603610) (lf 6862900449933387776138)) (node (lf 62125695672361) (lf 9150287705672744402968) (lf 62125695672361) (lf 62125695672361)) (node (lf 134154714497172) (lf 9372062992111659581512) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905708437688) (lf 1071931485487562760) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 35736342749209) (lf 1116987274916986924) (lf 6936768495413189017636) (lf 35736342749209)) (node (lf 2023575) (lf 9297933718055750565916) (lf 2023575) (lf 2023575)) (node (lf 9371950412022486253726) (lf 98415686680588) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 9445471633052583362572) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9740205152083657170948) (lf 3326241) (lf 1071950177184858126) (lf 9740205152083657170948)) (node (lf 1384489) (lf 131951999451166) (lf 8781650081564498575420) (lf 1384489)) (node (lf 7084401006900703232156) (lf 8265105207707556298792) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941613) (lf 135802303250492) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 8781496937186935144468) (lf 7822230220957683957892)) (node (lf 130304812884139) (lf 138551351017536) (lf 130304812884139) (lf 130304812884139)) (node (lf 15302557828) (lf 8486403092794760036404) (lf 15302557828) (lf 15302557828)) (node (lf 111830139851395718072385586) (lf 6272586614173472079880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 963853892469833752) (lf 9445804907121590779930) (lf 18143888187405)) (node (lf 132503030833321) (lf 8855301930079440338968) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882121) (lf 9372063005305799114848) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 792710503452491788) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954585) (lf 1008911878976176192) (lf 1071946878650351652) (lf 123705863954585)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 5905997838) (lf 15101321377) (lf 15101321377)) (node (lf 141304358904033) (lf 846753701934104588) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 720657306387382286) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1144050654123114616) (lf 8781496949281563050026) (lf 8338730055520019054755)) (node (lf 9224218816401005428890) (lf 7895981169550786134046) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 1112519960179884058) (lf 1892455) (lf 1892455))) (node (node (lf 85771370446980) (lf 3375413) (lf 129749620588558) (lf 85771370446980)) (node (lf 10994520702001000833058) (lf 98967589650476) (lf 8781713150650979549278) (lf 10994520702001000833058)) (node (lf 12819325087) (lf 7379481350381815316524) (lf 12819325087) (lf 12819325087)) (node (lf 1957999) (lf 130853897093212) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 720660608680460314) (lf 84628054252200188107210772)) (node (lf 61026184060971) (lf 139652339056726) (lf 61026184060971) (lf 61026184060971)) (node (lf 893021) (lf 9150548936441364922432) (lf 893021) (lf 893021)) (node (lf 8121131061) (lf 738665111853760520) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386137229) (lf 756691608145297438) (lf 8707655924293503942688) (lf 103914386137229)) (node (lf 93091568025198314593337364) (lf 9298275989428408090648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126021967331868826) (lf 792708309194244104) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609204256956) (lf 5903651734897633214476) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 84668569567246) (lf 2483200005)) (node (lf 99517413531813) (lf 136349643374616) (lf 8191201142220318539824) (lf 99517413531813)) (node (lf 35738221912093) (lf 9371720700947792756776) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121016393) (lf 135800692637732) (lf 8121016393) (lf 8121016393))) (node (node (lf 10403111059) (lf 3440961) (lf 6051252713483388846100) (lf 10403111059)) (node (lf 26941055131685) (lf 125356003328046) (lf 26941055131685) (lf 26941055131685)) (node (lf 96718788228420168508112928) (lf 9150539918246993887276) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9372026984762366017710) (lf 6936606350433440595976) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 32437539397651) (lf 3539327) (lf 8707628899397204787226) (lf 32437539397651)) (node (lf 1071953480082866342) (lf 139654083887216) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5839167571) (lf 9150593976835685220424) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 8707655911099364409352) (lf 974935) (lf 974935))) (node (node (lf 122606352326807) (lf 783718703467708456) (lf 1153009474127757344) (lf 122606352326807)) (node (lf 1564857) (lf 8412471988117571960860) (lf 1564857) (lf 1564857)) (node (lf 123710025195679) (lf 806237801183264780) (lf 123710025195679) (lf 123710025195679)) (node (lf 9408965512754617893054) (lf 8191075021639542636556) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 122887) (lf 3195163) (lf 90165859352590) (lf 122887)) (node (lf 6912598055) (lf 136349911810076) (lf 8781713125362212110384) (lf 6912598055)) (node (lf 139100906021037) (lf 8265006128515753967656) (lf 139100906021037) (lf 139100906021037)) (node (lf 13282196226605658472488) (lf 96763197677616) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 117110136283283) (lf 3342681) (lf 9445498659048394145812) (lf 117110136283283)) (node (lf 33538124849165) (lf 125356808634426) (lf 33538124849165) (lf 33538124849165)) (node (lf 9445602264933595545776) (lf 8486529190285791756334) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13577380161132323242032) (lf 1062924286097997832) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 8043618172539877081226) (lf 15301959780) (lf 999883785980543002) (lf 8043618172539877081226)) (node (lf 91882494649641645491191848) (lf 8855193843688383250456) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103367511432038939215151126) (lf 9150593983432754987092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 1071931485487595528) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293661) (lf 1008901983371526190) (lf 8707655926492527198244) (lf 53330676293661)) (node (lf 3825639465) (lf 7084360458003596869660) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051105) (lf 1062947927746248716) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926621089889) (lf 765688908641288204) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 92919001325701) (lf 3260709) (lf 999895880608120846) (lf 92919001325701)) (node (lf 3288670217) (lf 94569274638376) (lf 9445804925813288452156) (lf 3288670217)) (node (lf 9298023808193998979228) (lf 8412724196293774934056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68727060930605) (lf 12013240408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838675991) (lf 3539297) (lf 1062930883168370708) (lf 5838675991)) (node (lf 130304007577765) (lf 123158724870216) (lf 130304007577765) (lf 130304007577765)) (node (lf 179227241021446) (lf 8412670162993851039802) (lf 179227241021446) (lf 179227241021446)) (node (lf 2007251) (lf 8191047997842755108872) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 1134990678310223896) (lf 738678305724858400) (lf 51129505521677)) (node (lf 8855301943827497320616) (lf 8855337958876459368472) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332287332377) (lf 9150666049822886068324) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926889492541) (lf 999876089398542348) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454621) (lf 1144019867797536832) (lf 1071946878650384420) (lf 123708011454621)) (node (lf 9150449853405299277976) (lf 9298167905236374257692) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 16576643086) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751809) (lf 9445579719443640451084) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 81369766199310) (lf 1204359)) (node (lf 55528894341157) (lf 92369177608216) (lf 1071950177185234986) (lf 55528894341157)) (node (lf 35738222026797) (lf 8855220868584682405918) (lf 35738222026797) (lf 35738222026797)) (node (lf 135255904018658) (lf 1112492472791433248) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1215997190170861574) (lf 3424567) (lf 1071978764487606286) (lf 1215997190170861574)) (node (lf 96218878664867) (lf 117659287601196) (lf 96218878664867) (lf 96218878664867)) (node (lf 17114325151) (lf 6862999537914772619308) (lf 17114325151) (lf 17114325151)) (node (lf 69826438291503) (lf 1153057309192093790) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954912905) (lf 3506553) (lf 8781370839695903424538) (lf 88520954912905)) (node (lf 61026049777679) (lf 138553498501216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958095) (lf 9371954901322555981888) (lf 1958095) (lf 1958095)) (node (lf 16980582645) (lf 6494019600652427411464) (lf 16980582645) (lf 16980582645))) (node (node (lf 846764701413228684) (lf 837756401438113822) (lf 846764697050382368) (lf 846764701413228684)) (node (lf 103915996881045) (lf 7895918118056491204636) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718556701) (lf 1062947927477813256) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 693631314334793740) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122437) (lf 3244303) (lf 765699900402040846) (lf 1122437)) (node (lf 125906229469349) (lf 92369446043676) (lf 96763197980720) (lf 125906229469349)) (node (lf 68723570810925) (lf 8412499016312405999656) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584129097) (lf 1153019921904435236) (lf 7584129097) (lf 7584129097))) (node (node (lf 1220629) (lf 3162439) (lf 8707583860102396117012) (lf 1220629)) (node (lf 33538124898341) (lf 138550143057966) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691323553) (lf 9298167914032467279916) (lf 106115691323553) (lf 106115691323553)) (node (lf 9372022478413690945710) (lf 8707493781512778776584) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1270046982769180699) (lf 10470121500) (lf 792718202718519322) (lf 1270046982769180699)) (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 8855464086054305038408) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 846751502910849032) (lf 2023639) (lf 2023639))) (node (node (lf 855771900802187414) (lf 783720902490964012) (lf 9445795903220870905888) (lf 855771900802187414)) (node (lf 1564851) (lf 9297915703657241051164) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 792710508217499660) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841377) (lf 6272631652368769122316) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1122313) (lf 3326235) (lf 1071946878649925646) (lf 1122313)) (node (lf 11342766215) (lf 95668115193886) (lf 1062952873400926268) (lf 11342766215)) (node (lf 139101174472885) (lf 8412616109902717845544) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846266603) (lf 999897535378866224) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190661) (lf 3293533) (lf 8191147083631627206676) (lf 99516071190661)) (node (lf 97318390292645) (lf 138550948364346) (lf 97318390292645) (lf 97318390292645)) (node (lf 9445602263833815416992) (lf 9298194936729743179822) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17248952559) (lf 6936642379230459625480) (lf 17248952559) (lf 17248952559))) (node (node (lf 33537319477275) (lf 16912572540) (lf 999883785980575770) (lf 33537319477275)) (node (lf 11216124835161333661736) (lf 7822194189957278826520) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 135254360342678) (lf 9150666042126304673878) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980599003) (lf 9445732839631948070920) (lf 16980599003) (lf 16980599003))) (node (node (lf 87046201075363972919820312) (lf 1135002772938129454) (lf 846766896073637924) (lf 87046201075363972919820312)) (node (lf 8120639529) (lf 7084387479601361141788) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313305) (lf 1153019920293822476) (lf 70925010313305) (lf 70925010313305)) (node (lf 116061638510497148122693696) (lf 6936768482219049484300) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 900803497552822404) (lf 3162411) (lf 103359999082510) (lf 900803497552822404)) (node (lf 101716705222821) (lf 105564391079976) (lf 140746079043672) (lf 101716705222821)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 132507057873125) (lf 129754385449048) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429659287) (lf 3195245) (lf 1062930883168403476) (lf 14429659287)) (node (lf 103915460010125) (lf 138551887888456) (lf 103915460010125) (lf 103915460010125)) (node (lf 729161) (lf 8486511182484352008250) (lf 729161) (lf 729161)) (node (lf 2023635) (lf 6272613635771236352008) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569877) (lf 783712106397941788) (lf 8781388857392947822624) (lf 51131384569877)) (node (lf 1080969475564863656) (lf 8412670144302153367576) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332287234073) (lf 9372081023002843512934) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852675792889672658288700) (lf 5682263784414951669772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8265006124671624773784) (lf 1008923973604081750) (lf 8781713118765142343716) (lf 8265006124671624773784)) (node (lf 94905178124558541550665770) (lf 8855473069064303984668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15772442787) (lf 135805524606990) (lf 15772442787) (lf 15772442787)) (node (lf 141303956250849) (lf 1071933684510818316) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700928) (lf 1152998479011479564) (lf 155653)) (node (lf 2885984291) (lf 1117015862219309152) (lf 8191147095726255112234) (lf 2885984291)) (node (lf 138001394393259) (lf 9372062967922403770396) (lf 138001394393259) (lf 138001394393259)) (node (lf 130307497681061) (lf 806241100657721370) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155211) (lf 3326251) (lf 1153024867290284046) (lf 1155211)) (node (lf 828759099802173604) (lf 125355600674856) (lf 1153052355081388120) (lf 828759099802173604)) (node (lf 8523341871) (lf 8855473075661373751336) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091565) (lf 140746079010867) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642887) (lf 3211631) (lf 8781713109969049321492) (lf 14429642887)) (node (lf 8707709976289488486564) (lf 131955623329876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794255) (lf 7896107289032050409536) (lf 1794255) (lf 1794255)) (node (lf 1859795) (lf 8707583853505326350344) (lf 1859795) (lf 1859795))) (node (node (lf 103914654638235) (lf 963856091493089308) (lf 8707628902695739670560) (lf 103914654638235)) (node (lf 1532083) (lf 9150548914451132366872) (lf 1532083) (lf 1532083)) (node (lf 103972048137830297584074776) (lf 806221308240166920) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224653501) (lf 6936642381429482881036) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 729663413244969092) (lf 3211529) (lf 1153002877057400846) (lf 729663413244969092)) (node (lf 88255274414894044227608580) (lf 105563317338136) (lf 1153014971685896234) (lf 88255274414894044227608580)) (node (lf 68723570860085) (lf 7822194198753371848744) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584145509) (lf 1071955128343183392) (lf 7584145509) (lf 7584145509))) (node (node (lf 1204243) (lf 3178813) (lf 6493947549655459119124) (lf 1204243)) (node (lf 129205167022243) (lf 138550008840236) (lf 129205167022243) (lf 129205167022243)) (node (lf 70922862567457) (lf 9297996777246626889772) (lf 70922862567457) (lf 70922862567457)) (node (lf 140203907735787) (lf 630578715562180616) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 720660063086346376) (lf 3416479) (lf 8707601877799440515098) (lf 720660063086346376)) (node (lf 131403519221931) (lf 139653278580836) (lf 131403519221931) (lf 131403519221931)) (node (lf 16175079625) (lf 9372062987713613070400) (lf 16175079625) (lf 16175079625)) (node (lf 16980549845) (lf 8707628889501600137224) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 1008893187278503966) (lf 999887084515426336) (lf 52229017165851)) (node (lf 9002857885867424759972) (lf 9371657643955939688476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701855) (lf 135799081385996) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 9445426597056309575692) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1220741) (lf 3195157) (lf 999887084514967566) (lf 1220741)) (node (lf 8412526040113757855906) (lf 109961632350236) (lf 999895880608481328) (lf 8412526040113757855906)) (node (lf 95509714816837451367415836) (lf 9371729708147047514152) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121098313) (lf 1112511165160472618) (lf 8121098313) (lf 8121098313))) (node (node (lf 83418980840616371454885892) (lf 3342663) (lf 8707601874500905631764) (lf 83418980840616371454885892)) (node (lf 59926403964941) (lf 126455917625396) (lf 59926403964941) (lf 59926403964941)) (node (lf 106115557105825) (lf 9372062976718496792620) (lf 106115557105825) (lf 106115557105825)) (node (lf 8657969263) (lf 720650709317566472) (lf 8657969263) (lf 8657969263))) (node (node (lf 120407060603027) (lf 12080734260) (lf 9445525683944693301274) (lf 120407060603027)) (node (lf 62125695688745) (lf 7895909108658213191704) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133264076821) (lf 9150666034429723279432) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200477940) (lf 74772965425160) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1318945) (lf 1008900883859898412) (lf 8191120070829955956772) (lf 1318945)) (node (lf 2023615) (lf 8264916049926136627228) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194654) (lf 98415686647820) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023743041) (lf 8191093036038052151308) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9740205152082650513412) (lf 3211553) (lf 93464662720526) (lf 9740205152082650513412)) (node (lf 15503581351) (lf 117658348077086) (lf 1071960072789917756) (lf 15503581351)) (node (lf 139100905971885) (lf 7896161319033439420456) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772442795) (lf 1153057306105086000) (lf 15772442795) (lf 15772442795))) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 846758099980615700) (lf 7822122132367603810436)) (node (lf 95119232770189) (lf 126456722931776) (lf 95119232770189) (lf 95119232770189)) (node (lf 14228717700) (lf 9297996781644673400884) (lf 14228717700) (lf 14228717700)) (node (lf 16175177905) (lf 9445399573259522048008) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537051025421) (lf 783709907374686232) (lf 8781650062872800903194) (lf 33537051025421)) (node (lf 132503030849705) (lf 8855247886883911794712) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348809) (lf 9150666047623862812768) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250171) (lf 720652908340822028) (lf 16846250171) (lf 16846250171))) (node (node (lf 106113677910173) (lf 1116994971498381370) (lf 90166128214052) (lf 106113677910173)) (node (lf 16711622837) (lf 9150485866255372320796) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450662432) (lf 98418102239246) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304359002305) (lf 8781442889593360089100) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 286739) (lf 9482761497348356702400) (lf 8781713105571002810380) (lf 286739)) (node (lf 11476983971) (lf 1135039056821846128) (lf 846770194608521258) (lf 11476983971)) (node (lf 7010609527555859234970) (lf 7822176178857304195102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676901) (lf 135800021549082) (lf 15906676901) (lf 15906676901))) (node (node (lf 3020136461) (lf 3244337) (lf 130849266401294) (lf 3020136461)) (node (lf 828759099802157192) (lf 138549740404776) (lf 1071986461069115484) (lf 828759099802157192)) (node (lf 12953575583) (lf 9298275998224501112872) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399415980) (lf 135804584968284) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 48930482233365) (lf 3342703) (lf 6272613645666841002010) (lf 48930482233365)) (node (lf 8707709976289488437388) (lf 123159664394326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794187) (lf 9298059838636526469184) (lf 1794187) (lf 1794187)) (node (lf 2007157) (lf 6493992579054663139336) (lf 2007157) (lf 2007157))) (node (node (lf 88521223348365) (lf 1116978478823964700) (lf 792721501253402656) (lf 88521223348365)) (node (lf 33538661720085) (lf 8855473066865280729112) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070875) (lf 806234502379896840) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609606975676) (lf 8707529812508821061644) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 792718200033984526) (lf 2483101701)) (node (lf 99517413499043) (lf 125354526933016) (lf 9445795908718429044778) (lf 99517413499043)) (node (lf 35738221977645) (lf 8855211866882985787432) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121098343) (lf 846775147242684452) (lf 8121098343) (lf 8121098343))) (node (node (lf 10134659219) (lf 3350935) (lf 8707556838504631844884) (lf 10134659219)) (node (lf 8633913990596238000266) (lf 105564793733166) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 96718788228421268288241696) (lf 9150485875051465343020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735727) (lf 6051162634893771505672) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635262088) (lf 3383707) (lf 765696604954247194) (lf 828750302635262088)) (node (lf 131404458746027) (lf 139653412798566) (lf 131404458746027) (lf 131404458746027)) (node (lf 16107962574) (lf 8855401035659521736776) (lf 16107962574) (lf 16107962574)) (node (lf 16443416757) (lf 792708307113869320) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615255) (lf 1134993976845107230) (lf 999887084515459104) (lf 88521357615255)) (node (lf 516153) (lf 7822176177757792567324) (lf 516153) (lf 516153)) (node (lf 1576329145255452702) (lf 1112477078286237708) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445881521099734106302) (lf 6936696424625011425292) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 73735) (lf 3424537) (lf 765702099425329166) (lf 73735)) (node (lf 8412526040113757855876) (lf 125354795368476) (lf 8707863098672456384560) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 7379535391378320605224) (lf 103916399665325) (lf 103916399665325)) (node (lf 13282196226605658701896) (lf 846775148047990832) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 117108257235091) (lf 3227993) (lf 765693306687799316) (lf 117108257235091)) (node (lf 33538393350157) (lf 105565599039546) (lf 33538393350157) (lf 33538393350157)) (node (lf 141300197695665) (lf 8486403089496225153070) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584194609) (lf 846751500762988552) (lf 7584194609) (lf 7584194609))) (node (node (lf 8043492070650799079562) (lf 14228217940) (lf 8781496940485470027802) (lf 8043492070650799079562)) (node (lf 62126769446957) (lf 7084306412609045069848) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 140754200477880) (lf 1152996279988191240) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 53328528793625) (lf 1135001673426501676) (lf 792723700276658212) (lf 53328528793625)) (node (lf 9076653869361316282518) (lf 6641611578635998052380) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 135799082024972) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 6494019602851450667020) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92919001325703) (lf 3178789) (lf 846773490995822606) (lf 92919001325703)) (node (lf 26940786647049) (lf 136350046027806) (lf 9445732868219250393148) (lf 26940786647049)) (node (lf 9298023808194401697964) (lf 8855401018067335692328) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68727060930661) (lf 1062952878165819452) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 9445579723841686962196) (lf 7822230220957885309060)) (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (node (lf 6912925769) (lf 8855401024664405458996) (lf 6912925769) (lf 6912925769)) (node (lf 2023669) (lf 6493947543058389352456) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477269) (lf 1008889888743620632) (lf 6272631663363885400096) (lf 33537319477269)) (node (lf 132504104607917) (lf 7896107267041817853976) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106505241) (lf 9372081019704308629600) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926889607261) (lf 846753699786244108) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123708011454623) (lf 1080969473014235200) (lf 1153011673150980132) (lf 123708011454623)) (node (lf 12416524441) (lf 9371909845535072895004) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 7986675726) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358904001) (lf 8191201122429109239820) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 738671705165299726) (lf 1204357)) (node (lf 1351717) (lf 1144052853146370172) (lf 9445579735936314867754) (lf 1351717)) (node (lf 9224227823600260169882) (lf 8264916051025648255006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 1112482577186635808) (lf 843875) (lf 843875))) (node (node (lf 94567463469188) (lf 3391797) (lf 130849266434062) (lf 94567463469188)) (node (lf 1342097980676988962) (lf 102266124582956) (lf 9445795937305731367006) (lf 1342097980676988962)) (node (lf 17114325179) (lf 8486285994806401679404) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574823) (lf 135805658841180) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954929301) (lf 3408249) (lf 720660608948895770) (lf 88520954929301)) (node (lf 61026184060943) (lf 125359358771296) (lf 61026184060943) (lf 61026184060943)) (node (lf 761869) (lf 9298122889031309770816) (lf 761869) (lf 761869)) (node (lf 8389566549) (lf 8191093033839028895752) (lf 8389566549) (lf 8389566549))) (node (node (lf 6936696433977169445004) (lf 774706006654812190) (lf 8781442900588476366880) (lf 6936696433977169445004)) (node (lf 103916265447589) (lf 6198817663272125448220) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057749) (lf 846775145363636232) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 6051225687487578062860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 1062934181702746126) (lf 9463472261)) (node (lf 95119098552453) (lf 138548666662936) (lf 8707709976285125509168) (lf 95119098552453)) (node (lf 68723839311917) (lf 6641611585233067819048) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121016361) (lf 999897534573559844) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161207443) (lf 3506497) (lf 6936696429023057936404) (lf 14161207443)) (node (lf 33538393350187) (lf 126455514972206) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691421873) (lf 8265105209906579554348) (lf 106115691421873) (lf 106115691421873)) (node (lf 8855513644349823500462) (lf 630578720528236552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 32437673615379) (lf 3178881) (lf 8781415875692177211418) (lf 32437673615379)) (node (lf 1071961176731410602) (lf 138555109113976) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14430150867) (lf 9298167929425630068808) (lf 14430150867) (lf 14430150867)) (node (lf 2040055) (lf 8781442887394336833544) (lf 2040055) (lf 2040055))) (node (node (lf 122608365609119) (lf 837761898996252712) (lf 8707863089876363362336) (lf 122608365609119)) (node (lf 1515687) (lf 8486258964412544385052) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 1112482575844458508) (lf 140202833862871) (lf 140202833862871)) (node (lf 2105473) (lf 8707583855704349605900) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3244315) (lf 90166127788046) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 138548935098396) (lf 9445795912016963928112) (lf 88859811084653856798556166)) (node (lf 139100906021021) (lf 9150449844055423057960) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605524254760) (lf 98418102599728) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 86321931657349) (lf 3178845) (lf 6936768486617095995412) (lf 86321931657349)) (node (lf 59927477723173) (lf 126456320278586) (lf 59927477723173) (lf 59927477723173)) (node (lf 9445602264933595545760) (lf 9150611976940543574062) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419363565) (lf 1071931485486956552) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286173) (lf 15436177510) (lf 1062934181703254042) (lf 1286173)) (node (lf 11216124826914795126824) (lf 6420241640352802766872) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122609976631447) (lf 9298194957620464107604) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523833403) (lf 1152996279988224008) (lf 8523833403) (lf 8523833403))) (node (node (lf 53330676293657) (lf 1035923581135798318) (lf 8781442902787499622436) (lf 53330676293657)) (node (lf 4362543129) (lf 7379508363183486566428) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329689) (lf 1112518859728715788) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926621089857) (lf 8191120057635816423436) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 110511187370117) (lf 3309861) (lf 1062946276330831886) (lf 110511187370117)) (node (lf 97318121824421) (lf 95668786282536) (lf 122052099670104) (lf 97318121824421)) (node (lf 1564735) (lf 8486511172588747358248) (lf 1564735) (lf 1564735)) (node (lf 8389501029) (lf 16576643160) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893331) (lf 3309929) (lf 1071938082557329428) (lf 10268893331)) (node (lf 103915728511117) (lf 126457259802696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1468229559387750406) (lf 8486457139288823463994) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 2007219) (lf 8707556831907562078216) (lf 2007219) (lf 2007219))) (node (node (lf 51131384602653) (lf 711654512359882780) (lf 738678305993293856) (lf 51131384602653)) (node (lf 1080961229026328744) (lf 9150485864056349065240) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426865737) (lf 9298276031209849946212) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926889361469) (lf 1062926485121253388) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123708011454617) (lf 1117002668079775816) (lf 1153011673151012900) (lf 123708011454617)) (node (lf 1531963) (lf 9371954881531346681884) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 129749620252686) (lf 15772459235) (lf 15772459235)) (node (lf 141304224686305) (lf 76971988680716) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 81370034634766) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 94568200896536) (lf 1153014971685863466) (lf 88253503491431971867082756)) (node (lf 35738222026781) (lf 9371729702649489375262) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720846502) (lf 87966836219936) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 148436083138566) (lf 3522871) (lf 1071986461069115406) (lf 148436083138566)) (node (lf 102816082665643) (lf 123156845821996) (lf 102816082665643) (lf 102816082665643)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 1648386740367253606) (lf 1071986465699643500) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 101715631349909) (lf 3187075) (lf 9445453626350655242266) (lf 101715631349909)) (node (lf 61027123585039) (lf 139653010145376) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040845519) (lf 9150666030031676768320) (lf 16040845519) (lf 16040845519)) (node (lf 16712114405) (lf 6936741458422261956616) (lf 16712114405) (lf 16712114405))) (node (node (lf 846763051944411276) (lf 864777999202385950) (lf 8191201133424225517600) (lf 846763051944411276)) (node (lf 134702859460773) (lf 8264852999531353325596) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441811996) (lf 1071955126732570632) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358985967) (lf 693631314603229196) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 792721498568917006) (lf 10000375941)) (node (lf 125905424130181) (lf 94568469331996) (lf 999895880608448560) (lf 125905424130181)) (node (lf 68723570810909) (lf 8486285992607378423848) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584129065) (lf 806241101731463210) (lf 7584129065) (lf 7584129065))) (node (node (lf 29138736029715) (lf 3211591) (lf 8781370836397368541204) (lf 29138736029715)) (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 141300197744817) (lf 9371954890327439704108) (lf 141300197744817) (lf 141300197744817)) (node (lf 1974385) (lf 8781280757807751200776) (lf 1974385) (lf 1974385))) (node (node (lf 1270046982634954770) (lf 10604339230) (lf 792718202986954778) (lf 1270046982634954770)) (node (lf 26941189365801) (lf 6420169582758764707864) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 9150611991234194735176) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8191201120230085984264) (lf 2039929) (lf 2039929))) (node (node (lf 999887088878043286) (lf 837764098019508268) (lf 9445804910420125663264) (lf 999887088878043286)) (node (lf 1466535) (lf 6641602571436743295004) (lf 1466535) (lf 1466535)) (node (lf 140202699612375) (lf 1112485874379390988) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 6493992581253686394892) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 22541666164743) (lf 3522845) (lf 1153011673150554126) (lf 22541666164743)) (node (lf 15503532199) (lf 102265185058846) (lf 1071960072789884988) (lf 15503532199)) (node (lf 106115557073053) (lf 8486403086197690269736) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906726059) (lf 1062947930162167856) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235077) (lf 3342685) (lf 8707655917696434176020) (lf 117108257235077)) (node (lf 103915728511147) (lf 139650460008506) (lf 103915728511147) (lf 103915728511147)) (node (lf 15369674953) (lf 9371981913024715604014) (lf 15369674953) (lf 15369674953)) (node (lf 141303419363505) (lf 666607517815701512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129505521691) (lf 17046790270) (lf 1062934181703286810) (lf 51129505521691)) (node (lf 97318524526761) (lf 8264916047727113371672) (lf 97318524526761) (lf 97318524526761)) (node (lf 135254830145686) (lf 9372081014206750490710) (lf 135254830145686) (lf 135254830145686)) (node (lf 16980598971) (lf 8781713103371979554824) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625756967207516225564) (lf 864793392365174842) (lf 8191201135623248773156) (lf 10625756967207516225564)) (node (lf 8120639513) (lf 7822257242551085383708) (lf 8120639513) (lf 8120639513)) (node (lf 53332555800609) (lf 1153057303689166860) (lf 53332555800609) (lf 53332555800609)) (node (lf 116061638501487749844697152) (lf 792710506137124876) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 900812293645844612) (lf 3195179) (lf 103360267517966) (lf 900812293645844612)) (node (lf 97318121808009) (lf 109962437656616) (lf 1062971565098647640) (lf 97318121808009)) (node (lf 8523358271) (lf 9371954888128416448552) (lf 8523358271) (lf 8523358271)) (node (lf 139104127639781) (lf 135805524607064) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3244397) (lf 1071938082557362196) (lf 10671546515)) (node (lf 130304812884133) (lf 139651399532616) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286921) (lf 9298167921729048674362) (lf 5973286921) (lf 5973286921)) (node (lf 2023603) (lf 6493974564656153624584) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569869) (lf 837755301926486044) (lf 6494019613846566944800) (lf 51131384569869)) (node (lf 434227) (lf 8855392002071987912728) (lf 434227) (lf 434227)) (node (lf 66526963769369) (lf 9298276037806919712880) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792886373586534460) (lf 5903624713299868942348) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1008911880453079196) (lf 1117010364661170262) (lf 9445795905419894161444) (lf 1008911880453079196)) (node (lf 94905178124558541550665754) (lf 9150620974244193681436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1053968771944571042) (lf 130853897093134) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141303956250817) (lf 1152998479011446796) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171569856) (lf 8707863078881247084556) (lf 286725)) (node (lf 11208532131) (lf 1135030260728823904) (lf 8707655929791062081578) (lf 11208532131)) (node (lf 138001394393243) (lf 9372080982320913285148) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789605) (lf 1112485875318915098) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269899) (lf 3440943) (lf 6174736398) (lf 1269899)) (node (lf 792726454291169416) (lf 126455112319016) (lf 1062971565098647644) (lf 792726454291169416)) (node (lf 8523341855) (lf 9150620980841263448104) (lf 8523341855) (lf 8523341855)) (node (lf 139104127590573) (lf 140749501890648) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7895918115861830975622) (lf 3244399) (lf 9445795896623801139220) (lf 7895918115861830975622)) (node (lf 8707655931444491223180) (lf 136353669906516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925327) (lf 8265042170506912530496) (lf 1925327) (lf 1925327)) (node (lf 1859763) (lf 8781370829800298774536) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 1008892087766876188) (lf 8781415878990712094752) (lf 86322065875085)) (node (lf 1466531) (lf 8486511163792654336024) (lf 1466531) (lf 1466531)) (node (lf 103972048137830297449857048) (lf 1112466082901360648) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 139104664527037) (lf 666609716570521612) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3227913) (lf 720660604922314766) (lf 1089541)) (node (lf 95119098552483) (lf 109961363914776) (lf 8707863095373921501226) (lf 95119098552483)) (node (lf 33539064438813) (lf 8264916056523206393896) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121016421) (lf 1112519960582537248) (lf 8121016421) (lf 8121016421))) (node (node (lf 1543675923) (lf 3244349) (lf 6936669407425293664276) (lf 1543675923)) (node (lf 6862972516324592599178) (lf 139649520484396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 70922862469153) (lf 9298023798844391161900) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507192090799) (lf 5460866824533992112136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 828750302635278484) (lf 3441021) (lf 8781388854094412939290) (lf 828750302635278484)) (node (lf 131403519221927) (lf 131956831289446) (lf 131403519221927) (lf 131403519221927)) (node (lf 131956429406408) (lf 9372081002112122585152) (lf 131956429406408) (lf 131956429406408)) (node (lf 16980549813) (lf 8781415865796572561416) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165839) (lf 1026907585788018718) (lf 1062937480238137376) (lf 52229017165839)) (node (lf 9002857885867424759956) (lf 6346436651858344083484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418591) (lf 806229005090111500) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 6051252709085342334988) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1351813) (lf 3227925) (lf 1062937480237678606) (lf 1351813)) (node (lf 8412490009117514285188) (lf 116558702215196) (lf 1062946276331192368) (lf 8412490009117514285188)) (node (lf 95509714830349899516968988) (lf 7084360464600666636328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121098281) (lf 1062947929759514666) (lf 8121098281) (lf 8121098281))) (node (node (lf 83418980840616371656237060) (lf 3539287) (lf 8781388850795878055956) (lf 83418980840616371656237060)) (node (lf 33538393350181) (lf 131953475846196) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197728433) (lf 8486367060699206123566) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584210993) (lf 738665108095483912) (lf 7584210993) (lf 7584210993))) (node (node (lf 120409073885339) (lf 12483387450) (lf 846761398247063578) (lf 120409073885339)) (node (lf 62126769446959) (lf 8264843990133075312664) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 9372026963314640552008) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 999873890375893000) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749213) (lf 1035922481624170540) (lf 8707628904894762926116) (lf 35736342749213)) (node (lf 1368215) (lf 8486276978811053899804) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161129118) (lf 76973800620044) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023611969) (lf 8707601870102859120652) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 79791760605869319544422404) (lf 3244321) (lf 999892582073188366) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 123155906297886) (lf 1153024867290546236) (lf 15503515783)) (node (lf 139100905971869) (lf 8265096200508301541416) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846250155) (lf 135802303217724) (lf 16846250155) (lf 16846250155))) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 8191201126827155750932) (lf 7822230220957885309074)) (node (lf 130303739125925) (lf 131954281152576) (lf 130303739125925) (lf 130303739125925)) (node (lf 15302459524) (lf 8486367063997741006900) (lf 15302459524) (lf 15302459524)) (node (lf 17248952497) (lf 5903651732698609958920) (lf 17248952497) (lf 17248952497))) (node (node (lf 51129237069837) (lf 864774700667502616) (lf 8781713113267584204826) (lf 51129237069837)) (node (lf 132504104607919) (lf 9150422813661565763608) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 9372026976508780085344) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846119099) (lf 738667307118739468) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863954589) (lf 1135009370007896122) (lf 999889283538681892) (lf 123705863954589)) (node (lf 12953526441) (lf 8486457122796149047324) (lf 12953526441) (lf 12953526441)) (node (lf 12987084341976316444704) (lf 135801497583630) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 141304358969569) (lf 9445525676248111906828) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1161947396767268868) (lf 3162371) (lf 9445795892225754628108) (lf 1161947396767268868)) (node (lf 15235080355) (lf 1144046256076603504) (lf 8191201138921783656490) (lf 15235080355)) (node (lf 9224227824150620029098) (lf 8264898036627138740254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 1112511164086730778) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206988891270258692) (lf 3260721) (lf 140746079010830) (lf 1206988891270258692)) (node (lf 1400875) (lf 139649252048936) (lf 1153051255569743964) (lf 1400875)) (node (lf 17114341567) (lf 9372080988917983051816) (lf 17114341567) (lf 17114341567)) (node (lf 1135037413930598572) (lf 129754385449052) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 48929945329673) (lf 3408241) (lf 6493974574551758274586) (lf 48929945329673)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 8265105220901695832128) (lf 1925259) (lf 1925259)) (node (lf 8389599349) (lf 6936714436824497684488) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638229) (lf 1134992877333479452) (lf 792721501521838112) (lf 103914654638229)) (node (lf 93089501971846011145191444) (lf 9150666008041444212760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698569883) (lf 792708304630841352) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606910140) (lf 8781316788803793485836) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 846761396367736846) (lf 1409392645)) (node (lf 125905692565667) (lf 126454038577176) (lf 846773492874969136) (lf 125905692565667)) (node (lf 35738221977629) (lf 9150359772062875484200) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584145481) (lf 98417297260580) (lf 7584145481) (lf 7584145481))) (node (node (lf 10403094675) (lf 3375425) (lf 8781343814799604269076) (lf 10403094675)) (node (lf 8633913991695749628042) (lf 109962840309806) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 96718788228421268288176160) (lf 8265096202707324796972) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140203773485231) (lf 6272523563778688778248) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269787) (lf 3408255) (lf 765696605222682650) (lf 1269787)) (node (lf 855780697969082534) (lf 136355548954736) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16107962568) (lf 9150548940839411433544) (lf 16107962568) (lf 16107962568)) (node (lf 991351) (lf 792708307382304776) (lf 991351) (lf 991351))) (node (node (lf 105014166282395) (lf 1144001176099864606) (lf 1062937480238170144) (lf 105014166282395)) (node (lf 93696104730989123072213014) (lf 7895963154052764991516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195735) (lf 806234502648332300) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099733975230) (lf 720652912099065868) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 792723697592205326) (lf 1543626759)) (node (lf 1368103) (lf 126454307012636) (lf 8781650074967428808752) (lf 1368103)) (node (lf 103916399665309) (lf 7822257249148155150376) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282160192310947151912) (lf 98418102566960) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 99516339626131) (lf 3277145) (lf 8707628896098669903892) (lf 99516339626131)) (node (lf 59927477755949) (lf 116560715481146) (lf 59927477755949) (lf 59927477755949)) (node (lf 141300197630113) (lf 9150485876150976970798) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926084186161) (lf 74772964818952) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8043618172539944263818) (lf 14362435670) (lf 9445579727140221845530) (lf 8043618172539944263818)) (node (lf 62126769446953) (lf 7895963151853741735960) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376071255) (lf 8412679184486756958292) (lf 6376071255) (lf 6376071255)) (node (lf 2056315) (lf 999873890375925768) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293663) (lf 1144008872681259052) (lf 792723700545093668) (lf 53330676293663)) (node (lf 1515577) (lf 7822203199355556839452) (lf 1515577) (lf 1515577)) (node (lf 53332690051161) (lf 999897532962947084) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926889525313) (lf 6936741460621285212172) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 110511187370119) (lf 3195173) (lf 96762929217550) (lf 110511187370119)) (node (lf 3288670245) (lf 138549069316126) (lf 8781713131959281877052) (lf 3288670245)) (node (lf 9298023808194401697948) (lf 9150548923247225389096) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129722662957) (lf 1112518862949941308) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1237015) (lf 3490145) (lf 81370035191828) (lf 1237015)) (node (lf 103915728511141) (lf 116561655005256) (lf 103915728511141) (lf 103915728511141)) (node (lf 179227241136200) (lf 9298167918430513791028) (lf 179227241136200) (lf 179227241136200)) (node (lf 2056437) (lf 693629115311538184) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521685) (lf 1080947482781679640) (lf 6493992592248802672672) (lf 51129505521685)) (node (lf 132504104607913) (lf 8265042148516679974936) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426882073) (lf 8855473108646722584676) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558109) (lf 76971719639052) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 106113677893785) (lf 1116998270033264704) (lf 999889283538714660) (lf 106113677893785)) (node (lf 16711622825) (lf 8486511165991677591580) (lf 16711622825) (lf 16711622825)) (node (lf 17248821409) (lf 16576610318) (lf 17248821409) (lf 17248821409)) (node (lf 141304358772929) (lf 8707709956493916209164) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 765693303332175886) (lf 1335429)) (node (lf 29140078370853) (lf 85772107743256) (lf 93464663097386) (lf 29140078370853)) (node (lf 1548349) (lf 9371720695450234617886) (lf 1548349) (lf 1548349)) (node (lf 909415) (lf 806241101060374560) (lf 909415) (lf 909415))) (node (node (lf 94568470126730) (lf 3424565) (lf 140746079043598) (lf 94568470126730)) (node (lf 1342104577880981547) (lf 105564659515436) (lf 9445804944504986124382) (lf 1342104577880981547)) (node (lf 12819226783) (lf 9150368781461153497132) (lf 12819226783) (lf 12819226783)) (node (lf 62129856897071) (lf 140754065293404) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84122774184073) (lf 3424633) (lf 8191075029336124031002) (lf 84122774184073)) (node (lf 25841409253391) (lf 131956428636256) (lf 25841409253391) (lf 25841409253391)) (node (lf 892941) (lf 9150593972437638709312) (lf 892941) (lf 892941)) (node (lf 8389566517) (lf 8707601867903835865096) (lf 8389566517) (lf 8389566517))) (node (node (lf 720662262378037388) (lf 783713205909569566) (lf 9445525687243228184608) (lf 720662262378037388)) (node (lf 103916265447573) (lf 6641539521041959993372) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555767837) (lf 98415418212360) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023726687) (lf 6493947545257412608012) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 1071941381091704846) (lf 10000343173)) (node (lf 125905692598437) (lf 139648178307096) (lf 8781496952580097933360) (lf 125905692598437)) (node (lf 68723839311901) (lf 7084333443002902364200) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912811049) (lf 1062947929356861476) (lf 6912811049) (lf 6912811049))) (node (node (lf 14161240211) (lf 3522881) (lf 720657310145576980) (lf 14161240211)) (node (lf 26941055131661) (lf 131953073193006) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115691421857) (lf 9371909854331165917228) (lf 106115691421857) (lf 106115691421857)) (node (lf 9372026984762365821102) (lf 630578720796672008) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404224882845128286226) (lf 3309953) (lf 9445498662346929029146) (lf 10404224882845128286226)) (node (lf 1071961176731410598) (lf 139654620758136) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 9371954905720602493000) (lf 14698586323) (lf 14698586323)) (node (lf 2089207) (lf 9445525674049088651272) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076311) (lf 1080956278874701864) (lf 8781650066171335786528) (lf 122606218076311)) (node (lf 1515671) (lf 8855193845887406506012) (lf 1515671) (lf 1515671)) (node (lf 123710025162911) (lf 792710503654096908) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841401) (lf 8781370831999322030092) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208302727) (lf 3277083) (lf 999889283538255886) (lf 11208302727)) (node (lf 11342766243) (lf 92369580261406) (lf 103360267747388) (lf 11342766243)) (node (lf 106115557138605) (lf 9371810772940340330536) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040960235) (lf 96765009952816) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 3195229) (lf 792714904183635988) (lf 99516339658901)) (node (lf 59926403915789) (lf 131953878499386) (lf 59926403915789) (lf 59926403915789)) (node (lf 9445602264933595480224) (lf 8855473078959908634670) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175194349) (lf 6272559592575707807752) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143888236565) (lf 16107266160) (lf 1071941381092212762) (lf 18143888236565)) (node (lf 11216124835161333678124) (lf 6862963498122637312024) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135254830145746) (lf 9150593984532266614870) (lf 135254830145746) (lf 135254830145746)) (node (lf 17114833147) (lf 8707863076682223829000) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625612834976808796184) (lf 1080959577409585198) (lf 9445525689442251440164) (lf 10625612834976808796184)) (node (lf 8120705081) (lf 7896017197248293535772) (lf 8120705081) (lf 8120705081)) (node (lf 53332690018337) (lf 1071955127001006092) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926620958785) (lf 8707628891700623392780) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261243017) (lf 3326245) (lf 1071953475719790606) (lf 110512261243017)) (node (lf 92919941079177) (lf 98967321215016) (lf 129749620588632) (lf 92919941079177)) (node (lf 4362592315) (lf 8855446054063609479208) (lf 4362592315) (lf 4362592315)) (node (lf 68726792429613) (lf 122052099637299) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3342697) (lf 1153002877057957908) (lf 10671562903)) (node (lf 130304812916909) (lf 131954818023496) (lf 130304812916909) (lf 130304812916909)) (node (lf 179227241136134) (lf 9150539925943575281722) (lf 179227241136134) (lf 179227241136134)) (node (lf 2056439) (lf 8781343808202534502408) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 756690508633669660) (lf 8191093047033168429088) (lf 33537050976269)) (node (lf 1080969475564880044) (lf 7896161310237346398232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426865689) (lf 9150666050922397696102) (lf 66526426865689) (lf 66526426865689)) (node (lf 68726792364093) (lf 1071933684510212108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 864779649745649816) (lf 1008922874092453972) (lf 8707863092075386617892) (lf 864779649745649816)) (node (lf 34638710399003) (lf 8486529180390187106332) (lf 34638710399003) (lf 34638710399003)) (node (lf 15369789603) (lf 129754385448974) (lf 15369789603) (lf 15369789603)) (node (lf 141304224686273) (lf 999876089399148556) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 999880487445102606) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 95667712540696) (lf 999892582073597994) (lf 88255274414894044227608610)) (node (lf 68723839311931) (lf 9150539910550412492830) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255434215590) (lf 135800424202272) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 148437156880390) (lf 3359035) (lf 1153051255569743886) (lf 148437156880390)) (node (lf 129204361732267) (lf 125355869110316) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356162593) (lf 8486313016404165951532) (lf 35738356162593) (lf 35738356162593)) (node (lf 1648379043718676526) (lf 1112519965682810988) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 101715094446217) (lf 3219847) (lf 6493992588950267789338) (lf 101715094446217)) (node (lf 91277957943850287122169894) (lf 131956697071716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101190345) (lf 9298239982621621616704) (lf 15101190345) (lf 15101190345)) (node (lf 16712114389) (lf 765686709349597192) (lf 16712114389) (lf 16712114389))) (node (node (lf 846764701413179532) (lf 900806796221415454) (lf 8707709967489032486944) (lf 846764701413179532)) (node (lf 134702859460757) (lf 8486213928416270598172) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826911) (lf 1112519958971924488) (lf 1826911) (lf 1826911)) (node (lf 141304358985919) (lf 8191048000041778364428) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 846764694902669326) (lf 11074117765)) (node (lf 125906229502117) (lf 95667980976156) (lf 1062946276331159600) (lf 125906229502117)) (node (lf 68723570745373) (lf 8855220874082240544808) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121000009) (lf 846775147645337642) (lf 8121000009) (lf 8121000009))) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 6493992585651732906004) (lf 83417800140907063963435012)) (node (lf 59926403964965) (lf 102266661453876) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197744801) (lf 9150620983040286703660) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584211053) (lf 9445363544462503018504) (lf 7584211053) (lf 7584211053))) (node (node (lf 1270046982769172498) (lf 11275427880) (lf 8191147086930162090010) (lf 1270046982769172498)) (node (lf 35737416622125) (lf 6641530511643681980440) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 8855473093253559795784) (lf 14698569875) (lf 14698569875)) (node (lf 8658034777) (lf 8707709954294892953608) (lf 8658034777) (lf 8658034777))) (node (node (lf 999903581619609754) (lf 864785695783780396) (lf 6494019616045590200356) (lf 999903581619609754)) (node (lf 1466519) (lf 6862963500321660567580) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 846775145632071692) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808625) (lf 6936714439023520940044) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 792726996127137806) (lf 40134926082057)) (node (lf 11745419427) (lf 105563719991326) (lf 1153024867290513468) (lf 11745419427)) (node (lf 139101174472877) (lf 8855337967672552390696) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040943843) (lf 1112518862144634928) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3162463) (lf 8781442893991406600212) (lf 117110136316053)) (node (lf 97318390292621) (lf 109964048269376) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295834757) (lf 9150666020136072118318) (lf 14295834757) (lf 14295834757)) (node (lf 16175194289) (lf 8191020976244990836744) (lf 16175194289) (lf 16175194289))) (node (node (lf 15944730714125) (lf 702645114081869848) (lf 1071941381092245530) (lf 15944730714125)) (node (lf 106114751783085) (lf 9150359763266782461976) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 9150621011627589025888) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114816747) (lf 9445795890026731372552) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516225560) (lf 954865384912748602) (lf 8707709969688055742500) (lf 10625756967207516225560)) (node (lf 12953526453) (lf 8264979100320919928860) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 98417296834574) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002361) (lf 792710506405560332) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7379454317793297612932) (lf 3244331) (lf 999902477677985806) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 116559507521576) (lf 1071978764487606360) (lf 101716168319113)) (node (lf 4228341807) (lf 8486529186987256873000) (lf 4228341807) (lf 4228341807)) (node (lf 130307900350637) (lf 130849266401331) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429642899) (lf 3309933) (lf 1153002877057990676) (lf 14429642899)) (node (lf 130303739076749) (lf 117661971955796) (lf 130303739076749) (lf 130303739076749)) (node (lf 598025) (lf 9150611983537613340730) (lf 598025) (lf 598025)) (node (lf 2056419) (lf 720650713075810312) (lf 2056419) (lf 2056419))) (node (node (lf 85837127663781805736280084) (lf 864776899690758172) (lf 765699903489130528) (lf 85837127663781805736280084)) (node (lf 483379) (lf 9150539907251877609496) (lf 483379) (lf 483379)) (node (lf 66526426767385) (lf 9372063014101892137072) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304224768237) (lf 6051198665889813790732) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008911880453079192) (lf 1135024763170685014) (lf 6936768498711723900970) (lf 1008911880453079192)) (node (lf 105016045559979) (lf 9298194926834138529820) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 135805658841102) (lf 1876069) (lf 1876069)) (node (lf 141303956119745) (lf 999876089399181324) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 155655) (lf 9482770506746634698944) (lf 8781650055176219508748) (lf 155655)) (node (lf 11476967587) (lf 1144037459983581280) (lf 9445525692740786323498) (lf 11476967587)) (node (lf 105015911211163) (lf 6346436652957855711262) (lf 105015911211163) (lf 105015911211163)) (node (lf 16443613413) (lf 1112492472388780058) (lf 16443613413) (lf 16443613413))) (node (node (lf 1400971) (lf 3178801) (lf 122052099637262) (lf 1400971)) (node (lf 828755251310133384) (lf 131952670539816) (lf 1071978764487606364) (lf 828755251310133384)) (node (lf 12953575611) (lf 9150666016837537234984) (lf 12953575611) (lf 12953575611)) (node (lf 1135039063399416036) (lf 140754065293400) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1253401) (lf 3285391) (lf 9445804903823055896596) (lf 1253401)) (node (lf 8707709976289488486540) (lf 138552693194836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695883) (lf 8855337980866691924032) (lf 1695883) (lf 1695883)) (node (lf 1728691) (lf 9445453616455050592264) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186389) (lf 1035913685531148316) (lf 9445498665645463912480) (lf 103914386186389)) (node (lf 1466515) (lf 9150593950447406153752) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 98415417606152) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609606975724) (lf 666609716838957068) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 872488965) (lf 3260681) (lf 738675003700232206) (lf 872488965)) (node (lf 99517145063587) (lf 116558433779736) (lf 8781650071668893925418) (lf 99517145063587)) (node (lf 68723570860077) (lf 8412490009113151242280) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040457) (lf 806237802793877540) (lf 6913040457) (lf 6913040457))) (node (node (lf 1812111379) (lf 3277117) (lf 693635712381304852) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 98967723868206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 96716463925156082222497824) (lf 8486403088396713525292) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 132507192058031) (lf 5682227753418909384712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828746454143238280) (lf 3539325) (lf 9445471640749164757018) (lf 828746454143238280)) (node (lf 131404458762415) (lf 136354877866086) (lf 131404458762415) (lf 131404458762415)) (node (lf 15034073288) (lf 8265105225299742343240) (lf 15034073288) (lf 15034073288)) (node (lf 16443547861) (lf 9445498652451324379144) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 1080950781316562974) (lf 1071944679627096096) (lf 52228882915343)) (node (lf 9002839869819446395028) (lf 6862945485923151052828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576329145255452758) (lf 1112473779751305228) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 140203773386943) (lf 6272613637970259607564) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1071944679626637326) (lf 1105927)) (node (lf 8412526037914533249156) (lf 117658213859356) (lf 1071953475720151088) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 7379508369780556333096) (lf 106115557187765) (lf 106115557187765)) (node (lf 7583899689) (lf 1112518861741981738) (lf 7583899689) (lf 7583899689))) (node (node (lf 86321931657363) (lf 3178841) (lf 6494019607249497178132) (lf 86321931657363)) (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197728417) (lf 7896107279136445759534) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084202545) (lf 765686706262360072) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 120409073901723) (lf 12886040640) (lf 846761398515499034) (lf 120409073901723)) (node (lf 35737416605737) (lf 8855139800492854706200) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443416725) (lf 9298276015816687157320) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315284664) (lf 1062924286098604040) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53328528793629) (lf 1080958477897957420) (lf 8781415881189735350308) (lf 53328528793629)) (node (lf 2023591) (lf 9150359765465805717532) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 135799081992204) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590897) (lf 8781388846397831544844) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9740205152083657170950) (lf 3277089) (lf 1062942977795899406) (lf 9740205152083657170950)) (node (lf 8486285992611741450374) (lf 126454441230366) (lf 8707863105269526151228) (lf 8486285992611741450374)) (node (lf 139100905906333) (lf 9150539916047970631720) (lf 139100905906333) (lf 139100905906333)) (node (lf 9224444023324234498218) (lf 103366106251324) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7822230218758660702340) (lf 3342687) (lf 8707709960891962720276) (lf 7822230218758660702340)) (node (lf 103915460059277) (lf 136352327729216) (lf 103915460059277) (lf 103915460059277)) (node (lf 125358554284164) (lf 9298023803242437673012) (lf 125358554284164) (lf 125358554284164)) (node (lf 1153054011731837104) (lf 6051225685288554807304) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51131384569883) (lf 954846693215076376) (lf 9445795899922336022554) (lf 51131384569883)) (node (lf 106114751766697) (lf 7379562404179991855128) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287348761) (lf 9298276029010826690656) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372081034554964132026) (lf 765688905285615628) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910169) (lf 963875882702389312) (lf 1062939679261392932) (lf 106113677910169)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 135802302988302) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 846753701665669132) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 9445804899425009385484) (lf 1106053)) (node (lf 15235113123) (lf 1135043454868357240) (lf 8707709972986590625834) (lf 15235113123)) (node (lf 9224227824150620029082) (lf 8855193846986918133790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820260004) (lf 1071955127940530202) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 774704907278172292) (lf 3309873) (lf 122052099670030) (lf 774704907278172292)) (node (lf 32438747504683) (lf 95669054717996) (lf 1153052355081388124) (lf 32438747504683)) (node (lf 12819325103) (lf 7084333445201925619756) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399366828) (lf 135805524607068) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 48930482233353) (lf 3359091) (lf 6936696432321592819738) (lf 48930482233353)) (node (lf 26941189349391) (lf 138552827412566) (lf 26941189349391) (lf 26941189349391)) (node (lf 128657491869834) (lf 8855401031261475225664) (lf 128657491869834) (lf 128657491869834)) (node (lf 8121131093) (lf 738665111585325064) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638221) (lf 1144000076588236828) (lf 8191147090228696973344) (lf 103914654638221)) (node (lf 93091568025198314593337380) (lf 9298239960631389061144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 806241099449761800) (lf 16846119067) (lf 16846119067)) (node (lf 1139548161054703804) (lf 9445399575458545303564) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 84668301131790) (lf 2483134469)) (node (lf 125906229436579) (lf 131951596797976) (lf 846773493143404592) (lf 125906229436579)) (node (lf 68723839311925) (lf 9297933724652820332584) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584145449) (lf 135800692604964) (lf 7584145449) (lf 7584145449))) (node (node (lf 14161191059) (lf 3408193) (lf 9445426601454356086804) (lf 14161191059)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 96718788228421268019740704) (lf 8486457131592242069548) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9372026984762366017742) (lf 6493884492663606050824) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 32437673631771) (lf 3441023) (lf 8191120065332397817882) (lf 32437673631771)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 8486511190180933402696) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 8191147077034557440008) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326811) (lf 774711504212951080) (lf 1071944679627128864) (lf 122606352326811)) (node (lf 1515699) (lf 8264898035527627112476) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 1112479277309526028) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881518900173848766) (lf 720652912367501324) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617368583) (lf 3162395) (lf 846766893925957646) (lf 2617368583)) (node (lf 3154452519) (lf 131951865233436) (lf 9445732861622180626480) (lf 3154452519)) (node (lf 139100906021045) (lf 9297996775047603634216) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282196221107966115880) (lf 135801497911344) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 117108525670547) (lf 3293529) (lf 8781415872393642328084) (lf 117108525670547)) (node (lf 59926672416781) (lf 123157785346106) (lf 59926672416781) (lf 59926672416781)) (node (lf 7121298999747529801888) (lf 9150593962542034059310) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8657969201) (lf 999873890375286792) (lf 8657969201) (lf 8657969201))) (node (node (lf 8043618171440365453450) (lf 15033524320) (lf 84668570075162) (lf 8043618171440365453450)) (node (lf 11215908654132681343016) (lf 8412471985918548705304) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5973401623) (lf 9150548947436481200212) (lf 5973401623) (lf 5973401623)) (node (lf 8523849851) (lf 1062924286098636808) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342732825) (lf 864786795295408174) (lf 8191147092427720228900) (lf 35736342732825)) (node (lf 4362543157) (lf 6862999529118679597084) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329693) (lf 1112511163147206668) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 765688908372852748) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110512261111943) (lf 3227941) (lf 96763197653006) (lf 110512261111943)) (node (lf 2751766537) (lf 139648580960286) (lf 9445795918614033694780) (lf 2751766537)) (node (lf 9298023808194401632412) (lf 9298122875837170237480) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8389533805) (lf 1071960077420576828) (lf 8389533805) (lf 8389533805))) (node (node (lf 2080579607) (lf 3514795) (lf 999880487445659668) (lf 2080579607)) (node (lf 97318390243469) (lf 117661166649416) (lf 97318390243469) (lf 97318390243469)) (node (lf 179226167279622) (lf 9298023806540972556346) (lf 179226167279622) (lf 179226167279622)) (node (lf 2007267) (lf 693629115579973640) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 1116976279800709144) (lf 6936714450018637217824) (lf 33537319477261)) (node (lf 864788446912544936) (lf 8486403077401597247512) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526963769429) (lf 9150621013826612281444) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926889492573) (lf 76971988074508) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863938201) (lf 1135012668542779456) (lf 1062939679261425700) (lf 123705863938201)) (node (lf 16711622809) (lf 9150593952646429409308) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 12013240334) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224751841) (lf 8781496932788888633356) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 792714901499052046) (lf 1138823)) (node (lf 55528357437477) (lf 86871619387416) (lf 1062942977796276266) (lf 55528357437477)) (node (lf 35738222026805) (lf 8486285987109820284958) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407143526567) (lf 1112485875721568288) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907278172292) (lf 3359031) (lf 1062971565098647566) (lf 774704907278172292)) (node (lf 1342104577746755618) (lf 116559775957036) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574767) (lf 1062971569863491678) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88520954929289) (lf 3449251) (lf 8707583863400931000346) (lf 88520954929289)) (node (lf 61026049810447) (lf 136354475212896) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827023) (lf 9298167925027583557696) (lf 1827023) (lf 1827023)) (node (lf 7852564533) (lf 8781388844198808289288) (lf 7852564533) (lf 7852564533))) (node (node (lf 846764701413228692) (lf 810734803673841694) (lf 846764696781946912) (lf 846764701413228692)) (node (lf 101716973625493) (lf 7379409283991684235292) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 135798813589512) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 6936669403027247153164) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 738678302235164686) (lf 11074084997)) (node (lf 99517145063557) (lf 86871887822876) (lf 9445579739234849751088) (lf 99517145063557)) (node (lf 33538661785629) (lf 8264925063722461151272) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098341) (lf 1071955128611618852) (lf 8121098341) (lf 8121098341))) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 720657310414012436) (lf 7748434236364146507923)) (node (lf 59926672416811) (lf 136351119769646) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197744829) (lf 9150593961442522431532) (lf 141300197744829) (lf 141300197744829)) (node (lf 9372026984762097385646) (lf 8190984947447971807240) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1270031589472165906) (lf 10201686040) (lf 6936768489915630878746) (lf 1270031589472165906)) (node (lf 1071961176664260774) (lf 139654889193596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 8486529204579442917448) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 846751502642413576) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 1116985075893731368) (lf 8781713116566119088160) (lf 122608365592731)) (node (lf 2023609) (lf 9150341751067296202780) (lf 2023609) (lf 2023609)) (node (lf 140202833862863) (lf 806241099718197260) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841393) (lf 9445453618654073847820) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 91269532549255) (lf 3293467) (lf 1062939679260966926) (lf 91269532549255)) (node (lf 11745435815) (lf 94568603549726) (lf 999902477678215228) (lf 11745435815)) (node (lf 106115557138589) (lf 7896107275837910876200) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906726115) (lf 135801497944112) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525703317) (lf 3244381) (lf 792714904452071444) (lf 117108525703317)) (node (lf 59927477723149) (lf 136351925076026) (lf 59927477723149) (lf 59927477723149)) (node (lf 9445602264933327044768) (lf 9150620984139798331438) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192107185) (lf 6493920521460625080328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143888236557) (lf 16644137080) (lf 1153006175592841242) (lf 18143888236557)) (node (lf 11216124835161333678120) (lf 7084324427007554584600) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1108007568553951382) (lf 9298194958719975735382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 8781650052977196253192) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756950164884652056) (lf 1116988374428614702) (lf 846766895805202468) (lf 10625756950164884652056)) (node (lf 3825541145) (lf 8486313007608072929308) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 1112519959240359948) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926084087873) (lf 8781415867995595816972) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 756688309476966532) (lf 3309863) (lf 1153018270220419086) (lf 756688309476966532)) (node (lf 97318121824393) (lf 102265856147496) (lf 130849266434136) (lf 97318121824393)) (node (lf 4362592303) (lf 9150593959243499175976) (lf 4362592303) (lf 4362592303)) (node (lf 13429788193594314358828) (lf 135804584968280) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10268893319) (lf 3178861) (lf 999880487445692436) (lf 10268893319)) (node (lf 130304007577741) (lf 136352864600136) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 8855401027962940342330) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 6051252706886319079432) (lf 2023651) (lf 2023651))) (node (node (lf 51129237020685) (lf 774704907143184412) (lf 8707601881097975398432) (lf 51129237020685)) (node (lf 1080969475564880040) (lf 8265096191712208519192) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526963769417) (lf 9372026979807314968678) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792889672658419772) (lf 1152998479010840588) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008894837821505688) (lf 1135023663659057236) (lf 9445732855025110859812) (lf 1008894837821505688)) (node (lf 33539064422427) (lf 9150611967044938924060) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504007331) (lf 129750358917134) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 1062926485121859596) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1062930883167813646) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 1062942977796309034) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 8412724190796216795166) (lf 33539064504365) (lf 33539064504365)) (node (lf 135255904018598) (lf 1062947929088426016) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 148437157003279) (lf 3391803) (lf 1153052355081388046) (lf 148437157003279)) (node (lf 129205167038635) (lf 131952938975276) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738221944865) (lf 9297969755648862617644) (lf 35738221944865) (lf 35738221944865)) (node (lf 1648386740367253550) (lf 1153051258992459884) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 101715631349897) (lf 3375485) (lf 738675007189975066) (lf 101715631349897)) (node (lf 97318524510375) (lf 136354743648356) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174932169) (lf 9372026958916594040896) (lf 16174932169) (lf 16174932169)) (node (lf 16712114357) (lf 765686709618032648) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 954849991749959710) (lf 9445579730438756728864) (lf 1302559)) (node (lf 134702322458773) (lf 8855148809891132719132) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825498701911) (lf 1153019920025387016) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 8707556834106585333772) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3326223) (lf 87966836064270) (lf 1155205)) (node (lf 125906229436549) (lf 98966515908636) (lf 1071953475720118320) (lf 125906229436549)) (node (lf 95507501207548606221221916) (lf 9150368779262130241576) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8120999977) (lf 93464394358826) (lf 8120999977) (lf 8120999977))) (node (node (lf 83418980732527781374738436) (lf 3260743) (lf 738671708655091732) (lf 83418980732527781374738436)) (node (lf 33538124898317) (lf 105565196386356) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115557171377) (lf 9298194935630231552044) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084202605) (lf 666607512983814152) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 102815008792731) (lf 11543863340) (lf 8707655920994969059354) (lf 102815008792731)) (node (lf 62125695688749) (lf 7084252369413516525592) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380739747986) (lf 9150620998433449492552) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8120901689) (lf 8781496930589865377800) (lf 8120901689) (lf 8120901689))) (node (node (lf 999903581619609750) (lf 954857688331354156) (lf 765702102512386084) (lf 999903581619609750)) (node (lf 1564839) (lf 7084324429206577840156) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194702) (lf 1112492471449255948) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808609) (lf 738667310608580620) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740061028098481635332) (lf 3490079) (lf 846770192460890126) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 109961766567966) (lf 999902477678247996) (lf 15503515811)) (node (lf 139101174472861) (lf 9150485872852442087464) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846282987) (lf 1071955129416925232) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136348821) (lf 3211615) (lf 9445525680646158417940) (lf 117110136348821)) (node (lf 130304007577771) (lf 123158187999296) (lf 130304007577771) (lf 130304007577771)) (node (lf 15369576581) (lf 9298276001523035996206) (lf 15369576581) (lf 15369576581)) (node (lf 17248952557) (lf 8707529810309797806088) (lf 17248952557) (lf 17248952557))) (node (node (lf 33537051025429) (lf 711652313336627224) (lf 1153006175592874010) (lf 33537051025429)) (node (lf 132503030849709) (lf 9297933715856727310360) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 9298194964217533874272) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114816731) (lf 666609712007069708) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756967207516209176) (lf 1008908580441292858) (lf 8781496945983028166692) (lf 10625756967207516209176)) (node (lf 12416622761) (lf 9150422815860589019164) (lf 12416622761) (lf 12416622761)) (node (lf 70925010280481) (lf 135800692178958) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304359002353) (lf 8191147079233580695564) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 900812294652502150) (lf 3260715) (lf 1062952873400696846) (lf 900812294652502150)) (node (lf 101716705222793) (lf 117659019165736) (lf 1071986461069115480) (lf 101716705222793)) (node (lf 4228341791) (lf 8855464068462118993960) (lf 4228341791) (lf 4228341791)) (node (lf 139104396091621) (lf 130853897093208) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 3342701) (lf 8707863083279293595668) (lf 10671546503)) (node (lf 130304812884109) (lf 123159530176596) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286921) (lf 9298194943326812946490) (lf 5973286921) (lf 5973286921)) (node (lf 2056403) (lf 720650713344245768) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397525) (lf 900805696709787676) (lf 765699903757565984) (lf 88521223397525)) (node (lf 417811) (lf 8265105198911463276568) (lf 417811) (lf 417811)) (node (lf 103972048137830297584173128) (lf 9372081028500401651824) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139105067180221) (lf 6272559594774731063308) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008911880453062808) (lf 1144031962425442390) (lf 792726998811541546) (lf 1008911880453062808)) (node (lf 105016045559963) (lf 9150666010240467468316) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315693605) (lf 140749501890574) (lf 7315693605) (lf 7315693605)) (node (lf 141303419248833) (lf 1062926485121892364) (lf 141303419248833) (lf 141303419248833)))))))
set_option maxRecDepth 524288 in
private def p38116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca41d3533b810a020c00e801108ae039c0ca47d793da1f5c5015339a6721f343db89f0a67327bc3e18a12a66f05940ab90b6a66b16f40e043a387020e8a1d3c381074d4cce0438ec91e320c5c799532d810e020c9969331a662481416a8fcaa6630aec15e8fe09423283c50887bb13d94cbe16b91fc87f30df41fc532d810e020c995d1d11f760b0c8de53298f9e283a199c7550f550cc619883bf06654c9e32d8b5d810e081c1534b5996ba15bc5ac5325840a099a423c907108d1e461c1840d0dea0f2a1d0c38107411e363c886ed0f194c8e1c1875b08214c8639c80f90a66155a98fc7330e364b4a98ec7210f1e4c6e37e860e98cf0e0c2054c558e664c6a44bc7230f1d12be23b84af075a225c4564c538e66319a26cc73704be17dc30d412b8dda1bfc2a4412382560ed409144d589b20ec426a4c5198aa31443df8c52a6370fb498cc71d0e9135ee1d883bf050d346e68d8d7b0f7635f298bc7ed091a1eb298ac3eb05114c4e01e8812a62304a4093930f83164c2a986c0d72617020c01d8090a61304a40d983ca91e70f9c0f381288997132c25d83ca9037206c479409381060bf401e8092a60f0fa43a55305807e139297dc73325f54bf6041803f01254bee1f6874aa5ef284450187c513d94bd61f580f902514bc63cf85e70d6a14242df428b84b6187a142c28507660a2a969c3ed0e914ae607a80f30b822df6285802296ef2ddc5be8b830aba2e1a955c71d0e854a8e1f7874a98cf0fbc3a44c6598c631b463b855d18cd318e6318c690abe3192631c5650ade318a5bbcb7516fe157c5bb4b758aca15bc5ba52a184c617c430d4e858e361d0a45cc82f123a222240bc4fd25a5204e0418092901f246c43c4299a60a3d2c14c928110264a0c95084f700961af430a84f1117222f4407881725ea24148f5869d040e4ae490d4813a542204c7424c3d86461aca409cc3d05324a04409924125aa4bfa409cc3d040e47ac01592a109ee09ac978886d1026208c9694c3d85324a049518201243630f4186829310f2203c443930525fa49047a5829925024a8c365827106a530f69508e85187a4bdc01392ab1ff54bde97b804921194bde90d92fd24824bdc95084f725f6018a97bc29925024a8c1008821101e21e497b8292a5f74bf4138924090f7204c43d82929d0b14047a54c3d85324a0497e92410d963a1400f80210036089490d93051e9609c497d92f718794bee97d8a72a60b140495052fd9d0a0a6494092ff003e005497cc2ef01253a1690d92fd05324a0428c92a30402007c7428e8723d6084497a83b3077e097c12a825d101e20d443c8293052e0fcc97d86b30d6e142432f87ad25f214ac1bb83730bd216e484684d308b646a40a6915726070684980c05101354bfe28a8ffaa5f3080490d829925024a8c8f592f5101e21e497c8292a5fb0a64940851925460804104865d0bee47ac97a880f10f20a4c18686b325f71b7497cd24125ef0c3c84652f590d64bc614c928125464a8410085011e9600ac2ff826f043d0a669508e851d0e14047a592f525061b5428c865525e20a6497b92f90dde1bf42fa82090bee1a2434391eb0d5e1acc13784970f5a49e43c5858b05fe119c17a91571ff60a140b28bb31762188c5da52f98caa4bdc00a82110c3a182c35784e90d0e1d7c39185350e114bde12f825d0d650a6632a820b041e187435786b30ebe125c14c87ad0d121a2c2c387210e114bd695085011e96012c27b861509e222f440b88391172203c410908d25ea486c95c92baa5eb4a842808f4b009613dc10391eb25e700ac13780629103206c44052f1803e146432a850ea5df1b8c295487391ca21ca976c5870e114bae28c8336a5cb1b5432a8688a57b4a9414952ad923a21ea950d2a123d6007c00a92ad250214547fd92bd045a024a956d2a1255a47aa971c04901394ab630592bca543080495692e524824b8c36a928304da4bb47fd802f25424af42fe821f10d6203c41a92eaa5db4ab497192bd003e00543408092a5d74234974c05125cf0c4c04e52e5a55a1b8c971d28125b7144493c52ada55a3fec96bc51324f14ab629485192506423495e801509c61c9c2fe821304024ab496d92d71e964904015826b0626087c95d92e1a56221aa96fc09d254b4a9443d52db8e4e4b5c96d52dd8b16143a96dc01b002a01e403d83eb04aa0a0a96cc5170bdd4b5e2fa801f002a024c17b860ea5ab007c00a82dd01254b4e0258062a5a30c4414952cf8e321d1a966c01f002a0bac04952cb80f601e4964c3eb05054b1e48d88b8a58b21b448e8822a5871dd461748979256225a960c27b00f54afe08481d6a57b005427252bb80a2027295cc31721194ade36a92b58a3214a2069c4990eaa034a959c82d2563246c41a52af822e0f2a956c2af2557007c00a8092a553246c42752a790a24a9648e8836a5470abc00f80152546024c7fd52a385aa0b0c8f58207243521be488886ea5430b1c16a92410dc64a02476c5050a4d154647788ec8a6314c42a840d38e6a16e43f087ac818f031c0698022a53f146c35b529d89261d84207423b845208ec011529b87ce18860f68124863b098c31042518d2a094418e5299a53235d431d8c84a533188c3148c869a9b188c3138d4296f315bc2bd856516f2353494bc0f90aad08ce1e784170951089611282330045) (ReplayFast.packedGroup 6 0x15cc3f581bd26771e8c10a850b0a0e268c2e293b492cb141c295457392be0f9c0e185728f47257c0e187a312ca0f9c2b9c4d7091a15ca4b2c1c312be1e8c9d687cf0f7225942ef91bd1335259604280f5133a06e424c89f08f47257c10a87690386142c042850712ca06ec9d480f503720f0c3d1848b0b7e279e40287490de215624b2c93b042a142c28381cd276a17144a385072675257e10a850712be259448781cb13ce4cee3f5852aa63315ec9e349e793ce257c10a8965121e072c24681c3275a135c3e485df07d246f44d449e7842a253a4b2c95f042a1da40e18085010e4cec24c81b9078a0cb44b2896b13f227444f389e9279e26743f393c70ada280a4f3c2152572257a4b3c56d0ac2280c98c89f492cb021c4af933b0932070c04281b9078a0cb49d481bb0e6a08543b489e712c625a44b287cf275a1e7c9e385650aba25bc98c896692cb021c24c808503720f14196896312ca4f3c4ce87e713f74f1c2b2896e93cf4cec4af82150ed2070c0e99393279e4f1c2ef857b0ace4eb44fd87e713cd4f1e04393c6a79f4ea404281bb0e6a1e7c9d6899d0e961d129c9c087093202140dc83c5065a250299dc2150a16141c2e0933a92bf08540e1850b010a141c9c985bf03764ed44d089a312be26b42b3859f24754e4e9c982150386142c28393950b8a4cea9e3d1ff20da0c5c91f5395810a122c08081b8a72708543b481c30a16021404180110a0e00740e581bb275216fc39c9393100a1d2438e871f01ce4ef40ca8938a7271ce49d6874b25ed072e0e589e9272625aa0e5c1cb272a25920e5c1d303954f1695c8946a677070c04281bb278915ce10a81c30a16141c9d6899d0b8a4ed44d187b91359085610a8573128d46f6042906d034244e210ad3c7275a070c26a821509ae0f0c24691bd277a256c49c87b52676255c38e8746a37b4ef48de53c192ae1ed44ad51bd842a4f049e381c309ae12341e081250786135404291bd03424f3689d8083010a144c7ca53cb8c161a328ded3ad0ed241bc3b79073237a263c3da9307131546f6286801108b6035c345852309c508569e381c326ca13541f283dd003e004404393bd127a25044a1893908b6112449f8241128a085414791bca7834f0449d5365810e12249b253c99336179c9da53c7a782179c9e2d3b512754ef60428083277a3e540b8913a87f70df409783faa7870df41fd53c1838602140dd85e703864ea49b18573275a26744f887b513da4ede399874aa75302144d2c3b5076206e24cec085275115ce2b993ad0f7626740e1936312b526769db893a8ae74edc0e1808501061ecc2f381bb277e26444d68573122a12a420a8435033225ca48ac0850bce06ec1e783d507a6265c4d4895f0e3e314a2b9c74f0e5e02140e185e703764efc3d9849b0106021c45888ad122e24ac48a89290f2e1a4419889950d2e269c3fc8523135207240e2899d07aa1c343a081950ae6035c4cf4991a77e1ecc041808726c21fa43f28999134e26a43a8841d07aa1c3425488b5116e249c3bb86450c6e19a43388991134a264c11a8304a77f11d423d899926c226b29dec15702b63f729ddc8ad277324ac49453b7a76a179c9d687bb0f96067c0e4895b12ae1cd495153b5810a4ed489e81a120e14ed604281a3034a40aa955c73325551d169a789ec87db1ccc1f68744a767069c09b53b183e213529d7c08501ea03540dc89430922122c4a28233128d4eb604193aba7363f929d4c48b09ae0ed40dc53a78a6615629d2c495065a0f140dc53a380a213c404d93a1917a244441c539f8a263f929cec09b000e04da9cdc51324914d4e0439352a573070c042801f0022005c2839399037616f424c81b92572253c0e98936a73324ec0e6894e839324ec0e48936a72f245c44a489d925622729cac1cd12bd4e4e0e481d313454e4650281d312e14e3e24a832ca7134e244e641c59272071449d538d810e02142279322867b0cf44a0538b928e255c3e0895aa71326f43e089c884b7096c30e538784721a229c2cf8d02ae42b29c1c25706c20cb29c0c7330e894dfe39992cea6fb1c8433f8786a6bb122c26b535584ae0cb2500c6ff0f151f5e24b86b28fa31f445008a090faa27aa3e8c7d726aa1f444f453558fa61f5450052f7a5ee4d549ae537b82f23e6a9bcc7c7138d4d86249936087230dec1c85377928e1f4c4aa53758e6a1d543d441c5838a251a9b9c97d0fa626229a0c1f126814dc61c0845907ba1c941d25341810a020c9a0536f93361f4c4d3536d8cfe1e32505ca0b0f961f1c4f54a0b94161f4c4f7536b838607249b189aaa6d325643e58946a6cf1f1c4ac536589ae0ecc1965363810a16e40dd5361810e02141c1876108254d7e341878c93fb03c407789fd121e26aa9aec9f10faa281a9adc8b126b3245c48a53578e421e2a0e5c1cb13350ea61c083a8a6ab1efc3e089e8a6a71aac1985335810e02141c19334a6a30e041ee83a4a69f4d3c50287cb13d14d3e3e487d513dd4d364e187c913954d2e07a8499037106f607a848b037106ee0dd83c103794d260b08f90921f126448750a5a14a0594871481d903a22d2425c91710954cd6243840a921f02140809334903f1ccc38f83e30e891ba640f890f0dd14d1e2f8861c912722bc4918892a68b1d843d6534382e242829a0c45f03314cfe38083caa67b)) (q (ReplayFast.packedGroup 6 0xe743a485ed101539460e58749100536d604391bd010a07041e2832d010606f44ca89fb139e044c07689650396054c98c83990a1a141c9b0844b1b6a1ad4345932d139a271c4dc8697267239447f14db58396054c4b289cf010606f44ca89fb237a4c641ce8db51cab4eb46dcd38113cd36d60e5815312ca273c04181bd132a27ec8de9319010e021422581c102260f1419680ed07321ecc7288db91b6a3da47e593290dbe4cb2728c1bd010e05948378e55240239448e682bb265326f44b089b907a60c5618a84aea6330214008801d08da03842488113038146f604181bd132a27ec4e7896502a6072c0428087036646f437986ed073a104c23651bda37a4c1e3998748a5ef026c967c061257320d448d8820a37b020c0de899513f6072c8de92b913ce4eb295cc08701063f2c7b481cb0bd6202c40293530f3e4ae47f151bd810606f44ca89fb0396021c0b2906f240246f49d685eb101620149a9879f248e4ae618b89408e8b1d149a79329140546f60e589e693f73ea40b2918c939f265404189cf1f0205847ee49e9876a0ec40e049e7a6d2255a4e8c99b13561f2c4d449cf932a05940ae90d6932b02149e6496592ca020c4ca440b8922102a4cac99502ce05947ec49959fba058c9174965810a020c4b24969891a13424b1c9bb025e264a4a4c9631329213603184c1922220920e5c1cb12b221349d684c10fe7255c3e4894e89831ccc98341cb839621344ac85e912d207c40f981eb12924eb43f9895509821edc3e3895b12ae1cd498b86ed0e8d25260428523129241bc89d9243034e24ea4a4c011002e01e49d6876f139e274436a894112924ccc27f93c693a3021489f81651271273e9d680870662122419686d5078e48f4983899f8e7a255a4b4c959109a4eb40e5850d010a020c0088087003a3e547b48fcb12d207c42f481f303d63f7c7ee81a70ee61dbc4b98fd91fc205847c080e1088e11544cc89930d160a3c36a899d866226524b4c08312b221349d685070a563f7404380831f963da43b78fe10daa0cc47f1831713a217647ed4965a26e3e540bd913a9287250c4bd842712ed250e214843d137521360e584c7266a1434041808712b225143f9896903c624ec4ce8423084e250c49f8301060e08f434387fb12ae21344b2499d9276131c3f9850b010a141c89b906b109a069c4ab92310fce17124b4c94f12b224e42cb8429245d2136386872d098e1fcc4a79335128a1ecc0de8085010604bc49c81ed126e03bc2bd83db0e822464477884d022202e40cd496592b202140418087226e108c2138943127e0c04118823d12bf24f431f89508fe74cd44a2808503e207ac49c893b085204bc89b41cb8a1a141c04387f312be25943ff81cb066212244b3c32d04c61aba0e5c1bd2076021c8bd850d0a0e1ad40e54965837a021c8bd8085221a4eb44ce84d526ca259426b8487127625044a2812f051e24e422d893e92cb1fcc4af83e9278225624afd361091a4d8c4af893a8fe706f481d8085221a1fcc0d3918f0e964d84246895f837a021c8bd8085221a020c7d4801f002225141fb812f231224e422d8457127e0a3c15d894122da4e0c12047f3837a40ec043917b010a24ec0dd899d122a1d2c3cf81cb92820c5c8c941bd837a25644af81cb0386117c26a87f30396141c3fa852a8fe706f44ac87f30396070c3fb899d1275258e4c9828f13311fce3f9895fa77a24e23f9d3b5039606f43f981c30e96256422f87e309a91fce0e581bd268225623a5c50b0a0e17149ca85be839706f40e58958842b247447c41cb8396070c3a593a9042a1fcc0e180850a1606ec28385bf020206e424884730b3a4ea44a7894712b625140e881d30e5e1d4c49c89370f320494498881d275d1fce3d9937f25ed08560de8959042a1d2c04281c3037616d448a93a903961434283895f275a1fcc3f786b512ae24dc4a689410ada4f1a4afc7b326fe4e2a10ac1cb12b61d2c0e1808501ea06e424889450ea61cbc0de895908e60f0c0dd859d2752049410a879912524ef44958939115a4eba10ac7b3042a4e2a48ac085010e4e923a5c1cb0e96251c9d681bd0a16141c48a93b50b92256c3e087390392255c10a8958922b26b44d587c113521ccc10a81c88e97072c28585070e9617149da939913351d2e9e481c90f6606f40e180850106179c9da93bd122a26ac9df89730fde06540cc89a90172035c06a8415133e265c254870f0ae7224c1c841cb837a25942b9874b03961f844f389ee8e9715cc4b28735037a070c042808726c606ec9d4890f0f3e0cc43a587dd12c6257c4f489cf263227b24b1c087066225ac4b489fb12c5257e043833103a627444fc8967278d1d2e9c889ee8ae715cc39a81c3275a257c9b193a90e961f424afc96512bd279e9b5897092cb070c4b29363037a279c3f085e7276a26aa4f3c1bd12b24eb439a82150ae64ddc4ab496592ca15ce0de81c3010a15cc3ef87e913de28140e69391269626aa2b9c573278a070c9b1895f8392251a2b9c1c30ae64d8c39a81bd127625649da91bd0b6608544ab8523129a1e8e2b489488ae715cc9d685df0bba48e22b9d2b913d108561f792ce837b08543d181bd13d24ae43d18215037a27a40e1895f0ed2142c0428507140e4cec3dd81bb275203d40dc93ad0b7e0f0c4f341bd838608544af8965010a) (q (ReplayFast.packedGroup 6 0x206400648119022003240ac81500192036406800ca69f0604048425b8e6e096a495c53b12550cce39a8332a68f1cdc9a353178e6a4c5a951c73325453a163998e84a5a71ccc96952a18e6e4a82145c73705150536042814c829302140a4414f810a053a0a8c08502a10aae04382aa854b021c15247a98e6a1ea2209c383082510461c184108f631cd43d847ab8e6a1eaa206c38308190aa604382a8855b021c15642a7810e0a9a0a5c085029502560418094811f020c04747438e661d0a3d7c7350f5d02de1c380b6874b0e041d2461d8e6e187218ec7370639186639b86188c371cdc30d461f8e6e187a108c385042102460418090a52f1ce494b45558e7215522abc7390aad156e39c855a9357021c9a746fb8df626aa993c2e5264d238e48388e2a82f0b645ae54158796046c1cb80e0a82709043949350a8231834274490991ca2422a07c7950d3d50362649406a8170104122540780a6501aa04c4b9064e0ddaa03c0550795277e04389de8c971854325540580520434030540380c220ae455882a810307b4573407f80fe003c04054018e421e229ffc04509c54ff6043866106460a9a9fdc04b134d1dee08785db03bd092e025877a8487092c00a8242a7f30f7c07053f78a6a16429e0c88110ad226e1d688b711354d1640393451011214648e885090cf4f0443353f587ca133a9a7c663269d4fce9f98fab1f2e056c7f453f3a7e6055c0b89146a7e746640b2910ea7e309c403353ef904620be48e882e9ccf399c73483caa7db08d4142477b821e1dea9f5c04509c94fa601393c6a53b0e0c94e4a09810e28229f3d3e71ffa059c7ce53e782c605ec8ac4c8d8ebe1eb2645cc8b18f21efc64653e587ce4e9409453e39e9a043c939440f8706124420753e1821e01829efd3df02de05640b98f9aa7bf4f7c0bd81671f214f7e7d7816322251d1e2f38746a7bb2bac56f87bf15cd4e9e39c93a6a7b70e0c20753d987ee460a9ebc7710eea42522acc7390ab14f563b8877523614f4e24f8354a79f020c9e753d1894211029e7c2e3040e0aaa9e6c1fb03ee0f9c26853c98a661c229e3c271102d4f1633086b4941700ec0c280ad01d123be135835890bf23bc42f48f991f2247450553c1920e209a9dfcae50a462b729dec10f00cd4ed60538065275f02fc421c823104b2474421406992222094033c0690002019a9d4c10703f94e961e084cea7332094488888a91e703d4479484592222112475d35911d54e561038246a727198c28753918cca198c384538383aa213e427891b10c14dfe1f783ca90d322ac43453778cbe1974384536b893e076a9b2c0850a1d4d3e10782ac933b17ac4ce47a78f4e17129a5c6d90f3e1ad29a2c7190f1d025e041803d05c6025a9a0c75b08194cee330933985c62d72999c20704814cb61f384cea63317b43a351bd823201e272ac11b07961c1c2ac4e5185c64c4a6dac03d1423081c1718240914f241c4534a0f920e219a505c88906a921e643c891b110d235648e88d49413198428749fb8cc22d724efc6610559276e39c87350b91273e39c87350b7d26ae1dd87050c35269e013806290ab241c42a499d8f3e17124ccc03900f9265e170820704892656176836e93230e1c1c28022900b202c355880492cb0fdc549488f91ca223a4afc65b0a1d23f601c84e48b8f239447e45c38b8e140c2e146a98a0a14242e046a38d521a8c287492b81fa155a494c73509264d123d6c7350f5922d60568022912b0e0406a83e107491d26042808708170e0c20547478db214aa258c1bd0106004400e815312ca26544e784b1072a038408d89fa8963259420a81cb037a021c4af87470f6612c43a4899b13564efc4d484ad115a24ac49488950ff226444d389ad0e5e1d3c3cb86910d2e267244ac1cb12be1d240de89ab139e26540a98083134627ec2cb81f91fba41bc91c810702323cb441ac0270092026c41a891b10421dee27f80608e9312c43a3895f139e26544b281530396142c283812f13be1d242e289988e931cd49b0846d13c60e743a444b18e8e257c4ca81cb0e762254258899b025e277c3bd89da912b1d1c4af8995039626ac09789df13ca1dee9b0880489631d1c3d98965082a06f41ea84b1116a22dc49388b1122e225439d895f139e02e44ca81cb0e1a0e443bd9361100a277c4cb89ad0732112c3a789930eee19a499649df837a020c4fd85eb133326640b2906f034e490a4ccc0831ed2069c7ef477b8e8e1ecc4af89cf132a259420a8153039606f4041808708de11b41cc83050cd21dec3bb81650b2e1d444fd8f6913be26640d385eb1fbd1d1e4af899503964eb43a389d1025e27c49b089db13ca1f2c4f149f19422283c4f787b513e11d1e4e7896502a6004400e87330e8e0e7438e80e892bf273c4ca896502a6072c0de808313f646f498c839d14160f0c4af8db514124eb26dac95f12ca273c0e58153010606f44ca89fb237a4c64505849907860e74728495f810e25944e781cb02a6020c0de899513f646f498c8399141612442378305077e0f0c1ce868105061d244af8956941f1f043e58a12941725944e781cb02a6020c0de899513f646f498c839d1b6a3952504c74713db282c4f68a0f0f9a2822994c5450e1136d60438965139e072c0a98083037a26544fd91bd26320e646da846f060a02140e086df0792) (ReplayFast.packedGroup 6 0x566624393daab2f07c422b84d28fbf1d3c3cb43338fbe125c3558332ab2b1c943ad93db26460ec42479327074511ee3dd847b0955564e35187aaab2315bc3a0558fab1e317c62d862518b1563eac7863f0c6634daac7cd3f0c5234eaac6c47926b71f2c1ea874126b612aaac5c6550d1556263aa87acab0f146c28742dd85ba4bf294fc79f253d5616326881b1181560e3ad82aaab0312643d8557f807a2402abec5050d5216fc24c87aaaa6f54dc9a0557b8f3e2022abcc5090d1155de18692baa9a700a4a6955758a8e4ca2ab9c58b2ae306149a054638a36518aa2dd45b104155be0bf81af268152ce34786890eae52caab6c4cd06f155ae43a88feaad3208c410886d258e087c31184f0aacf080c10f556586a6027cab1d2b1110d55864478358aabf162c0df543d856e50f2448c8910a1d557632a86b4aa871ca4aa1555784de555aaadc0ab0795556620687630a1d555e01585ff29b25556962821ea87f13eca1f55538bfa4c12aa8c26906e5553e2f88708aa9b1624332850eaa9716242c39522aa93162428755478baa0694028854d0b52239caa2c83f29c5550e11e83a2aa2b043ca8a55418626027aa9fc2b7052554f6330944caa770c5c95d54fb8342014405394faaa7302fc00380608ec3029ca8344938ec2124c3d555378922053aa9ac8dd0eed54ce17b8812aa63232c45f552f90ce075aa96c31728a954ae0d285d129e154a628795278b1e1634a91552585ba204aa91c6010c0e1c2295ec31704060af495e92baaa43012c01484fd283651a4a69551f862e50ac95292baaa3b1a74a8dc90910795466014804929a6208495894e6a9272144a49551783424c62a8ac04929e5544e30a869caa232264429400d90aa0032a87c7210c1d236e1f083a49093212446d550d840e0b94122550b8a761562a84c0ad029d50fe125804b0a9a50fa448c14f0ec610322a9c5530a7d1ba61178022871f1ba41e88891071d541e0d18136aa0b01142c7858d284a13a2a81d4b50a1d54062498761081953fe0d08137109e075aa7ec1a129f7516409b54f9823a501aa7bc01b048d4dde9bb944ca9c3150ca7054f5a54a027aa79c1a50baa53c6a7194ef83ae53b6507883aa9d713fc51254e982462852a73c1a10135539605380bea9c7069404d54e1821602faa6fc20705b20912a6ec655289b0214a2654db841e17eaa3bc60b28ed53661378816a9af043ca6ac04900c1534e0848060a9a30a9c1558257091e0cd2a67c30f0139533601980908177080c158821b01762052a65c2fd007a023aa64c84510a5531e1f19380a98b153427654c38c2a34a2a60c3e5050552fe18f82a6a97b069c04f54bb81c21cac07154b98416008a276c61509d952de1b081f4a96b1964a59c6570e1152c607080e30e560e8aa57c729075152b6053815d276552ae12082450c120e92a54c4f1061a184435954a7857650aaa52c88f06a5528e2a684eea857080ca1554a1a86a4ae402f549f80420912a4ec60b27d5502ea0583a481d713c49d092ba81cb03ac00980e4a937196c16f82a68cf719ec28754998b1a1c22a01d403118551de32a82f128ed525e2608060a92b069c04d549391be16a2a48c00909e1523e3c08708a8cb0c3ca3e8837105e4ab4a32808ca91b0bac97e548b87be1cac1d2548985ee4bf2a43c0450c1613a2959d2b301195216405880929071d543d8548189261d843d8547f8be2186aa3ec30f257551ee18b92e2a8f3141434454778dae1a22957c11f255d51d610382aaa8e7123c9ed54718b5251be47188bea8db181c346872309d151ae391878aa8d34b1c4105467807a0bbc0475465800a0a4aa31c79f0b7d51860538161026d517e3b2840ea8bb0f2c07dc0fb01fe008aa2dd2b10135516642a883b0135515e0538136a8ab4af40505453803201e2a28c20305254ff616e93fca89f17fc326544d8a364b72a25d3db1355512627194478e4e183aa22c0310446030ca21c5fd28831504274543f90424b1c277543d861e4b7c978543ba80e01daa1cc03f012150de26681faa86b012497354338a121abaa18c7b1100550be0bf9340a85b1bfc2ac542b862e0a4aa14c4ab113e22ba498c8a11261509e02184e8a5f305fc97c54258c0a183438454238be2183aa10c00b043d507e3cf8806822f045c13b541580825052a0ec0a70275506e30a84f0a83313c4a06c69d27272424460534b806e09ec03b5341815a052a99bc4b928194c66024809aa613044c08d83caa5f302b407152f1861e0a5272ac1a72766001c04d4d4d8012028213bc27704fe0f2a5bac049105a4ac404e499d81ea4c2249ac0f91ca9248e3d993809243146c978491d8a324c623a3c51b0e8d246e043895e922f146c9a549118a3626723d3c51b0f4d241e0ae93369203020c97c47318af62dd2298c7310a611d0639687408f331cbc3cc47978e5e1e5a472c6251a990e361bd838c871f0dec1c7423388ea08ca45bc383268122ae0439392914322dc450485b916e216a1d6c917075922a645588a8910722ac4414875915621d242cc8ab10b121264558848907f22ac41f4811923a2042436c91d10d923764918920913f248c44f425391ca094a466c8e51269232e48388cc902b244440a48bd9222232a44cc9111179203648d880c90ef246c4804819923623721d6c8990759094e43b8252801b)))) (q (q (ReplayFast.packedGroup 6 0x5af4b5c812502463eb41e083c501ea05540d0897308ae11342308949065a0cdc36e92b500ea0de2b5cc083010a3e647c296b92d7f05847f956b992725af404180851f323db40438fcf003e004400b8507003a07bc2328457089a11840f0852b128a25a449f8959128e24ec3e7828f034e3fec7fa86e52d723f6ab5ec083010a3e640438fcf1f0a0f841d28fe70dda0fdc0af8411033625eab5dc463127d5ae6285850703da07840f78461128e24fc4a085c506964d4c4aa5465856a51924fbd6b90b2a165c4fb56b99302164c4c649a18b3e168c4d04969929e008a3f3c3e90fce25a2b5bd2e900a24e84a0d56b595ee5ace95192fb00fd596eb2d85a8ad6320fc47356af87ee59149e095a2ad5b116c26a409f813e5aaeab18354ad5312843b987d8ad4f00dc1c9827d04815a96019963ead470b149e956a182a60242b4fc20325a15a7694e85c2ad2f0434b4b40a9815203bc09b569b84060a5ab4cc18526155a5e27f8066ad2b50d41899690ad270c3ca679691aac60d4ab43c03d2d0d5a3ea769318ad1b0c3c1a9568b807a0be44095689807a0242b43c2f9011d4afe0b692be8883128422056858c2a0c44a0656838bd2149aa2bc15528ad5a061f083a0acff0644047487b84060d4c43d8888acfb080c15d869d12160a4ab35d66b013959ee009814eacf3101c152567787ee0a5ab3ac051283559ce2a18580ace31534585566f95ee4a8c512566d8f8a3422b35c83d12121a7ab34c4fd0c2a13c4b33c8c112121a6ab32c02b29b15036a0684f0acc700dca6f56618c32187c37e89ab11560efc2c593daacbf1a74485c883121559762f88618acb7239c41f809a9a931e5439e8d48acb3019442180bcacaf1cf457b5655a8d20192b29c1a1027159460198812ac9f20ec47185aaac9b054401082a4ac97012c27e881728d2506a220c773088159260d681f4ac8f215c4408296ac8b0fdc0b3813aac8702c40d5814aac830f7c1d0563f831e023ab1ec17326d558ee1cc8240ac730b845ae563784ea0814120561d84f60de2304c2fb0cb65872301c6090c061c22b1ac3e101ba049ab19c1a5177958c60199524ac5f1004154562d85ca51d2a54c05125624b1ca54809cac570914121820907361c22b14c2ff01295516adb80512a8a230ab13c4fb00961534a3884eeac4b056c09b562380660b9c409562182de0232b0fcaad156a18b455955c9a58e4ac402895b50136152cae4561d840e100415544f1809613c2b0dc4a50bbe077ab0cc2070549585e2f386df0a4958563918548ac1b1e0c347560bac1a582ab09c5170aad584601f84e8ac1b128cb06560f891a134ab06c4a12321582e8ce84a5246558260249404ac0f042459ec38b1679134e1f384d2ac0b03e42ac560387820ec409455f78096528a523ca51148a157c52354f7a9ee01daaefc03909d1516e0d39318994b05d4168808c994315a45854c9b8e461e1a64cc4990f5d2efe39683db01de0eb206dc0db0196008a5ddd42508630114274442d886210dc2128ce0884310b420d8bbb082e2efa20dc42d0836108464d4c5babbe317c3158c5a977b0124a2d8062885b2ef464c842d1941328e15f82cb265e48125bfd5f716fd327eb018ca5193e105c6515603ac0632842118c9aac0710742178c98a65f0b0c997560184e23192affc0f503813ef606e8fbc81e703dc0798022abfb14546c152cf80924b3c04e55fb9506191458e55f986520cac1e555f7859e2e0a72ad2a925623952afac6d32b1557ce1c5826d044557c6417808cabdf03f401155ed8c662bdaaf5c7370e6a1ae27dec72b074d349e16b82d523912e0e5c1923305a247425c1c2cb058e47725bfcfbd1fda0b147e24a9995362a642b28aa081f703ec0e04099809202625b6c74f0fbe1de446e892c96d72dfc5b58b8316da15945b94b838ada159c6984b6b96fe349c5b5857b1a592dfeaf595ed16fe15dc5c155ed8afa15e46aa55eb8ac615a42b58b86abd34ee447444af8682093c25755e7875e4c1aae8c05101413166ae88c58abcb09c41368f149f7b0b3c16482cd1f79578e28486d30d0d2fe63198bf8a7334e641a755e1913a247aaefc6450c5e34faaeec62d0c86191c64255db8a12140caecc7370e6a1abaaebc04900c55756284808f002a0aaaae9c04101c152f628583bd1aa3015c4c84d4f814e1cc26a5c0a702be1cc25bbc3552ac64aea398d4bd254e4eca2b0cb770e62352c2b385611aa1352e6a785711aa91cc62ba87310ada352aaadc04101ca038c1c0955aaba35744ae986470c723202ae9d5d1190e19046b855d18c86192431e8c7eab9f501c03e4c5998b2573c69c863f1a85573e31d86451a75316662e8c5f0c6e3162ae6cfdf0a9a3f6aae5c5190db21492ae4c19f0b81571e02884f09a9b0adc18783551112221c95692b11a9a54faae2c0ff01ea01e2ae1c257259157060199532ab7f1e542d555bd85e60252addc013012156e62618374ab6f1534adac05109dd56ce2c581af0b8156c601f84e2ab5f196c155411d823a0e5407055ad829e008415555ab809613baad4c10902aa029c05f88412562545aad3c7af0f520ec43769380ab4b162c0a647598046264412e83ca8eaf1d5c3ac850e8907120c3cb400f801e006c12455a386220a52ad0d31f18aa139aacfc809100e1c64969559d8cc2505aacdc7532785) (ReplayFast.packedGroup 6 0x1eec3e781c30392256c9b1894e80bb02640f48939026224dc4788011002e021c904831512e626a44a2894b07ea1d2415784af00ee24f478e83d700ba009c024808d105a4aa49638e550152094413891fe84a3021c71f8e4106720d741b5894112aa093c1d6889b110a2314128853109e51d264b98945003e0044043893f05a20b2c16b8427237e47fc90b8959232e19fc1b68244862b02640439209128e0c5449f8433083225649c68944862b04c44a38099010e482471f8e41062a0c34257893d01de0d044a291ff083a0ddc4ac86830e5f145490b44af8a1a020c04383df04620c0418483a306d21ca43928686862b0abc04c81e90262020c0088017010e250418a8f1d00ee08c41ad8300862b009c5ba808c813304c40f48939235224fc2308099046223c40998011002e01dc79b8027011a20b495892e3061e48b4178851524b103be49b83d7010a021c9b09335271a1d24633848f12b6251c4ac81c9127625043dd80ef095d04ce098850b010a021c1fb894526c24cd49c6874918ce123c4ad894712b2072449d89410e5e0c543dd81a7062e39f470d8e83122239d204cc1e9127246a449f846111e20214043809907ee2514633841107621bb41d14099810e020c0f48939235224fc2308309060223c409883890a1a004400b91d7040600bc0468833105a21cc44092b104360884a5382690bfa496c03b86d71e6e1a1c0248725271a20341d1894502660f7404c830d06ed46a60f48939055e0b0c15a82bb057e46a48eb91e72396119422b881d12b2251c8f587cb103e255a8d4c2bf056a0b0c0f48939026224dc6dc922d057e0b0c098893703d224e415a8db924b20abc37191978a1a1a2c4aa8689232e1c9411c83dd260e24f43228956a32f14349c383789b730e4c2328457089a0e6c4ac8947128a1d441e98475140a12a445788dd0eee1c349838956940b1ecc6dc4315926e0f4c0428087083a25149b0874918ce123c4ad81c9127625043dd80ef061e0c524d4c72b01be4d42478c08511d107a609880850022021c00e8153135223c4895914f02ee05ec8539145297607a41ca8937127e118c22a844b12b2266c4a3894527020f4c23a87510f6650a49e148f1810e059490a88f102c649541cc91e305760e540088131003a054ca5d808513ee26a449f846308aa266c0ff85ed270127de4d491a9222126a60ab8171229d266e4a38959127e255c386844b26b611d44a24973888e4cd24a4c9f7140a16644fa41cd8f660e7426193812716251c4ab93610faa4da44a2894f01a6073240ec50d10231b8419ec7830d1507a615d82bf223e0e648a241cd825e24ea098c33d01aa021404181311f320734888914f02e224e20e6c0850262073419e80dd003e004400b801d03d25b1c408914e8263073419e80dd0106007c0088017003a2074b6381311f5a07a47f98811929616544b44131ad8e20740e6833d020e141c043816302ca468408c81e91e86421492a92150a4e009c024839909ee478c03082030576208c49f8811089604c44a2481d839a021407a81c303720cf406a8495093220740ab8938903b14340418507010e3f3c7b68ff302b625e418783171fb63fe436e86b4839b0cf406a80831292465c0e6899a8667056c7f941cda32e0ccc4a481cd067a03541f0881d02ae12b44b991a30bce421484689a9131a1dcc83c839d07324e04828898b05761f2cb5d49a9867a03549c6897b07ee41e41cc8463135241428cbc3331292020c7d69197235305948d05197810e0ccc8be80831f5a25240e6833d01aa0f844b991a30bce46848d4936f131a1dcc3b69197073a0e649c0917113160aecac696bb92ee11544be536f810e45f40418fad067a03549b741cd867a035406e8083010e07347d6917d234205944c289f726df4e344bd83f7232e0e64231917113530aec4bb41cd810607344cdcf6d1fe606840ad8972839b142c2838157095a26144b99085039a17744fb91a312fa42343f185c49293021404188e91f310cce19e80d501ba0214041808706663e64895914f1272252c0bd8599228a25641cc911f05765aea199c33d01aa020cb628ff32d8e059c7f38333127607ec097844712890cce19e80832d8a3fccb6381671fce0e747b680871f9e0f842f685e903e63fec9c08ff5034e266c4e889a9271a118c3e0936f12920ccc4d656c7867a035449c56c5867a035404389392d8a058c0b29255242a0e6415d91e2ad8b24e449f893b02c60594097925508962512b61c51324715af62899214ad731e343a248e98a26453a19ec08511d2429c19e96b9229e05dc49c53218a02149a474d6b911d223c60ae816521d923a619e8938903b021c8be9061095b055c0d08972867b0cf425645e5903e1d12256c0850106066a19ec3e1010e5af419e84ad024a0f041e2832d0dba0cda256c461089a115c23284152d72007c0088017003a070c0f781e1128a24ec23f8959128e24fc4b487510f9e12b42f285e30b2616742d0894b26422532256c8e911e2227440e83f9056a12b2b60c6ff0f550cf6b5e8461089a115c23296c103de251400f8011002e021c00e8959128e24fc4a08969067a0a3c3e791ff0dca486ab60c08501060652b5ec08501065af40ca51a3a34640fc0d19086a347069c0d091a2ad7b141c0f7852aad730f840428083010e3e147e78f6d1f32)) (q (ReplayFast.packedGroup 6 0x1e62078d083034e49aa077c48f0d6903b6280949c81a7182c12440a981063fe404cc51324ed01762888ff2809f203c14a404d809a1054041808500ba3e647b6808702663f3a026c04d02a6026402e80831fce11840e4845701de272c4de8475009e2444257404f82620264026808300ba3f9c230896108ae26f40428f991eda070c0d081d31326270c0dd9363049a013a026c04d1271013e2f38ffa809b020c042805d1f32013405480d3009a020c042805d1f3225049c680990106021402e8f9902623f9c2318961138626f44dd83d303a2013c09784750956264c45888ad1fe6212c9dc81610b2a04444df80ed01e227044878533139a155c2ce889a81a7013404c805d0262020c0e682511fce034c2318fad12c2073c4de42518106021402e89411f31034e9c680990106021402e8f991fce118c4dd812f1326034c12685ed1ff509363d9881f271107360268083010a01747cc80a988b2253a026c083010a01747cc8941009a1ecc40f80a90132020c042805d1f323db47f381cd1f5a068412689f126c62742126c455127d0736041805d1fce02a404c80851f3207344b9845503d6258a0e6c04d0f66207c4f3404d809a02a404c8083010a01747cc8ffb049a1fe44a08fe704a2070c4cd404d8152020c042805d1f3204c40e68941049a09447f98161126e020c02e81cd1ff617ac7fa81c3128e020c02e8f6d010a3e640d38fe71ff602646e08dc507a6172c4ac893f1336112c3f2894512b611d423d88b11096013408880f12cb50946041808500ba3e641998fac849b020c02e80851f323fec4a08fe7013204c44b987fd08aa131c4e58961139226ec7d683db0e1a1d440ad87410ef2237448941cd8132020c042805d1f32021c7e787b3103e27b44b981cd08aa3f9c1fb89e113c61f1c4f241cd93964de44e440a98132020c042805d1f323fcc0b0816702b625247c28fe71f5a1cac1ca8399039a09347fd881f01520f5a126c08300ba02147cc8ff302ce3f9c0ad8fad12921cac0b08f85072a0e640e684c7115d073602e80831f7e02647b680871f9e04c40e6824d1ff6131c0fc819f04a23fe4182d4f52855094604180870da61b6c1828251100a26e2126c92301521d120e6c08300ba3db40438fcf061e0c5c7ed8ff909861b6c2f28ffa8133020c042805d1f3207347c296bf09e624e422b808300ba021c7e7881d1fee0adc7ed82bd1f7e093404c84f307260e6c50286e51ff5093627984651272020c02e81cd1f0a0214b5f8f988133017404184f3039a3e140428f99049a3fec40f8099049a207c02e80831ff6021c7e7881d1fee0adc7ed84f3039a3e140428f9913da115c261897902aa3eb2126c05d010607347c280851f325afc4bb84f3010601740438fcf103a3fdc15b8fdb098a1ecc20a80851f3207347c280a71eda37046e2813112f21134126896d13d627841e98475051e12a445888ad009a4ee43988ff5113628343cf966b1ff10936279808300ba20747fb897712f211340438fcf056e3f6c26287b3082a02147cc81cd1f0a029c7b68dc11b8a04c433889ef12e227941e98475051e12a44ec88b1115a4ee43988ff51136284c3cf849713fa0cdc12683ac92f32624338898c92ef13cc041805d010e3f3c40e8ff7056e3f6c26287b3082a02147cc81cd1f0a029c7b68131271a11947f9816112f625f44ae8475051e0f4c25488ad11664ee42a887311136263c3f0898503a6178a40ec4f3055e143440e868b0f0625da40ec4f300ba020c0438fcf103a3f6c1588fbf07260e6c9838083010e01747e78f6d103a3f6c18784f3039a3e140428f9913524dc423287831ff63fcc0b0897d131625e43e09353131d26a602e8083010e3f3c40e8fdb05623efc157850d2795261e3198986903b13cc157881d0dc625de40f805d01063fec27981cd1f0a0abc0428f990a1a1a2c04cd37108ca5afc04c44f3810601747b680871f9e02147cc81331fcd0736041805d010e3f3c4d48fdb12ee3fdc371808300ba021c7e789771fee26a47ed81cd055e143434589b31fce2074232845909e63fea4d9c50d055e020c02e80871f9e25dc7fb868b271a1c9434480851f320ae41fb8fbf13c208e412889b30c8a278a4bbc2c1057a25da4d4c2b1056625de7df83991fcd0736041808500ba3e640e6894f9fce25060b38ff2839b017404189411f5a0abc0438fcf07323efc15e82b11fee3f6c02e8083103a3fec1ca8085039a3e624a0c083010a01741998f9892231c349ad40a988aa116405448f18a2643b2462c51323c522be983880a913f0f1419b489b8ea61e62442c1a522a120ce28a92808fa3144c7a147498daa1492298c3df0e5208e41d344f392fa26243e9881f131512be18a89c8894f182c34443f58ea6168c3cc43e3804e57c21ebc7d1062b1c7c128404f8f661f3c3ea89cb13921c94a63404d809a013c1d6425187c64c1a0f4c3e30e3e0e8a0e4c46508c625da077c461089a26ea054d34d139102669b9898a80bb23c4098808700ba37a48308deb013241e415f83f7127e251425780ef12790266043805d20c207a449c8131126e1054230893f05860ad415d8db920a101760f4893902621434043809900ba1054230846508ae113449f8959128e25143a8847507f2227c45780a9059e0b1c1a39217237e24f411c868c815324dc1e984a9094e) (q (ReplayFast.packedGroup 6 0x1994153559b87ba0f2aacbc2c7056a47124edd5db13b5553601e954cab2b04340b080beab2354042e2558d872e0392ab7c5590b91554630a9246aa9b0be4b1f55138e721cd42e14cfb87ee33ea9c5c2570505213e0ac94c7109e4e2aa84c1912d0d53fe4289506a707068c9c18760911b283c44654fd95ca2cc4a7ac48d0f5d50ce3cf943328c553c628794e58ec61042a6dc9fd0e1153660ac94c787ee49baa5ec03b05ce59faa4fc2090bf551ce0cf81dca8bf0fdc09c543d830a5422a14c20705c20e4c12454218162008aa05c381070a091a9b0c61526c14fce13e827507954f7e0c3814ea7a715342d453cb81ea0f2a9dcc2cd27a526ee10389baa71b0454055810493770b844dd538b834623fa9c4c2bd28a14e1e1718812a6df00dc13e936ea6f3008412048ff82b24daa454c8a911fd256e084876110ae214c43984c112b522264448676a6e7081c20082e105494dbe1cb8240a6d30acc0ac83f72b464f0493745a9834616a2444c88906b123ee173840103125754b3d808e91ef23dc47d92a910de5084b124889842a22229b1c0ad030e574a8cfc58b233d4d86188869ca6b7122c2675353830a11829a6c4a506b14d0e2ee84a303b5241e483934302d205dc8895343920e4d0c85446e9847e1ba29a5c013293d4ce61c0838504914cbe13c839704854bc60ce919f033111c61cc818d098611c2960c5090d1542ce960817b02ee42ca960d19902ea42da938c65b05be1a228d4c279235149be0d18138a4d70e1c1c1814ea4cb081c909525d815a061c020839901d148de2c79498a4270aaca3982a695db0924576868ca3c3142434651bd8e7a16128d4c3930485467e0568150a32f141434651518e520e8a080c73902020f2a8a6c7832b1143ae1b9837507ca0a1a841c6150d861e546bb4ff181ea04927dec39904853d0601895f29d07056ca7e4e7d82b653fa1edd37507b50c1618b8304885b0accb57441b885a106a73ac051287924d639c893486f700a41bd4e4182b6594a71fc0272c41386e01495a8994710546514d27859e349a6f5c2cf265d316eaee8c5a823b00d408e4de9877652f26e2c3dd2b2d3706387959092430adc97845f98db22482151c5f90545266e174899a8957122c2554db9806e58da5bac5172c2d2bb6227959494271204acd4a0d82c25072502c65b2c5927f633194da93df0f847de49eb81f24e9a495c7391255279e282868a93c72cd457587cb166d2786261837893b3502c12149d18a2e17a497749cd894a0d524e4c48906690a8e3b182a30ccd206640c85aa83f3173cadf41ad82fe06b4230848703f1270e01a897b023205fc08b93372c911f5e3eb86ae839b00dc0e649c18a9a26fe27c873d1a5926f6043954c93770104b1d437f8dbe1a2a1bdc37f06f6042405e49b38a0223f208bc9b300f2045c03d49b380aa014c957827700fd26a616d83fd06420a924cdc65b07fa0aa23fcc2ff102503c607887f91fe1264e0038863104a02fa4c7c5d50a9a16a24bec6e30a5125ee01a91bc92f304649a543ef806e4b02195c3ef270103c6078832b0a023d022dac10b03ad03c692e897b12f245341958f410b6a4994a6684af24d603c42e68a5f03ca2bc22dad19f24ba25ec4bc914d06563d04a6696b315ee420c0d08a5f0376145c29385b5032e2bbc2af856d15da035c512497b89f249724bcd26512f214449374979a10601444bc832b1e82570491b818521d6594415782eb05fa484c8f0826d299e080c018883710da087c2fe8501260925e619594cd1e8125de175808e92e721bc43e49638192008a4a4c04929c52516455870892270c4c35d87932cd51d860aa876092030554a72432b928a0cac91b803f12024784a92921304064bf415789132aae49ba195d0830092258c28c827112920ce44a2803f122649bc02c84fd12e6205c4148821111e206c963832b09de4784142854b0bfe2a1c53d8a830ca6148c26d873b18ca49724b9c9452872054c0248003005243ac9878185233e53f48a64971a9522082195c32b06a60c34187933b24250cae15782b7011e484c3308a0926724f3c1958765028a4f6a4b1c94924e2258c841943512db20f4484951292c70c4c8414961850a2a1a4adc05f129f002410f494992261b2c9374945922649bc28a8ff092830c34aa8493f8dba4ad249bc82700c924c62c5956e92271fe47f892fd05d6484c04991e100560abca44803f246e09c4041891300965364b258823104249c443692c724ba146436a86552ace528c28785fd24d616242748923a8d61a1a489c4fb24b924463ab878a828f051ca2f490f84d6012401588af903a018a44dc1a50ba2596a425c03b011d207641092b1299d201628b852a8ff3144c93247978a9a13e469487798a66155238bc5010a511ade27e941a8d631b742f2c5012569142e101952c89e70694a7844af8a2e5a0a255c1e709a51146228829b091e22da241c4810ea60fe423dc9310f2d119635b85050d611186056814887eb17b429543db8f5e24a4246846e87af0c8cace43d3a21e069c8cd439b8ea21de21c8c71707210e560ae81611ffd0cce9ef93f2852b1cac06e88da84a3142c283874b03ce1712126c48107e907462868507010e259c19841cf8e4a0e8a0c9c0d50325073613d824483931c643a141338d2e1f0c3a984828263125c3d741118e9e) (ReplayFast.packedGroup 6 0x17de12f85f70c392f462a694712b692f3e3a193b70dde0ecc30d442182ca381a20dc42108362f645e7841917a12f66215841f17b15eae020839904915ea67f48f8302c23e5abd3c7b515d15e96b658b1a8bf7195c2fd57a3878a0ecc09357a18e7a3f9a2dbc5b70b5e143a0c5c18b29995e7e0b182cb01195e7602481a11d06000c97b55dd8bba5772bcdc53b01fa02da441c71d270121665438a79068a29ca09dc859110604eabccc38507060b6415256ed806a0e041c381192dd9003610183f70062029c0068a0ca8a34a94a2848af84d622babc9c3bb075e0a24bc957978f561712457c049115d5e56137826d1b1d5e4e1c28381007a0bf41205791831e58a2bc7c3171c755e36186830f06263a6abc5c18129995e0e1dd83af01a65e0c1788288af1318ac3228a84af0f0cdc1b7578585625caabbfc2af2b5e5dfabc1c3850702182c123405b8012016ab63c65b2d8d5e06968831110f321e41a9577faefe38a415d8e3aaeff0b1c15a8e26aefb2bcc3498afaaef7042450c577993be5caa74dc385070639144ef8e9a9b4b36840d08da49c93374415a8e449bc3392418883131bc15dde038806b00455dd61dc832caac7558c1a74e499bf60c3c72457738092533abb8cdad2edf011417d80d2aedb0ba4ad7c385070656baa2ac05128a95dae16282b11c795da69529388aecf0eec1dc838507060a94155866106695d7e32d975eaecb0e0c1c09763957e2b2c2118ae8aec3558c9dc575f870a0e0c17582aaaebb020c01f899085df0bbcb944221840600c4110574b85e6065a70dd5191c3613dcba5555f8072138a6d2c19f07060e1c6d08da5034a05442c58dcca4d70ee41de8383070e0524aaf926aab0f1954ac340d3870a0e04069575b870a0e0c16f95aeae5309ecb9457598eea28ca2b9c4170ae608cababc58b02a15d561d783bd02515d4e0c8930aaea30bfc047552f814e3a0a9efc0e307c203a25b0d52f00cd1016056840527bd1a565b0869517095d3e145965d09b20912ba6c0ad0331599e30a86b70d861e54b33567f807659fa40ac20310295d2e2a095b0ae934b1c420574789ee527235bc04b0d6d5c9e0d197270ec122a60b5838b05a61dc445457458a9a57dc3ca9743917e238c2d34815814e0fdc40a887d2d355d0615c9676ae7f00acb9d573d815a4f7ab9dc26f2c95561630a86bd09fa09bc2ff958509e15ce617981890129595627e804b04de5954a0d48a9ad9a22a433b54918e4a0ea26aac54d1aa9241634e8903120a4ab444c949105255cde4289456a98f206c32848f5a87200d403c80d72b6121d60ac83f72c8e531a326c64d10ea23d2b9ac5f30cce1bb430744ed89f213b2a62c4f92989597eb2f9450ae6718ec10d44ed8a9a263ca3784ecae6318e43239566ae5f514430a965e81f303e42ad572d82be0fdc10182b92c8e5072110c38b044159fe179967e91c30af4ab347598c2a1af434e45a98a9a068c2d4815911be238442888990eb204da09ac2c10269369e6d38da507955cae6d98db107955ca601b96e0ae4f214446f85aaae4b211c4385723ad0201fab90c15d228d5bc60b896f081eb03d4a58571f820e160274ece9b1d3a0f2a500c6f114014296852816302f642a2b8ece45057638d2b8dc16902e205bc8715719a67a11aab8bc1510296060c206571585b60a9a99fc6f5267d5c4e1f3812488d306341cc8468ae23316c6a18d3d0c663172b87d70f02c605ec8ad570fa2920594930570d8092534ab85d55f029d504e13d8037040e504cb314be78bb246f25f2c52306f12eae5d58be50c662f9ab84c30d06e95c1e13c8273079559e61909678ae0b5c140b7817b23595c168ce817124c15c0e92c82bf242d5c0639e8b1eadff11240a8540f913221f243bc877281d5bf61e283b302491d6600394a2817b1d6413083ca80b7086c003805b01795bee1d996faab07560c909545f8342517a65bc5750ae232dab7dc3b1066d5be6056817f029d04ee09d800b052d59de1019676adef0bd4347878529655bd60c684c303fd583617a960cade7082c15652718dc649c2b78c15722b55bbe05696ed82fe0382b75d1ad02ca445ab74d21f057647bab73c32113355b9608a943a9283250497155bf834e56faa7cc03500f653e403f56db891a1ad2192c3252db557561c395d4adc7061c9a056e187020e1412056df833e4c02b6ec32109660dba61ec66118795b6e19383caadb305a40b78ed8adaf4aec34a95c6adab179cae456d384de559ab68c5cb0a59566e1c0959aad9f20aca6a53c586464f1209ac3f7052e002c09a56cd8ee2128c22256cb8f264f743e087c5162d5b2696395aaad8f0e0c1c282acad8b5214acf92d30dda1ec2b5fc4cd0dca0dd2a0ac17f282946a617691a8932b130c4ca56bb8036005403c48db8e52236ab31c27b2cc55abe139831f06dd5a0e58c81f115d159ee3648676a5ef012497b566b8a0614a2a0ac0ad2829596e2f488049f7b0bb47de56538a824be2af9c4c32be559263998735101158fe3729624ac771c74629447185da11c2b1bc11900fd58b691b8150ac4b17b4296562190722264adb5617833e07eaaf9c2ed06f14d8e1cc9362abe317549e9404f87ee013aaf4c2712c95577625281deabb7082401155d58702039a4e6c6cd139956a6131861e8f331e64af485e0ab47001c428813cab3b))))) (q (q (q (ReplayFast.packedGroup 6 0x4836370960c93b7146c4ed51dd80a64e3207ec0fd2a1522460428890a33b00a4b2c5149805254e2873d40b2c5541fe3ae850e9e7b51f4970920c9cd7206c4144b83a4b22e0c79e84ff1cd539b641c827100d139ae5c18f3d23ba48cc83f919d2fee00fc73584e30a8239b492c92610bb609c40338821104e4b1c50788cb2bee1adc2c085851e7649b42a5920ea0ff5fdc735803f09c615047368b831e7a02449878153030212bc87391491e7600a405380bf10824ac4a2d907e9fdb13ecafb4e6b9cda5fdc01f8b831e7a4774919925909ee012c13892611cd64674048930f02a6060487391490052150c9da4e6b9cda39ac79d851724c247749198b831e7a09c427b97f724b2176c03388291042209c40d92c7141e232c35b926d1fda152c90785850a8258442fe86530c9e1aec367861101e2179ca19520f8e761cf407885e70db21e7c40485c3093651ca7f6cb831e7a4774919827109ee39b40338821258e56d483f4e6dafee2e0c79e9259021e0434907919c9cd713dc5c18f3d24b257dc461882b23ba4fc49194b83a3ba39b473580390a0226cc27187272a620abcb288fed1bd62e0c30282072ff249b428c8a090cc214d415587650e1154c6bc08fed20fe4774919925900a254c493683132d56145c79d854d2ffa467444d9260affb53340a997fd20fd5aae8ee923320fe5e047f6953124da0c4c02894cd02a6496493096ab1e76153444d919d2ffb5e2c0c591491a9e439ab55d7811fda140429486bb26424774919907f2a6249b418997b70bce467407884a52d564ba2a98d4cd00721404271854120fe26cc8ee92590a324ad499086d90b964ec427c80f11d0a1cf468495312c165feebdb8f3aaff341fc8ee923324b25fc627c96b6afaf068497b55318a9a56dca98857ea41f4c3c87351dda4b25fc48ce97f91e7a043c02584fb2f023fb401f92fd2afe549415791dd241e09bc01596550406019493688231042209c36e851910da4b1c465852b043e57dc2e585fd1e7658443a385412fad59560159654aff31ac493689b30a02597430a84f915e559be08784ff2cdd5fc6bf897f7af023fb2bfac54d298713e4a6157f1a4b24c3c01f94392a4a439c0a98181241e49848a480a720fe5fc479e86b12f6e49b479d97f3862e1cc2bf8c0a72afe47740188543021a5654024884709fe24de1378936afdf0424be157ed8e4e1522bf1d2b126055f76028879f0a3603ae35a86af061a184407556738b9a59cabc0c51324c152c603f9453296208c407055558bce3cea6f5cdeb241e0ad491955538002533a933c30325f9497e0d08b9aa46300ac1358062a41b22bc13582b109ee554cab351db80565554aeb519ba61e5334b2889b30e4e140401c807b00f208d40f797af0a924396381860ea0fb0bf43444feb8592087a79dd7dd1fd648c48cd82af21ca03c4bf1926701260bac36f91db241a09b4101907d0a5213dc92f85011e76012cb32802b2ad1497e87280f12fc6499c36f907d0a5248c4bee8feb0126476c1368339150e140414252578d8a5e02872d25f0f664394bf692670f1a1dbc58c85d924ad5fb6872923123365f747f5833924be024c8ed826d2f5e140414292570bb22a02bd7c52d0d024c128cdd7dd25fa3faa872d7dd1fd64bf4bee8feb0f66439498785eea1cb439491897dd1fd6497c8cd876f24ce024c8ed826d0d9e1ecc92b873d0a865ebc97d92ab14f95ebe59686810a464c128cdd2310d9e1eccbee8feb2f5e024c8ed826d23365fb492b873d25fa1a0c59692fb150d466e91897dd1fd6024c8ed826d0d9e1ecc19c919b09aa12945748a7915ca1a0cb288284af5f1ecc91883390f1a5ebcbf6c7b32fba3fac92f930f21ca495c2a1873d160e4aac59957afa3361294bd757eb8bb22c62bf4c6af0fae3232ae5c5ed2b955f9e25280f0a69b1b3c9a65231a462497cbf192672912144c7f557e58dca17babf1c51124bd132e1bb805500a6132abf0c02b0096043c962c065258a5b4abefc7030dde1522beec51324bd5f6674292ab284d5cdeb9b8836a4d31cf4518507da4ae141428c907d24d213e430a97d91e765f6e4d985012cba2bcabecd675118620fc415805125e650d495d953b23b648c418694172419543e33f950eafaf161439e80f0afab146450457d383ee07ec1f38126a8a7004ca295597859e565aa3ac2e128e92a7654f8aa30cd62a729c9d67527261d62be8c5cd2f9f069c5e846ab8d56125c3d54d278026006403d4b839a4e2e0abe6c4952bfd005600d801500f55f2e16382cf23dd5f26244849503f95f1e198848f05555f166bf8d1b1b0335fc6c04d1daf8a346c6bf8d1caf8b1ef43e187b71a4136063e68d809aff1f4c3e08d7e9a3b1ef43da8d1c9aff1f2c6bf4d178f6a1efc68b5691ad2202729c5c3632715558e1879563299d16d62ea85b4aa5705b4a9557c3834a4bdaa51c4fb009657dca34d469280910162c78404a8df528ca37898eaf830bdc04a57bf807223f427187270be717cc30757bd86260d52bddc8210b165722bdcc7090a8a14fabdbc501095d5ed632d86630c1d57d6360809ea83f17aca0f554f8b0e1624284851b0f3e1b4cafa86890d5e1e04aa757b385fe1e0cafa57b180661fe2bd7c78d09aa2ba2bd6c5e72b955a1e36a852aa9e30bfc97e547188221d94a784e07804e02325ecc1892d0d) (ReplayFast.packedGroup 6 0x11f60d184f927a651bc46f800729fd11d6abf83d487f300eca99967f170619cc09943d58a2247621e8c5472c210f36376931a872317d4108438d8e061bf42c8437d84de5f821aec02b2da50d6e3728e62863b2e0c9ec9116852718bc640424d862e306c60b8693183108ce18b945483a7074c1198c7f0c4a320a119c63f0c6635b20e9c6450c5618dc63e4133ad3200ec40995252cfe54ccabf8339261e02e404181d30f1a4c8c3d986e5049a0d74119878f0eaa04cc5968b310eae1fbc28b8b1515aa06ec53485a303d23cec20b8ac482670ce43c687b304661e3c157829306b604ca119c7210e320e3456b8b1f079e0df2099c6fd0eaa0c743c687b3263a096c119862315a62acc0998b2a84672b445588b23026708cc9dd8132863b271c3ab851905164c74561862315810a4e24d878d0dca0ce41bb8293071a1e3c37e83910fde07a42958a750a320c743178ac287232b1c3ab81cf07660ec4975438d8e321c9456342938f1a1ecc1e782930f1e1c8438c8ad7163e0df6119841711260e42149c3cf061a1e343d9874d06fa11d41198417116222b45c19397113a0e341fc93c304060a4c440883d0a224664981907a86fb1bf453b87570a320c743178ad286bb093424d967f007654cc3c686e50f665494b4c93232afe0ce405c808306fa0ddc1e883cd06ba191453b43cd81724c8c1e883cd0c8a29d21e8c78d0f662b541ae8ac5079b1c940e7878f07660ec4975875686bb0f541ae437d849a0f54b3f803b2a661e3437287b32a4a5a64991957f067202e44e3837d15aa0d74562437daafe59fc4e3824d07aa00eca99878d0f665494b4c9323067202e431b931d15a22b041aec7110ae50936b3f803b2a661e3437288132afe09341b38ae506ba2b9c31b931d15c10d76572878d0fde14ac28c931d05162b843118ae2849b59fc01d95330f1a1b94abf835d049a0f341ec83d1039e2b1c3f88abe86bb1e3453c8a870fe22a2431b931d15050936b3f803b2a661e34372824d15ca0ddc1ae864515cd0d76572878d0fba1fbc29593450a321bf418e862f15c50936b3f803b2a661e3437287b32a4a5a649918813261e1f8c1ae87f70fe220142958519037609345968a6b166a2adc58b86970b4642648b181a123690936126864515690936126824f8c8a2b52126c24f100a5a6498781bb06fa11f43228b1514d22cc4126892f26b22efc6e08a2f261a2c0a0e9cbcf16663cd40e98b2f1e7a2a2c31b862b16422ca483bc5f104b53cf679a81d3165e2f3c3228b3283a72f3c599969900765494b3f80830a3e074ca388ad89e6b2f3c5998af91e6a190c5974bcfaafe00eca998bcf1516315498f9610979f3cf4590863b0c522cbc59486e50dba2f3a79ec71b28465f6459486e50c5e2cba4dcc6e5276d074e01d881306d62ba437280912d325494b3f930f1e6a148c58c87d501e226e420b81d3159203545194f358076204c1b48a8b0c922be2731c5e71009212e0c8884a9cc3319c20680ad0b1e224268fc3bf07620a02608c30f299e0ac4a284b6180563cf24ffc6c52d092406aa59502901b203479a890109fe4902406c80d21be347c9278e61275a398c6088fe524a5240668f924f101a437c73093ad1cc649244808f351fca27fa480c90123aa492440690df27565a648a1943902a649049879195021e176c137907703422d82480d24912024eaa995c1850b1655c4a1e81b717b2025caac52d98a8a151ca5952a7aa9655e2903c2150ced461eaa5867d0a1d3f9602185170a0226cc27187272a961514a814d7f8d6a1abc131861c9af3010ca9184e49a3f203486f939b1fca4c3c8ca924109f2347a6abc501256d347e2ea939b1fca203486f96992ea6450c2d480f0926f009ca1f480da4924e7c49b880d2f16450c92497b7249e41dc0d39241196717342a68cb2926f24dc9244ce3a95a4a9ca2d4937a73e3cd4025924109f624da659d49328c124de0868029101a00fca1c934f2492063c8a1854301e2029caca8841108e4aa4413964500ca481c1378cb2901b4924406939e9203024c4ff480da872054c8ca80b92482042c6718f35024613ec02592490a8620348a18189126e024c480493781e24924929878d2eb12406078802923aa0e2c0628847126d2036920919519c63cd49248543009600a4085943925fa02e409680a71202065c420968b05ce20348ea8203240d338e97e85011366338c3408c1124a5338e29692d90a51338615e942a9977145c2924cb5814e057c05f4cb39ca2475260ac10b1201304e32d9264982314449244a078a6e14d40a7484b85fe212a4ffc51124a527e63a8877713ab57849e149c787be073a4dcd18707ee446a4dac497290526c64d88b830ede49524d8c7710ee649d24d6cd571af2167c6af49a38872109c67047678a0614143b349a19342281c4fc85a5134526864d089ff0b4226b21a4d33126550cfe4dc834913620cfc4da434986920cec4ea49b9938e26bc1a189b8885710ac6598c130b4a32ea215c42b1822167c60a442b8b42168c65a4419883210cc2158ce29a37347468d8d7f1a3d51ce1d983c5025150ce2888b82a76b531c460538d84e209b47864deb82e205a48714ca3994637aa68ec7931a39345e3e08d16a5c30114bc1526d8a325a1a930c2db2db9496616c96aea4670ac4b4f520f815a54da069c04501a5)) (q (ReplayFast.packedGroup 6 0x1cd4494929d2a021fac388959b05360a7c49686ac8aaf22b40f681e70aad24d649a8ae117d216945f94ae18b4616845f5493597362e642cf8ba28b2707cc0f388ad023207b45708f3b0b263ce479b85cd0aae59c22c9c1f303ce22b45708f3b020e009c2c9925509f6012ca018fec8b2707cc0f388ad15c23cec49a85cd0b252b8628b89312b324a743b285c48b2724d414a81f3115a0e7c0f683e1090e1e4499a8e652b361ab413088b712c6164c2cb8a44926b0a540f988ad073e07b41f084870f224cd449a8e652b362c54356493587c20a540f988ad073e07b42438791126a2b8458ac26114922bfc2cc8963116f22dc3ad93270f1d24d60f381f3090e566c49a95132ce23cea570c0c901b225a2569c96314922b462c98a44958f1dd44b1ca53160e165458c492d803209940a585030b161acca4048ad87c20e9437686eb0de20a541c08bba90832f0c5e485931781155e2ab86ff0a724d04acc47df87c20e94090872903991e4610282070f211c4624383dd07021cd4a8094812b36082cafc8661054d1ba637491508d5b03644b1448384b21c42240c75109021f7c241892d056e54d20c5c0290a86565205fc6ad2312062c7948ac71e7622b4a1c930f245e054c0c090d3226e00a4053922d021a150c05f884125524ecc83548ad915a48ba563c6ad23122b1c917930f11592b1e869906b0a2e1ab48c485e90a4e48b427b852b245e150c0c58f290096043401486ad2312144c7ec803f28724d3c0a99137014e02fc4208847104a4b1c41388c92b8e1adc0328633246a161436c85d901e122c639e8d468fe318542a684f90c3e03e4694418b8a02062c7ec906b0fe221a20c5d22d20d61ab48c4922f2f1644dc0c590d32ff6224e0d38cb2910b01fca2993f929611ab691788850a02221435684f720d6070c794922d0bb6043cbce91370a263f64b4c90d30246150c5148a270bce4aac93480f0910b224c79d851720d650cc5ba87f10a4e2214794489391263ca483594330fe31fc445846ad9e76224c2808f288d5314242e486a90d5a125c2f387aa9583142437f875d2add271e32f850e9327179c373498faaee2d722dac1a529e6264c2da48b1a56e48d2456c5131fb1224e2e8922d2c4e0694835488581e217a48c4922d0e7a59ba3f8c8850fe23f62442c513245d1fc607691c90a0226cc3489651055e0bac34091fd0a5250ac28b887d0fe23cea43ad5b52fba152c284946290d314545c147f191321fc223ec5d508f91fc691694c5246903ae02880ea8e331d0c74287190d0d1d360d295408e230954011466f8bea008a331c1df10c623542cd45a98eba1ea22b9c54d0ba615fa265c25706690fe60228207282e0b64ace8663284a2eec384872b04910c768d19111110a40ba14bc65b0551088e015805e843b088c002821c83b31d94909413b827647341388f10827709b41378f2c8267132c1fc813303b21dd43b8930f007654ccb3f95252d32204c157809102a60c74abf85a90ae6398c33783f7052e47b40d1813b11ce263c8f1466fad324c3cabf803b2a4a204c15795332cfe02440a9813307f20c740ec87710eea132c2d485731cc606ec90e81a30cde29a214bc3f70fe2080c847829703420144440952d107a4a1ca8b893f0a023d322b9c74d0a2e14a428085728b531b9436e9223212a47cc94782338406068411945738a5214ac27b85cb0e2221a42b9921d0b524852434d1ed0b52478a2b9c3f709ee1fc41018f4d27c60a5c015804b0ae51d3691192890fe247ca388c4f71cc6488c7a991f324f20fdc101802b0096043c14b857390fa1304137806489970fe409981d90eea1dc4987803b2a6659fca92969910260abc0488153063a55fc896915f22421b9473191592062080c0d284cb0a3208cc8ae44cb8a52453ca8a85011ddd0766987803b2a6659fca92969910260abc048815302660fe418e957f03b2132c8ad877322ce1b94294852b1cc613dc2e5916122a640cc3888bd0899700eca9995252d3202440a9813307f24c3cb3f8813055e0c74abf81d90ae6132c157874d034242443b9909706b642723a6c86904060fdc3a64869aafe47bc8fa877306b647ea2b9c3f9007654cca9296990122054c099930f2cfe204c157831d2afe076426583f70346536442b88511102237c2b947f1a9b2215c44096768ae7263cb4d91e6899744c490f877324561b9473185290a56489427b85cb0b52485a0ecc2af0a2e15cc898921f238a489483387730ba2068c91581d92ba220ec47187f083b31b9443a80030016068c7238e45061a1fc446f88e710a221b4434883f24de545c20e84231e46076410d810704d2132c03b4875aa0e214446f87f1a7a6485a2b9c5170a3215cc0058203224647e482b97f323e915ce28b85730e2221d40d090968e2345840d290328ae714642b99165046640ca2b9c5170a320fdc43a91f52522425c09c93c128550c76abf857322ee445c8c1831d235a1dcc8dc86e51cc646cc10187110e9b591c09c4711834e41122b9d57f0eea4f548bf917322261b94731820307ee46ac14b887f10aa04e40d3904087f300ecb3f9533261e2e0c1fc8511233111d698695b087f30fe401d967f2a662e0c23a85730a2249522b9d5331706204c15795250ae6482c27c837d1e721ac483d92630ce70c5c9c9437d89f20df22b9d5332865) (q (ReplayFast.packedGroup 6 0x26c4645863317fa32fc2128cfe915b170c49a8f3a8ebb2e0c4d897a12412451492a82c302ca2f22215c4ab08c213dca33836b2c324c9400b878d0dba147c302842b0e7a26c4456875d10d122b67e78f6d1ff219cc7fb475d8eba0b5cb81475d979205ec456442b8f1a03c421592ff250110ae215850f09a6155c3198c630a7215622abc5570ade32bc21e8d528aaf357c2148cf889a72eac2b78bed0c662eba215c6670dfe1d74560960512ca18cc2158bab0ade2fb2215d3e7085610f44d643898e5222541f083a506d6051c39b83890972566c149804d0e7a03c49b6894313962794212898c871317c426983bf0c3906e61cf8bc1045e1ca449688e507c20e245e08729112a2fa449687eb099a12ec60b839f28ce0f841d280c9064a23940a3812900da0a6c99283330372566c39c9513126a155a5d4cba90c6219245d94c17873e2f045f5c23f052a138a5d4cba90c662f825f4c39f17820f8411f892d052a2fa4271806d16292fa60f983e1073e04a429183ee97830a545e08be381b213a25e7c735091a566a5e0c3e1024e0f841d286eb125a0dac1cf81cd040a566c25c8124925b0c941cf88e506e624b411e95fb01150c9604588e506ca2ee41928645177f18cc5924325af122a1a045c8e501160d945dc832503a52ee6244873704c6566a192c08b06ca23941f08381064a2a245968ad18c5e2c9a192c737064a4a82563d71118b635d431a8c868117051c56b8ac715a2022c5504ba7853606e25d2c48b09721184199408b81160a3c55b4ba197c62edc31a8bfa81172b1c0458a50962b07cc094408b828e0e7c5638ad12c32519c212808b1f992b46472892d073e08ac11e82f106d625445fb8c5903a635c456882930d5a2b86036805695a324b40a38cfd07c24dc46b9842917061b2407884cd02492b1e49688950e522c7a472c39f052a08e4218463991ca18e469f86371a7927664ec8ac71ef2059c7c34ac782be4dea4ecc175214925964b289cf974e2ee42138ba492cb170c9f3842b087a109462746418c82563a05bc3a50de202da496c5fd073e0a542184641925a189c320863d190924b649686310c6a3202496cc7d0c9235ba45bc8b7125a35b43218d6e925b18c43168d70916f34ec69b862b1a7118e631c863d1ae922b68a7896524291e460b888408b272fec3148bb685375c2c0a4429384be0a6a0e9c1d3253235c41498d6e873f5a041f0839e828f0f840a39681073f454414a9426853709943564147890e0f841c0829b099e22b42c98147081a1bd41cf87908fbf16642cb8afe8f234cd41f08487028e103437683a50f221ab21c4c36b0db659744ec414787c2121c14d84cf0f220b640a3933f063e56720a3c4870536134c45b81470ffe0f8414a8791099e22b416c87df086208e499a812928ce0e24496806d0d5924b6399873718b62ed45fc8bfe916f0f84243829b099e1e4416c87df115a164c99a83810d5a0e7ea0388f2828f0a54a43848705360f8426788ad0b26051c39a87330f220b643ef839f09a61e3c4008365282e06fc28289ce915b0f8444a80d50dda1ca409096630819164e45683e1090e1e4499a88b7081a319c3768593074922de45683e1090e0a6c2678791266a0b6418f87df2b3a164cacc48ad87c2121c14d84cf09a61e4499a81072b364cfc3759599081a0e9444a934105b2140c284858b16ba1ab4a338365008e0e2429585cb0fee4b042ab88ad1b56372c6df8da31ba606943ba8ba0915b22b470e84f31be122b645684f31c421c4470c48ad9bf2379c388c2d70eea2f222abcdcf0a263a2a1c4c3891b56372c0b98dbe87130e24734816f1c390e260b8817b1c310a6e1f084870f2207cc0f381ed115a0e245e785570e220a6c49a88b72b364cfc6e78097081922de79d829503e6079c0f68487266a164cacc8c670eb6025c7fe88b715a2258a45bcbf10d5a1dd4130932720090a6e1c4829503e6079c456839f01b207b41f084870f22155c388892d2b364cfcacc840d26824d3c28185091b96373c6df8dc70b9a0a6c45b9327158e374a14dcdbf090e103414d842b087a2b849e68dbb066a0b34aec86d31ba52b8626683231bb61e2c6eb87951ad524b62ab8389052a07cc0f388ad023207b41f084870f224cd42c9959918ce1d6c5e0809705ca24b47b78ff31ffa3e6c0d3854d14c524b65708167125a3cea570cf9f158e3e5a496c1671fce3dac75884fb2fa1164e1e3839f07024d0428187650b1a2efc3568e610e1208f413289fc87130a540f981e7115a07b41f084870f224cd4044859315c22c545e7838927ce4d045df892d0d592f3e4988be9285a56621c4c8ad0232164c57083f30936041c1c48bcf0a2610fc7a69273114a13ec0258027292d2fa6498969c979f0f8414a81f303ce07b4456859315c22c542438791266a0abc5df93412b32319c5e0d59d04c21ab25dfc5030a121ab4730826116b92c56243959b0e721ccca898e8b1cee05ec5234ae18b2607cc0f388ad03da0f8424387910b3a155c388893502f6058c570959b267e382c20693410a062c5421582e5173714547474b1582f60b2c16b8e5725de3a3a570c935073e121c99a86ad04c222dc496842b087a2c6453685a3166d24b61cf8381047a0f1c2438265125a1d949a08c6705ca1454b87492d890e5664206934113fa5262388c487266a) (ReplayFast.packedGroup 6 0xf8405a83bf099e07cc05b817d0a625a0411b829509d105f614a825504b203640648315004601340a3c96912ae15bc4a540b787c2022c05a8147052a02dc0be8725039e4dc41df84cf03ce07b426887e303e6064c0e885c30ab21bfca43878e83a311842ca41938b3a03e4210417d816e0f8404580b5077e133c0f681e703e613440a3829502fa1c7c0f487e70ff60e942308193049e07442cf832483a308141df826103a21ab2192c3250852451c0978a5914aa0d0c534432594ee2b541a18aa8849f0f8404580b5077e133c10281f3052a0f1c0a380bf096210a435689d904ca11942cf8adb15aa2aa434b924683270f8404580b5077e133c0a381e703da07cc14a80b715b2064c4b1824e83270f8404580b5077e05f438f83a503d2081426887fb03262a2a127c325025e29b20c9c0c901b202d41e38959165e008c1a189d9157105f60a3819302fa2b640a38ad7016e051c1278a7684a31d3c2d184850f31093e1f0808b016a0efc26781f3028e2b3c0a3808b07c202d41df84d1099e070c0f3859914b61ecc2b78ba5123215442f085a307c2022c05a83bf09a2051c56d87eb049d05f60c983e1011602d41df84cf03e602dc26887b303ce0e8c2cc871308521d441288925123e249c9ac889d10b605f41d2872907b20fec1d58c0d0c7e307a1fdc08b07c202d41df84cf03ce29aa1ecc47f07f50eae5d28dc107564f0c0978a5482fb070c05c817d025e29545328ba514d50e8e1f0808b016a0efc26781f316320f8404580b5077e133c0f38a6d016e2a2c0a3808b07c202d41df84cf03ce07b40f98295074611844b243a387c20e943948b210c7e2cca192d13b08c20524add84bc83270a5458383e1011602d41df84cf03e60a5457f80b707c2022c05a83bf09a21ecc26781ed03ce051c14a85970326307467a847f025e10a43a893c3228e22842308927074a1c2c1284193816e165c1f0808b016a0efc26887b3099e079c1e38147052a0e04386819307b218fc31983250852094405f892504da09c49ac91d91e721d04a03803702320e942ab86f10e521f7c5bc4325852a0f844ee8cf119e61ca414983a484a310a41cd41939816313423f812f08521d444ea839a816f0c5405b83e1011602d41df84cf03da24b205bc3e1011602d41df84d10f66133c0f681e703e6070c0a382950e5245441179543074a0c544a180b70fd61fd449a86ad04ca2b0428f82510326273a128c8ad1e76089e2ac85870b89064e5d58a6f1396134c5d288eb0bc502de18a8293064902d618a80b50746064c05b825101161ba41f08283262a01c403580750472089c4ba89870c7a262c011498792a2008a4bac97f00451ba605a83a303260944374892c8b2725d42c98bf692eb25d45d88625176525d6319863f17e91ba605a83a3032602dc1288ba9268e25d457083e10dd125d64c5898712e92ea61f08beb22a124d62ce80f912692e9e19d8a3894df2f7c6008427178d064e0f6819287470e8c5374ba587b237025d0c63714952cde2b78a5096231f243dc8c0293972f744e58bf095832ea45d0492d9496294431f8a38916f2e0c7f082b31fa918865908b330c7a2be205ac0b507470f8406a8620816b051c1d1848b029a05242308295016a163c1e1838117765a02128c3a30916051c1f0815304a207cc4968461024918e631c88b6925b09440f98ac084a3054c1d1848b028e0944496846115832b041994ac7859e0adc7e64ac182a629be14a83e12c22550c04a49e584121c22496c25107c204923efc1532d02569405b8711011e08ac011425182a60e8c24583c3028e0a541c082512d0224b40a996812d121c422cfc1530fbe258a25ec0bf21ae05d47ee4425a29e1cf48af4251828e2f3c1d1848b097a207c08c8295084a09442cf496582a62b645838963166604bc2b7914e91cb1f2493c459f81920a541f0805711c910960a98461084a165698585a0884b108494b86f10dfe1e2c2128acf15fe299458c812f0b3210a48a34425884a168c59a8adb166e2c2409784290ade4512212ca6114d629bc2b785950f7e49e2210c425084229bc2cf8a628b434f9c79d44218b42168c58843a3979e022c0a3829507c2133cacd81f303ce07b437583a3074a036423089e507c2022c267959b0dd60e940a381e703da11840f98bcf052a259408c931108412596a8987330e7224d44568e771c1a390c1fb896493cb4e1c21095130e661ce449a8a471ced276624482612b3502de1f080c9016d250e4c589430099272e2138bc2935b1efc602498d97de2fc43da8bf2930b021ca5c496597b62f7c2b78bdc928726042b78984925b54140a648e58dd2509a3aec205048910863ae8895084239a244ac17b02c6382a3aec3c70786372c6d381671b7d1c464ec8711214a05dcb90471193b25ea22abc08501062764871914702ba3fa2255c7fb103d06e60f381b8885709dca7c442596362c2c2d28a64873f0b64b0c408b862a022a1c4cac72e22316c318864919050c961928389176618ac5da43898c8a2fe2192cbb717fe18bc5fd41b989162e9a045c39f052a521c14a892d17821ca444a8be9182e06e4045838909560e7ca3383e1074a051c192836b2c3223942158bcf0f1a109439e84d301e22e942ab959b0c661ce4631442588c21e3421280f1250249e47fd915702ce1c42212c4610eba)))) (q (q (ReplayFast.packedGroup 6 0x1ce0ae913b2b4a05346468072825f0f8499e823f0a620e0472794070a0201ea090c739280e008c49595a52f3501b60458071062a02dc1d584c702321154b5283e1267a08bc11f804d0a6212d40f38457088e116411b83d9024201b47f982b5059e4854502927480db01b45248b37148904861c0807b1a4e0154a038149179e0482036c06d085229845828aff159a04bc0118565084a108457e442988522c5c4b48acf14ca157c0978b0b08421092214c55d0ade2c34011979b084314ecad29296809b14c400e8017009a01ec26d814687f72efc59643ab87c2022c1d5839902490eae03883e1267a27bc06c850109c50e9633c85f285535ed415443a3a68e0e221cec36d09ae0e6e1df8282872b162cb9e434995f22ca42758b0e816f0f840f9812507c202dc2808b14816f03640f980b709c50cfe19f8fc11fba0ac47e8433f867e0b1c15a91c0867f473415d9200867740dc18b91788373241c0dc8f9b1f0e05547d7417d8ebe4bb2038c0712c6a022c22a807113de037439583e1070205f40928275896a4abc12ac6f90a9105f601b817c849f144c7ef420d8a263ea20e3c15b24bd06e60dc93491ef506e60b6815b1ef1064eb7896ea80e301c42704075a1f20e548ad40738842490a038c3150116115422b845907c2064c03889b3162a08da038c1c7032601c4045845508ae11641f08255041a09d403a807300da06e4047824f20063f747f98fff098619d40928faf0732177c7e0821718f1093e038808b07c2093c26184b3024a03241cc833b05aa3a3cb7489852b350cee71891ef2b360b0c4c291c0849f093c922427580e2022c22a845707c2049c09480d90732130c04791cd248a0b547ee41b9838e095410680710116115422b807500e6023c0dc92451fba093e16182d52402265c8e641b98116115c22a819304aa0834039808f0372400cb808ff283730f84045845700e2095403a806d098612cc09280c90732111c0dc829b12a2116435685f70b2627dc1278b130ade2c0212ac3e113662c52106c08b08ae11641ec41cd84aa082c13082a4838f064c038808b08aa115c22c83e1038e07cc0e6812701b20e64047820c839b022c0e384b503ce07cc0c9845508ae111c22c807500e607349a5875d029209465e781212b3507360458455038e5a9408c84b503ce07cc0e1819300e2115c223845907c20e9c37681cc841b083411bcaa315420f6454d823711c9073610681cd0f5a56941ec8a931476295c11b812f229d08361ec81ca839b0f640e641e98f921ee466141cd95462a845528a57153608dc3da8250838f0ce40c980710116115422b844708b210541f081250252135c06c80c9073201d4239848b091a12240478149038e093c0e583d9039a148c0f48ba7147907a62cc8b030c6e2c020e6ca8b06762ae20e5d7cb067d071e0e383d90a462a7c550864514e1071e0e385230419071e0e58a9b1476071c52b41cb846e46820c9c0710116115422b844708b20f8426384c5096e049409480d901920e6403a806d04ea07a439a8bcf0fd609540c981cb011e07341ec833f9ffe0b247e041cb87b22a7411b92748327115422b808f073a0e6422384590702072c1a4819307360e8c1d28791067d0e961a4823724710e8e8c68fa9221a059442041e988aa115c1cc84c5098e111c22c841507b207a21cdd73d080a526219fcfdb1f52176c1a48841195a166465c42558416095415541e9811e07a47ff8fc11fba3fcc164823683d307a48c691a122e60b1c11bca9b154215bc54b41e98f660a4c0f48157046e0cfc16a82c724890cfe5518a9315421c341cd42938a2a47ba13ac08b07c2131c09284b7098a1ffc0e9808b08aa116439b8bb92b360a4c19f81ca84ab1434011424f96662a2458f824f0cea085c891420d951e2a7c5518aa1154a1a5c38687b716d90736acb834883270e04acd9407041a008a0bec2750eb90486a89817c80e326cc03840b787c20374092407180e22f3c045845908aa478422b8447024207cc0f384b5098e053405b959b02fb1ccc39c84211c1a3a6412a824e82430f8409080dd17c501c6045845507c201c4261817d073208140e6812082fb0f840458071098605f406c8124816b1094550407180e2022c22c84550d1e115c223841507c212ac0c983a3074a03241cc81b90d1e0efc05a866907b204ec51c8a8b14fa2a245408a7714aa1c3c3e4847f025e27e21d2d6290d1e0efc05a91e10242079c263814d074a0eac1ecc59f15a50eae777915f227609c45458a890f922a021d2c24f04aa0c9451c863f14950e8eb1a819380e2022c22a819313de081401b82448327022c22c8455032619543464325864a05940b08f8e864b400c0ae90fc84ab0954192812f14921f24529432595b21f24567425594ca1f24536424f94a22b5c0978a6a846f249448f9359113a08dc5098b3516362a345d28b08846f2b5c53b8acd174a2b3a0f4ca391496085c51d41938116116422a868f07c20efc22b8071016a12ac0c98be30249064e1df91970d1e079c263868d0a1a142432b86592b26171430c81930b26167c939908f24865fc494341d18bb21734804417d93de13a205bd19723c21712038c3e1016e01c406c8126816f0f8405b89ef01ba09d409340b7816e01d427340b78116116422a868f06da521c14240b583e61ffc26b408b8116) (q (ReplayFast.packedGroup 6 0xebc37993811872334c3198cd088530c5cb974275a94e4a94a3d41c1896e036437186e50382011421482750bfa116422ac3af0de64e041dc870100de1eac37d814d01b20eec1c283bd070636846ec84552dc20d8c1b682a52e560c5c6478c970f82325222ac14d1bb20ee4380806f0f56036435d86f307760ebc1de835f06d20bb416c87892e5636f418b877108aa337c3198c4088b31454214c1c1008a03641d786f30dca4e043718e9f07760ef402b8e79133e26420e0c3bb01b20ebc14386e30de61c1430786e527020ee4380806f0f561bec0a681c10c82010c1d78707077a148c26e8559024e158473c8e2d2b0a36520e0c6f30e0a183c1dd83b9077a139427485230a3e4e9c02b8de90b7e264404289510382268474b85ff1c6509d6022827506d24ce20a6c0d900de0eec1dc83af077a1b8c74e842907b20bbc0a6442980de036437283af0de64e041dc83bd07761b8c74e86fb0e0a10a429184850c821164307448580de036437186e50852148c38083bb075e0e0c1c0836d06d20a1c9ff8c9b08d6327c737442980de366c06c83af07720ef41dd86e31d3a10a422c8286885301bc06c83b9077a0eec1d786e31d3a10a41378e3708b355fc0a6442980de03643728ea1075e1bcc9c083b90e021eac371842906d6309461887bf185910a675083b90e021eac379878718a2322c3dd87cb0f9e35a2210c0272bd10366210842901b2396a22ac69d19b6335c48187b5240d10a6210806f07760ee419a87010de60ebc36f96c70df61eac406938108e61342210c3bb077201bc19a87010de60ebc1de84ab08b2121425e842108523a7436f87ab270213447504429884201bc22a84ab08b2121425e83bb07720cd437983af0c2a30ec64984290dbe1a049c08cd10c7e335a214d7f11cf1108635d806f08aa12ac22c8485097a0eec1dc83350852134c04180331566108431a85011559134e28a939309f2370a214c14d0066533428084e300fe035c21444bd87760ee419a8de106260c3cb638e9b01920532242c4ab08b211541dd83b900de0cd425e8de12d8e37d40648484897b01bc6fd86151876324c1368ddd088e1a046fa85111bdd1166255845507760ee403783350e021bcc1d784bd09a637d46c386df2d8e09c43d593811bfe11cc6218459187e148c3df8c3689a712f422a83bb077201bc19a86bb075e0ef426982710092022c74e96c708e629ca269c4bd09560eec1dc806f066a1c0437983af1b36366418986df0f564e046cf84d188b2148c5578ab70f7e2aea25ec06f0d7612dc24295fd04e20124045814c896f0eec1de84b580ae5d72255c06f0df5121628a8da088ff185472f44739bc2397cbc78de288b311642398c91199a1a043128cc888e7189c3188c950d02334a22ccccb1926335c340863d19a1115603786fb075e0eec14183b9066a115411a976708b2397c6f18e3b0c2a0c5c6494459846a01bc6f08a8e88ab0ebc1dd89b30511111e01b940a88530eacad8423f871631220a6c5151ba9022e189969080df1b5411f806f0e0a1bcc1dd83af070a0e0c045814d0dba1b6472d8289270209c4214860f088e277c3538236888f38d437987050c1e39140158e5b04e20eec1dc832d1bea5e344578c390c7a30fa214ce9f1cb60eec1dc83af070a0e0401e8a110482391417c832d1bea0c3c2688b83094230d2045c6dd047e01bc36c83af07760a2438286f3011610a4b45860f1c525e542ff8a828853203438086f307720ebc1c1838109a21e247258771016e5d92045c3af0de64e041dd82890e020ee41c084292d1613443c4808b04e22a2453a8a79151610bc3e580f088531c1437983bb0242183c30e82368117367c0458d92847f08fc0374421ad22011c4c843ab8de609463838548847f1b54064d6510e0a1bcc38389b30a0256c4307823500fe11d42a4406f8dba1b5411f82510db21b5436e86bb075601bc06482690a2a0eec1dc83af070a0ef41c18dd91b4236a46d284a51a9a0d64b95888713be4ac4abb40c98d761b7436a86d904a201bc1d583bb07720ebc1c283bd07060e0421080370482091c2fe85151bb236846d48da5094a3534b9589df05c20c340648dbc88431b5412883d98de61c14112c60f136501be1d5806f04d20f6428a826d1b5901be1d585151bb20ebc37993810e020eec1c387871b921dbc4ac8a8b15460a0c11a822500de18821d5c3af0de64e041d58e9e87b300dc37987070a02138c03f81190a910eae2808e790e7a13e457b42518daa1aec12883ab029a37d4138978d00925a421d5c3bb07720ebc1c283bd070614546c18da1009209c4b48830d061e5de213ac0452815094636e86d5047f396c28a8db6846f2a2454286251505053636a8d98825f063ca1c412184e209b46c540d98a22394a064c771094223e433b40b79592105c56c408b89425d92039c30f2ed251f2038c6071201013602683e1025201c4045845508ae0f84039954d011e036499e40738116131c25a81e70986013405b831508aa115c223845907c258d409380d901920e64230823707b20cfc0e68250809b01c41f083ab02324cf411f85310e52022c1c0804d04ea136c036c05500f501361c083e10116111c22b83ab03ce12d408c8071267a08bc11f8315016e130c26384552d4a0134090845900da203409783d91fba435c039873d14a1) (ReplayFast.packedGroup 6 0xc3499d91188aa34ae404e453b90f248ca298c0492bae4ae4973451f8a1e1d5c2c844e78d825a5226bc0f3024911fe23f84d3a22e144488944bda5fa5d2ca1c44b5a5aa4ff223fc4b51dca11fc076910888ff12d477295c11f2212f4812851708fe4464371802f0c2a14044d986072cba134c15782df2216529c18b887d2cfa21bc44c97312ce9134e7c8911513ce0e0488d8783221e0ccc0cc82d1178913469d086b6897b12dc77284b5896a442423f973f223112de280897c896b55fc239c4731f2111fe23f86b11dc911fea3b910904de00ac23f86550a321b8c81284ab809612164b8806288ff146427b897c88e7144c889446b84de45da0f3c1e71fe111661f487fd110511562468c8c888f1254a2e4423892a4f2a195c71d0655102e01c848313310fb601a807887b30f1414443b9827e102a1d5c1032bdd0e1e2d493750d150e1601d897687031a443d986c30f2a4dd46a28d770c6218d46be83ed19110b062e982c086cb029c73e414d8372293a090c09b00de032409086b10a0214a428b83bd0e0e15641dd87050c36144c7388e91029a530a197c0390a020eac27142ef8bce1492160c4fb2e890a1eb4781d685031e7c9a2412180de1c1437983bb075e0ef41c393070c3a015c09084f70a520e2431c850704760a1a090c3bb077a01bc02b87050c3a1bcc1d79307024226444aa89530c56255a0e9c2870c1e074a0a6ce710a9a3a22090c7050776187437983af260e01bc0228287029a5c42064c0c9024205341de8dc30de60ebc983850109ee0eec1dc8da100ae37244c880851b4e5f441408dcc829b14041dd83af008a137c143814c8503370c6c1806f075e0ef428b852b0bce17a46ec8da902521cf40878a3083831e54b934121819201bc29485171b9a0ef4383961307761c1449f861b1baa5fd46e140c98de61c1c01f9489026655fc2a487050de6183c274409b813638a41dd83bd01924b8472d8515096a36da069c6c91019032604d8e2900de1c1437983bb075e26cc28080c92ece08d409040c9813638a40768e5b0a0201bc95a83bb07720cb40378e5f0df611cc35e847f19a9026e1408e5f03820eec1dc838507060e1c06488371bc60cd4028953b2602026c71d819f1c2a0ab428481511c06069cbdb8e588193378c95682811cbe034c15783bb077250ac19a8e3b2d8e396c28a8db70192070204dc383070e538c04d93031c06067cbab8e588503070403785e484333474be28d2483830eec10983af0502034c03787050de61c1c1de97950382183c342867d04324d1c26d8e4d260e1564632851d0582203439e89b7190a31b423f854d0d5e16dc72c42c19c9a363c1d783bd0bda179c70a81291cb2043c2a68b4c84331bcc382860f0cd20eec1d782811b1e01bc1c18381042e0e2437d86911c9a13fc6238c4b18ba318462f87150ea2108c3e386d10eee237448642178de6579a090c61d024107061dd8213075e0a040a6c06f0e0a1bcc1dd83af260e036630e81d281a71c141dd861d0de60ebc10983bb05061c14069860f00de4c1c0e940d3875e084c1dd828301a6036403786f3075e1404090d3070711036638283bb0c39034e10992fd1b6e5dfc1d783bb05061c14bca80d30c3a30a2069c06f18561bcc1d7862b260e30b2037c06f055e053406c812101a65dfa0a6c12101b201bc15781c11cb60b0c0a641c18242022406c806f055e0b3cbb38e488243036403782af07760ee41d783bd0382048410b82192ece5caa10cc06f01b20abc1dd83af2ca20a241ec97671c4d085e10c80d900de0abc1dd83af056e36dc10b8e288433036403782af07760ebc71a8dd1042f0f64b2882888243070403782c104320acc10b81211b79086603782af2b5e036471382191b610b0606c806f055e36dc7148219aca25e4a10bc1c12ee204861d786f30dbe4e041dc86d501b201bc15795af07760cbcb2882892f2638dc71c8121062230fc39e8e2c838301bc15781c12b5e085c06c806f2ed6392c15c8e3a842f01bc15781c12b5e0864bc882168433036403783bb07720ebc1de97851b6d085e1d781c10dbe0ee436a80d900de0abcad783bb065e1bec109828307060e0426b846b0cfe11cc1c08459042e086461941c181b201bc15781c11cb60ac4bb38e448383036403782af057a0b240a6d7671c75036603782af0e021bcc1c2838307021b8c37282c1029a084c1778dd1057a07046d882a506ca0362177c06f0dc6053437987050426183c1d786e527020ee438086dd0f561bec157838507060b54b8e8e9f054a0d8c1b286410a465b2c11b8b2b0c522c8a0a6c2c10de61b9438086e300de0abc1c283830702053471a8dd107b20d8c1b682a51c8a0afc06c8b82829b1b9437187010de61e1c160806f055e0e141c1838105de0f641b1836d054a11ac22382c30299111e6d882d71c790f661c28381008a0902177c2c100de0abc1c28383070236b40e082c308d6389c1b282a4858301bc112c2af25f907060e082d505ae38aa0e0cdad05a636f20a6c2c11b7903663c3846a80df036438286f303821b8c0379729044901be0e0806f01b21bec1d786f30dca4e041dc87010f561b8c0a6838507060d7c1b582ef1bea3a7c30a83d9062e391415682d9074a26ca1ecccc519b61f0466b42ef81b20da40e086e50dc60f641778037088e17f428a845488b3))) (q (ReplayFast.packedGroup 6 0x4248784a6d82b242b2254c1892ea10e6e1f284a9046a0e6a52dc9a51fe111de1a2847694af0edc1e184ce94ab1f8cb074a4b8c2a47a2524c7330e6a200a1ecc3b507b12916198848f140928f612b8d1f066928e60d28bd094231424abe49358cb624d23ffc1710ffd204617a881092bf020c4af49ff859a2b1a0bec73502f9268e27e89fe886710cc4d149e58f862792269c2fb09a5079e1f381e68e9314643a446758cea48b24fcc5012abd256e014895a817721bc05d405b8002016a40ac2b91029279635d8d8093bb5ebc97e49d982da53824eac2d92825273e0aa9382939705cc9a149c3adda270a4e3c2c51e8126e60d3847293431224b6d499f8b7224a209ac851255a04d24c8d3a12605263e95892c72dad261e01392ce930b1cac1d4497780564bda4bac00b043525a6138853092cb063c0484963a58e3fb24a9d4ad2a2256da4a5c589138d25160298558928700e42c388fd2fda138a197c32f04ed231e2c096c9118d24d620082e92b59165e32a85190b2d24b618b95d091bb53b49b548af924e18620b7c8dd115e05bc0b9816b1f0d249e28c892584c64d1c357491f8cfa5efa48cc31518aa039a486c46728d524161b3807e92033fb427d96cf118523e6175881288470fac21148eb89361aec1a6885891cb081c17096a691bb42cc4578f7b02f23eba2b8cb590ae215ec65843e19f0205b47ee427d84fa00dc03f801507c20902457c8af1bd61ffc7f448afa1663eaa456c08500a65082450d5b1113b5f7ca234885806a2212254c3e506ce133a23bc4770951220e024969290f72f5c2758bd490f341fcac948698a223d1a42dc113009921064d2935a84c71abc13186b48fff05b40b98f828ffb0bccb2847fb937a25123fac6df0d111f9e36a860e8e27140c293442384ae108a263c77f0f0a521c305854513ca1c4a212cb19162e1f2c56f40b5898e507a03ac07502d205742398177017202240a987111dde02d489d84c30fea07fc08f85010a5a58fc4dc84252f6e1f9a3fac17702ba02d489d816908e601d477785ed0bd21404b5984250fcf45648a78e0b1c1200e408b83c10ab61f7e2a684f91a5902d60bb815d02d211cc05c80751dde453c7058e09016a17a48ac8501136600e4271812b2fbe1c9c38485330a9a17ce27c8aee816b140405a82af058e0ad41679121225a17cc8ad40b58a5a14548ad89b30d021b7cb5980b48f93597469445738e7a15ca3dfc2e113f51ee6163830f10f51ede27f870a8f3351a435b47918e7a174c2c1407582ba05dc05c80890f2201d48a7913b20620124138969709fe208495892e722ba146436a865529511e460bb808901721e4437180758a2a01d23c8c16902ba11cc0bb965b229e528c8ac47899ad235ac3e58d188eef1b5cac5475189825a5a3a7c3b5076206fa3a0c26d06b11c96aa595868e3f5914239471385f65eaa387c2e701291c3668f93f48b270ac42c9470b84d600ac2984707877e0ec414447058caa1b5438c470185ee023a2c2c10b0b090f561ea948917051be6053818a8dd3162c0a546758dd22e0ca4486748dd31ba479b90790d6200e492d85151fce58c4abf88132412475c157831728564ab448187588dd31be492d86e91fce00fcabf9489102654948eb8b83055e482437dc2032aad1be637c973f23ad1be6abf86758cea3f9a374c93f10d213dc3588f37004e146436e94770caa41e48eb826f09551b46b2e86150a022bca356c4d128f519d628992548ccb0b2405f44e7859209ac2734641ab061a2a1c2c185070918f609596108bc3095c2f0828888ff1544aeb422588fe08947d9447f8c7a26cc167847f055e0ad48c182c70c8245da31ec2b5059e11fc8c182cb17060b1c8bb84031c3e38841578045284a18f4320cf03004e57a49f491b710421984958898f208918f628084e3208a14d48d297d52fe246da31cc3ab23b902ae4dd80ab27e5100e332840328e918ce28b85870a1d11fe15a847f0a2645fa314c58b08e5189e2918b1688ff0b1c23f85578a2645ca23fc2af059611fc269c6090be511fe289919888e7134c23f910d0aae442c23982af0be6442416392fd1f21188629a850e8be7196c50282070c160114576455788fe443423982b7222e0ad47c882b3221e212c85082af2ca23b9401482b122124094138855708fe443423982b122120adcba391168b471cf46a145998d8a09c4b4a4557abae4ae42ab447388e611fc886859909ee1404772804b204a5adc88c85190b46445c36a86552952208497980932211168e23f910d2d6e446402582710d965a44186830f22164cec33091092aae17fc9798201104620a4153821510da223c1738677043a17cc1ac459f8e7a321a2ccd0250c423b942cc93052b62168c2cf46218b324c14b28868109a517ce217910e8b334c1423f910d0b3209c41368ee52212179472890252232597419885e38d8a18541898cd48b334c1423f910d0b3259442f290252232597436286150626320c66a823504ae0a0c2f0c3b106691666982847f221a3b9427e804b0b321b2c36291172232527432a851922124bcc4b890248b47012423f910d04e21aec36c808b2231167e772911109fe11fc886827122364aac39e8c5f27da32aa2cccca927da31722cbc6d50d69165630a85938622597a2aec615062224122abc47f221a51f495d92e92216) (q (ReplayFast.packedGroup 6 0x5d8c05b841d085e2af220fc95d131615b44c1417b8932125435a416381e2058c20f900282c705ec0b1915e93cb48dc0a544338f3e17ac404441f82ce3e8a20cc419193e10cc673841f19dd086668e82191a3627943e38d228833126c20c8c9e99af00fc2544cd38c7a4fdcb08447f809211fa668c7650819333608480492a55332e406873d247121cea8080ef0819016e439884500b5332605f838b202d331601d8185011d330e24c9588906313dca0247518ea220c209ec13d000e028265cc19f275132c60ad81a10ba232c2659c86310c22144958939c9963395443088fe995f0684a2b4c8999120f2a2c0c10b0b0132a698f8802992f176c0858364992b00d4ae291dc99274d1c2324c91a80e22d2647c19b0e2224e2646c30f08830fdc2204a398bb628e2220c2b302ce110402788a296e71cf45b9422184060ae41c5803104411b4e1d4872b0c0e577a05ac6d30f0602d2241c4830505322e39e854d1a59322601a96e48c830bac3208181012931e60218c78817700ac05d49b9834a26e2641c05119052a7627c8a9c990b140c22a86b4961f0eac2ad4935a7d24fbcbcf47a783661e9a05dc26b299e207405d88389087252c58740bb8176017a0edc4a50bba076a0c1c1831269062e053810d031613ec421806699075884a4a4c81805a05a495994e298ff13e4be84c618a36318263ec1a702711a2632a860b290e134c50282e50d121a343ad86d328d531e6aba84e898db4fbc7034c69861e0ac4b484c6587620cb2631c4fd09f23aca630c6550e4a37a42874c5d85060e8a62cc7a50f3617ba628c0af015a16424a3c7550fc21e2a1a6c93d12aa0d344a348b5810a22d2627c7e12b113136412886d12e918be31795c68faf1acc3eb832c98970bf461c439d87ca0e72621c5db021605b439e95dd18861612623c0852a511a3e367868e988722f44324ad1a99251821fdc3fb0c8a2b42620d38d017d30fe2a68c6897af0104073974d17ad2a0e5438a830c6e2a2261dc3bf268e1f5a61cc60b25c90b0e16b82c324150bee32a82fb094d30d64fe9574801f0214056833902420114176839907fa576c302800e98674ae495d4c31aa763c62211c1fb03fe108c1ba4c2d84f62652614c0dd048d186e12f861a983f1dc49e844c782e205a487c444782e205a487d43fd880a55d492e42e1a90e151c2a294b50c16131a082c0fd0ac102ae1cc8041010e081c33082e128ea2394b1c8db907fa57e42239407015603cc1d58104983b1e940754c1b8ee62e0a60cc6592a91305e29c85548b0b150c2c246518e7a194260ac65b05d258ba608d7df09d1303628d85c90a121ae2605c04325f13016053815f0185300e17a95b897673c8c5c18ef31eaa162c5d9440985be102415442d585aa0b445c14bff8efa200a5fec19f285d2a7e1388a9e97f70604a1c4bf9821200a4be14ba991f62ea25fbd30303425cda5fac61516052fcea52882897e3491404991cc97df00c402888148503252c1404bed8a36282433081d897d704bc9334975806205e4162838b12ea0b141c5944497d30ec41d04be38ff2065a5efc3f31ce9258e4b188208c830bac32d92cd0c812f761019568974b2e9489f4bdb84de55a25d3cba722392f5eac6955a95ab146c56a4bd5ac8650524a5c51b12952f263ba80f095bb13545dc8adc8db71b6c94f4bc78cc25f724cbd021030a40d214ac997052a4e525e2cb83178705cc24f877a9783042480c4bbf893e273a5dccb15101a128c05f4bb7904a03025dac03110292ece16d84012c992ec61ee83a0975f03f40a84bab87aa02fa5d4d53d1e752e9e85e9573239d2e9605686e924952de60288c1096db02b45acd20f11212d3697483132ec10f46b0883d126512cde188953e931f534c4c78820964700aca1f4b218716150c08580c0963b00c460a4b1b8cb60bac3444b0996124a1a58ac49f2fcd2c4ea7689ca961f146caec92ed0a1d2c2e162838b0ee61112584c19f034255cc8ae477f85be1a2a36bc6d70efd2c0e0288b02960f18a4ae4477f85ea1dfcac544c785f6131c3464a4f833a293a2cfc7190b3d2c162c596ff0dd12c0e18b9418809b0134a1d4b01857250aa57fd6412e450886b998220914b21bc4524afd84be187257cc5111e0518e6223863883b307641554139a8b204e208ac5ff04da0452208c76508212bb6136944e95c321140604adb8bfa0d7256cc65b0c812b3e567953d25392b5e41596648fc70ae4110448d891a1f8cac44ad58f3e2492569c2b704491a3e2508358843b182c34741158cee08742178358809b04540264acf8a364f1229dc31104d60ac429d4acd815a010c011446182fe1182463c4fb0b9a15342a1810d118d0e9e39583df074d2b1ea2488fc95771cac9a84ab9a47204cc7f94aad8e4e4f222bbcaad0aee34542b18d108aef15dc2b48d0c955b342468285651a0503163dd87c1166503060628003018103d63a780f5037d10ee249953d125110de21d8437154509961ef823922a1097e12f826500452aa6646907f0f5918fe58e863f16590e8e1d18c58953f09b478b4a9d834e174c5e84a9b8a223f7244ec9b3113a27e254bc51324892a4e138826f239d113e22784630555199604383308957009c25542d385a6199244dc54d113529de8d2927b034a4222538d6e91ffd226e028889a876b0ed49d24a6fa34a) (ReplayFast.packedGroup 6 0x4cca29ec20705c614f2466c153241e0cca2c0c5430b011f6e46687da84430884b928b209c5748ac8fd909d220a2fbc8b34973a8563e9a497cb0112e61f8a204c3210811044649781109c531364a5f947e9c4f14548004e218086035c2714497892e387e2e285c30b0e16246c9466780524ebc0334621825615243338620868f0abc1a3809502a61dea298c2710a61386670c810f021a42ea70cd0f30212469a70ad725043514c6014853092c30ce413889609c1b196c175868c9c174ae4bb94e09ab3a0e7cacc836e9c0714547814cf399e63c0477881a11d9d37fe2888f429bf3144c7a74df5866e0f0409397c88ebb09cc3ae4deb89aa2ee45b44de78716436216bc2d71e1904d60ac81a129ce04d441b4de39c3645726f0c1a129de545a5e0c10f1781377601580292185367e1378d9e9bb300ac01490c09b8300ac01490c4999f1cf46674dbf898253526ded6fb260d36de7c48fc31fea36c608696549b5b35ec3d74da7a0a60aec8314da593724c626cfc0a702be0e2c8ce4d999ee658247c54d958a263aba6c9d3a71775363ea1290e69b174bf4ba983029b0f0114993860b05ca081c2f082449b07144475c4d6b9e762c0479040bdadf602f26a9c811241a181ca5a4cf3937233ca3bfc65b0efd2566021942727be25640744c859aa63eca537ca6f021e3212566c6071ad51d8e20687631599360607193df28e626726bbc6fd289535d62998a1096b3162c5ac4d738256199a527c16f149d35c610782a69adf0b7c32d80450c164c9c253836329bd35b68e1949d2449228645093049ad752d46234d698e7a3eda6a9c10f1fed2b86570887c9aa31d5c44b931d2c213516a43860b25b134ee0d795bb0dd134e616f8296982b5db4174865b182a100415580210416083c19a89c907860ec424a962d0f0a5c6434648dd82e6174446e4b4d8d822d3269bc4870916467a444c26d0bfe222246ec1a511ba1d3269acbf51f9534ce28a92449a4b56dca8893b29a4720fcb6f49c78bfe271a5aec2af16ba22da68fc7710ee6491209ec1a70279347628a91e699474f5c83d49ff861e0c4c7eb48b793fe328c45b4d1b8e7a3fda68cc3131a212cd6306878693df4a8c40f92fb1d0a53da2b5c9ef0ad62cd268bc76f0ee241ea3dfd5f90f7d345618783132441344627c93928af3159c2bc95b49a1b029c2164c11acba304430c4d078a26491a682c4cb2a1933fe461883f2ba127a6b7789e899fb462c795810921a933e627e95aa99eb0c3c8c14cf39d86068c7604cf18d960d62673c1590baa336e65988fe822b1b2c08a43bd877a0eec6a84cd1820e594a65bc4f7177932b607d81fc993f4ac4bb94c8f9dbe3d1c0858f02990b043485c414d832a053208ac2cd022909563758254983f17fc8294c0184da17fc7f54bd5a41e2f523a8c2710ea2381a5f9c2b52d192fb61878b8097431d543c74ad195a21be25c0c27117e65a5a5bec4ff121d2d6e01c95b12fbe2b1a59ec6f121c92cd62b48b8c80db4d1c83b806c965f4ae4a024b1f82d62cf2588c74f1fe127be6958b810afa35621d3c0dd09ad01f64f783a700f92c36289928495cb0c5462a8246910709c4441478f8f1e225ca084ab58c0e1a1a4acc60b22a1016e015805a90af144c7a8416590ae05947c6485780ea40040b08fa090a7128c3b986628b5316a43d4875f0a1d205628991ae80b70e2c15c881507ee057ca0e885700b6214a485c75b26ad1a7e18b94a712161a7a475d48102620a5a42cc1a72b7e5ac405047c18ae225621a1cd071a861f046a24165a1f60594856434190b20d04475834286832b941a08ab495d7196c172868a948b185466a421d85e20872265d327148a132a566ccd126ca319a562cb2f15ca10bc56240efa9ca03ba564c5032fd12af61668c1e955b142464245858bb616122aec6c526c114f6a9e8bec87370d9c1cd4481856e1572158c2b109010e0e1c1853c8fe73a143f944118a1210424d6c08313591906bc8864085c35dbc1704aa58e722ab20ecc50903b12a8e8cd89f895435c6c8594a91810a2b32059c58701651fc634887f0870316741c048afab5259822cac5f1115d1576360855c89031b142ca4427884e1202205c05508150aa6b0c82a89507021499543f9af320fe2354c5050d5107be0f7807e94a70d34406434386862aaa2a9c3bf00ad02ce059855294a32e8452846ef8dde1bf43c54289876e0f1c1444a3f95ea2bdc3158af2819b03340cd4a3b96fa14fa4facaa115461ed4552453d8eca14f438449e395f6278c68b966c93c734d469987b51a61268661d8aa912490cb64d0832c92b32d6c65b8cac8f8f278c3e387cd0fa62cca3e3cae70f8e2ba23f9c81f25f6090a3eac7f312b110f69ee96cb2f4a1f5459a4325864a3e8c03a90ae88732cb459887b5165d1046208876524c910de21c8437159210f45484439947e28ec21c8a528f87004c9bc463b8c7627d43e987c3166927d659687c11661278e5978b2d0f962b924d6c085191d201e1da97128f43201c40587a126fd03bea8080ef18cd03164f180c52f4e2b9a4c6cb3514d61694586496b93ea280c2ba896a92bb263458889ad18011eee05b895c8f131e2468b8d670f7634524aec0f12d96278a3dec0ad13c918fe5ff948f100518ee5728ae70f7a2baa24cca830c7e191431d8b1e865b098c19686b4816f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cc4fc963f2d6601b43bc85a30ad61b0c7e445a39f921b0c2d14bfd8f9e36dc5fe8f7c9c870b04288900c97fb3e4c7e98d8317fa0b047214bfd98c63f4c6c185ed0dca14ac28185cd2b0a5f445e88bfd1f3d3f4e75b958520093e4eb2d84af0dca5f64721873d0bb2189a721ce43201936de02197b70a0226cc4fc963f0bfa01b47ec457f8f9e3e4c812857e99730abc16f942b1fa515fe7be89d11b6e173465c857f0a863e3c1608ea48aff318c6ad854d117e230c465882b0afe1cf475e8f8f04de5a5a65cc5cd18c617b4266902f0a863a945e88cb92ca940be2e68c631ab615345e888bf033e232cb8f81fca04b3e4c4e886910a0226cc4fc80392c7e30442fe8fd98ef23f243618e9e9f935fd480443438d860d0a249d5b3092617127c9c7cf1efa22746ad88c31056360c13795852d2e3e2a7becfd91efa27447e18feb1d5613fc2e697d10582589c7c98fc9033e05fc2f694369efb3df47ec89d11f863fac755810d09fe3fc66ad854d117e232cb394feb9c963f0a7ecc5111f893f3602484ff25e53ee601392f6903f207c95580e49f6f14548c84f9dae7e42f27c8d7f11df525dea53897710f9327616f92712cba52bc64e4ca5805e32927bccf790a2a430a7bcd4050a2a3c5216bc2d71e293d069638d5a9e7b5fd48c74f35896e1b8c4f34f29aeee2b02786c0390a022b1c37b8116869f127c162834e96bf479488f8761217d2d5e015804904d652825aacb5f16ae10745aa4b1f82162c7a784c4150386068452c88411555199e053866696a70acc5a94ee593223baa760c10f02163afa750c4fd2d6d38de85e8f0b1a3313ec3cc49919322356a67fce371e1125de44c8d5a91cb33fc6ad47cf9ede25dc4728ff3011634647ee80ed1c7a1f3c75a4d1981da35bc71e87891fa123964728d191fb923967ff8ff31ede022c7728ff301163dbc4bb86bd1d423ad40878e3d008a145c6e5869111ca356c68887992cd20b6410388c3061a3e1c3c9974f105620fc15383f900ce4c642848545033e10c427185c51d2e148c1fd4ea18a2e14044d985270bfa179c75049779fe625dc7b797f11fb925de7e089771fe63dbc0458ec11dcb13b47fe4ec18a2e3fcc25b8ee492ef3dbc0458fc11fe63b047fe81a51e1a38f475a810f12ed3c367fe8ff31c971a4427c86151c953b067e08ff31d823b967358eb49d833f047ff8ff31d82145c2ff86bd0c961cf4801850105dd3b067e08fff0bfe1af47f986e51d43400c74fc73d0c9713e43258d5a9d3b20ac8a44e9b89fe09c44b180669d33177c8de4e97862a4c7c9994e8ba802086420c80f08eb3546c3ac4e69834a39a2744d7f11d5d39be6318e6d0e1656147f04e6dafe23eea735c10f2ca939a60d08f9c9c131e247dc4cb5996a38225d7c821258e1ada249c493175d391e0158e469ccb1af475c4e619e762c047e94e5b9ab60c5c0d28cfe8c97230440d864a9c1355147e14d5b89f259d26a7c1551a9d13b60d284ec994f185427c8ca699135fd47e14bf1840e0b649b78ae106420c7c6444ae1840e0b6470449e382d60e2c5708b00903313fc3e7d435021e39b2034c06910711f1640c89328f1359d49d0953a87ab376486091ed07aa44840868bf08aef320c8c7456393c61e242bb85630f9e1f146ad4d4b86260c5c7e54cc789f63ada65ac4fb1d552fc6053815f196a53249d948a1834e589a368c54d198d022e0458faf234213e482086d11dfe5adcb9f918d2afe45ca368d6752d6e230c8c6883f2c6254ec8bf408b8da213dc0458e3d095e19244508313261e00fc97e812f269e0abc2cc8edb1e9a3ce46a58eee9143022c3688e3d261e13dc5f88e492afe2282724d23909fe3cb271ecff309fe3ad2045c6d109ee38f498784af1c9219243629651055e1a44987803313f22a8c60880470c6a022a324c4f9210918d627b82690c9218d403f963b164d39265f88e489c7b13e47f946d18da2396c9878e3d1cbf397cb5b901b210a1e647664e5fa1ae48e43cc8f2c9c7b55fc987948905ba38f487c8f4f0f3249d272dcf6f1d6a396c7f986910c2a1adcb5b973f11863f747e0883f00824aeca9d830d1fa20b64b5f974f20065f6439e8b269cb73fcc3cc8f869cb313f427c8efc9cab13e48c54e53821a367a597c049165e50d23ccc04b0f311b4634886d11365393637283f49c8f1cf47234e4b8a9a1f2268ccf6f1ffe34647f94bf18cd2392ca44906f231a435c5f88051007e5e449a788f9017e44ec5da92009c971a447ee8f6f1f5e3e1c7f986e300a2274430a84f928363ff445f88c30a9a232c41587c91d6a0434b4b96550f2209a47e0900305e255b23e4c9f90a0226cc3bc87c89c7b38f427e84f91e85392601986911c921e5eaa89239248627e42808c110f2d3926abf8e398a022d6a19dc6bd067613f471c4e4784de17fc0328e6b0ca539166bd96c49b6f36dc75b4e439d7a56147e44e3d9c7a19cc766958520a538f678f8e3bab0a470219dc6910c2a38e4ac2940d067645aa71ccef71df210a47614e37862e3442265c4cb13752f36b9680be8dc31b84ab64bcb97962aec5e64e358a264682211c4cd2ada59242114ba5a27e06145d24d1f817e347c4064e3391f6496a472cf6f200219cc7e8407784f600dc03b8125097f0bb413d83b3076212fc4729786913f0f0444f4e3184f600dcb3182d911b6) (ReplayFast.packedGroup 6 0x27bc1f780550d2226ccb2e97b70426145424a8c5b0cb313e45fa44958fe235b2234c27b00fe38c49308255022d0f1608f8469293a13dc34883c501da361c6ad88c11186242441f8495286a129e3c48fca892b3abc2ae8eac88d31f3c1e285112fe23f821e2c7cf0d2203241e2860b01da0bc46b794870dc6150410e84a728f21da432c92ef0b9617b4a3584c3235257cc6018273113e0cdc1e184951a8a049c0fa81530847166c7a088d2878b03243e783c50d560bb4261818d08e211a4211875b0f0e1bac378872317751aae3e786ab078a13ec3db8511200a173472197d117a217b42668f9f033e05fc0fd47b78f9e1aac27d86910bd2145cb2d86bb0dca18543c68b030a222e0c8068fd50bb21dcc4578d5e8d570f146c1846f8a0209ecb1b43c588de01641e287b6884717b43728422878b1aac176846f00b21a442f4965b0dca1fcc28883c520191aae23780590d561ede6318511200a3e2c0868ff08d57011434885e92cb61b943c68c110a222e0c80685638c2a1dcc2ec8d5e892706bc2c58492891f06bc2c596792f2d11be3db82ed15a2360c02286911822130c17680c90a0226cc4fc827b07de12fc616961d2c7e1834742825502561de4a0386ab091e3f243c3846f03de158a568c6910bd25edcb2d86e51d7a1fcc1e2c5d90e7a18541e247b7808a1edc6c180450d2230440648501136627e413d83ef2c7e01fc30686051d0a09540958779002e4cdc7e4878d1c621ea431082190a42158a3dbc6910bd25edcb2d8eb91d621b943ba8ebd0f1a30442ec86151abd192e0d38ad08aeb14443e7411f8c96047c2ba85130f6d2abe32d927105be38a23dbc557155e1a4428089b313f259743bc85130f6d25ce28086e3096e14b428288110bdd1edebfa91aa8c9f392c8ba45758c96047c3e78fa513e215d47d487b719ba3aa22bacfb119ba3aa437185cd1b5236ac7f686152caa589c45d88c1033e26e446a92ad103615d4a93957924e20abc4b94575821a3dec27f826f0dc64d04b7181531f562c047d392710efe17f43b4864f0aea166a66ece4b1f6132e62898c7b8a2a46b24f8c5111f65192e325811f13e2155c2898aafae7e3bfa4f8c9b30bfa140428b85270a52179c35d851312d33a7c8d8464b823e3e94325973f1d51192e28b85011366149c29485fd0bce1aec6b4864a903f1b7cb2d4105903e041407143ed8a2634ca08fd7f1023d0a4e013818389fe25a208fc1830526047c28983ec8dcf5fd48e745a38dbe58921f6d1cd07da5cfc79643ed9c96490a08fccb90f9e047c142973f1d6e3abc2e6831304da1b142888eb907da17b475e87950c450fb675b869118ea30dc36f81311d7a1e5463d411f8d2214044d989f92cba1de46ae8313023d074639e83ed0712570c66e411f8d2214044d9965d13f21de43e780390dce047c2f68fc92556180439381d10cf2543c29085a302320d0a2d1c039025615243d485350a1e005c4f881f300f1074627c85a2823f1c9c296852711da01bc36f8e850d02141c5b58119023e09542a485370906005403d940703a25f1c55746e793f21de401c89b30a0222741e6811912f6514c03f801700aa120c98f94c107620f7c5b587b101c25bbc2f6818d27b61b9c1858e8a9abb5734a614cb99f763f0c7f58eab286a327641c88991fd93226348965d19112446135891085275edc0c182930a2639b4b9f97b71d1131de2888fe085271f3c149973f0afd24460248313058e1c2cb4884f70d7614922bfd7f11e590a4e8e68f111b5a009c4b441838afe0ce409081830a260a4a21ccaf512aa14742d4863b0872130c48849b58dc617b426689411c8a0ddc16f89779b7a15aa381c6070a8e509a2b5c809136a202a285c1a70576142a1f6c73d0d8615ac6a143438c2a13e4a618d3f0ada2dba149c69106860fb414986e30c3e49c416f965d0e0625041c3973f12a73d348418f52928317b42668e452ad91c0e78891ed1fda4e842d3461f89f2187c017973b12ee3c7a30fc78923810fb64e8829399720a4a1a1c0432f6e14044d989f92c7e01b43bc83430dc65fd494484f90c2a1b0c69e43438a0258fc4d98e8502325edc4fc877916d60fb400b8545008601b43488f0d2f7e0f341e184b90f52270c2c8850f0a420d0a2d3c0271282592a1e2cd5d0c32187c38197df078a5e8c2ac856083070ce4090851309f2169c63b973f0b4e35f463b89d10d22365c76d8f4d1ab618544a988bb1dde4ab4a538f1f24e2549c0c18f3905a20e2c64e4d499e9a35247a94d7d9afa32e46d6c4ff1e2135f663b8cb9ae7e14547a74c779e221e648604c73a7263d3a5fec10d130d169e348889d2f6e14044fc80390dc658fcb598c1104aa04ac3bc81170f5212e41a1d7f5251213e41a1457f867204842d3857e8c47356c2a697428b4f2ff437187cf1b6e318c4e88f7d0d22169c13786232fb231cc63b86c30e7a1e546438dad1af931de0218ddb18ee5954be885030a12041c7d18c4725f2163c2c686872dee51aa63bc5cd2c4e5f440cf942f1f4531ce80486b70c2a1b0c39e93b48c4709bc37189d10f9e1a442f684cd1c8a0ddc37095a905be5bec65c85cd18ea31cc311862b18e231dc303930699731adca078cb88b4f274475b8d5b0b9a1534be88bd1117e3a9c0cf88e3285e169c281879525de17b475e4db780861b8c4e881190a02)) (q (ReplayFast.packedGroup 6 0x3e632c8f1881e75e8c98a829480330f1408f833902420062072caf119422c5a06dc7570f0d034637586f10dda151c5dd40cda5563a1421840c78bda133437280c708620e4c62a871d12ee0dda063c60d01b502f607980568033144c022869101f6034400c80bd01fe10c427194870c1a036c27b97d9018e03340728555125603e42ad86ff01ce040c3c3822f0faa008a07fc691008a02f4ba785470ef213e407f84db01b608e4bec965681ff1a4427c87790a8e4fac99793070ad603fc066c5230d22033207fc6910ad60394371947925dd039627c8691018e2a6407284c3031a0f6c21e40e585861e2490f40bd8d2211a402282f105da02f421884e30c1a08f427b811b01b61e340638101020e5f6407280ff0a4607c43e34101930e0c5c28a921e81b717b421b40bd85e211a4022854709f2046c05e83152556314c98385ed099a27a40fe40bd8d221de405e84db2cba58fcb2b8238817b151c17682f10d224fac1c9878d017a148c066c0c70d8610e2063c789244502f605e836b06ce126205ec0bd020e035cb0b8fb8817b07fc0fe80df077232643dd401981a203ec23480450d2217a428b89d12cb612bc37284f72fb2036cb2e84db0032046c05e84c309720db4063885b03da1f0c07440c7afb224c402281050ac203fc06681e3045e031c08181470755031e39c85592d82387a05ed7d901b618143068045017a041c08981011f72031cb0b411b9e9e19cc78f40c7831a5ae4063411382260114010822f04520814074836f03c20cdca898496817b24c408285612dea07f407f80cd0e721e340d881b304ca0dbc05e896b0e8a15c4161928c8033036c302860d008a08d4176823d045a4d7c1b5835f01fe041c0808745018e07ec074819f036600647dc82671b2e4c22063c11303c2031ca898e1f00ae05f41df88788203145494640ff8ac203f407340db9262011421880db265e1d7407f84c309720db43c6824301ba037c0fb81b11cce0f2c5e7889512ba3a5207fc101020e03fa080d6f503fe07f43c680df036206cc1dc84191ccd036e176935f06d20dac06d824701ba037c0ff40db840a08ac06d8107023603fe06b81fb033e26747dc8d9681b707fc0fe83f1036206cc1dc80b71ccd034607d8469008a1a4404382d9040e034474b80ff161e15acba784f901b60404271851d0a4616a44a98027048a130c0f581f103e6291c97c85a102c61cf44c6424586f20dd4134830d08fd040616c80451d2e1a4426d854502021ebc6a48af315ee2bbc57d856d0d32261a11cd7f5251104061e1832107f1036e1038045010e2c3c16c80d11d2e036c2b0811b0226040426184b910b607b40749333015a09cc1b0933f2b320e7a080c113040e021c92c80571522031c0fd95ff2f9a12441cf40db810e136c4768b6b297e044c02b80da81ff0344306820705b235bc04380450bd2145cb2d8931137a1b943c384712426284407e83ab0046015c12c831f15c1034610382d9010e0114a6f8431049209cc2a280d101ba037c0118057079203fca5b83f881f711a407d8239048a182c08084f904f1040630584f9020110de26686e512ee5afc11a8376870f5bec6fa4245a7d613dc1228789219509169f584f708621a442348045070e2b941c9812b182204043d482f10dc6254c2478244872701142f684cd0dca15ac404880b05e20bb45d04387a7d613dc218869108d2007c26c8393086e0bc4371821d070e51e439187570f16254c247cc03021a0c344c34437a7d613dc080440f9176356a201c5151e450e4e9f584f708d217b4372852b0a0a040417887f4847312bc27b89d101f608e413c4245848a522c1244279a1f219cc8654239895e13dc4e880fb08d204063d883170f323c7a07dc469008a1a440438d6f05b2081c0808239161e5d3c07d93eb09c63a5c1c9827911b60d0a1c9c2d92666100c1c9899488072aec1b78393861a344487c40fb8d220b64022974f040e021c58780fb0c1a3a5c26d856b072609e446d85610a3a148c87b90fd0b52420a1c9c3930f6d03ee10382d91ade0114a6f843104923154a4580fb0ad6130c20183630262326c10c90fc8473081c16c80450d2217a428b965b137a1aec372848f0fe6103c87e8edb09865b2cb344101840e0b640438469008a1a443558e97020215ac11c84e3086e03cc46d963504f24cca21bc691025613e43d48d49021a289211cc207008a021c58782d91d2e18346b784f709b608e4261839304f2236c2b085232e121ec21c9c20705b2021c99995f30726148c46d8560847313dc34882d91d2e15ac1038087161e1edc13c82730472236c2b085230f1a1ec41869417073e56741ba8509097207c4acc84372c86399a46dc0f3024d15ae2f684cd0dca15acb5f47b785b24ccc46d935117ca1582080c20705b235bc23480450d2217a428b965b095e26f437284f7091e103c26189a924b21eac3d8830d282e26542848a1104f204042e247b197fa31ca207c0872426066c50880fd0756008cbe98057081e0732355c20705b2011434893eb29be10c412484f705163154a4584c3080626a435587b10f6e03ec186836317fa254a07dc2071352130c16c8087073e4dcc1ba844d01f6148c0fd47b78bda1b94a4246aba916100c39585e92cb61b941b185491aea505a234c0450a0227e4237846904f6140403f80452c7e) (q (ReplayFast.packedGroup 6 0x13b475b40718a2e18cc038411b8266047c00689b313f2140408d8163096e145c4b987791912356c27c88bb14724ab473041638266010c08d816313f214044d9806d01920034a2386f70bea22b4215824d030e0ffc90783950e265f94b35424d861214447e28fd517060ae465341638a0226cc036800d049a12dc28b897302c5093608f85111faa3e7c18b81a111c90796006816383320ccc30a84f917c1046e2808043136601b44fc8727019204cc00697b5023602b40b19447096e1b8c16f85030a2e1dfc29681b10ef217bc3be87ef2f72373c3f8834282c71bdc2fa88ad08560c8420389aa823727e42a08501136604cc08f85db001a046c25b86e30a2e1dfc4b987690666108a08dc7272f6a021c021806d01920f34a2386f70bea058c16d811b13525c540d8827f0c7209da0b1c087001a06641999213110a58ec0658f2882374984a7c40f9818604cc3e740c3801a030c07c957f0236048c7548ea50bb6011408581631cca35bc0a541638d22318c608861517162dbc2918b8482370034348827b006e55fc4d985010c1a01b41f7807f002a314c00b84d7097e06740b78ac081f355fc3e740c3818603e408d948905ba4bf415782f3001a058c0f2824d1dbe4af476a424d881e209495681fb28563c6a0f2ccff1e29058e19d8f0282373a946c1811b02973ab4631878882371b8c0068ea902da150c2ed877f0ed2108a07cc339024200343488039136627e428080190e4e150412a97df0256152408f8c110c1e2a9429b8535096e1b8c28385170a5a25cc64485ef033a52bc07c811b1efe396c7c4411b801a067408f87ff02360e2c2768f3a823721ec5e940f98ffe176c01c82df0efe1da43fb859b06ea0de446b8321065e211402995c50046052c150841b1f062c747cb40c381161f3c00c8edb1e2200fc16e92fd02163c7c1798f39125e510c4f14019ab8238e2006c11b0386006434882c30236070c08f948d06625e4498780c30092016412c80f9007e0a149a78163017e00342e681e51142428a0f2c64b021a595488e416386260a4a006d203239e4364006913c8187046c0e180c30033024c00c40c38186058c08d82c30386047ca469791261e096401f934f03ca044c77488931da907967858ed71e322f3477541638d220b0c08d81c3023e5234198811b2f161a449879651299a00ccbc8825901f226cc4fc8501182217f4340867d0d0a04ac4ee85a30e321ea40f881e5043203c40b1824d034e42bc497912682c7434444991348187046c0e1811f2f224c3c161825901f21a4479d948d06620bec7898edd1e5e3c846b582030a8600c41c5817906260b1443e887f108a229c60280c302c63bc40038f59030254b42f68bcb2c2d0bee161811b0386047c07c8691261e5944a6689b313f21404340867d0d0a04ac4ee85a30e3207c43d4821923ee48a4158880c8587070c161426585e21b8c13d961d0dc227841b984c9097208f4132833700aa25e2161c2c32afe0062161c11b0386522408f42678c4e34c2132c6e3140a49c44858aea84b3070c0458089003108f613d82f1006e275413294aa823709640e1823d0112022c987811b01f200fc9a7826725fa0abc14a82c30b32091a161d0ff249613ec2984267847a0b74abf8259025e2e0c01f934f03860224045930f0106046c07c869104ce0a5402484fb1c560b0487f91f51ca6458214acef31eaa224c76f4279831e56f2133c5ed099a1b947228377070e0efc12e97a31959091e86d8893227d046e12c823d261e5944a6680f913662a8c280889d046a01541098e5100fe07bc24a852d0d76196207cc1c30d225edc11e80890106022c12385170bd24c3cb2d826713a23064049881f2f220a1407c831304f20cc414a811b052709c4539411b81261a4408d829305623b9a14ac0f11882176461b4293885a11040538ee284f3196c17592cd2425046e01f92fd11f21a041988f2709d24aac08d40f9838608f4044808b048e2744bc880bf103e20343b985d92cb61aec25784f72f6e03e413c8543021a05e42cd88d7117a2f9a13cd7b7047a091c4e8965b0d7603e4049930f1f3909ce2a186f91092166a07cc03f11f203e2132c25d066d091e0e1823d0112022cbdb8247261e596c35d8259025e4bf45c182af0b3200fc76f8d5b0cb222ec791882510da0b8c78a95e512e9091e11e82650a2e17a4b2d812f0d76070c044808b048e55fc72885110cb24812123d30f0386022404582470a2247446d890da848f39341234267a61e17a40d7858b0302590cbe9424783860224045878d261e1a4401f82dd17f630441238b830ac638aa132d7b72cb61aec13282590cb23c8a132c23d2f6e096416e8f3084b308f4123c1c301120916288808a8487180c121844f23c107ae043865b137a4b740f5423d8386006211cc0831aa108be39c8d92845301644b0420b8c123052102c2c9111107fe022878e83fb176c2c041fb82f22c820fbc8cd02dd07b65378c8e82c712840b141eb85ca304a0f1c33916fd078619c88b68367142456440d18de603420d8c20b297d063636a82fa82fb1464aae416382f22c2a0a3c17f17a9046e2ec8cce82271b1432c4019823e1a441e28019023603b4089411bafe20fb2089d49d1b0e13dc0818293020b144c3c48f1e8207527427b851302031e2490040ff986a10c207dc789218d) (ReplayFast.packedGroup 6 0x3f94aa38fde8207145c96e410180a6040469987ce8203014c2898c7681975fc4081810100a60034065973f012645b2065c00d00a604048c880cb0489040e08080cb00a60034bf88fa88203206408081030126014c080810309fe09dc02c8053050a043c0068105024638dc1378a18820b043cbce85db0092014c05c884b017e05cca8a8287033e2e9c9798823104e4ab45078b010ef62ee436f8105225255cc90141058136020c1c2865b16363814038913c8207206408084ff019601640298691020600ac7dd8d87094d040e27f810f01961f3cbce80531f2a040402494d72f8620847ef92b10a2e162c04e891b1a95040627f81030306206402c8053020a397c029810100a6025c0c2899122750416087805900a600342ed81050246093435e8d1921b50416087979d0bb6014ca848105017d060e08184ff021e060c189943516ae2cbc41b883d107220ec956888f0982283ca6b8067000a0bec861851121810bee17d91ef0d822cdc9dc91c1297a476217dcbc3068e4b4428891c5053752f45c1418380b2014c13b81832e7e38da13bd73f2399060e08780532f3a060cba980be8307176c0878053020b05cca8a8287033e14445d241039032040c02284ff021e032c3e7979d0bb60164029800d1fc23e5414d86bd049a51cc05e82071a69040e065805300b239ba065c0cb0112047c013805900a61a440828d870306040a082c02700a600340c18fb68197009c029810f09fe144cbe1898725ee0c4c18b81a12486480489d85170b16246c6994077aa8e3d52029c0cb06c20bec03b810500a5032e06582fb00ee014c6b7827686c30bec065807700a613dca4e85151bf10d7e27b8cba8677144c90f43378a26456a197c10f1069032e06582fb80a6009c17d82ef975e092a16cc5db04fd052e37282ee80ef016416c80ca809b0ce4090827b05e21b8c026837306f2052c44f84b300ee015419b42d984f61a444d985010c1a01fc629830884fb09ec00a807f006e0b64999827d074d0b5604392710cf61dfa0cec16929f5032e0658053001a0674197833b001a032c0ce82d5065f1b8c19c81210d2226cc25b89f90a021804b2e85170ef214b464a85ef065e3cd41af82d7263e0d9c4018a492aea1e74215435f947e2bd43f2977c865f1fbc27c8a3e833b032c029800d0d220674197833b8a26187a197c691001a014c065819d05ab021c32d92710672048402982fb2a8e144c7a68d9700e106763718089007212dc2808c110a2e25cc550819d149e290c3168a4c81970b5402980cb04ef09dc6fc40cb80861a444d989f90a022cf4b2e94470bea032c03f8079263e0c7e4a28342819714044fc80cb13d658ec184831f2eed0b5616a8053113a13e43c48402863f25343d18956861326cc280803900da27e416b8a7b2bda5f6a16ac28d00a60bec16a8415113a264427c8d5b2a8a230c41f92bb26020c340cf851517650b5e31a807f150a58ec3188a8885ab014c17d889d2db213e418482d505ad0c2602980511ab622ec461882f105602340178f78809b010413d837306f25bec244804c85f7014c044811f0672048400682fb06120bc46b7949d0dc613dc6a287891c250c26029800d19710bee02982fb001a144c68c90b685f7014c28980530112047c006830900a6003470182fb00a6022408f8339024200348d68e1d0d7a030c32c917e85f7014c28980530112047c00682fb061303b477f42fb80a6003470180530112047c022800d0d2209ec4d9850100fe00541f785fd002e135c1f384bf1c625bec1bb86bb0dca25a213bc51500a509662c6858f0c0655e2029c05329120962029c2590192014c17d810f001a1f3c2ed86e306120bc46b7949d043a13dc13b8d450f1236ca13bc0590246079412687830d8609da184c25900a60bec184973f09fe3822184c6e301920164043865b05be49c40d883090056012402c90eb18c60c342a894d6861336bc0388cb485f70964a448259001a047c6b7949d1f4e0a8e27b878884b3096402982a3026655fcb9f8d1921850a8e2888053048a04cc01f95252afe376402484f929ae2084958809d062e38ea150d4af07521cacb08425980a600343e782590aea32147d98dd31ba2176c13f8f9f09fe0a8c0078b8302e654541509004854754847c54129801e4d8c1e483b7025102f604280bd11690a860568085008a016434885170b16143c15082db233e0a8c3b188b50782154a16dc58b033e06dc143815311210b0e2c59591233d0a862c58517015a011434882d9040e59e445788b505420f241e380568543145c455811b05b2034402287fb2aea02cc02b970728e60c7c999824d047a038c1b886950bce371214dc7cf0bb6043c02c800d0246318c35e824c84b3014c2ba825884ff056c6f042778092263c7c74259ae7e3f12126ca2f047b28942918a2883cb06740b78a14809b0cdc1e3804d1b71052e24489d52df608f207cd55501e1030e13d804105b2081c4dd8bf12cf24dbc648405381f255fc06180c900a636140a586e302c70bc46a2414b81f255fc06180531b061f3a029c0d1019255fc020800d04f626cc4fc850107de01b403f8d27002a181402980d701ba090417682d903ca052c1e186f5081a0a6a0a5d4f9246e483a08dc517137903e606180f90266047c08d814b0266361406480870a223ae432d927100e2)))) (q (q (ReplayFast.packedGroup 6 0x363c3e184db0b0e14fa161c51102520cdc75a810f03ca38f41b983d71fa2034402180491b961b7428c80c906ce3fa41b5813503fe3e6c056858b26ee0b6c2a2853f0b96177c07382c320060c542de880086cf04a419b85111d6a043c0f28e3d06e601246e586dd0a32003c1768f9b06d60dbca8b83670bbe20e4801889910e90dce75a8dcb01923f0401580fb2fae3e6a0f2c51102523ad40878f87005207947fe8e3d2f85079609485111f0e048c75a810f066e14641b98fc11c7a5464b868f9b104202142c5894b2b920d9c17681e486cf172c2f3836686e73ad47c38029009238f4979826f0bfe54644118f9b10da54f44708fd086e35f7443a85091186348c2e2436f85da1b7428c836b06ce1e7c2f384c52fba2024284873b0b7e152c029436b8cbe30721b3c24d143619b43388a2b166a28ca1b0ca330cd628aa1a1c7750ede03e2193c1a102b639f40eb80031b7e219216dc6dd0a32021408180ad05b6252c32e89db233e55d4a80840d284e0efc1938c92866f003419b833f0a22400219fc0832afe04cc01f809110260b7417981970677040c08f97352c210cde006851120023d44943803f2d425452147c1a52c4d074e28d858b030a54f45b6412987da14540e9812903421454289832f1e9d04a628a812903a71ac419f41298a2a0cfc28c833703a60f5c27c83470b1604a409184c703da37e4013824b0a260cec4c38343104620844138b83105e57245078e070b96179c0ef828f049a4a3406687cd0fa62d945a48453172104a619f83d702522e0cb828df90687009c125833b10460afc1f141d38a2a048419f86dd03a6131c27c83472a7a37e4044802729ae144c1b041d3867e0d0c1a380cb01f6151c39b83b7078e1bdc39981d286c329c46364347aa8a2c321a1c4fb1bf10cfe006851325150c7e36c85ee8637144c9434287801a47c47e68f50848b003422395151ea1047ebef8d72822738640858ee081f70214065944d1296037e32e95748197509c02180ad2a7a513432e860f0e52039ca3983910179014e27788bf1196160a006c00d01f6037c0458089023e03b4065400dafe2003402980fb01be3edc04540df81be0a1c06594cd001a044c01987f9032e59443488053048a0cc404180fb136627e428086812cba181c33e8549020614cc2f18f3c86331b14522424581960a1c089813d85d65942065c00d01f6032c0298f9082270a1c06f800d0d22044418d40df850e0c64122811301f60034a6681852ca20abc049884b00a600ec04189b313f2140430086850d02151498680df019e23d44ee8529081601fc02385cb0a2e4c7c24194c10bde193c1db83af076218fc6338793027a080ca9680b707a504f607d800d0c464602089c319027a03ec065800d02263be218dc0fb0196003457c4319850e00ec47c824581f6032c0068af9048a0a1e07d80cb001a047c143851301da3aa2143c00d01f6083628989f0827b03ec0658053001a026c70b8efb006a083404194cd2ca206140c882af08e602fc2889191012623e48b6917b28560c5c1fb887f1102215441e8fe5027a463a106c00d01f6014c106425180662f8ca66417182e20f820e8c49f1e11041628b828682031aec73140fb820a014c34880fb007e04040e89651136627e428080ed05fe0bac340806d0c0e1b4c19885290a92145c299831904a21e5a18cc3132c3d094602980bf0dce13e430a8a391bce33a20e8c0cb00a615fcbf881d0845b150c0b6810b2a5600041b041d18bb6003409180fb007e032c02986911dae042c2a18c1109f2356c30a8ff1117e2dbc5c28f2f1196148c7318e99101904464fc89b30e4e09440884101820a5fc407d8053001a1a4404d8101022327e44d987270a025334b28803f010638e4bef82550256152472882f9045a08d429b8621032e01fc28b84d707621d3c206962c8203014c0658f311b1a364476b86bd09f2356c30a8d111176230445f83190636235448488cb1e5a28e434d81fd0b0a176c0b685430a9e1cf439f859b075a044207dd7f101f60404029831f0a2e032c348809b037a36ec7578c19136627e428080ed1286548c303965d00e22dd448d85330e8619e44068d4b0d86074207dd7f10202014c18f8517068614040768943123603ec01681691e8220b4289833f011903ee02984f901f50d0e0658053001a1a440918ed70216185427c8ee5145a1e242c5861911563c6218fc31f2fe21f3c0298f811fbe042c27c8ff0863f5fc41a389f90a82014c1a1831f005a05a49218361821616d21a3d7f10196014caa38f2e82035fc40804343aa8e436218fc0cb00a61a446ca89b313f21404b2e87790a26357217dd6fd066a04961e083b102490a1e4258185015a0e145ac41838a2e306432d88af0c6601c4a6d4105afe204140c1803b0d220a1ca6689b313f21404b2e8545261a033c47a807f12320c7a143c0530196356c461883f1862032c02983851dc9060e082818300a6032c7968245936627e42808545261a23d403f894520ee4c7c1a14183820a09140c18277aca226cc4fc8501046a4c3403f424580a606f40c194cd136627e4280818503224c3406f80cf017e01fc20583cd263a0a0ca6083b127b602da0c1c0cb00a6144479841058202041406580531e5a014c0de809b1cae3f94aa39242820b040402981bd0136032c2898dbb1d5e) (q (ReplayFast.packedGroup 6 0x7520fec26b103a088a0f0c30703c22a5209ac0c5133e1092068c00f01a204d4161839f024607f40f68edf21f2176c13f90ab2a7a43345b0947d218620ec5ec8a0f178907f618a81fd062a043c02884f7066e177c2ed90fd059a1b645e3433789ee0dca166d0cb0d9609c415b96928587034416190ff113643e2161c0d1051e0b0c064851121ed0b0e76d889b1db907f608794ea826b034409a82c31f1504d6068851503f90346007810b059a04d406883370bb605b42a18365073e048c51397df0e8e0d9c9828361094a5774331886310ca1dcc41284c11706511c27c8bd922923bca1b0cf5d09f60d821b3c36509ee093436783619eba459c024802900c254f44108c9f24550cde0688135059a003c1cf8f4f0052386c8ad953d243e0c3c619824a81a304d4166810b001e0cdc1b084f90a2603421b0c16d0a02250cbd697d506c25774915946520190d8643092b10a2651f47ea43379ffe05a41b08123142a0654a9e833686c314044a197d5066d04d6166810b001e0d9c041894b073e048c1c985db02da150c16d8747144e06f4bef8c9b074e0d8409a43a7ad1603c21b0c4f709b60d8412643938a36042c3a383930b96177c7a980291c3613ec12597bb22bd0e7e01f83392ca226cc4fc85010e8e22740368399846a5a2c16b8adc86cf0b34085800f0732048c1b385db0a2a318c1b9436787321d1c091810b09f20d9c0b490030d96177c126436782160d9c50a953d03290e664d989f90a021c9c4a197ad0a925f54288836702a605a40dc8a0717be3f421b3c10b06ce14547e84367856e0c3c1b3961b111a27321b3c51520050b36085800f059a0a3c1b383991eaa4a1470d816d0a8645841cf8b831786218c4328825098213fc8a44399845a528c7a7436789f20d1c0688ffe866f487c19b8ffe859b042c007828f02460d9c28c8399059a176c0b6854306ca0b6c79d839f1de200a427d824b047a208495894a92ee61984897439f831250e2166cf4d00a213ec70d970d22b220a4410888f25624b1cbb9809d09e2487418686110cc22ea499d86b3093e0b348f686bb11dd0e66007810b051e048c2ea839389f20dca1b3c10b07260e642ed8366873314547fe4393821617541b3ca290bde1b641b3438789fe0dce365824c86df0b3c3a843678d9628ba19bc16928c90c562888eda85b7127c3ba86628587144c87c41fd8a223e1a0dec4a50ede198a09ad447260904a639e8d0080a7153402940f9821e285a06fc10b021e3a9206bc3230cc25c542fb8c3c81a75ce479c400f8252003400781bd01ae491c7ee80d3299a0a3c4fc85010e8e252c64d8ccb2d6613e46a38d1f03225a2c44e40d3801e035c79680d30192490a069c0d7001e04a47ee800d248e034c7248f2d0092146492280df1506542489d80bf0a7a04d490040df9e5a395c04d91cd027603ec0158bbd034244ea069c0d7001e3cb408781291fba00349238519248a048c86b8e1b2276162c724970d104257242e585e701a6093206bc00f01f2037cb2894cd001a26cc4fc850103fa09dc0c8854501ae23d46c5807f128a4c7c5b582c30236179c44b96ad1772347c6908d0b0ad2344a0fec00d03fa0b0e147851124a10a3e2808519256a0c7c99041fd93f226cc39397df0256140428b93210a52179c64d8e85101a144492887e72d161cf427c8d1f1a8d037e07c800f0bb6144479881fd01be0a3c92540df9e62043c00692511cba00fc2ed81bd0136252c27f8327227e02b408181852ae6037c6c041fd8a223cc4087800d24a2176c0de90db0a860d94116913f2496040c4a584ff2e1a209c50788cb257e07f45f3819f0a96203435485f8844313fc3648e4683ff1d5c0ff41e591363cba07cc00f025231da007c129001e03e400680190d62400207cc00f0252003428880190d62402a065d4ef26010066099957f003102ce3b7873d1a8e27cc3ab937c801f04a400680b3001e4a2c7ff8f4f0a321b7449f957f02660124087852b09ee47bc6ec812325fa0b742e5824d29aa0abc90f826f17b9003e059800f026607b4091957f001a50e497e82dd02a60bcc07c9515019613dc49f833f252103e65c18f5b1e463c5476f86dd0716150c1108b63130a2dea065cb832872054c2ed8ddd144a28a4a6a851d104e08e45078a330ef610742178a21143e2fa43b1400f816604a475c84ff02523ae4087800d2016176c1938f9f01a2003c51c9004801f021475c8dd31ba2252ca9e81030cba55d4065800f05b503462ed8eb9021e0c9c7cf8085001a402c0918f8b1b3209340b68543045a208c413900511aa283c465894b0206166c95f877b03fa067c3e6854b0d5217e480640b382520cdc28c86dd0a2202ccabf8133127e00fc091809110260b7429584f702a60abc179823901a23b6c7888f1f1e7217fc1c587e310d621c440792c7114e4e24adb95c72d9a0c347a686110db63d4a068c5cb021e3764a8a8a2f1466535433588271456283ca5781df143e1f3421780f8816714440948eb501663ff4064cc9d129102ce0f2851102523ad408780491b960cdc36e8519019238f41b983d701a23f44161960328e6314c18a8fe90ec60dac09a81ff1f364ddc16d919f0a8a02cc2e585df11e61e84801431580863ad46e586dd0a3203241cc800f05da3e6c1b595171072130444c80672b6a09a42a58fbd0746) (ReplayFast.packedGroup 6 0x29b20dec10f0baa06944a494ed03b906de0068b8322ca07f494841b58b3615044fc401b80365d4c08f4151801a3d4408781259ea247c40559220823f01a4072c00d037e144c0068511201502c63f687e914ba0d14534401b80d2003c006801b0162039487d9103215a176c0d0815b1966075c08996512c460be486780732189039600d80b100d2003c006810b01ca145c092811f026a176c64b9165070e3bd209acde31ea1047e041811e824b006c07285170162020c0348123023f588c4d989f90e4e5f7c31040e5801a01a408580b1037603440728123142d0396006806905b6042ca668153019502c6034800d03aa01a40068165032a042c0588a150a2e05940ca94e914b626cc4fc85010e4e04ac4a185490a6617242e085e7024a1eaa058c069001a05940ca81bb01a228da00dc069010a02c400d88fb17b20cea00dc069001a04d412280b100d2003c006810b0476054400d94e908b6286c07285db0a8628a42f38513201606f480740e5a5160b3c800401b810a0ce44d989f90a020394081872704aa047c224845b0a925d9c29b8b050816122c0da89c907960a941f2801b1331054600680690476042c12280b1001e054451184a5036e176c51485e703c506de945900106de3d420a8c58b010a0ce44d989f90a02040c393811f0a92100429b840b02a206dc19a9373113909160588069001e0ce417d8123010a26cc4fc81030e4e047c2a493731679078e289900e837f389c94540e5810a26cc4fc81030e4e047c2a48401140d02c6034800f001a02c447d818917b25334089812301ca04fe87d85112205039619c8331001a03940b6822d16760c3c91340e59ea248848f88049017502c6006806905b6003c0f1810b037e039422f84570892116c0588a291466287c5108a1b0bde1fb438a87b3084e28d2058c1bf01ca116c2248069001e021419c812325360bec58880b101ee05444d989f90072140c39382a90cde1882072c00f00d203940df81e30216003420a8a23094a1274122812b027e285c0d2831b200d04fe096813f2b02288451a875308f6284a122c10b001a27e45138543250e091480040e5837e0034034800f05b6021419c812305f62c444d989f90a021de439397df0a92163429b81510802114ca408621060e17bc19580e4860f0c1c290963b01c90c1e654834085b717542ed9286837f003403481e30476042c0df94e88477111c0b6900083c700340ead0fb0a263e320dfd26b037e26cc4fc872704aa5f7c2a4853713c906fe93580850e9e2c444d989f90a0200e439382550a9214dc503840b08020ffc0df95cf280e22b411d8390826b3e3428a910281a306840d29162819305a40aa8fa080ef05cc2ed810b0a860b6a034c00f0672034403480770192089c19c84d50bce1e7c3a586d914ae34dc99684cf07660f741f48801026a252c44b41358672282c5eb81e306161f0207cc15903aa035619b88648193003c068806901f201dc3a380c903a6020c4a5878d162a043c02c930b14460354b0193db016e2e0c07885df0d9a2b7c27f93be8193003c03480770e8e2c5406440f980ee01a4068800f067204d404181d3044e078458a836501f22b7c04181e10b3a1e3457497d9060e1cf45734365a99a140471097d915ba288c2be8ae6844f146426a83b510821e7c2f382270b850d1e1a18c1a860f3d741a18f528503020c0f0c6d90bce0a0209ac07700d2003c19c8747162a1354064c1352a7a032209ac33903c103e62ef85db1ea503260cc8333148101de00780d100d201dc09a80c9068e043c07c928505b20c1a07cc1bb1e76127c1b281a101f10d962889158868f00ec79d810f030a023c15784ff04e20d1c0339285104e0d865078bc2868f127c08784ff04e2019c414888f19e10cde260819389fe4fc209ac0770192064c27f8134832701dc02c8192826b04d47fe40f980b20ce452e93e501f103260648076865f2c348024077865e0a3c03b432f851e0cba0c9c51303250cbe288818683b30b8c1038097141206140ec41fd8342339a034c0692ea603420c3d5471e9902ae02481fc80d301a4289800f067202ac03485db01a2064c3a397d9065e3ae4806810f09fe09c439e86cf030e2bda197c51100d10c7e27f83268327003c19c85db062a318c07d810f04e2019c41092b1030e25243659004830f0934a399315150e148c54040fb91363ada055c0690a2603442808069001e02ac2888f9f0342056c44d8cb3200a076cbd6900c815727e42a28547030e49ac14783952a7a4ddc1f98db31cea374a034c00f015603ec27c80690a2a3d3c8ad811d83420cba034ceb51f36043c13880692a2d03ee05580d109f2047409a8b9b289a19740c3926b07fa03ea09ac515068d047605580d1030e49ac27c8dcb2a8a3ff4a2680fb0cba0ff2055c0d1001e047409a8fff1d1e3a348ad81932606519441b921f105e02ac0e591ef005e023209ac00f01a2047428a8134862b1464293831f256904d62808f9b1b9637240d09303107a20ec44788e32be23ff4bd69003094a1b346a68fd10156072c3a08fc0823b27e42a289b30e4e140419c80ad030e49ac08e9307080a061c05685190a4e4ad42e586d926fa17bc1ca86e926ee4d7409a8e94860f551c8b042cd94ca148c53442c38342336a102c6cb040909fe98188391076226450788ff0af2))) (q (ReplayFast.packedGroup 6 0x5bf49648ac0819303249c241e580fa006c00681bb01a21de45cb8b9d09d62e620dcc00d1f423e3464b900080fb006c00786550daa146403e80830a1e05bca1c819701be0bfcbd99611020a562a0b7c03f1aae195428c80830a1e1b54aec80df2c2237a439240df8a6a03d203ec00f003606540dc807d01be048c3a3870503ca05bc93641e58daa195407a8533083e18ca06fc6d50caa047c4d9850113f214cc3198ad512fe4aac4c18569131501f600d81bb03720654007807d0246054459c810b021e037c2898eda80fb146436a8655023e1ac401c89b30a0203b44fc86ff124a30ec3a48535262e313c504850f2b160c04209801700fa11b20b7c9390a3219540b7850e837b1bbc6bf85b90b6616dc0e28a55083d05be2d68a4682a306840d28e690a264562082c9251876562207ccd57001d006e007801b01f200fc2548151070a0614a658701299a0414006818703be2a7c0b884ff021e00340b780670056209c1b091de82e3003444d8f5682a3003c07c803f0952006c00681bd0246044ca4481710b16145c48d81e5009213fc0a881fd042e43a48678271093e08b61599562842f0034b86882103ae4ac4a3e921083fb003405f90dd03ae5c320a8c331001a491c93181512442345417e8b5283cb0cc47998f25061e28720b8c00d02e2061c27f81df03ca226c88041e5845a5c340eb8f3a83bf0034931849f04a9075e2ed854302da208c41388d5104a283c2cd80c1085e1dea0dec00f01f200fc254801b010a570407689b313f21404b28811f0c0e19f434086850256277417585370c6617bc1988187037a102c03f828325a60e6c1d89430837b5bf496488070681061e0069247113649320b8c00d1dc23d5c1168f5082df012400697c327c2493440e922681f3006c042800f001a05bc07c858b02e202b428b81030cae06f40c3810f10ad061e007801b02de03e40b880850206145c32b858b015a06f42898171008602140b7800f003603e428b8c190206195c1de800d0b1602b40de87031d26061caba81531b021ef20decc190e0600346eb8dd51d765ee4aba854b290e33e47e381b795ae230a0b8c0f90b16003400d816f001e044c0b8800d088e144c0c3c517123600347a8922109f2009c1259465130e208c4108827248e0c3441795c9141e1b8c04685cb03be0abc24d837482e3145c00681130246400475d8f8d0bb608ec2a1802909f6092c12688231042209c46a95c9141e166c2f3877b0f9a403a0b7c00f010a03e44d985010a2e040c33c852881f73a447498fe481f3006c034c00d00d2551c18d4069801a400444d90068037021400786550daa1464aec850f0b1a01a420a801b1aae00fc625802501ea13a41de8acc81eb585455a8548804b195404285190a1e163ca6e86d5015a0e140c2887301e9006e00d8513001e537432a8519003601a40b9816f01f2176c36a95d91d6e373462386870ed2331ca54882111a6092c2cd8025288103e6a8a851301f503d69a9817b01e901a607c800f0caa021428c86d52bb253740218171256e13dc1de8c470d0e551479d878300d105c602180ad0a321b5404280ed096e140403b83af0776085c24183a28037003c32a851929ba1b540b792b709ee061c00d802712e2535a0b7c5190daa03b425b850100ee04fe1d783bb042e317207cc0f9027e003c32a80850a32143c2c686d52bb25374294926d0bde226c79d87832bc62b3426f8de881f304fc07c8339001e53740b78171007e312c25491d918823ce487184ff006258ca0b8cf4d1e762ea40878bd9243a02ac8f6416f827e03e400786550a32537436a852909ee006caa28f4d04e212aa09fc00f0caa021428c850f0b1a047e4d989f90c0e152207cc00f01f2335ca4480be81f303e400794dd023e04fc79d816f2a2a08b476c413f801e195404285190a1e163436a95d929ba04fc0908c472dee093a09fc00f0caa021428c850f0b1a1b54aec94dd0242311cb7b81712a2a079208fc0f9001e537408f8f3b02de545479c411f801e195404285190a1e163436a95d929ba048462392e52dee0abc7968fdd2486435c0248c8081f3003c09080778caa146436a95d9188e26ca034c5ef24d9006eaa28ffc801f003400780690036047c03b813f03ae06f40db80f90bb614448b28f5b03bb043c18f40f98b3a127c0068f5122ba2c2408780f8836f127c0db851104a906f600780690036047c03b813f03ae0034a668153037a16740df85db0a220b0c8b241bf893e00348ae8b0904fd06f608f94cd02a601a4007801b00ee075c00680d105b64dac43092b1260104fe03b811f003601a40078339001a065ca668113024604fc24f81bf03fa2cfc26a88410bce2ce45a281a10bb6457209fc00d24c6452c64b90e880ef047c041801b00ee00ec0c2808f027e145c2c5810316da0a7ca1e413f848a003c0ee849f00d2003412a85111eb606f4948407780d2003409f800f00d20774122800d022601dc9458f5b01ab03545e1407783ba003c034824503fa162c0068113093e006c03b8f51005200347a8851702460ce451184d50bce398c3f584f90b8a09c40cf8bbc83fb127c006813f04aa01dc0fe4255801a3d440de9286848b047c03494cd030a04420fec22d2521078e28890fa83bb006c03481d7801a50cc93141d586720cc424f8ef51e4a0c3c78441bf82d6) (q (ReplayFast.packedGroup 6 0x45427f8c4b2912047401f80490daa195428c916b22da52a413897731042575c41b940500062144858884b004a1c7c8b7413f827e045427f804901a2195428c86d52bb2003c93680eb29522084b329405028a144c7d28f7b0c160b8438189470d0d05167d793e9231904fe08a84ff01a21b5432a8519001e04fc4b89664827f51dc2ab8fa4822b034432a85190daa5764059800f1b1204fc041850f09f2045477c82eb16364a9c6238f01190611ca08ac13f0166003c0688c4b1dee522477d826d09f20144a3e8c6910721b3c44c8f072b6e04d478040f9896a0514bea40d181f2034425a97d50cc2020c0598519001e13e40ac8049028a0a1408a91ad232245dc2358225005648c45de88291042067c44792b1258e52a495d8fed09e256d435d86d9061a46cc308854b06b246e460685b70bb2582c1738c24822b02cc07c80d12faa12d40a28159001e13e43308511009204ec8b9918d005617fc16486cb278e476cb48882310520804186821510da223c153811505ce46620a2c661010600fc1de82e32676081c9e7809706521d940a28411089a36d412483d905121814306942500ae0e0c29a85391475034607c80b3001e13e40ac804901a246b48c18171232255fc09992fd287245dc23581ed21723774179815300ca150c5c1882307162eda0b8c00f009213e413882252ee60c3c41c969111321b3c7f691b9026a46ca068c1590092003c05984f901f205c406885110239034609992fd055e14448bf91731bb2034413785ff258905c600784f902b203e4abf851102e105f63138d46826b1b6409a4171a2fe46340248271061e1b2c5698353110e222c95884c12aa6018a0acc00f01662be477f413f8166003c75485131dfd04d628c879f0bce0dc208ec00f22fe3bfc8c68b7d22e502ce4d9850113f21ac4393811d0cc25f5429a854901661b54076813f0a321b54aec89f90a6a14044d98d790ebe2492059c9f913661c9c08e97d50a6a152433080870a821ac428080390a32003c07c828f299a5944b119321261a167408d97ad0b6e054c486852900da0abc03f96b30d7209a418681590d76172c09a80b30b36144446c91b9111e582c1a84159a35a46648d884f927aa22c208ecd570d62140407c811d1b162d6a08ec5010a3203e4294806f0d760a3cbd696b32642172cb2882af0106252c4fc94cd121a054c2ce89b30e4e15042fe86b1001e09dc17c86050a92250c55286330d461724352819f023a02cc09a859b11b2234c2e392b10cee33d4ae84135868e0d0c8dc40b39caa02ca08ec00f22fe46b48c691b123320c3c39e93d519bd02ce74291910166203207cc00f041a03e207dd50903b103e663d8fae81ab0d4c443888b25621304aa995d681a33bfc08690b68163029c27c8d24813f1b74402407d89f215ca034c6dd0a55006e007857708e5003e006800f003601f407c8069013e212ca4480b10b3a034406a85db03ba522442580830e0600346cd8d9d0306075206ad48910960034923926302b206fa068d15d1dea452c8a080cf821e0352058c00d2912212c16d818703be05c408784ff064e226c8b1409f803603e4034811d001a3e8475d8135200101a603e8043001e03e400d800d00d2020c42595c1299a26cc28080ed13f2594471080cf13ba23e403f85450d021a142058331050614a41db83af0762269428b952318ce03440c385ef0ece02c452c4069801e01f438180f9003600344d9850101da27e42a2817d00d2145c5ba81bd03420714289850116ea03b407d91f1248e4a3c04382c70d9e129468a809e838b14045ba97d9001a375c6ea8fe3201e3f9439e80870cca27fc4eb41bd9c1e38447d0914122d24494aa587fb0d9e09b43dc913282fb01f4007801b01f227e42a285011366010c00684b70a2e01b40dd80d10aaa299c52f84eb14c504d608782d881f3003c9368135001e195428c86d52bb201f42f3870301f2020c4258133129616dc3c5817d04c6562c34382eb2eea461a07cc00f026a179c03e870501f2146436a8655003606f42d782630d5e165430e92e50d0e1bbc0c682f5050a12620dec5e70e0a146436a86552b0e07f4972868703ca071419981bc83fb1804ac3801d00861c0c32a85190daa576495b84db124e1e942d997b92eaa57520e2c2f508ba032c0e241e58192066209ac0f9001e01f400d8135037349b40a8c5190caa020c28786d52bb20e343818133109600ec1de8d7f18b2251c62883d12b160bac0a8825f268d054635786b30fae3164130825d18a2008a09ac00f24da003c03e80430e06006c0dd80f90caa146436a95d902a217bc49d850f077a0e346bf879b0fca55d43848a6b14c214e42af8a62822726044c1855f1315032e28c86d50caa16c42dc850f122a05f2064c6d50caa4b94233868680fb006c007800d00fa03240a981b903ca048c089819705fe032c09a90fb215a3b842ed8de0826b145c041803f077a0034a4481350bb6325c7088ef5228213fc0c98c43047a20848b492a72da9032e00680d105b6032a0eacf3303aa3cfa0f2c1b90192006c00797b1032d06e6064801b03290326a1c807d0192006c0dc811d8a2600348ae811d1ea1032600d807d001a0324007811f1366140407689f92cba14cc0dc81e50a2e2dd44be92ab03fa085e28990fa83fb032408581fd16822d242b48b4283fb) (ReplayFast.packedGroup 6 0x4740ae827101fd05767ae8edf1e2a1dcc2ec838b19d9047627c90db23a23cc489f80511ca5014e3c68b8328e204740ae80530ee65faa029d10500a6459a0aec78d170620349028d1f227e176467d411d9e623c8c7ae8c8d1de50206007928d21f23d3c92284a1021a1cf40408a3081b3003c00d8519027e2474094930f025e1e340598b83007e4d3ca1c811d02760a540ae80d8827f4c3c09f889c82bb003c0ae87730bb21284b41415da526528c882413fa5fa50e44d98501264208d40f7413b923a04bc3c68b83007e4d3ca1c8519261e020cabf84b50dba1ac4715852b02e207c4554821882534aac7429610823b4a149468a9d22b50366123924a8167144400d800f261e02cc44e891d01b20ce4142813b023a17a409492ab01fd04a6b088e8501fd0476059800f0036036419c8beb2faa00fc9a7930f023a334a06cc01b0166003c987812f0542146411c889d123a036406882851a3e02fc09d813f2399036600d80b3001e4c3c09782a12872146411c889d007e4d3c48e811d2c224c1431e85412fbe4aac09480d90a561b741428d1f017e04ec09fc23f21ad036627c800f0b9607c4291811504321eb41df8d7b01b104a678883d52399047600d800f01664c3c44e84f9287214640978239007e4d3c48e8083167a0f3474285912faa2fac36e81710a562aa42e581f10432045694497cf22bd035613880d4819b063c38740b38036003c48e8519010655fc01e93131ca25a24b45934f055e51c406685110f1a054c007930f022a0474094965b2f6e1aec09f815d24461cf4059415d861e013c87e8b811ea504fe854912d17da3bba094c153001e04a409f87710942013c90e85d30e7a359c0f88d20809f0fdc02788a3157904fe94490fd2446069c05383f7026e4f044904129a2be45643b884a10ba61cf469093b11acd0476007930f01e2482c87191470d9a0c3c05387311e765edc5c08f38822b1e3405f8d1f1996340489d83f7240102361fb812880a709c404e404f861e013a00dc1bf02c20474013804900a6003c2f4801b09f206f428d8271134e208c4148821105e206c95892c7026a04fca3e92bb2b8e04542848589061a5e34308873d0d9e57ac32985fd0a26456c90f979f13fa2e0cb1c81cb011a057463c90f8837f0474029800f0036034454b411d82c2014c00785e9003613e40de80d11fc23e7c1388135201a346c3678fff0bb2027408e8f8b2fb2099a0b0c053001e5edc00d8df91d710456289928c8037145400d40b38ee22cca00dc16100a6003cbdb85e901a202cc0e28a9b0d9a318c02882710e7a035408a8fd100365f640668f871f8203ce08682208037014c04386610c66046cbea8271001e06f406885e92f6e06fc6e48dcb15120a1400d8045284a2eec7c380f3021a28c20dfc51b01d652a46b185bb104235642b38192822b1dbc2ec811482c307140df40ff95022a242b785650af629f453f89eb1431006e02182850e0e0f645dd9425003655d407f86a71aed0276086816101390716029800f2f6e318c09a40d5856e0352059c053001e5edc05941bf8a22400a0dec5e90a3602140d7858b2a7a56cc4a587a701fa5c5a09fc4fb2b9102762a1866680a7014c197809d00a606f427f800f123a04fc2898c8322b504fe0138513001e4a347f68901294622fc08390f9119604fa0dec09d09fe02747f688bf11961534029800f123a3ffc80697d10f2201f47cf8107021a15046058f8a813b014c007809d1eaa140448e9293030f1cf427c96b4813b014c007809d1bf2153428089f90ef217ca04eceb9136614044fc891d1d0a1de44e0900c80a7145402940558072140444e97bf158e04644bd807f002e0154141850f07be5bbc1c640538a223ff428c8053001e061c75a804918c63f7436582710a9a3fb464194a31182230c7cd8f87111e20ac41f808502fe02b4021923103265dcc04e8fc1020e3f4418692f926c6574c33089fb16ba1de47f481ff04620d6463784351759061e28089f9123a5acc801873d0ef21f7a029c51100a5060e36e85190cc20c8c0c18c3d278a17dc21d82ac83071b7428c97d5064630f41c68aad04b60dda0b8cd7b281105662ff826f057a4b12029c515001e146436e86b10a5224747fe8eb50a5613dc80180490b965f3c39e8fed1f36014c45f8107021a232c7c3813f80fa010cb29411d98ea4bec6b141159632072458b40d5861e0352068c6dd2cb502ce2888eb4803750a43df400f801a003c00d8e251c4602cc08a8fb5010652248c9811d1e0a13fc13880d10e06212c04991790056243c5de9185070a060c4dc91b481a3003400d800f016604547da948923260474782827109fe46bc85d9697294603444118821236a1b3c412851723761be42f38b06823b003400d800f016604547da94892326020c7118e25136614044fc80ed027a59448c28331123e0c3c03884f9236a1de43684115801e003400d881481a3003c00d800d1e0a01248d790bb02463864a519405049a46d441188210b96145c41295c90df218a2059c00f001a006c8db8511235d006e06886550a321b54aec80b3022a13fc09f8083007e5224625850f050a04741758b1b2ebe562c953946d0c02311c3ab81051afe1c2400d87dd0fc214d429c9600823b034408a84ff00921b5432a8519023a05164b892f2823b02cc068813f001e))))) (q (q (q (ReplayFast.packedGroup 6 0x322070c00d22a62e0c0f081a1022a4a02064d54f019102f62889214815b00ec0418519030a02b42c58a830206074ca9e94cd011e053c32e844b01c251cc10880bc822b2c4c9804113801a49d45c18cb122a501060208085077a1b5432a95d9008205fc05681ad02265bbca5d876304b20e5caa1923708c208ac2fd861703565052089d5d9028e5be4a80826281ef13f45de40e9aac220f2072c2712ac50096425803b198a0bf401240c98daa4b949ab958a80fb042401380492fde01f427940b18ba2593a03ec5cb09ee1d22031c53d031e025a00dc6cb1105004625286cd16d22d1c5c7845f1bd5003e2888ff6801b006c289801b00fa01240068011019202c427f802701ca09c40318821258e4ac400780e90a2e17a47488e932576571cae48d150c22552c2c48c35284d03a600d807d0092003400884ff004e039413880e900c50396006801101ca341c00d40e58036144c06486e3001e0ce409080b101ca058c4e8807d00b20044006828701d3258c94340e5801a004400d85131d2503662f48cba8163006c008800d042e003400880c9003601f405880e500b2361c32d80870112144c06c924723e2040c16381650ea10396006801100fa13fc058801b00920394a0285131042491c64f922081cb02c400d807d004e004400690dd219e382c9e340b18192003c4e8807d0036004400680d9042d01f600d8011001a215c27c800d0022006c064800f2f6e14042d189f90ef25acc289928719164a3a00dc00f01d24c3c0068011019202c402c8dd71baa13fc03e8fe304e201240728fc7050a243c918893d1fae208432d92c709e2006c308881f00e25f6411b40e5801e03a4987800d0022032405880591bae01f47f182710e06012430582e11b0e3fbc1988fd713fe0acc5588a732d2218dc9698ab680fb02c4008800d001e03a498780c909fe37546eb87030086039402c86e313a2058c803801b136a1534be888bf201e3e84465879119a201f2074c0e50162012402c80c90022003c00680e9291200fc049812f291a4d3c27f82851b820cc407b82710526575c1878823219e471c626921081ef43748e980bf1ca64502074c0e5001a00447c680b10092032400784fb2946501480388230a2e17a440f882509261be47d040e58022003c006811301620324074948901260392074c011001a4002058c0c90022003c00680b1261e3aec28089f92f6e168c3bc92ab01d102c6006800f0022032407b80b11d763b8478b803f025e52349a78f3f1e4a2fbc77a40b1816200340078011019226cc28089f92f6e168c3bc92ab02561ea4074812f299a5e2c97e89dd28d607c43408219252a441c449916881d303a480340b1801a003c00880b102274c3c80040b18022003c00680b12f6e3d42058c00d001e00447a8900121f65334bc58153016103de04980ed1d7503a62a689bf201d039602c80c90022003487d924720020434a46812481c7082c03a40c98022003c00680c9007e038c987934f2206459494580e51eb6012437c864b108e4a444138831095d039600880e3001a003c064928b007e4d3c8b2930f22065edc449929081c70324008800f001a4c3c0f180c9007e003c4b2934f01ca12bc27b965b0d76038c288810d00920044006915d24c6367c8f8957f1ca2491c06a922081c7003c07297b70022003407140e5801e032401f934f261e003400880e5220242b463f90fa81cb032401f800f0122054c9a7851101630044006928701624572071c5111ea10366008800d0a26528c94340c98022039200dc011001a56dc8034011801e006c32a86d50a320044041965b07ea050c0ae401180360044007926d0daa19542f687188023006c008926c81671b5432a85192bb2137c63040238dfa1d546bf4011801e006c32a86d50a3200442f485ed002604144a889550c6e255a009c013256d007e28c86d50caa2682009c5ed0daa17a432a85190a1e06cc082801301921bbc6bf861d077e5622009c6550daa14642f485ed0a1e0414972801f036617dc28087570046004a00fc45508ba007a011c0df28d64fdc26e8c5108c622d412f80e101ee015a009c0230bda17a428c86d50caa0414972811d0a02509c27480b30026165c1318d7f0dde0e34174938f0291008e2f685190daa17a432a810525ca1404a3b817105ea562400fc6ef1afd004600d926d00364adc00f81610036003c2f685e90caa1b54343958b0a32140426d892518764fb43d686ff0aaa00440f880d88023004400e800f022612c401180e901c6216c1a64023810a0c944aa936712ad007e0b08085003a006c00785ed0bd2172c36a86550d0e182cac58519096e24fc0b882f5124a13dc26d87ad0dfe155400f895903e227b408a851320125f3c7d1401f810a007c008801700461c4408941618036003c2f685e90daa19540aec6870a3226820a1d7910daa14641fa86412cb64c3c04186550eae28049ab88730a3e4b949a781812f160bdc0098127029202cc0bd89670b2d014e0298704824f1234196411d88a224a42cb40ffa62a30a206cc9ed14a502ceac48cc307820ec409381f481031cf43678c868047066c042850f0286008a029c7810a321b5432a87dd260e165c1318c648037003c00d808301664c3c28c891d007e50e4097934f17061e34094813f09f203642f480d10102014c72882a1050a) (ReplayFast.packedGroup 6 0x49dc750923882eb00342f485170b1606bc4e880d90b8a244c91c40e3810a146436a86550a1e311c06f84e080eb074c0ba8075105a4b1c01681cb256e1adc071417580ea20b4958802d039617a44e88749001a02f4a1a809880eb01d401681cb001a144c703914f293a338c8f19273058e274491c4171801a49d2016c02d03a503a6006809881c70034071927c80d3146403440e399c64552016c1b109ee003407186e313a200b407494870c1635bc178821d0152031ca3c81c90e461d5c2d492830f16130c31d402d81c6274437181cb00b202e401685190caa24740b880eb0f5a2aa436b89ac805b072c016800d23d25994137847f10460c344178c03194a496a071c1cb017200340ba81d927f6208c410882f256207bc91f91e92ee60b1c65292191c0e038c92d41ef8daa146432a84aa83b309c413791ca82eb0164016800d02ea48fc6c393c71c1648620bac00d0daa146432a818d187252a425582af105a09c470381750ce906c627b81cb03621a4402c800d0a625cfc3c491cb1b0e47fa0d8c6910396003437181b109a251ecb9f85a705e246fa0d8c9d10dc6072c02480590cb635bc16f81b1155e25048758719061a4b8c41c84c107f6269a0e5c1450a0207640e981451aae12bc2d181cb03de26cc303965d001a07d41c092d683eb00340f9c51324e507be0e581d3028a14a4282868b001a02e46ab84af0b4614b40f785072d6603b44fc8039023e14dc0f9821925ad07ce0f9807f120a0f9424141ef8f521bfc08f41e58b46355cb5989b30d8a078eb2e81de839705140e981d90263168cb5986e3095e355c00689b301da27e4b2e86810cf219fc3bc8131039620343ca861506922cac59387cb29ea2b8a098c9b32cba00341898131053247ac18482b129a2486a098c1e314960b1c547813113e9078e5598b27165204c43da8b2a83bf28fc59686311649077628085a31366181c01c89f901da0b7c08b8f352dce1024a3541d9801a05140e98d57013107563718c0283a7003428a811483975edc91d41c5801a3d1a002c271038a001492b41c586221b14138835324ae222c004884c837f13044229148837b09ac01584c110de253c91841b382aa068c59c4183801a23120a2c00d0fa104ee074800d00aa1b743588519033601240c1893f09ee04ec32a9489028a3efa09dc00d00aa24747fb81290275060e00680550d62066c02480e90672048436e851903661954a4495d91f7e3fd47d681831fe600ac66694e304de3f3c7c288372c66010c27b886d09c6149427285450bde17f46a9835d05723f9a0d9c00d00aa1ac40cd927b1fee469493a8133199a43c20cdcf4729123aca074c00d00aa51dcabf811d1fed035e28c866106461b7435980d70bee2b3c4ef40d5801a49cc4a491a080ab145400dc0d5003619a4006805501d2146c0cd803f096a06cc142812b037a596c4b286d9047206fa0dec51100aa06cc00d819b096a03a4330808702060354334800d23c63d0c8d0914f1c3643b4a5e822724aa0a0424f81bd040906ce00d819b096a00fc074851b00aa0354334800d23963cac142826f0366596c98789650db243541508675047206f411f41b381aa006c0cd84b5001a472c02a8f2b0cc2021c074826f0bfe00ac0819139247219a48c58e1b03424354a5e82270cea0b4c140877511ee59ec40640e980aa035400d8669001a14640cd803f096a06cc0748965123a08e4142812b037f2a2c0dec66913622f2493c40e9801a03a4288927281d306cc00d84b501aa00340de81bf03760c746d2883710a20a1409580e9297a0b9c60382c916be45c20dfc1b3037a006c06a800d11f604ac074c511001a478c8d0925505921b2c4a4849f01d106ce00d84b5001a144491c4183801a3fcc7fa85190cc20c8c36e86b50f2601747d680b1923a060a02ec1a50162252202ac0d5003619840d9851b00aa1bac37b95d90fce26ca02ac01b0cc2021c0d9851b01aa19a400681bf06725f544d9850113f20154081872712865eb4bec80db00ba588c99082270b6e031496d41bf8cc2021c28d81210d625f544d9850113f218cc08d8fdb0e4e5eb43849623264208e468f85f10b5a0d220d9c0d50cd21ac402a828e81ab145406a416782ce31f206ac01b001a394402e401b8a2a006a05ec00d2d8501ce2a284e280ab1464bdb80548037006c00680d5017a06cc0df8511001a01cc91c41bf801a06b20dec00d1bfd06ce00686b125fa0abc6ff86fb035b14448f1419b801a017206ac00d00363efc7e780d500e63f6a06ac00d00363efc7e782bd04061ac4aab8eb2812300347a597ad09ee04d2027d57f008a0a3c4d9850113f2594403697ad0731006e288801b02fe01140068965269e0244abf8813123a453c0a9921524724954157804f24f1006e006801b09ee05fcabf80d50355006e00d851b0a4e006c00685e724f23fcc8d092150d9255fc91c82b7061e12945bb40d58336485436580d4833714040cd41ab801a48e20cdc00d1e8505ee00690d52476462c5fc8f2a803700340bd9239051e3d0c00d921482ff00347f9417b801a55fc7f9401b856e006a0b2c339024205740b0c2f525c9057632a95d9188d053e0cb8b9282930624a664147801a3d147768f3719623d0a095c27104da3c3a092c51906be52a208ec00d022b144c93a40c98cc21b54baf82eb2bb2)) (q (ReplayFast.packedGroup 6 0x1d64a9d402d830234ea00ac02d001a23c4289807d03a601d43718077002a01a428b8073001a39c4739914f0b160b5490a827502c6478a03ec02d001a144c876800d002a01a40e9807513a21b8c03b8e711ce64684a8b88390982058cb3291e280eb01f403b8073001a144c03a923880fb05d40e9801500d20034043865b020623a403b81d3002a01a428b80730d2200b4006807d2a2e055c41b882f0a26381c8769239058e07248f1407d802a01a403e85e90a2601dc0e9801500d2145c0398691005a00348769239039224448f14077802a051203ac2b50b3101ce00680e900aa0454074801500e651dc00685131e86478c27e826f00e901ce05e80e900aa003408a807301d24adc27b827100eb07bc0744073802a01cc03480e900aa003477e81c51e56024493680cb0daa53743678a6903423bb2039c015001a1f44289801500d217a4074800d00e61d2427b819c80e703a402a8170806b010c0398d78802f5ac40fc4015802a01dc00686b1013100563488077001a02a401a8117136627e4280965d002e059468e827b00fe0054710963b01ba09041768ac10a2a5c1200bc0a9006a26cc2fe8501002e00bc15d94a710fa21bcab3826900f6011c03a4117815201dc00b800d08de1404bdb811912f658fc4e1804703e6045c8f5850b22ad045e054850112f6011c03b800d08de04644e18017062e1e5408b88590b96173c28a852d026249d208bc00d223e1b0c34f4017815201dc006801708de046408b96bc82331404b1f869113665974bdb833902420f0c39a8e771d0e3c343719082822f26cc4fc854708de5ed408c850100fe58fc3a196bb12f65edc01a86910672048408b933703ba0c844d483cd0f1a0a9c3d48369043220ca00bc50113f2047403b818307de05d400b827c82cb003407688c4823b02a44fc85450a8e01dc4d983390242047425b86e30c02145c296877902ca17bc64a952308561e741d884bb260e18fa08ec2130d2202a401a80771366597400697bf158e17d408e85170a52052c74281ad06c60da4153872e835b00d403d807f002e388408189f715810476054803504262b1c37b89b3079a04744fc85470d2201dcb2e8339024202243bc8c9508560ec498381ad0dca17bc3c387a90e260704259836d0916121c0fb92f11581070600680c5106506b634881e2823b02a44fc85450a8e01dc4d9833902421aec35e852d0a52145c3bc85ef192a059421583b109764c1c08e95230f3a2ffa0b2c00d035902a603b8691005a00344d989f90a02597430a8af30a2a0b5c878931f0dc62c9c32181de80ef059400681c10a0201dcbdb927d00aa4adc93d4077805a05940e08089001a14044d989f90e4e074c30080a921e6380487790b50daa19543a480771086032c8538195095902a60068d571d0239fc0548fe524f906be00681ae839700348d28055234d070600696c302ca07040e941c9899607aa0e0c02d001a140407681c121de42fc28b89430562246c86441c193660c4c348800d2cba144c9398e711ce63f9430a866513a505960b280bc8363003402a8d57247906be879805521e1059628981650b3a00b400681af0a2a49d48d08501026207920d7c9b30a0200348769277234201544bd95cb24ea005c00f41658b3a00b400681c302ca03a402a811d0a0226cc36a86550e92180428990ed0a3257644fc89b31ce217bcaba879b124d05960e9800d02ca144c13680ed23c50596362874d107a223c18981a5001a55945f98357055e0b1c16584a501da47ac8df91d70dbe196c19e4069801a1f440e9816500d25cfc0c14165a93a4b8403481650d2200340d78d8709ee0034210878923fd06be3718163035b144c7394165805a00344784069828a03a400681f30a2605940348027001a453ca2d8839098202169e39665247251dc8f140698a3201a40b286d50caa5764016800d010a143c2c6858f0a2639c4876815d1af21a1c27b801325de06760f782712471059602a811c80d3015408e8069256e13dc05e827103dd01a628c80690daa003419c947702ca060c33a819d105a4ac428980d4833b0b442898e3f234101a6044800d13ee06740dd800d063a19540348a370bde20440cc419d801a0c7401380bd256e09c465b4175801a5af20a6c1ad23cd047e2eb81c080fb003471a402d80fa144c01680e3801a468203ec07d0d22038c05c800d023e144c0a681750dc61b947a185012d66227413d830882eb05d42808f4282eb145c294414daa4201f208fc07d01c600b400680510a2649cca718c81106e1454417811d023e49544b995211e85047e15f8ca5242a35bc8f1407d81c6047c0748169001a01543588145023a01f40f9411f81d201540ce800d023e537408a411f801a23a2071c11f001a026407180bc823f015408e8169005a02e404486d50caa02f40ba8195035e053428089b3023e2dd47428633131225fc321898a829b02e40d781950daa1d1c95b814d12721c140598a50835f0654006831d037628da0bac519005a195436a80b9001a0214287858d01be047ca43812302560a14bbd814481c70c4c362896d257501d618b92df294d00b628a8075005a072c02480b9001a144c73992751ce2038c93b817524e606bcb1f86e324f21e5436194fd1662126c9ba95a70f8d06be0068513039600b403a9275017239c473980e3001a) (q (ReplayFast.packedGroup 6 0xc0c0c480728123005c027800f001a024401987f916f201d48eb409185623c3a039cb79223d01a6288927e809f01a4007801703860054006807301260244348801b035e454c70d804f03890246006800f002e070c03980930222029a039c00f0126144400b800f2afe09dca84800d247a2e0c7a3849f04e20124116921701f23a8493f4069801e00f4abf8017001a2f642888069030a09dc04b94cb011e3d1c90b923d17060abc024849f01c901a6288800f17b255fc00680bd00d2312c90b8073247901a60078bd9017a1444048807300d102f6728800e814f1444878927f2a423d1a048c00d002e4324028921901da548478e4069801a003cabf923f00d20a8ca4e4069801e55fc006923f00d248f2039c00d0122029c92d86c500e5029e03a801681230c3c00b81c3001e00343488c4b009e06bc5c18f4703da00a424f82b3009209c49cc805e80a300342889216808305cc0b690e0802f144400b804100a2003c00694890122469c8c585190daa19546258d5722e23bf472c812b00561212048c00f007e00349878093269e259447c807d21e647a48aa925b176a486203ed30f0106050c28c86d50caa05bc48e89a10d0d01060288017001e00340e5927f261e1464878891d007e04bc97e813f0f1a4a049a78b83055e3d1c4d891530082479c150838b176a09bc6249217096a0a12020c00d1e8e0144007957f01f248f490b84a101c9005e007800d00a2005c8d2930f21e200fc097934f1706454c05380412afe394491e842d242d0106006800f007e4d3c8a992fd055e04bc5c1930f21e2479c44e8bb51e8e485c2cc82dd2479005e30a8051001e0034a44801723161b140208e592d6d0106a44918b027a03b48be859322e1005e0079489007e1a44006930f012652349a7896518224bf419882af002e1b14189859919aa1b7c34086831366336479b87731e95005e05f90d5239647fc5da913880275224007c015001a003c00a800d00fa146436a86550026005c2f497b701b23acc27b8135024a0dac41096651f7e0634a43860b1245005e00a800d00fa004ca6e8f99002e3f6c36a8fad03421d1c95a926d1ff6172c06586cf0599004e03e8d57001a005403e8ff50caa1b5428c8eb300263eb402e83150f2613dc0754013802a003400b807d1fb63acc13880490caa1b5428c80130e9213dca548821102e48c403380291f7e041c7c2818d0d1201047f38fcf1f320fdc0b34013802a00347ed8eb30daa17b47fd86cf0026182c11440138caa1b5400a800d25ca1a1c15780131106021c7e740738c2a01ca03ec015001a024400b8fdb00fa3f3c00a800d13463acc07682b11f7d01f60068015002e3f6c04880dd0cb6021c006801500fa3fd46e38dc3013301c44d9407d801a005404c8fbf002e3f6c048807d05623f3a03ec015001a005c7ed80991f7e09b404883131b8e370c03e859d0cb60ba405088eb1ff61e542e780bd1d6600e44d9850100da014430a908310b235842908c471f3102f602c82851519026600a800d002e3f6c03e809109a602f203ec017002a00347ed809900fa024400a800d1ff6005400680c701bb3a8475940c78a02168a05ec0ed1f9e268c75940998122005400687950b9e026418986c7018e3f9a04cc017002a00347ed407d8122005c05e8099002a00340508ffb00fa06940488017002a00340fc88e7107e1d347ed40a18dbe0282063d6a910ee24ca05ec015001a3f6c7d688dd1fcd02a6b2e83188143196c174833c8133024400b8015001a3f6c7d68fcf0e9a20f4484855c812300540068ff8804332cc0ed4017802a19a400680171ff21ac40cd94771f7e09bc01580211f5a04eca6e8f99034203da010c015001a005c7fc80d10275005e006801501423acc0488ff51b8e370c01080170dc602647d68ccd12923e1441c8163098259947df4099801a00547fa86910d6e599c30a8ffb0bda031c9778fbf0a0a0262050c015001a02447fa805100420c5c34886e30c2a03b44d984b70a023efcb2e86070a0a026427a80a911024ab441e89030142169435040a98a0a0054006942b16020abc7f389e710220e047fd4099862e005400688bb11824ab44848b010d3a3f9c36188111ff5024600a800d0a2e024425b8eb281231ab4010c017002a00347e740178dc61dfc010878305be024456c820f002e0ccc0cc877d24e21c8432d975b010e1a4400a800d1f5a371c7cc8709034218cc0dd8ff5173e17440e387e117462abc3498b9c81231a44bad865b05be1b8c3bf80210f06024419c800d0cea05cc00a808702063fd42e88aaf034a01446e3877d0ed2185404c8eb3015220dc45d88df014259d42d5830d0d2e13dca4d837518425aec01a81e6815323540da409989fa4e8a048c01700fb00540068fac804349c432d975b010e00540068dc7004201c47fa4021802a005c0068fad1ff6177416f86910dc616743ca88eb0bde1b0c6b240178dc61dfc938872105be196cbad8691002a00344e8807d1fea014400b830d1a7207544854017801a00547fd85cf1b8e02441558021041e21647cc962d033e005cae84091801a00547fd83f30eb61e2c2008f99034e56fc42c95a311bd01f64e882df0dc61dfc93887210ad64b4c3704077a72235c43844075861e4aec41c889900a20acc24f956316ee191c3174073862e5474a9d4069862e) (ReplayFast.packedGroup 6 0x146432a86d5010a13f44b84041809e010400f801b0042000c006805106262d5ca1a8109107a223c04b90ed10964952028c01b003e522400181aa809f000c00692768083000c0068041009e49dc00d807d003d013e00180e28083000c00a808a806b52bca488e0c8043005c00d8093003f000c0b8401b800600540bf4017800600348f1401380925fbc08484f72da213ca007c5ff1151000e00b800f001a000c0098133003648fc00f8f49299a5a64ba9815322aa496c0d08cb1196649f4b1e85170b964c8200fc003001a006c034800f002600ec001800d0036007c8aa8185011e04cc91f804f23d20bac5b09218803f005c0d08003001a003c0098133003648fc02791e904d600ac07b401b801e004c01d80830a32006c6ab86550daa212caec801f12960ef401a872509ee5844343813528d5007e00f800f0026006c4258d57002e070c0128133001a051c795401f80361b5428c8655002e070c00780130266355c01281510e9213dc006831d27461844359830d2952221c041850f071a35fc3c9884b009e017479d91e524762a4c1a7401b802a006c00780130266013c00b81c3001a479c91e801f051e49ec53b81c50ba2252441d8b61141e485cb1e829a803f005c00780130266005400d81c30106007cb2894cd2d325d4c3a396ad01c1007e00a801b001a003c73c8013026600ec00b923d1cf6013c0e2801f2f5a1394ad89281167a1c9c9bb915302b60684010401f8092005400d800d001e004c00b804f23ce070c27b92f3015a2084bf191528027000c02780170386003c00a800d0026048c028801b003e06bc0e291e703da333470d8049005649ec8a9953d242e080c05d923d0dba24fc97e8a2f09ee0abc5ed970c803f003c028803f0a32004c02780170386020c006865502de1b54a4495d90a1e0a1406f95b12c2213dc1de801f2a4e05ecbd9831d037604ac020814e80a3004c001800f001a43cc7a4805100e6522491f4073801a000c00b8ccd24fa0124084804f23d2003c041826b0156088c90c88210cb64ac408194e722a9014600b8013000600347a4804921e6042402791e9001e014491f826b0156088c90c88231042209443692b129ce455401f89751c6501460068003002e004c7a490f3199a49f40e1833f001d004e0078019001e000cb2894cd00a201cc00b800d0026024492d809b027a01d490c409b8006003400980690123005c0e1800f1aae0e7c1474073801a0bfc0c4915300aa4552028c00f0006005c0e1812d04a22fdc0d74013801a06c491f4003801e004c0968017038601cc00b80130342056c0968691009e070c0078083001a144465980510006026c727923d1e560124a8b952f1d0604e441b90d501460fcc46a88510076212c33a89cb28be20348ff86df0cb60bac56c8297039a0dfc10783350ed21e043be83b12c061c240e7863301ce48ec2a085d10b35000e00980170342056c659804f001e020c006954103b620dc4288091000632c4a2f80a71c5e38b48f591bf23ca1b7c32d80711635029e00b8003001a013c00981a12a8220f4447831300a204ac1a74003801a003c02780170026056c0d08cb303b6550441b92ad10a2515c04880a7026e000c00580a31c820fcc4368051025a1a440e18f3723ae4384078826b0e1648cc01d86df09ee482458d8b7505d60a5c0e685fd037628f44e4821f181e0d2c60440a7909642fc87a923301424322048c013002e0684aa0883710a2515c95680510a22013c007800d23ce43c47a39233014e0a6c90b40518026005c0d0815b19661444096804f001e003402883132a82076c41b883d10a2223ca2b809123ce4a0487897531706044cb51810124f5024600b801303420144aa08837255a003cb2882af02b6214409b800b25a20c4c0968691001a5ec409e920906620742028c00f2ca20abc00b80130a220684027800d239648f4182813d23fd004e028800d002644e400796990026014400b81c3001a02447958cfd01790246028800d009e004c8e58091001e594409e82af2a3e47fa05ec017001a014400990d52272024434881c3001e016466681232476145c2c5895f066247fc18b8a1c8027004c048c051009e005c0e1800f001a024428891e7247a04ccb9c90f10cea0e2c05e81ed02460a8450f40bd8032003a048c051002e070c007800d227201ce09984bc80a3003404880510a22454a028c09100e6013c007800d00a2029c05e88fb237e139c90b40bd801a2e0c27391d6814f50d441e888f0626005c027800d0a22479c04bc26b069d01460488073001a0144434800f11f602441898017009e020c00696512d32025c24f88dd0a2249ec8f390f102060e2c14e8aa717622aaa04bd433012301cc18983390d22013c007800d0122025c05380bd06623c740a49699241243241c586d3154d02f619c8691002e003c041800d070a082c32d813d1e6e040c46e8f44814f3bb409e912a812f01cc0488313002e0ce4348800f001a50d45ab826b107a0424447834f012e451442590a6812f003404b90c90416438204bc84b070a4822048c04f002e003c041800d223e46fc1c2865b027a42fc0818f0f199a4792039c04f001e00340399435106e4ab4919911f007e024425491d705661662048d435106e4ab4919804f001a0532039c00d012221a41468339009e003c0069651299a)))) (q (q (ReplayFast.packedGroup 6 0xe74684402b803a04b404b826d00ca0164142802b0102044428881c6810302d4040402b803a0164142804b025a025c136812b03ba043c3a3813101020884088401d80ca04ac04b8037024a082c0ee802b055e02cc09b80d70d621b7408b8135057a043c088820129ba195497286d70e0a4a9c3bb81c70262068403886070c021da42ed873d02b609cc137801d136e25bc0ef92f52f7102ce095814b026a13e4059414b84160774735809680570194095820b03ba025c27c80b3026a043c0159655022e035c09b40b38a2e12dc35889f90a0223f408881372cba071c393814b079a185409887870ede3502015c4f9012e012c015810f06fa59540ac85fd026e05840884065838e061428b812b012e00dc09282050a82150c4fc81df026a010ca1384e30bfa09bc03281dd041604b414282c5041a552c48d811706020ac44d780b3026d083604b8185025a0b14088830b263a4b0a105c9d104160442032c09704de13ec015804b041e043c09680652caa208c09b886d01ae045c15c9566840b061428b812b012e081409682c5041a0774107813503fe1404294803911fa4adc340806d194e04da107c02b1786219c125420d812e0614102812d058a5edc2f484af2cb604d435d828504d60834088926d103e04dc09886b70bb212843b9873d0fb62302106c6690bfe0c2c61384db1845081610281fe8417025c06897b7026e561409a42058a2e12dc4e8813503ba043c2ed81730402214c09842018a2e12dc09a80970e8e5cfc09b408182561b540988705010107fe2888110800b0ad400241fda7822832001c0031d8107e60018ca283ef000c5e041f58006369a0f9c0031a2d07be0018c1e83db000c66441e78006265a0f2c0031bed078e0018df283bf000c7af41dd80063d8a0edc0031da107660018ed283ab000c84841d3800640c20d4c003035107460019072839f000c82241cd80063b220e5c00320d907260018de4838f000c7b741c58006408a0e0c003203d06d6001901a8363000c80e41af800640420d6c003202d06ae0019080834f000c81641a5800640a20d0c0031ec1067e0019034833b000c815419b8006409a0c2c0031ed5060e001907a82ff000c82f417b8006418a0bac003209905c60018eca82cf000c82541658006413a0a7c0031d89053600190508293000c80941478006377a0a2c0031d85050600190488277000c81d4139800640fa09bc0031ee904d60018ea28263000c7bb412d80063da2095c0031ed904960018da2823f000c819411d8006421208cc0032129045e0018f66822b000c810411380064062088c0031ee5041e0018f708203000c84c40f9800641d207bc003213d03c6001906881d7000c82340e98006422a073c00321250396001903c81c7000c82040e18006417206ec00320710366001901481ab000c84340d3800641c2065c0032085031e00190648187000c76740bd8006423a05dc003212d02ae001909a814f000c75f40a380063b1a04dc00320c1025e0018f648123000c82c408f8006415a042c003206d01d6001905a80e7000c829406b80064222034c0032139017e001906680bb000c82a405580064232027c0031be101360018dfc8093000c6f64041800637ba01bc0031b4100860018dfa803f1754427401b800641ba00bc27b006e0bc4132804d06f24ccc06193710efd005600680030d22185432497da802700e428092ca801f000c250868f06aa09b4186932720a500367668003801e007c02a86690006003400d801324e6070c00a833f2471005600d800d0006004c00f805524ee005492a80171e8650d4273883723c62144a848bd921da32bc8a740178006003400a92550026007c02a927700365944b118149055e0be490a914f0466005a00ac013003e0154001800d169a49da007c00f00364c3c01080150b3a007c02a8003001a49dc8d080d50d820c4c273883d23c6223ca8493b924a90056006800f002a000c55c4021801e000c00a800d1572003c00f80550006003400d930f1e8649dc8d09651299a0694157819100424952007c00f00250066ab586768027007c02a8003002a00340459276801f006c001800d009e003c00c8f42801f013c00786e500360104014805d0025003e00d804f2afe0104001800f009200a408489491072130402f805d09e6175c13791f280bb054ca1c400f8082006c027800f2afe0ce402e400faafe007c02a800323e24a3c7a887fd24c61b24007405d80ba5944b1887fd055e007c001806923e64af49114069834a007c2eb87950d7e01a425187710f8a1f62034c003175610a4905405d8036013cabf8041003e000c7a98f11023e1afc2ff8eef1152034a027c01f00aa000c00692770036010400f8003001a48e4360874d062620f46a7888f229e4ee492a804f17b2139c00b405180d64b2c241938b02825bca027c04f0036010400f80031e5a1d3418988371a9e4ab47778bd911f63c446708f1e809f006c020801f00065944b11814905f2013c41b8851255a1d848908ce12259013e0d280030e9a24b49004021893e0082020c003001a43b2010c01f062657d200fc041003e006c0108003002a00347a196512b8204f4bd88d57055e48e41988d15242a495493b92330116220440781c3093e20f44438aab2f7a1d3426a86bb1cc649ca020c01f0042000c006802b0082) (q (ReplayFast.packedGroup 6 0xbdc07c826b093e2d2a029c213008e002405c979105410146019803103b200240c4819f01ce014404e80e880a300cc01881d909fe03a2023c033008e53c40d540478066011ca4480f8808f00cc049809100620764135833900120e2c1428a74806300240199651299a570409e82af05fa0bfc0a98d5701f203c404881ab00620e2c101805100a6011c1f9826d043621ac438880f114e0a4421f8443068a12843b48ac50dbe03da029cd572ca20bfca6689b313f214044ee965d0d0211640f8839b0711014605c82a0808f26cc34280b680431b5432a82ff05fa5244a5786868013011c01085190106195428786d500123064a6e965b036a038c0e9884b0266060c064801b093e05ec07783f7044e2b2a004c047001202f2023c047001200840d8930f1aae030c065813301a6212c79d8c4b00ba083c06a40478042009636a965b29ba020c28c8c190caa143ca448d57007e05bc42587030192089c6f486d50caa18cc28c8c192bb21c9438486870dde014c2f3957a804300240198101022a00cc98780eb026603e442581ab010600840268fe5012603a407381d9041e0242004c03300120454023948910964c3c04980f901d206ac075809102e6083c23e81d903ce5332004c00900a216740e180251aae06e2028c0091aae312c0a480a71646044a004c00900fa06ba004c65501061464287859d02664c3c012813b0126355c004813902a2038c142814504d6173460b8c3e808f039c019d489006501160418016807b060c162807280674bf417f82eb05fa00f4987803302ea02fc07081ad008a0734bc5801b033a0fdc0fe9740808b0bf40198175007a4c3c0d6803105d6038410182ff03da02fc0e182af0112072c0458543021a05e41378e15018100ce01e81c30112022c01e81c305d60bf417f803317f60112019c033007a4c3c17582b1014603646d8809a808b011c0b24033807a5e2c0e182fd05d60bfc0228033008f059c0048d0d033500ce17f82eb05fa1a44022803d00664c3c2808aff0562026c06c861509f20e2c6088ce8807b00f402380570a02014202bc2fd05d6021415880dc80a300f4028868113650116022816480a30144b4c804705fa0bac17f85290a2e015c03282b1018d0196023803d299a054c1758065034a11f404d406585fe0bac17e85170562015e0b2816703364da402e4051808e00f434882eb06620bf40288167062226cc34080a880a300f417e82ff15fe011ca6682eb00ae1b7c294852d0a0a011424f8051076a1fdc94d8687073601fa028c2b100a22afa02bc0470d220bac17f84d51772011415880d904da18541c58c4505163392028c38b01b1011e01e813b05fe072417e8121299a054c01980830a0226cc48f806d00e2034c0239699039611f40ce404782ea18540f682a1158500f634882eb06620bf417f803d010a05d40b28167029e127c1888aab0e1a0a4a01ec2eb05fe00f405f8045856205fa01ec03d0276073473581ca807b09b417e82eb05fe00f418880dd0146127c1428a790d8a135436f8228807b1a44175833105fa0a14539403782665ce425e402b8a22000601580150036047427f8000805755fc00a958500e50026004808480270644a664009a61e0522001c5db00060932000c48100023944288817a80031b0430a80012836230440d8aed0a2201ca000c4810c2a1b0433483390106011c025802b0002053c0b3803f2ca25334b1189b30a0201ec03c806d0026247c1e68d3d07d60efc12b96f300a24f6a000c001001209b42ff864d180100ae01e8e51014659444d98501046a01ea00bc1c7002e07fa00ec17d01b627cc2918a02802f005c09b801d28ee005c09b86550daa146400e80ed0d12521c305818d02561a1c029802328d600ac03280370c6e12641ec8707274e4d542fc8597020e1f846aa40378056005c09b86d50caa00743058687031a521c28c802328d604b4076813504e204ac3448045006e04944a8850f01be55d4104949f0c2e03fc02b8c71169e17b408781dc80af14d41ec8707045e015c9aa85f915224fda032c02b002e04dc36a8655003a182c343818d290e1464011946b0d1221cc09680ed026a09c40c2812b187201940838779024e15346358cf71a1e08c420b8cea80cb14642f3879f18ea0cb4acf402b802e04dc36a8655003a182c343818d290e1464011946b0d12014c09581c70bb617340ee810708661e7c1964017803a005c02280ed0c1600ac09a40178d2200dc092801d0dc6005c09a812b02c634640ef402b8d2200740968d051346045a00ec02b026e04ac00e8107012e020409686b100c902060158137025613e400e81070a9a025c136808113f2140447e80390ef2315cad090771a5a34a439e862b02621b646954081812e0074083812b00cb04d40db8fec805704ac27c801d020e153404b86910f9e1854a6287c90b9a230c09a882b2b0a09bcb2a82c102225a5c08781310dbe077c0ee87030bda26d409682850d8a31d200ec01d025a0194095809709f209b401581370f9e0ac430a86c5022e020409a95850d6e044446080a1103619440984081825a025c09b82b1022e021c362861509f200dc09297b713f2140447e81dd0e4e5974bda85db1a5e34f4038899280570074096809704da04ac27c802b026a5edc28088fd03ba5eb47428131094a1b3c39e8c5f1a86) (ReplayFast.packedGroup 6 0x567a008c02500b200ac00e8005005a04240b68123006613dc27f8cbb006224fc008403380b20094002802d021205b409185dd049a1b24018806b0a863a6446488d1104a3a72016c5dd0f66009402c802b000a044c09181f70e7a13fc12686c903820024a6e8705002e06544838b48803b009400e802b0daa014c012801d00561b540028035004a007401586dd005a1b5402d402d803a0034084816d003a0034012802b0daa1b6428880692bba2194260819300d50076018801d004a179c28b9320803b14444fc89b30e4e17f42a080390a021aec0128517000a07040e781e303ca01a402e85dd00d62274955854902161cf4109852f09f2161400e806d1192233c3b5876d0ee634fc412881b0c2603041c786528023179c002802100d61dbc00881ca804b00dc01281b5017a00b4a518014805b00940da8037005a00cc00b80bd00be00347f688c310565a5c138826f003655fc0394033804a00cc016c025017a06d401b8d5700590096012803100a600dc031800d118e015a031c031003e017e28c813f051d0096012805f006e00644fc89b30e4e152429b87792fbe00e42808513008a186cbfa405f8a2200c4055405d82a605dca66801680af144405d40538a220702000c0090002039a028c513006500de08e8513002e0024023402f835e02140a080f3039d00b6a51800c802b0054073402b8032003c01580170012000600081d48057001400c800f001a009c07182ef023900862f380548033007ca1c8009001e00ac0108181023e4c3c0e0800d00322e0c01f802d03a2014c728808f04d6002402b402d80560024abf9525011e5cb402f40218012003c015800d00322e0c0e78021038204cc0e880cf00d50086007800d0032003c0158009039e2e0c006806b005a0744abf833f011e00840fd97491fd900b608481d70325006601580090322063c0c481c1023e01ac0158009039e042437c8847006e209c0c981d0801f006400b8009001e02aa00cc51301cd003e28880e6801b00340288016801b0034004802e800b0014bdb8019002e00240178019002e00240078005005a016e28881d0805b006400b802d261e002400282710a22015e0e0811f031601aa029c0090056070408f8b831a1a017a01ec79f0db2245c2fc84650a1a197407e8afc801f00144e8800f2f6e00be28881da801f003c4e885e90a2e001400c80171c9a4c3c04f802d005e144408f402f805e00ac029806900d62e0c0e0877300ad00be28880aa8033144c002400f800a09e400f4005801e145c00c80170bd600bc9778005003500be0078517003200cc00b401980120fd40ea86d90056039a002d7b7001a009c007800502f6021c28a81d50142196c0c18103126a074a002c0332f6e0034013800f16ea13dc00280e727d202d4a6e88230306074c417979e801f003c08c817b0a2e17a400c803d25de00bc00d80590d9e09c402d8073050a14ec07386d50caa167c08e405b856a0464a4e860b086213dc0388005061a039c2cb86d50caa06343d28922807b0064019c51503a9006628b800f02f6046402280170012075401681d3025e07cc0c1878d28e20474094808c801f003c0ea801901a2016a00cc119001e075400d805b00661b24031930f019a01cc0f7803d036a07cc0c18019138d003e08d85e90a2e017404392ef0cb618cc08181d3001e00be00a926d01cd003e00d932700e609b408c86cf0012005c163802f0cb6013c0208059050a003c0c182e9133601dc6158c250f0a1b543468c2f0f561c6c0f4400f8d9e002400b979f1172003a02ec30d0a2e17a408d8041009e046402e85090b0e01940ea92ef003601e4073801500b2178403d807303d60b94103824280f7002400b82c700e101e62f4926c80e31b3c1388353111613049f4406580ba162c0e9811900b60c8c00d8515002e018c98780cd00e606d40f98183007a0e2c0af84a1088a22944e3405b80b6039a02ec517010e282428780e70cb6075402dc02b0065015e2ec827280a700245c181d502e605e40e7930f03810146289800c808f144403540358a22073a019c515002d00c6004801e804b040428980170043002401580ba803f144c00b40098066146404186550a1e007c2c686d5001202e407a803f0066146404186550a1e007c2c6858f0daa57640189611077a548a00fc01f004a00ca00fd4f100661b540188009017200d40e18047003e532cbe085fd295e00840a7819b00ba05d40b28109177d00860e181bb017200840b5838b172a0144b038cf280a3070c0914021838606ec05f8171034e3cec135810902aa068c4ad89cf06962e7a00fc0350386011c0dd94f100661b5432a8031001202e49728b1b20fa0bdc0108123003e01440b881a71e7604240d94051838606ec0b5838b163e0c745ca4047a9e2002405c8196803f059c0cd805d02ea059400f814c806b53c401986550daa00c40048035163641f43438143008d00d6019851901061b5401a875700a100d601986d5006a0146ac582fd05d653c40198031001201f4023c14508e60394042805b01b900d6a7880330daa146400480b90d0a4d5c1fa8197012900ce01980350126024201ad439006600c40ec8035291203e41358050806b00cc01881d90012014c07581090426011c05c803503562ec4b4094912c820e841d480f107621bb415c840d16aa))) (q (ReplayFast.packedGroup 5 0x8c4938c3b0c0205740829523229a55d448e80af03322562007c00b0002002400b800f00b2144c00a400f8002002400b8003001a00640078421009e010400d973f02c601ca005c0010dc61b540048017001614040068019001e009caf4801a8017000c00086df2fb21c0c02186e30daa01bc0048017293a13941d2965d0c02543c340800b002203a40e58055029a185415882c7138a32f465f809b023a006404c87b511d63302008c0010dbe1b8c36a8009002e13e400880f901ee024439e82c71955004627c80010dbe1b8c00480170c2a329c69f873d101a0b1c03a400b80021b8c36a8009002e01240e4804d028e0b1c65340078062000602880030016011400b8133261e000428c801d0022252c009800d0a0227e400393212f5a5efca3580ad044e5acc08c85b70189004e00581d50006005c099801b00020074365801100e609b40f782c9261e038c009804309fe06f4445934d06a60464186803c803b000c00b930f0016038c099801b0002004c14780bd001a043c74d401380160472008c00b000a038c28b801b03aa000c02280172a122a0c07d818303a6089c0bd9471093e07841fb81f90f1a33ba005c511008e000c2898017261e04cc0e881cf0016003427f8271277a209c5078bc32ea62e0a005c0030a26005c98781cf02660744023803b000e594428089f9136623d45c184750a8a251424f807f09f256841cd8d031a1215b45b340078026000e0018025000a038c0da8007001a0424015800b002e00240ea811d0246004400e8747023100763d985df0e7a1b240948b870a462e32008c003000e003408e84ff004a0014091800b002e038c0da810900565eb408c812916e5002e00181b5004a001407181690112001c006810900560474091851503aa53743a38705032a046439e8b48800f000c02c8015004a1404bd68119030e0472001c0250a2e007438b801f004a0014001801d0272003427f81af021a048c2a18009039e001c09d835b2afe012c017400784e21b2c5a88b7b16e23154bef84db171a2e2412d86251715000e001800d004a145c00e8716800700940088007038a179c02c802b000a044c09184ff0006144c00b8009013e070436581ac800f04240088059003a0094002859d0246008427f8003000e211c41288271192019c3228584800f176c084816d0a8613fc0df8865257e1dec23c802906f61be44ec91490182002c00380a51052209c0eb83cf0352232c42e885f0b0a22cc39686450c5611dc12983ac8043042401480590056145c02a80210f3e149427b804b00c220a44478513002e002401f809f00d600f40e5830d04e21b2c1ab8b510936) (q (ReplayFast.packedGroup 2 0x6ca3b8011123a02c403982af05ea05ec56d80128007047402080010012005c2f2800d004e146432a95d900060014a6e874701c6074c08c824b021e055c4118827105e283c703961b055e006c6a280d703e9004e00086550a32000ca138687004651aa008c3390242146400086552bb20024001958b25ca) (ReplayFast.packedGroup 1 0x5800f0002002400b85e5001a001c08e8003017a3fb449b88bb1186038c436882b27d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38116 : (runProg 6 (evenMask 217) (s38116,get4 s38116 0) p38116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h38 h52 h71 h72 h98 h99 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3311,(R Z7025 u110 110),(R u1 Z3 1)⟩,⟨Z830,Z4658,(R Z7572 u110 110),Z830⟩,⟨Z1481,Z5190,Z1481,Z1481⟩,⟨(R u98 Z2573 98),(R Z6206 u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3524,(R Z7126 u71 71),(R Z193 u72 72)⟩,⟨Z1036,(R (R Z4792 u8 8) u72 72),(R Z7831 u108 108),Z1036⟩,⟨(R u27 Z1566 27),Z5405,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2792,(R Z6648 u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z557 91),Z3818,Z7285,(R u91 Z557 91)⟩,⟨Z1142,(R (R Z4870 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5705,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u121 Z2941 121),Z6788,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z699,Z4154,Z7418,Z699⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5032,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2245,Z5872,Z2245,Z2245⟩,⟨Z3195,Z6905,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z7051 u71 71),(R u65 Z31 65)⟩,⟨Z908,(R (R Z4739 u8 8) u72 72),(R Z7621 u110 110),Z908⟩,⟨Z1506,Z5303,Z1506,Z1506⟩,⟨(R Z2646 u99 99),Z6340,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3596,Z7173,(R (R Z326 u5 5) u39 39)⟩,⟨Z1079,(R (R Z4810 u8 8) u72 72),Z1079,Z1079⟩,⟨Z1621,Z5443,Z1621,Z1621⟩,⟨(R (R Z2832 u39 39) u53 53),Z6710,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z612,Z3874,(R Z7314 u110 110),Z612⟩,⟨Z1176,(R (R Z4892 u8 8) u72 72),Z1176,Z1176⟩,⟨(R u104 Z2045 104),Z5750,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u121 Z2977 121),Z6813,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,Z4222,(R (R Z7468 u108 108) u110 110),Z726⟩,⟨Z1354,Z5071,Z1354,Z1354⟩,⟨Z2389,(R Z6030 u71 71),Z2389,Z2389⟩,⟨Z3246,Z6930,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R (R Z7076 u71 71) u110 110),(R u65 Z69 65)⟩,⟨Z930,(R (R Z4757 u8 8) u72 72),(R Z7672 u108 108),Z930⟩,⟨Z1524,Z5338,Z1524,Z1524⟩,⟨(R u52 Z2663 52),(R Z6423 u108 108),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z482,Z3649,(R Z7209 u110 110),Z482⟩,⟨Z1104,(R (R Z4832 u8 8) u72 72),Z1104,Z1104⟩,⟨Z1644,Z5502,Z1644,Z1644⟩,⟨Z2863,(R Z6732 u71 71),Z2863,Z2863⟩⟩,⟨⟨Z650,(R (R Z3994 u8 8) u72 72),Z7341,Z650⟩,⟨Z1206,Z4911,Z1206,Z1206⟩,⟨Z2117,Z5781,Z2117,Z2117⟩,⟨Z3075,Z6838,Z3075,Z3075⟩⟩,⟨⟨(R Z776 u71 71),Z4338,(R Z7495 u110 110),(R Z776 u71 71)⟩,⟨(R u91 Z1388 91),Z5093,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2430,(R Z6073 u108 108),Z2430,Z2430⟩,⟨Z3271,(R Z6953 u110 110),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3469,(R (R Z7100 u71 71) u108 108),(R Z163 u8 8)⟩,⟨(R u91 Z979 91),(R (R Z4775 u8 8) u72 72),(R Z7720 u110 110),(R u91 Z979 91)⟩,⟨Z1543,Z5380,Z1543,Z1543⟩,⟨(R u101 Z2742 101),Z6490,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z506,Z3753,(R Z7241 u108 108),Z506⟩,⟨Z1126,(R (R Z4853 u8 8) u72 72),Z1126,Z1126⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5587,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2900,Z6762,Z2900,Z2900⟩⟩,⟨⟨Z678,Z4062,Z7389,Z678⟩,⟨Z1232,Z4972,Z1232,Z1232⟩,⟨Z2227,Z5846,Z2227,Z2227⟩,⟨(R u121 Z3144 121),(R Z6885 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z804,Z4498,Z7521,Z804⟩,⟨(R u91 Z1423 91),Z5152,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2458,(R Z6118 u71 71),Z2458,Z2458⟩,⟨Z3293,Z6979,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3315,Z7030,(R u1 Z10 1)⟩,⟨(R u65 Z866 65),Z4710,(R Z7581 u108 108),(R u65 Z866 65)⟩,⟨Z1488,Z5197,Z1488,Z1488⟩,⟨Z2585,(R Z6270 u110 110),Z2585,Z2585⟩⟩,⟨⟨Z247,Z3546,(R (R Z7155 u71 71) u108 108),Z247⟩,⟨(R Z1040 u116 116),(R (R Z4796 u8 8) u72 72),(R Z7836 u110 110),(R Z1040 u116 116)⟩,⟨(R u91 Z1584 91),Z5414,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2802 u102 102),(R Z6654 u110 110),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z576,Z3824,Z7293,Z576⟩,⟨Z1146,(R (R Z4875 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u101 Z1901 101),Z5714,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2945 121),Z6793,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z705,Z4174,Z7423,Z705⟩,⟨Z1307,Z5043,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z5970,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3206,Z6912,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R Z7055 u71 71),(R u1 Z37 1)⟩,⟨Z913,(R (R Z4744 u8 8) u72 72),Z7626,Z913⟩,⟨Z1510,Z5322,Z1510,Z1510⟩,⟨(R u52 Z2651 52),Z6354,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3604,(R Z7182 u110 110),(R u1 Z417 1)⟩,⟨Z1092,(R (R Z4814 u8 8) u72 72),Z1092,Z1092⟩,⟨Z1628,Z5469,Z1628,Z1628⟩,⟨Z2840,Z6716,Z2840,Z2840⟩⟩,⟨⟨(R Z616 u108 108),Z3880,Z7320,(R Z616 u108 108)⟩,⟨Z1187,(R (R Z4896 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z5763,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u121 Z2981 121),Z6818,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z750,Z4242,(R Z7473 u108 108),Z750⟩,⟨Z1358,Z5078,Z1358,Z1358⟩,⟨(R (R Z2404 u39 39) u45 45),Z6042,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3258,Z6934,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R Z7081 u71 71),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4761 u8 8) u72 72),(R Z7677 u110 110),Z934⟩,⟨Z1529,Z5350,Z1529,Z1529⟩,⟨(R u52 Z2667 52),Z6442,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z488,Z3726,(R Z7220 u108 108),Z488⟩,⟨Z1108,(R (R Z4836 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1649,Z5545,Z1649,Z1649⟩,⟨(R u52 Z2870 52),(R Z6736 u71 71),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z665,(R (R Z4010 u8 8) u72 72),Z7350,Z665⟩,⟨Z1214,Z4918,Z1214,Z1214⟩,⟨(R (R Z2166 u108 108) u110 110),Z5787,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z6867 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z783,Z4358,Z7501,Z783⟩,⟨(R u91 Z1392 91),Z5100,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2434,(R Z6078 u110 110),Z2434,Z2434⟩,⟨Z3276,Z6958,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3475,(R Z7105 u71 71),(R Z167 u8 8)⟩,⟨Z989,(R (R Z4780 u8 8) u72 72),Z7725,Z989⟩,⟨Z1547,Z5390,Z1547,Z1547⟩,⟨Z2753,(R Z6512 u110 110),Z2753,Z2753⟩⟩,⟨⟨Z510,Z3758,Z7246,Z510⟩,⟨Z1130,(R (R Z4857 u8 8) u72 72),Z1130,Z1130⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5612,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u57 Z2929 57),Z6766,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z682,Z4090,Z7397,Z682⟩,⟨Z1240,Z5008,Z1240,Z1240⟩,⟨Z2231,Z5851,Z2231,Z2231⟩,⟨Z3158,(R Z6889 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z810,Z4526,(R Z7550 u108 108),Z810⟩,⟨(R u91 Z1427 91),Z5165,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2470 104),(R (R Z6141 u71 71) u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3298,(R Z6986 u110 110),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7038 u71 71),(R u65 Z20 65)⟩,⟨Z878,Z4726,Z7586,Z878⟩,⟨Z1498,Z5214,Z1498,Z1498⟩,⟨Z2594,Z6288,Z2594,Z2594⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3563,(R (R Z7160 u71 71) u110 110),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1063 u5 5),(R (R Z4800 u8 8) u72 72),Z7846,(R Z1063 u5 5)⟩,⟨(R u91 Z1591 91),Z5421,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2806,(R Z6666 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z588,Z3854,(R Z7300 u108 108),Z588⟩,⟨Z1152,(R (R Z4882 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5729,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u57 Z2950 57),(R Z6800 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z714,Z4190,Z7431,Z714⟩,⟨Z1330,Z5054,Z1330,Z1330⟩,⟨(R Z2325 u110 110),Z5983,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3210 u110 110),Z6917,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R (R Z7062 u71 71) u110 110),(R u1 Z43 1)⟩,⟨Z920,(R (R Z4748 u8 8) u72 72),Z7638,Z920⟩,⟨Z1514,Z5326,Z1514,Z1514⟩,⟨(R u52 Z2655 52),(R Z6380 u110 110),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3616,Z7188,(R u65 Z443 65)⟩,⟨Z1096,(R (R Z4820 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1632,Z5478,Z1632,Z1632⟩,⟨Z2854,Z6720,Z2854,Z2854⟩⟩,⟨⟨Z624,Z3886,Z7329,Z624⟩,⟨(R Z1197 u71 71),(R (R Z4900 u8 8) u72 72),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u57 Z2067 57),Z5771,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6826,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z757,Z4258,(R Z7478 u110 110),Z757⟩,⟨(R u91 Z1379 91),Z5082,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2412,Z6050,Z2412,Z2412⟩,⟨Z3263,Z6941,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3443,(R (R Z7088 u71 71) u108 108),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u27 Z954 27),(R (R Z4765 u8 8) u72 72),Z7685,(R u27 Z954 27)⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,⟨(R u52 Z2672 52),(R Z6469 u110 110),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z495,Z3732,Z7226,Z495⟩,⟨Z1112,(R (R Z4843 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1654,Z5572,Z1654,Z1654⟩,⟨(R Z2883 u40 40),(R Z6745 u71 71),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z670,(R (R Z4026 u8 8) u72 72),(R Z7378 u108 108),Z670⟩,⟨Z1223,Z4948,Z1223,Z1223⟩,⟨Z2193,Z5799,Z2193,Z2193⟩,⟨(R u57 Z3112 57),(R Z6872 u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z793,Z4394,Z7509,Z793⟩,⟨(R u27 Z1396 27),Z5116,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2439,Z6090,Z2439,Z2439⟩,⟨Z3281,(R Z6965 u110 110),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z181,Z3493,(R Z7113 u71 71),Z181⟩,⟨(R u52 Z1008 52),(R (R Z4784 u8 8) u72 72),Z7732,(R u52 Z1008 52)⟩,⟨Z1552,Z5397,Z1552,Z1552⟩,⟨Z2768,(R (R Z6630 u108 108) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u27 Z522 27),Z3764,(R Z7275 u108 108),(R u27 Z522 27)⟩,⟨Z1134,(R (R Z4861 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5674,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u121 Z2933 121),Z6774,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z686,Z4114,(R Z7404 u108 108),Z686⟩,⟨Z1249,Z5017,Z1249,Z1249⟩,⟨Z2236,Z5857,Z2236,Z2236⟩,⟨Z3173,(R Z6896 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z819,Z4550,(R Z7555 u110 110),Z819⟩,⟨Z1446,Z5176,Z1446,Z1446⟩,⟨(R u121 Z2516 121),(R (R Z6148 u71 71) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3303,Z6991,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R (R Z7046 u71 71) u108 108),(R u65 Z25 65)⟩,⟨Z901,(R (R Z4735 u8 8) u72 72),(R Z7616 u108 108),Z901⟩,⟨Z1502,Z5231,Z1502,Z1502⟩,⟨(R (R Z2641 u99 99) u116 116),Z6308,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3575,(R Z7165 u71 71),(R (R Z321 u5 5) u8 8)⟩,⟨Z1069,(R (R Z4805 u8 8) u72 72),Z1069,Z1069⟩,⟨(R u91 Z1598 91),Z5431,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2824,Z6688,Z2824,Z2824⟩⟩,⟨⟨Z602,Z3863,Z7305,Z602⟩,⟨Z1167,(R (R Z4887 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5737,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2973 121),Z6806,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4206,(R Z7438 u110 110),(R Z721 u110 110)⟩,⟨Z1350,Z5065,Z1350,Z1350⟩,⟨Z2348,Z6018,Z2348,Z2348⟩,⟨Z3234,(R Z6925 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3385,(R Z7069 u71 71),(R u98 (R u65 Z65 65) 98)⟩,⟨Z924,(R (R Z4752 u8 8) u72 72),(R (R Z7667 u108 108) u110 110),Z924⟩,⟨Z1518,Z5334,Z1518,Z1518⟩,⟨(R u52 Z2659 52),Z6398,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z459,Z3642,Z7199,Z459⟩,⟨Z1100,(R (R Z4824 u8 8) u72 72),Z1100,Z1100⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨Z2858,Z6728,Z2858,Z2858⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z3978 u8 8) u72 72),(R Z7336 u108 108),(R (R Z642 u5 5) u45 45)⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z5775,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6833 u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4314,Z7487,(R Z771 u71 71)⟩,⟨(R u91 Z1383 91),Z5086,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,Z6055,Z2418,Z2418⟩,⟨Z3267,Z6946,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z141,Z3449,(R Z7093 u71 71),Z141⟩,⟨(R u91 Z970 91),(R (R Z4770 u8 8) u72 72),(R Z7715 u108 108),(R u91 Z970 91)⟩,⟨Z1539,Z5376,Z1539,Z1539⟩,⟨(R u101 Z2734 101),Z6474,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z499,Z3747,Z7233,Z499⟩,⟨Z1122,(R (R Z4847 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1658,Z5579,Z1658,Z1658⟩,⟨(R u104 Z2893 104),Z6753,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z674,(R (R Z4042 u8 8) u72 72),(R Z7383 u110 110),Z674⟩,⟨(R Z1227 u8 8),Z4957,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5832,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z3137 121),Z6877,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z800,Z4414,(R Z7516 u110 110),Z800⟩,⟨(R u27 Z1403 27),Z5127,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2447,Z6098,Z2447,Z2447⟩,⟨Z3288,Z6971,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3517,(R (R Z7121 u71 71) u108 108),(R Z189 u72 72)⟩,⟨Z1026,(R (R Z4788 u8 8) u72 72),(R (R Z7822 u108 108) u110 110),Z1026⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2780,(R Z6642 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R Z7280 u110 110),(R u91 Z548 91)⟩,⟨Z1138,(R (R Z4866 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u52 (R u35 Z1826 35) 52),Z5688,(R u52 (R u35 Z1826 35) 52),(R u52 (R u35 Z1826 35) 52)⟩,⟨(R u121 Z2937 121),Z6780,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z690,Z4134,Z7409,Z690⟩,⟨(R Z1253 u72 72),Z5023,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨Z3181,Z6901,Z3181,Z3181⟩⟩,⟨⟨Z826,Z4622,Z7564,Z826⟩,⟨Z1469,Z5183,Z1469,Z1469⟩,⟨(R u121 Z2532 121),(R Z6160 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3307,(R Z7020 u108 108),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3312,(R Z7026 u110 110),(R u1 Z5 1)⟩,⟨(R u1 Z836 1),Z4662,Z7573,(R u1 Z836 1)⟩,⟨Z1482,Z5191,Z1482,Z1482⟩,⟨Z2574,Z6246,Z2574,Z2574⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3525,(R Z7127 u71 71),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1037 u116 116),(R (R Z4793 u8 8) u72 72),(R Z7832 u108 108),(R Z1037 u116 116)⟩,⟨(R u27 Z1571 27),Z5408,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2794,(R Z6649 u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z558 91),Z3820,Z7290,(R u91 Z558 91)⟩,⟨Z1143,(R (R Z4872 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u101 Z1895 101),Z5709,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2942 121),Z6790,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z700,Z4158,Z7420,Z700⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5033,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2248,Z5954,Z2248,Z2248⟩,⟨Z3199,Z6906,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3352,(R Z7052 u71 71),(R (R u65 Z34 65) u97 97)⟩,⟨Z909,(R (R Z4740 u8 8) u72 72),(R Z7622 u110 110),Z909⟩,⟨Z1507,Z5318,Z1507,Z1507⟩,⟨(R u52 Z2648 52),Z6342,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z406,Z3598,Z7176,Z406⟩,⟨Z1086,(R (R Z4811 u8 8) u72 72),Z1086,Z1086⟩,⟨Z1622,Z5452,Z1622,Z1622⟩,⟨Z2834,(R Z6713 u71 71),Z2834,Z2834⟩⟩,⟨⟨(R Z613 u108 108),Z3875,Z7317,(R Z613 u108 108)⟩,⟨Z1178,(R (R Z4893 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u104 Z2054 104),Z5751,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2978 121),Z6815,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,Z4226,(R Z7469 u108 108),Z728⟩,⟨Z1355,Z5072,Z1355,Z1355⟩,⟨Z2392,(R Z6032 u71 71),Z2392,Z2392⟩,⟨Z3247,Z6931,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3413,(R Z7077 u71 71),(R u98 (R u65 Z70 65) 98)⟩,⟨Z931,(R (R Z4758 u8 8) u72 72),(R Z7673 u110 110),Z931⟩,⟨Z1525,Z5339,Z1525,Z1525⟩,⟨(R u52 Z2664 52),Z6432,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z484,Z3651,Z7212,Z484⟩,⟨Z1105,(R (R Z4833 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1646,Z5507,Z1646,Z1646⟩,⟨(R u52 Z2864 52),(R Z6733 u71 71),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z651,(R (R Z3998 u8 8) u72 72),Z7342,Z651⟩,⟨Z1208,Z4913,Z1208,Z1208⟩,⟨Z2130,Z5783,Z2130,Z2130⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z6863 u108 108) u110 110),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z777,Z4342,Z7496,Z777⟩,⟨(R u91 Z1389 91),Z5095,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2431,(R Z6074 u108 108),Z2431,Z2431⟩,⟨Z3273,Z6954,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3470,(R (R Z7101 u71 71) u110 110),(R Z164 u8 8)⟩,⟨(R u91 Z980 91),(R (R Z4776 u8 8) u72 72),(R Z7721 u110 110),(R u91 Z980 91)⟩,⟨Z1544,Z5382,Z1544,Z1544⟩,⟨(R u101 Z2745 101),Z6492,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z507,Z3754,(R Z7242 u110 110),Z507⟩,⟨Z1127,(R (R Z4854 u8 8) u72 72),Z1127,Z1127⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5596,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u104 Z2901 104),Z6763,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z679,Z4066,Z7390,Z679⟩,⟨Z1234,Z4987,Z1234,Z1234⟩,⟨Z2228,Z5847,Z2228,Z2228⟩,⟨(R u121 Z3149 121),(R Z6886 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z806,Z4502,(R (R Z7546 u108 108) u110 110),Z806⟩,⟨(R u91 Z1424 91),Z5154,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2460 u40 40),(R Z6122 u71 71),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3294,Z6980,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3316,Z7034,(R u1 Z15 1)⟩,⟨(R u65 Z868 65),Z4714,(R Z7582 u110 110),(R u65 Z868 65)⟩,⟨Z1494,Z5199,Z1494,Z1494⟩,⟨(R u98 Z2586 98),(R Z6272 u110 110),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u38 Z267 38),Z3547,(R (R Z7156 u71 71) u108 108),(R u38 Z267 38)⟩,⟨(R Z1041 u116 116),(R (R Z4797 u8 8) u72 72),(R Z7840 u110 110),(R Z1041 u116 116)⟩,⟨(R u91 Z1585 91),Z5415,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2803 u102 102),(R Z6656 u110 110),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z578,Z3825,Z7294,Z578⟩,⟨Z1147,(R (R Z4876 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u101 Z1902 101),Z5715,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2946,Z6794,Z2946,Z2946⟩⟩,⟨⟨Z708,Z4178,(R Z7427 u108 108),Z708⟩,⟨Z1324,Z5047,Z1324,Z1324⟩,⟨(R u101 Z2317 101),Z5974,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3207 u110 110),Z6914,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R Z7056 u71 71),(R u1 Z38 1)⟩,⟨Z914,(R (R Z4745 u8 8) u72 72),Z7631,Z914⟩,⟨Z1511,Z5323,Z1511,Z1511⟩,⟨(R u52 Z2652 52),Z6358,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z7185,(R u65 Z434 65)⟩,⟨Z1093,(R (R Z4815 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1629,Z5470,Z1629,Z1629⟩,⟨Z2841,Z6717,Z2841,Z2841⟩⟩,⟨⟨(R Z617 u108 108),Z3881,(R Z7325 u108 108),(R Z617 u108 108)⟩,⟨Z1189,(R (R Z4897 u8 8) u72 72),Z1189,Z1189⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z5764,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u121 Z2982 121),(R Z6822 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z751,Z4246,(R Z7474 u110 110),Z751⟩,⟨(R u27 Z1363 27),Z5079,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6044,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3259,Z6935,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3434,(R Z7082 u71 71),(R u35 (R u1 Z92 1) 35)⟩,⟨Z935,(R (R Z4762 u8 8) u72 72),Z7679,Z935⟩,⟨Z1531,Z5353,Z1531,Z1531⟩,⟨(R u52 Z2668 52),Z6450,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z489,Z3727,(R Z7221 u110 110),Z489⟩,⟨Z1109,(R (R Z4838 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1650,Z5546,Z1650,Z1650⟩,⟨(R u52 Z2872 52),(R Z6737 u71 71),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z666,(R (R Z4014 u8 8) u72 72),Z7351,Z666⟩,⟨Z1216,Z4941,Z1216,Z1216⟩,⟨Z2170,Z5789,Z2170,Z2170⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z6868 u108 108),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z784,Z4362,(R Z7505 u108 108),Z784⟩,⟨(R u91 Z1393 91),Z5102,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,(R Z6080 u110 110),Z2435,Z2435⟩,⟨Z3277,Z6959,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z175,Z3488,(R Z7107 u71 71),Z175⟩,⟨Z1001,(R (R Z4781 u8 8) u72 72),Z7726,Z1001⟩,⟨Z1548,Z5393,Z1548,Z1548⟩,⟨Z2764,Z6522,Z2764,Z2764⟩⟩,⟨⟨Z511,Z3760,Z7247,Z511⟩,⟨Z1131,(R (R Z4858 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u35 Z1773 35),Z5628,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u121 Z2930 121),Z6767,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z683,Z4094,Z7398,Z683⟩,⟨Z1242,Z5013,Z1242,Z1242⟩,⟨Z2232,Z5852,Z2232,Z2232⟩,⟨Z3161,(R Z6890 u71 71),Z3161,Z3161⟩⟩,⟨⟨Z813,Z4538,(R Z7551 u108 108),Z813⟩,⟨(R u91 Z1428 91),Z5171,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,(R (R Z6143 u71 71) u108 108),Z2471,Z2471⟩,⟨Z3299,Z6987,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z7039 u71 71),(R u65 Z21 65)⟩,⟨Z883,Z4730,Z7587,Z883⟩,⟨Z1499,Z5215,Z1499,Z1499⟩,⟨(R u52 (R u35 Z2597 35) 52),Z6300,(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3564,(R (R Z7161 u71 71) u110 110),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4801 u8 8) u72 72),Z7847,(R (R Z1065 u5 5) u53 53)⟩,⟨(R u91 Z1592 91),Z5426,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2811,(R Z6668 u110 110),Z2811,Z2811⟩⟩,⟨⟨Z592,Z3859,(R Z7301 u110 110),Z592⟩,⟨Z1158,(R (R Z4883 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5730,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u57 Z2952 57),Z6801,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z718,Z4194,Z7432,Z718⟩,⟨Z1344,Z5057,Z1344,Z1344⟩,⟨Z2341,Z5986,Z2341,Z2341⟩,⟨Z3211,Z6918,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R Z7065 u71 71),(R u65 Z62 65)⟩,⟨Z921,(R (R Z4749 u8 8) u72 72),Z7640,Z921⟩,⟨Z1515,Z5327,Z1515,Z1515⟩,⟨(R u52 Z2656 52),Z6382,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3618,Z7191,(R u65 Z447 65)⟩,⟨Z1097,(R (R Z4821 u8 8) u72 72),Z1097,Z1097⟩,⟨Z1634,Z5481,Z1634,Z1634⟩,⟨Z2855,(R Z6724 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z630,Z3887,Z7330,Z630⟩,⟨(R Z1198 u71 71),(R (R Z4901 u8 8) u72 72),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u121 Z2093 121),Z5772,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6827,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z760,Z4266,Z7480,Z760⟩,⟨(R u91 Z1380 91),Z5083,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,Z6052,Z2414,Z2414⟩,⟨Z3264,Z6943,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3445,(R (R Z7089 u71 71) u110 110),(R u65 Z116 65)⟩,⟨Z959,(R (R Z4766 u8 8) u72 72),Z7686,Z959⟩,⟨Z1536,Z5370,Z1536,Z1536⟩,⟨(R u52 Z2673 52),(R Z6470 u110 110),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z496,Z3742,Z7227,Z496⟩,⟨Z1113,(R (R Z4844 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1655,Z5574,Z1655,Z1655⟩,⟨Z2887,(R Z6746 u71 71),Z2887,Z2887⟩⟩,⟨⟨Z671,(R (R Z4030 u8 8) u72 72),(R Z7380 u108 108),Z671⟩,⟨(R Z1224 u8 8),Z4952,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2209,Z5809,Z2209,Z2209⟩,⟨(R u57 Z3118 57),(R Z6873 u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z796,Z4402,Z7510,Z796⟩,⟨(R u27 Z1400 27),Z5117,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2441,Z6092,Z2441,Z2441⟩,⟨Z3282,Z6966,Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z182,Z3495,(R Z7115 u71 71),Z182⟩,⟨Z1016,(R (R Z4785 u8 8) u72 72),(R (R Z7818 u108 108) u110 110),Z1016⟩,⟨Z1553,Z5398,Z1553,Z1553⟩,⟨(R u38 Z2770 38),(R (R Z6632 u108 108) u110 110),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3799,(R Z7276 u108 108),(R u91 Z541 91)⟩,⟨Z1135,(R (R Z4863 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5675,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u121 Z2934 121),Z6776,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z687,Z4122,(R Z7405 u110 110),Z687⟩,⟨(R Z1250 u72 72),Z5018,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2237,Z5860,Z2237,Z2237⟩,⟨Z3174,(R Z6898 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z822,Z4578,(R Z7556 u110 110),Z822⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨(R u121 Z2519 121),(R Z6157 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3304,(R (R Z7016 u108 108) u110 110),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R (R Z7047 u71 71) u110 110),(R u65 Z26 65)⟩,⟨Z904,(R (R Z4736 u8 8) u72 72),(R Z7617 u108 108),Z904⟩,⟨Z1503,Z5234,Z1503,Z1503⟩,⟨(R Z2642 u116 116),(R Z6321 u108 108),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3579,(R Z7170 u71 71),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1070,(R (R Z4806 u8 8) u72 72),Z1070,Z1070⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R (R Z2827 u39 39) u53 53),Z6702,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z603,Z3866,Z7306,Z603⟩,⟨Z1168,(R (R Z4888 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 Z1998 101),Z5747,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2974 121),Z6807,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4210,Z7439,(R Z722 u110 110)⟩,⟨Z1351,Z5066,Z1351,Z1351⟩,⟨(R Z2352 u45 45),Z6022,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3239,(R Z6926 u110 110),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,(R Z7070 u71 71),(R u65 Z66 65)⟩,⟨Z925,(R (R Z4753 u8 8) u72 72),(R Z7668 u108 108),Z925⟩,⟨Z1519,Z5335,Z1519,Z1519⟩,⟨(R u52 Z2660 52),Z6402,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z462,Z3644,Z7200,Z462⟩,⟨Z1101,(R (R Z4825 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1641,Z5493,Z1641,Z1641⟩,⟨Z2859,Z6729,Z2859,Z2859⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z3982 u8 8) u72 72),(R Z7337 u110 110),(R (R Z643 u5 5) u45 45)⟩,⟨Z1202,Z4907,Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z5776,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,Z6834,Z3052,Z3052⟩⟩,⟨⟨(R Z772 u71 71),Z4322,Z7488,(R Z772 u71 71)⟩,⟨(R u91 Z1384 91),Z5089,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2420,Z6056,Z2420,Z2420⟩,⟨Z3268,Z6947,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z149,Z3458,(R Z7094 u71 71),Z149⟩,⟨(R u91 Z971 91),(R (R Z4772 u8 8) u72 72),(R Z7716 u108 108),(R u91 Z971 91)⟩,⟨Z1540,Z5377,Z1540,Z1540⟩,⟨(R u101 Z2736 101),Z6482,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z500,Z3749,Z7235,Z500⟩,⟨Z1123,(R (R Z4848 u8 8) u72 72),Z1123,Z1123⟩,⟨(R u98 Z1752 98),Z5580,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2894,(R Z6758 u110 110),Z2894,Z2894⟩⟩,⟨⟨Z675,(R (R Z4046 u8 8) u72 72),(R Z7385 u110 110),Z675⟩,⟨Z1228,Z4959,Z1228,Z1228⟩,⟨(R (R Z2221 u99 99) u108 108),Z5837,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z3138 121),Z6881,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4470,Z7517,(R Z801 u8 8)⟩,⟨(R u27 Z1404 27),Z5129,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2448,Z6100,Z2448,Z2448⟩,⟨Z3290,(R Z6975 u108 108),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3519,(R (R Z7122 u71 71) u110 110),(R Z190 u72 72)⟩,⟨Z1027,(R (R Z4789 u8 8) u72 72),(R Z7824 u108 108),Z1027⟩,⟨(R u27 Z1560 27),Z5402,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2784,(R Z6644 u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R Z7281 u110 110),(R u91 Z550 91)⟩,⟨Z1139,(R (R Z4867 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u35 Z1827 35),Z5691,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u121 Z2938 121),Z6781,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z691,Z4142,Z7411,Z691⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5025,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2242,Z5869,Z2242,Z2242⟩,⟨Z3184,Z6902,Z3184,Z3184⟩⟩,⟨⟨(R Z827 u72 72),Z4638,Z7565,(R Z827 u72 72)⟩,⟨Z1470,Z5184,Z1470,Z1470⟩,⟨(R Z2537 u97 97),(R Z6162 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3308,(R Z7021 u108 108),Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3313,Z7028,(R u1 Z6 1)⟩,⟨(R u65 Z859 65),Z4666,Z7575,(R u65 Z859 65)⟩,⟨Z1483,Z5192,Z1483,Z1483⟩,⟨(R u98 Z2577 98),Z6248,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3539,(R (R (R Z7152 u71 71) u108 108) u110 110),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1038 u116 116),(R (R Z4794 u8 8) u72 72),(R Z7834 u110 110),(R Z1038 u116 116)⟩,⟨(R u27 Z1572 27),Z5409,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2797,(R Z6650 u108 108),Z2797,Z2797⟩⟩,⟨⟨Z560,Z3821,Z7291,Z560⟩,⟨Z1144,(R (R Z4873 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u101 Z1896 101),Z5710,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2943 121),Z6791,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z702,Z4162,Z7421,Z702⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5037,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2249,Z5956,Z2249,Z2249⟩,⟨Z3202,(R Z6910 u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R Z7053 u71 71),Z35⟩,⟨Z910,(R (R Z4741 u8 8) u72 72),Z7624,Z910⟩,⟨Z1508,Z5320,Z1508,Z1508⟩,⟨(R u52 Z2649 52),Z6344,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3601,Z7177,(R u1 Z408 1)⟩,⟨Z1089,(R (R Z4812 u8 8) u72 72),Z1089,Z1089⟩,⟨Z1626,Z5462,Z1626,Z1626⟩,⟨Z2836,Z6714,Z2836,Z2836⟩⟩,⟨⟨(R Z614 u108 108),Z3876,Z7318,(R Z614 u108 108)⟩,⟨Z1181,(R (R Z4894 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5752,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2979 121),Z6816,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z733,Z4230,(R Z7471 u108 108),Z733⟩,⟨Z1356,Z5073,Z1356,Z1356⟩,⟨Z2401,Z6038,Z2401,Z2401⟩,⟨Z3251,Z6932,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3415,(R Z7079 u71 71),(R u98 (R u65 Z71 65) 98)⟩,⟨Z932,(R (R Z4759 u8 8) u72 72),(R Z7675 u110 110),Z932⟩,⟨Z1526,Z5341,Z1526,Z1526⟩,⟨(R u52 Z2665 52),Z6438,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z485,Z3724,Z7213,Z485⟩,⟨Z1106,(R (R Z4834 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1647,Z5537,Z1647,Z1647⟩,⟨(R u52 Z2866 52),(R Z6734 u71 71),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z654,(R (R Z4002 u8 8) u72 72),(R Z7346 u108 108),Z654⟩,⟨Z1210,Z4914,Z1210,Z1210⟩,⟨(R u98 Z2152 98),Z5785,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R Z3100 u116 116),(R Z6864 u108 108),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z780,Z4350,Z7498,Z780⟩,⟨(R u91 Z1390 91),Z5097,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2432,(R Z6075 u108 108),Z2432,Z2432⟩,⟨Z3274,Z6956,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z165,Z3471,(R Z7102 u71 71),Z165⟩,⟨(R u91 Z982 91),(R (R Z4777 u8 8) u72 72),(R Z7722 u110 110),(R u91 Z982 91)⟩,⟨Z1545,Z5383,Z1545,Z1545⟩,⟨(R u101 Z2746 101),(R Z6508 u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z508,Z3756,Z7243,Z508⟩,⟨Z1128,(R (R Z4855 u8 8) u72 72),Z1128,Z1128⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5603,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u104 Z2905 104),Z6764,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z680,Z4078,Z7395,Z680⟩,⟨Z1236,Z4999,Z1236,Z1236⟩,⟨Z2229,Z5849,Z2229,Z2229⟩,⟨(R u121 Z3150 121),(R Z6887 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z807,Z4506,(R Z7547 u108 108),Z807⟩,⟨(R u91 Z1425 91),Z5160,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2461 u40 40),(R Z6124 u71 71),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3296,Z6981,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3317,Z7035,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z872 65),Z4718,Z7583,(R u65 Z872 65)⟩,⟨Z1495,Z5201,Z1495,Z1495⟩,⟨(R u98 Z2587 98),Z6276,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3548,(R (R Z7157 u71 71) u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨Z1042,(R (R Z4798 u8 8) u72 72),(R Z7841 u110 110),Z1042⟩,⟨(R u91 Z1586 91),Z5417,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2804 u102 102),(R Z6662 u110 110),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z580,Z3827,Z7295,Z580⟩,⟨Z1148,(R (R Z4880 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z5725,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2947 57),Z6795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z709,Z4182,(R Z7428 u110 110),Z709⟩,⟨Z1328,Z5051,Z1328,Z1328⟩,⟨(R u101 Z2320 101),Z5981,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3208 u110 110),Z6915,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R Z7057 u71 71),(R u1 Z40 1)⟩,⟨Z916,(R (R Z4746 u8 8) u72 72),(R Z7636 u108 108),Z916⟩,⟨Z1512,Z5324,Z1512,Z1512⟩,⟨(R u52 Z2653 52),(R Z6374 u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3614,Z7186,(R u65 Z437 65)⟩,⟨Z1094,(R (R Z4816 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1630,Z5474,Z1630,Z1630⟩,⟨Z2847,Z6718,Z2847,Z2847⟩⟩,⟨⟨Z618,Z3882,(R Z7326 u110 110),Z618⟩,⟨(R Z1195 u71 71),(R (R Z4898 u8 8) u72 72),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5765,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6823 u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z753,Z4250,(R Z7476 u110 110),Z753⟩,⟨(R u27 Z1377 27),Z5080,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2409,Z6046,Z2409,Z2409⟩,⟨Z3260,(R Z6939 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,(R Z7083 u71 71),(R u1 Z99 1)⟩,⟨Z936,(R (R Z4763 u8 8) u72 72),Z7680,Z936⟩,⟨Z1532,Z5354,Z1532,Z1532⟩,⟨(R u52 Z2670 52),(R Z6466 u108 108),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z491,Z3729,Z7224,Z491⟩,⟨Z1110,(R (R Z4840 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1652,Z5548,Z1652,Z1652⟩,⟨Z2874,(R (R Z6742 u71 71) u110 110),Z2874,Z2874⟩⟩,⟨⟨Z668,(R (R Z4018 u8 8) u72 72),Z7352,Z668⟩,⟨Z1219,Z4944,Z1219,Z1219⟩,⟨(R u35 Z2175 35),Z5790,(R u35 Z2175 35),(R u35 Z2175 35)⟩,⟨Z3105,(R Z6869 u110 110),Z3105,Z3105⟩⟩,⟨⟨Z787,Z4366,(R Z7506 u110 110),Z787⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨Z2436,Z6082,Z2436,Z2436⟩,⟨Z3279,Z6960,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z176,Z3489,(R (R Z7111 u71 71) u108 108),Z176⟩,⟨(R u52 Z1002 52),(R (R Z4782 u8 8) u72 72),Z7730,(R u52 Z1002 52)⟩,⟨Z1549,Z5394,Z1549,Z1549⟩,⟨Z2766,Z6524,Z2766,Z2766⟩⟩,⟨⟨Z512,Z3762,(R (R Z7272 u108 108) u110 110),Z512⟩,⟨Z1132,(R (R Z4859 u8 8) u72 72),Z1132,Z1132⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5636,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u121 Z2931 121),(R Z6772 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z684,Z4106,Z7399,Z684⟩,⟨Z1245,Z5014,Z1245,Z1245⟩,⟨Z2233,Z5853,Z2233,Z2233⟩,⟨Z3170,(R (R Z6894 u71 71) u108 108),Z3170,Z3170⟩⟩,⟨⟨Z815,Z4542,(R Z7552 u110 110),Z815⟩,⟨(R u91 Z1429 91),Z5173,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2481 104),(R (R Z6144 u71 71) u108 108),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3300,Z6989,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7040 u71 71),(R u65 Z22 65)⟩,⟨Z894,(R (R Z4733 u8 8) u72 72),(R (R Z7612 u108 108) u110 110),Z894⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨(R u52 (R u35 Z2600 35) 52),Z6302,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3566,(R (R Z7162 u71 71) u110 110),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4802 u8 8) u72 72),Z7848,(R (R Z1066 u5 5) u53 53)⟩,⟨(R u91 Z1596 91),Z5428,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2813,(R Z6672 u110 110),Z2813,Z2813⟩⟩,⟨⟨Z593,Z3860,Z7302,Z593⟩,⟨Z1160,(R (R Z4885 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5735,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u57 Z2953 57),Z6803,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z719 u110 110),Z4198,Z7433,(R Z719 u110 110)⟩,⟨Z1345,Z5060,Z1345,Z1345⟩,⟨Z2342,(R Z6002 u108 108),Z2342,Z2342⟩,⟨Z3219,Z6920,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R Z7066 u71 71),(R u65 Z63 65)⟩,⟨Z922,(R (R Z4750 u8 8) u72 72),Z7641,Z922⟩,⟨Z1516,Z5329,Z1516,Z1516⟩,⟨(R u52 Z2657 52),Z6390,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3619,(R Z7195 u108 108),(R u65 Z450 65)⟩,⟨Z1098,(R (R Z4822 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1635,Z5487,Z1635,Z1635⟩,⟨Z2856,(R Z6725 u110 110),Z2856,Z2856⟩⟩,⟨⟨(R Z639 u5 5),Z3891,Z7331,(R Z639 u5 5)⟩,⟨(R Z1199 u71 71),(R (R Z4902 u8 8) u72 72),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2096 121),Z5773,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6828,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z763,Z4298,Z7481,Z763⟩,⟨(R u91 Z1381 91),Z5084,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2415,Z6053,Z2415,Z2415⟩,⟨Z3265,Z6944,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3446,(R Z7090 u71 71),(R u65 Z117 65)⟩,⟨(R u91 Z964 91),(R (R Z4768 u8 8) u72 72),(R (R Z7712 u108 108) u110 110),(R u91 Z964 91)⟩,⟨Z1537,Z5372,Z1537,Z1537⟩,⟨(R u101 Z2729 101),(R Z6471 u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z497,Z3743,(R Z7231 u108 108),Z497⟩,⟨Z1114,(R (R Z4845 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1656,Z5577,Z1656,Z1656⟩,⟨(R u104 Z2888 104),Z6751,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z672,(R (R Z4034 u8 8) u72 72),(R Z7381 u108 108),Z672⟩,⟨(R Z1225 u8 8),Z4954,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2217 u99 99) u108 108),Z5820,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z3132 121),Z6875,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4406,Z7511,(R Z798 u8 8)⟩,⟨(R u27 Z1401 27),Z5119,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2442,Z6094,Z2442,Z2442⟩,⟨Z3283,Z6968,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z187,Z3496,(R Z7116 u71 71),Z187⟩,⟨Z1018,(R (R Z4786 u8 8) u72 72),(R (R Z7820 u108 108) u110 110),Z1018⟩,⟨(R u27 Z1554 27),Z5399,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2771,(R Z6633 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3800,(R Z7277 u108 108),(R u91 Z544 91)⟩,⟨Z1136,(R (R Z4864 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5677,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u121 Z2935 121),Z6777,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z688,Z4126,Z7406,Z688⟩,⟨(R Z1251 u72 72),Z5021,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2239,Z5863,Z2239,Z2239⟩,⟨Z3178,(R Z6899 u71 71),Z3178,Z3178⟩⟩,⟨⟨(R Z824 u72 72),Z4594,Z7558,(R Z824 u72 72)⟩,⟨Z1450,Z5178,Z1450,Z1450⟩,⟨(R u121 Z2523 121),(R Z6158 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3305,(R Z7017 u108 108),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R Z7048 u71 71),(R u65 Z28 65)⟩,⟨Z905,(R (R Z4737 u8 8) u72 72),(R Z7618 u110 110),Z905⟩,⟨Z1504,Z5282,Z1504,Z1504⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6328 u110 110),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3589,(R Z7171 u71 71),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1072,(R (R Z4807 u8 8) u72 72),Z1072,Z1072⟩,⟨Z1614,Z5438,Z1614,Z1614⟩,⟨(R (R Z2829 u39 39) u53 53),Z6704,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z605,Z3868,Z7308,Z605⟩,⟨Z1170,(R (R Z4890 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u104 Z2042 104),Z5748,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2975 121),(R Z6811 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z723 u110 110),Z4214,Z7441,(R Z723 u110 110)⟩,⟨Z1352,Z5068,Z1352,Z1352⟩,⟨Z2382,Z6024,Z2382,Z2382⟩,⟨Z3241,Z6927,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R Z7071 u71 71),(R u65 Z67 65)⟩,⟨Z927,(R (R Z4754 u8 8) u72 72),(R Z7670 u108 108),Z927⟩,⟨Z1520,Z5336,Z1520,Z1520⟩,⟨(R u52 Z2661 52),Z6406,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z480,Z3645,Z7203,Z480⟩,⟨Z1102,(R (R Z4826 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1642,Z5500,Z1642,Z1642⟩,⟨(R u52 Z2860 52),Z6730,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z3986 u8 8) u72 72),Z7338,(R (R Z644 u5 5) u45 45)⟩,⟨Z1203,Z4908,Z1203,Z1203⟩,⟨(R u121 Z2109 121),Z5779,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 Z3069 52),Z6836,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R Z774 u71 71),Z4326,Z7489,(R Z774 u71 71)⟩,⟨(R u91 Z1385 91),Z5090,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,Z6058,Z2427,Z2427⟩,⟨Z3269,Z6948,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z161,Z3463,(R Z7095 u71 71),Z161⟩,⟨(R u91 Z973 91),(R (R Z4773 u8 8) u72 72),(R Z7717 u108 108),(R u91 Z973 91)⟩,⟨Z1541,Z5378,Z1541,Z1541⟩,⟨(R u101 Z2738 101),Z6484,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3750,Z7236,Z501⟩,⟨Z1124,(R (R Z4849 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u98 Z1753 98),Z5581,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u104 Z2895 104),Z6759,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z676,Z4050,(R Z7386 u110 110),Z676⟩,⟨Z1229,Z4963,Z1229,Z1229⟩,⟨Z2224,Z5844,Z2224,Z2224⟩,⟨(R u121 Z3142 121),Z6882,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4478,Z7519,(R Z802 u8 8)⟩,⟨(R u91 Z1421 91),Z5131,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,(R Z6114 u71 71),Z2451,Z2451⟩,⟨Z3291,(R Z6976 u110 110),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z191,Z3521,(R Z7123 u71 71),Z191⟩,⟨Z1029,(R (R Z4790 u8 8) u72 72),(R Z7825 u108 108),Z1029⟩,⟨(R u27 Z1564 27),Z5403,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2786,(R Z6645 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z554 91),Z3816,(R Z7282 u110 110),(R u91 Z554 91)⟩,⟨Z1140,(R (R Z4868 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5695,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u121 Z2939 121),(R Z6786 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z694,Z4146,(R Z7416 u108 108),Z694⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5026,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2243,Z5870,Z2243,Z2243⟩,⟨Z3186,Z6903,Z3186,Z3186⟩⟩,⟨⟨(R Z828 u72 72),Z4642,Z7567,(R Z828 u72 72)⟩,⟨Z1475,Z5185,Z1475,Z1475⟩,⟨Z2541,(R Z6164 u71 71),Z2541,Z2541⟩,⟨Z3309,(R Z7022 u110 110),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3314,Z7029,(R u1 Z9 1)⟩,⟨(R u65 Z862 65),Z4670,Z7577,(R u65 Z862 65)⟩,⟨Z1487,Z5193,Z1487,Z1487⟩,⟨(R u98 Z2584 98),Z6252,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3545,(R (R Z7153 u71 71) u108 108),(R u101 (R u65 Z239 65) 101)⟩,⟨(R Z1039 u116 116),(R (R Z4795 u8 8) u72 72),(R Z7835 u110 110),(R Z1039 u116 116)⟩,⟨(R u91 Z1580 91),Z5412,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2800 u102 102),(R Z6652 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z565,Z3823,Z7292,Z565⟩,⟨Z1145,(R (R Z4874 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u101 Z1897 101),Z5713,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2944 121),Z6792,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z703,Z4170,Z7422,Z703⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5039,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z5958 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3205 u110 110),(R Z6911 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R Z7054 u71 71),(R u1 Z36 1)⟩,⟨Z911,(R (R Z4742 u8 8) u72 72),Z7625,Z911⟩,⟨Z1509,Z5321,Z1509,Z1509⟩,⟨(R u52 Z2650 52),Z6350,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3602,(R Z7181 u108 108),(R u1 Z411 1)⟩,⟨Z1091,(R (R Z4813 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1627,Z5468,Z1627,Z1627⟩,⟨Z2839,Z6715,Z2839,Z2839⟩⟩,⟨⟨(R Z615 u108 108),Z3879,Z7319,(R Z615 u108 108)⟩,⟨Z1183,(R (R Z4895 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5761,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2980 121),Z6817,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4238,(R Z7472 u108 108),Z739⟩,⟨Z1357,Z5076,Z1357,Z1357⟩,⟨(R (R Z2403 u39 39) u45 45),Z6040,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3257,Z6933,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7080 u71 71),Z88⟩,⟨Z933,(R (R Z4760 u8 8) u72 72),(R Z7676 u110 110),Z933⟩,⟨Z1527,Z5342,Z1527,Z1527⟩,⟨(R u52 Z2666 52),Z6440,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z486,Z3725,Z7215,Z486⟩,⟨Z1107,(R (R Z4835 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1648,Z5543,Z1648,Z1648⟩,⟨Z2868,(R Z6735 u71 71),Z2868,Z2868⟩⟩,⟨⟨Z660,(R (R Z4006 u8 8) u72 72),(R Z7347 u110 110),Z660⟩,⟨Z1212,Z4917,Z1212,Z1212⟩,⟨(R u98 Z2163 98),Z5786,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R Z3101 u108 108),(R Z6866 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z781,Z4354,Z7499,Z781⟩,⟨(R u91 Z1391 91),Z5099,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,(R Z6076 u108 108),Z2433,Z2433⟩,⟨Z3275,Z6957,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3472,(R Z7104 u71 71),(R Z166 u8 8)⟩,⟨Z985,(R (R Z4779 u8 8) u72 72),Z7724,Z985⟩,⟨Z1546,Z5387,Z1546,Z1546⟩,⟨Z2748,(R Z6510 u110 110),Z2748,Z2748⟩⟩,⟨⟨Z509,Z3757,Z7245,Z509⟩,⟨Z1129,(R (R Z4856 u8 8) u72 72),Z1129,Z1129⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5606,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2907 u116 116),Z6765,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z681,Z4086,Z7396,Z681⟩,⟨Z1238,Z5002,Z1238,Z1238⟩,⟨Z2230,Z5850,Z2230,Z2230⟩,⟨Z3155,(R Z6888 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z809,Z4522,(R Z7549 u108 108),Z809⟩,⟨(R u91 Z1426 91),Z5162,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2469 104),(R Z6128 u71 71),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3297,(R Z6985 u108 108),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z7036,(R u65 Z19 65)⟩,⟨(R u65 Z875 65),Z4722,Z7585,(R u65 Z875 65)⟩,⟨Z1496,Z5204,Z1496,Z1496⟩,⟨(R Z2589 u116 116),Z6286,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3550,(R (R Z7158 u71 71) u110 110),(R Z294 u72 72)⟩,⟨Z1044,(R (R Z4799 u8 8) u72 72),(R Z7842 u110 110),Z1044⟩,⟨(R u91 Z1590 91),Z5420,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2805 u102 102),(R Z6664 u110 110),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z583,Z3833,Z7296,Z583⟩,⟨Z1151,(R (R Z4881 u8 8) u72 72),Z1151,Z1151⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5728,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u57 Z2949 57),(R Z6799 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z711,Z4186,Z7429,Z711⟩,⟨Z1329,Z5052,Z1329,Z1329⟩,⟨(R u101 Z2322 101),Z5982,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3209 u110 110),Z6916,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R (R Z7061 u71 71) u108 108),(R u1 Z41 1)⟩,⟨Z918,(R (R Z4747 u8 8) u72 72),(R Z7637 u110 110),Z918⟩,⟨Z1513,Z5325,Z1513,Z1513⟩,⟨(R u52 Z2654 52),(R Z6376 u108 108),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3615,Z7187,(R u65 Z441 65)⟩,⟨Z1095,(R (R Z4819 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1631,Z5476,Z1631,Z1631⟩,⟨Z2853,Z6719,Z2853,Z2853⟩⟩,⟨⟨Z621,Z3883,Z7327,Z621⟩,⟨Z1196,(R (R Z4899 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2064,Z5769,Z2064,Z2064⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6824,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z754,Z4254,(R Z7477 u110 110),Z754⟩,⟨(R u91 Z1378 91),Z5081,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,Z6048,Z2411,Z2411⟩,⟨Z3262,(R Z6940 u110 110),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3441,(R Z7084 u71 71),(R u1 Z100 1)⟩,⟨(R u27 Z941 27),(R (R Z4764 u8 8) u72 72),Z7681,(R u27 Z941 27)⟩,⟨Z1533,Z5361,Z1533,Z1533⟩,⟨(R u52 Z2671 52),(R Z6468 u108 108),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z492,Z3730,Z7225,Z492⟩,⟨Z1111,(R (R Z4842 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1653,Z5569,Z1653,Z1653⟩,⟨(R u52 Z2877 52),(R Z6743 u71 71),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z669,(R (R Z4022 u8 8) u72 72),(R (R Z7377 u108 108) u110 110),Z669⟩,⟨(R Z1222 u8 8),Z4946,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u35 Z2179 35),Z5793,(R u35 Z2179 35),(R u35 Z2179 35)⟩,⟨(R u57 Z3106 57),(R Z6871 u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z789,Z4378,Z7507,Z789⟩,⟨(R u27 Z1395 27),Z5115,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2438,Z6084,Z2438,Z2438⟩,⟨Z3280,(R Z6964 u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z177,Z3491,(R (R Z7112 u71 71) u110 110),Z177⟩,⟨(R u52 Z1005 52),(R (R Z4783 u8 8) u72 72),Z7731,(R u52 Z1005 52)⟩,⟨Z1550,Z5395,Z1550,Z1550⟩,⟨(R u38 Z2767 38),Z6526,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3763,(R Z7273 u108 108),(R u27 Z518 27)⟩,⟨Z1133,(R (R Z4860 u8 8) u72 72),Z1133,Z1133⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5661,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u121 Z2932 121),(R Z6773 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z685,Z4110,Z7400,Z685⟩,⟨(R Z1248 u72 72),Z5016,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2235,Z5854,Z2235,Z2235⟩,⟨Z3172,(R (R Z6895 u71 71) u110 110),Z3172,Z3172⟩⟩,⟨⟨Z816,Z4546,(R Z7554 u110 110),Z816⟩,⟨(R u91 Z1430 91),Z5175,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R (R Z6146 u71 71) u110 110),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3302,Z6990,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R Z7041 u71 71),(R u65 Z24 65)⟩,⟨Z896,(R (R Z4734 u8 8) u72 72),(R Z7615 u108 108),Z896⟩,⟨Z1501,Z5230,Z1501,Z1501⟩,⟨Z2633,Z6304,Z2633,Z2633⟩⟩,⟨⟨(R Z298 u102 102),Z3572,(R Z7164 u71 71),(R Z298 u102 102)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4804 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u91 Z1597 91),Z5430,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2815,Z6678,Z2815,Z2815⟩⟩,⟨⟨Z596,Z3861,Z7304,Z596⟩,⟨Z1164,(R (R Z4886 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5736,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2955 57),Z6804,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z720 u110 110),Z4202,(R Z7437 u108 108),(R Z720 u110 110)⟩,⟨Z1347,Z5063,Z1347,Z1347⟩,⟨Z2345,(R Z6008 u110 110),Z2345,Z2345⟩,⟨Z3233,Z6921,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R Z7068 u71 71),(R u65 Z64 65)⟩,⟨Z923,(R (R Z4751 u8 8) u72 72),Z7642,Z923⟩,⟨Z1517,Z5333,Z1517,Z1517⟩,⟨(R u52 Z2658 52),Z6394,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z455,Z3620,(R Z7196 u110 110),Z455⟩,⟨Z1099,(R (R Z4823 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1636,Z5491,Z1636,Z1636⟩,⟨Z2857,Z6726,Z2857,Z2857⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z3974 u8 8) u72 72),Z7332,(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1200 u71 71),(R (R Z4903 u8 8) u72 72),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u121 Z2100 121),Z5774,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6832 u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z766,Z4302,Z7486,Z766⟩,⟨(R u91 Z1382 91),Z5085,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2416,Z6054,Z2416,Z2416⟩,⟨Z3266,Z6945,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3447,(R Z7092 u71 71),(R (R Z139 u71 71) u99 99)⟩,⟨(R u91 Z967 91),(R (R Z4769 u8 8) u72 72),(R Z7713 u108 108),(R u91 Z967 91)⟩,⟨Z1538,Z5374,Z1538,Z1538⟩,⟨(R u101 Z2732 101),(R Z6472 u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z498,Z3745,(R Z7232 u110 110),Z498⟩,⟨Z1115,(R (R Z4846 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1657,Z5578,Z1657,Z1657⟩,⟨Z2889,Z6752,Z2889,Z2889⟩⟩,⟨⟨Z673,(R (R Z4038 u8 8) u72 72),(R Z7382 u108 108),Z673⟩,⟨(R Z1226 u8 8),Z4955,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2219 u108 108),Z5830,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3136 121),Z6876,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4410,(R Z7515 u108 108),(R Z799 u8 8)⟩,⟨(R u27 Z1402 27),Z5122,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,Z6096,Z2445,Z2445⟩,⟨Z3284,Z6969,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3505,(R Z7117 u71 71),(R Z188 u72 72)⟩,⟨Z1021,(R (R Z4787 u8 8) u72 72),(R (R Z7821 u108 108) u110 110),Z1021⟩,⟨(R u27 Z1558 27),Z5400,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2775 u53 53),(R Z6636 u108 108),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u91 Z546 91),Z3810,(R Z7278 u110 110),(R u91 Z546 91)⟩,⟨Z1137,(R (R Z4865 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1818,Z5683,Z1818,Z1818⟩,⟨(R u121 Z2936 121),Z6779,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z689,Z4130,Z7408,Z689⟩,⟨(R Z1252 u72 72),Z5022,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2240,Z5865,Z2240,Z2240⟩,⟨Z3180,(R Z6900 u71 71),Z3180,Z3180⟩⟩,⟨⟨(R Z825 u72 72),Z4614,Z7560,(R Z825 u72 72)⟩,⟨Z1455,Z5180,Z1455,Z1455⟩,⟨(R u121 Z2529 121),(R Z6159 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R Z7019 u108 108),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3341,(R Z7050 u71 71),(R u65 Z29 65)⟩,⟨Z906,(R (R Z4738 u8 8) u72 72),(R Z7620 u110 110),Z906⟩,⟨Z1505,Z5292,Z1505,Z1505⟩,⟨(R (R Z2645 u99 99) u116 116),Z6338,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3591,(R Z7172 u71 71),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1077,(R (R Z4809 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1620,Z5441,Z1620,Z1620⟩,⟨(R (R Z2830 u39 39) u53 53),Z6706,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z608,Z3873,(R Z7313 u108 108),Z608⟩,⟨Z1175,(R (R Z4891 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u104 Z2043 104),Z5749,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u121 Z2976 121),(R Z6812 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,Z4218,Z7443,Z724⟩,⟨Z1353,Z5069,Z1353,Z1353⟩,⟨Z2388,Z6026,Z2388,Z2388⟩,⟨Z3245,Z6929,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3390,(R (R Z7075 u71 71) u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z929,(R (R Z4755 u8 8) u72 72),(R Z7671 u108 108),Z929⟩,⟨Z1521,Z5337,Z1521,Z1521⟩,⟨(R u52 Z2662 52),(R Z6421 u108 108),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z481,Z3647,(R Z7208 u108 108),Z481⟩,⟨Z1103,(R (R Z4827 u8 8) u72 72),Z1103,Z1103⟩,⟨Z1643,Z5501,Z1643,Z1643⟩,⟨Z2861,(R Z6731 u71 71),Z2861,Z2861⟩⟩,⟨⟨Z647,(R (R Z3990 u8 8) u72 72),Z7340,Z647⟩,⟨Z1205,Z4910,Z1205,Z1205⟩,⟨(R Z2112 u97 97),Z5780,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z3072 52),Z6837,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R Z775 u71 71),Z4334,(R Z7494 u108 108),(R Z775 u71 71)⟩,⟨(R u91 Z1387 91),Z5091,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2429,Z6060,Z2429,Z2429⟩,⟨Z3270,(R Z6952 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3465,(R Z7096 u71 71),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),(R (R Z4774 u8 8) u72 72),(R Z7718 u110 110),(R u91 Z977 91)⟩,⟨Z1542,Z5379,Z1542,Z1542⟩,⟨(R u101 Z2740 101),Z6486,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z504,Z3752,Z7237,Z504⟩,⟨Z1125,(R (R Z4852 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u98 Z1754 98),Z5584,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u104 Z2899 104),Z6761,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z677,Z4054,(R Z7387 u110 110),Z677⟩,⟨Z1231,Z4964,Z1231,Z1231⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨(R u121 Z3143 121),(R Z6884 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4486,Z7520,(R Z803 u8 8)⟩,⟨(R u91 Z1422 91),Z5135,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2454,(R Z6116 u71 71),Z2454,Z2454⟩,⟨Z3292,Z6977,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3522,(R Z7125 u71 71),(R Z192 u72 72)⟩,⟨Z1032,(R (R Z4791 u8 8) u72 72),(R Z7830 u108 108),Z1032⟩,⟨(R u27 Z1565 27),Z5404,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2790,(R Z6646 u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z555 91),Z3817,Z7284,(R u91 Z555 91)⟩,⟨Z1141,(R (R Z4869 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u52 Z1838 52),Z5700,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2940 121),(R Z6787 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z698,Z4150,(R Z7417 u110 110),Z698⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5029,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2244,Z5871,Z2244,Z2244⟩,⟨Z3193,Z6904,Z3193,Z3193⟩⟩,⟨⟨(R Z829 u72 72),Z4646,(R Z7571 u108 108),(R Z829 u72 72)⟩,⟨Z1476,Z5187,Z1476,Z1476⟩,⟨(R u52 Z2554 52),(R Z6166 u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3310,(R Z7024 u110 110),Z3310,Z3310⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38116 ok38116)
