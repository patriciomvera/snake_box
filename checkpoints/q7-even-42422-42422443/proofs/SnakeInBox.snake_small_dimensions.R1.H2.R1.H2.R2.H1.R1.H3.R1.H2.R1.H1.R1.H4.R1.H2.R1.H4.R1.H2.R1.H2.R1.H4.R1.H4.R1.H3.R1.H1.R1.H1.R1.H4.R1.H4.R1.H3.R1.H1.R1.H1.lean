import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s18751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214464286772) (lf 57349) (lf 57349)) (node (lf 15704899746) (lf 1622086) (lf 15704899746) (lf 15704899746)) (lf 1513271052884099144) (lf 139104664527069)) (node (node (lf 122891) (lf 900803493190008856) (lf 122891) (lf 122891)) (lf 516135) (lf 16846151899) (lf 3424553)) (node (node (lf 10268893319) (lf 1144000075715772444) (lf 10268893319) (lf 10268893319)) (lf 1135012671898730652) (lf 16443613413) (lf 3178861)) (node (node (lf 2617548835) (lf 107761535320076) (lf 2617548835) (lf 2617548835)) (lf 8486466154191170060422) (lf 1007733) (lf 107212853051420))) (node (node (node (lf 873787397950718084) (lf 1080971125838446656) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1360121175547961382) (lf 96768029491236) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 1744981) (lf 17114734785)) (node (node (lf 96217938927759) (lf 9297915703657241051164) (lf 96217938927759) (lf 96217938927759)) (lf 8120705081) (lf 9298167940976811344028) (lf 3391803)) (node (node (lf 1253513) (lf 8117206978352254140424) (lf 1253513) (lf 1253513)) (lf 12819325103) (lf 16175128745) (lf 3449251)) (node (node (lf 99517145063587) (lf 122055320911886) (lf 99517145063587) (lf 99517145063587)) (lf 1646789) (lf 8389566549) (lf 900827138461597726))) (node (node (node (lf 13221798021) (lf 1008923977362178134) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 8707755012281399296048) (lf 62126769446959) (lf 62126769446959)) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 792713258540826760) (lf 9297942725255005323292) (lf 792713258540826760) (lf 792713258540826760)) (lf 16845856923) (lf 9371950412022486253726) (lf 3211591)) (node (node (lf 51129237069837) (lf 114358336749576) (lf 51129237069837) (lf 51129237069837)) (lf 106115557171377) (lf 1941739) (lf 3539327)) (node (node (lf 15503532199) (lf 114359544709146) (lf 15503532199) (lf 15503532199)) (lf 1925327) (lf 8523849851) (lf 1135014319756378152))) (node (node (node (lf 40134926082057) (lf 1135039060579942512) (lf 40134926082057) (lf 40134926082057)) (node (lf 1080961229026295952) (lf 8707800060372300988486) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1008923978503880856) (lf 3260687)) (node (node (lf 12147990681) (lf 9298113862040845713436) (lf 12147990681) (lf 12147990681)) (lf 68723839311917) (lf 6913040483) (lf 3490135)) (node (node (lf 52228882915351) (lf 120955675049996) (lf 52228882915351) (lf 52228882915351)) (lf 11953940565910645915652) (lf 1080994218402152652) (lf 125357412974692)) (node (node (lf 97318121824421) (lf 122057602613296) (lf 97318121824421) (lf 97318121824421)) (lf 5436465223) (lf 14020088513050675347516) (lf 878307492130979886)))) (node (node (node (node (lf 286727) (lf 900827140340645946) (lf 286727) (lf 286727)) (node (lf 33538393350181) (lf 122060555403356) (lf 33538393350181) (lf 33538393350181)) (lf 132505178579089) (lf 210015244730462)) (node (node (lf 1206988890263601156) (lf 7822131141761518780444) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1515687) (lf 1810525) (lf 3457327)) (node (node (lf 10671546503) (lf 864777994169057310) (lf 10671546503) (lf 10671546503)) (lf 4362592303) (lf 16443547813) (lf 3309933)) (node (node (lf 1859747) (lf 8707854071681992327180) (lf 1859747) (lf 1859747)) (lf 44535120453641) (lf 811091) (lf 878307490923020316))) (node (node (node (lf 2483134469) (lf 954873085252239432) (lf 2483134469) (lf 2483134469)) (node (lf 11879702671) (lf 8707800041680603316260) (lf 11879702671) (lf 11879702671)) (lf 14832804051) (lf 16980385985)) (node (node (lf 927837191354318991) (lf 900805692213264412) (lf 927837191354318991) (lf 927837191354318991)) (lf 12953526453) (lf 1826911) (lf 3375425)) (node (node (lf 17044376608787) (lf 108860778528776) (lf 17044376608787) (lf 17044376608787)) (lf 17114325167) (lf 16174882985) (lf 3187075)) (node (node (lf 810740302977712260) (lf 8707655914397899292686) (lf 810740302977712260) (lf 810740302977712260)) (lf 14027399305) (lf 7852433461) (lf 107212987891742))) (node (node (node (lf 4764852231) (lf 1026943873429831776) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446953) (lf 120958090969136) (lf 62126769446953) (lf 62126769446953)) (lf 14967038103) (lf 3211529)) (node (node (lf 936845489248256136) (lf 8412553052910864777244) (lf 936845489248256136) (lf 936845489248256136)) (lf 35738222026797) (lf 193520556818524) (lf 3195211)) (node (node (lf 10537361549) (lf 8707863076682223829000) (lf 10537361549) (lf 10537361549)) (lf 869299194305118384) (lf 68727060930667) (lf 107212988088350)) (node (node (lf 15503581351) (lf 8707655920994969059354) (lf 15503581351) (lf 15503581351)) (lf 1053962173398220994) (lf 8523833403) (lf 107215269134380))) (node (node (node (lf 9740205152083657170950) (lf 900805697045331996) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11363716799950966136868) (lf 129755660517446) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 123159531028632) (lf 3375385)) (node (node (lf 14295670941) (lf 9298122869240100470812) (lf 14295670941) (lf 14295670941)) (lf 68723570810909) (lf 1876069) (lf 3318163)) (node (node (lf 10551816850382935736334) (lf 6936714439023520940044) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8412670170696942895236) (lf 1974385) (lf 131954482741360)) (node (node (lf 11342766217) (lf 108864268189756) (lf 11342766217) (lf 11342766217)) (lf 5302181903) (lf 16980599021) (lf 1026927929101942830)))) (node (node (node (node (lf 1335429) (lf 107214866939962) (lf 1335429) (lf 1335429)) (node (lf 59927477755949) (lf 1818718) (lf 59927477755949) (lf 59927477755949)) (lf 8855446076609906966728) (lf 17114816735)) (node (node (lf 918820095555379332) (lf 711654511084814364) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368215) (lf 68725718556701) (lf 3424565)) (node (node (lf 1253401) (lf 900815587817930796) (lf 1253401) (lf 1253401)) (lf 8523341883) (lf 1892455) (lf 3482023)) (node (node (lf 29140078370853) (lf 84671925010446) (lf 29140078370853) (lf 29140078370853)) (lf 110514274869385) (lf 2056403) (lf 1035935127148740636))) (node (node (node (lf 1122437) (lf 1080973874818842696) (lf 1122437) (lf 1122437)) (node (lf 12819226767) (lf 122056797306916) (lf 12819226767) (lf 12819226767)) (lf 14832804037) (lf 139654889996480)) (node (node (lf 114908697059469) (lf 1080949679992438812) (lf 114908697059469) (lf 114908697059469)) (lf 12953526425) (lf 69825364418591) (lf 3547567)) (node (node (lf 102815008776339) (lf 1114120) (lf 102815008776339) (lf 102815008776339)) (lf 11806208975238779568176) (lf 126459139653800) (lf 3416479)) (node (node (lf 1368103) (lf 114358739402766) (lf 1368103) (lf 1368103)) (lf 647179) (lf 16443547861) (lf 878300894658461736))) (node (node (node (lf 13355786375) (lf 1135030264486920288) (lf 13355786375) (lf 13355786375)) (node (lf 132503030849705) (lf 120958896275516) (lf 132503030849705) (lf 132503030849705)) (lf 14430150809) (lf 3195149)) (node (node (lf 1237139) (lf 9371783744745506291740) (lf 1237139) (lf 1237139)) (lf 68723570860085) (lf 123710025212113) (lf 3244369)) (node (node (lf 121506572230797) (lf 84671790792716) (lf 121506572230797) (lf 121506572230797)) (lf 1614019) (lf 62129722662957) (lf 107214464483380)) (node (node (lf 26940786663433) (lf 114360215797796) (lf 26940786663433) (lf 26940786663433)) (lf 14027432077) (lf 16980598971) (lf 123158389325868))) (node (node (node (lf 110512261177481) (lf 109960827043884) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702591025317) (lf 122059750096976) (lf 134702591025317) (lf 134702591025317)) (lf 8255152219) (lf 3162395)) (node (node (lf 954862087250788484) (lf 9298167905236374257692) (lf 954862087250788484) (lf 954862087250788484)) (lf 106115557187741) (lf 59930162274341) (lf 3391845)) (node (node (lf 122606218043535) (lf 8707601870102859120652) (lf 122606218043535) (lf 122606218043535)) (lf 98530627489893313900199942) (lf 1657386792527724592) (lf 139651064135806)) (node (node (lf 12416524453) (lf 114362363281476) (lf 12416524453) (lf 12416524453)) (lf 14027448463) (lf 139105067180221) (lf 878304193998700596)))) (node (node (node (node (lf 1597575) (lf 954870336271843392) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 7305703376888051138596) (lf 59927477723149) (lf 59927477723149)) (lf 8855446076609906933904) (lf 17114833137)) (node (node (lf 1171471) (lf 7379454319987958022172) (lf 1171471) (lf 1171471)) (lf 3825639449) (lf 12839492374438441811996) (lf 3408183)) (node (node (lf 153935386189832) (lf 76974940848136) (lf 153935386189832) (lf 153935386189832)) (lf 12953575611) (lf 15503777959) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 107761669537806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1646791) (lf 8121131109) (lf 107212987269150))) (node (node (node (lf 11074117765) (lf 1008922877850550356) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 7674728336952530599984) (lf 35737416622125) (lf 35737416622125)) (lf 2007253) (lf 3162371)) (node (node (lf 97316510998665) (lf 6862972507520915324956) (lf 97316510998665) (lf 97316510998665)) (lf 12819341499) (lf 8265145767599913156766) (lf 3260741)) (node (node (lf 981886983818403986) (lf 7305757404690416893960) (lf 981886983818403986) (lf 981886983818403986)) (lf 1441187618913452080) (lf 7315742819) (lf 3383707)) (node (node (lf 3154436103) (lf 129751902421006) (lf 3154436103) (lf 3154436103)) (lf 1794253) (lf 25233924212) (lf 1008913530189774888))) (node (node (node (lf 13355901063) (lf 1144039662764933220) (lf 13355901063) (lf 13355901063)) (node (lf 132503030800529) (lf 114362363281476) (lf 132503030800529) (lf 132503030800529)) (lf 15101239449) (lf 3326221)) (node (node (lf 10537345171) (lf 9371846795140289593372) (lf 10537345171) (lf 10537345171)) (lf 35738221977645) (lf 15101305041) (lf 3359063)) (node (node (lf 121508719730829) (lf 103363488743436) (lf 121508719730829) (lf 121508719730829)) (lf 1613893) (lf 13429788193594314407980) (lf 109964250185800)) (node (node (lf 10920724719606218145828) (lf 107763951239216) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15906611405) (lf 2072701) (lf 138551552344108))) (node (node (node (lf 7379454317793297612932) (lf 1080973871396290632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098981675520925860) (lf 129757271130206) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832853203) (lf 3178789)) (node (node (lf 5838675991) (lf 1080949680529866780) (lf 5838675991) (lf 5838675991)) (lf 139100906021021) (lf 13134604257418382180388) (lf 3408231)) (node (node (lf 999903581552459926) (lf 8707655913298387664908) (lf 999903581552459926) (lf 999903581552459926)) (lf 127008023044231) (lf 16175177937) (lf 1026927927625547800)) (node (node (lf 12416524425) (lf 1605700) (lf 12416524425) (lf 12416524425)) (lf 999913480378695822) (lf 16980549821) (lf 1008913530995081268))))) (node (node (node (node (node (lf 155653) (lf 1135014320561684532) (lf 155653) (lf 155653)) (node (lf 15704998062) (lf 120960238452816) (lf 15704998062) (lf 15704998062)) (lf 1513271053890756686) (lf 139104664527037)) (node (node (lf 221195) (lf 711654505984540700) (lf 221195) (lf 221195)) (lf 516119) (lf 14967070875) (lf 3457321)) (node (node (lf 14429659287) (lf 9372080982320913285148) (lf 14429659287) (lf 14429659287)) (lf 1135012671898681500) (lf 15906676933) (lf 3195245)) (node (node (lf 11208532131) (lf 108861046964236) (lf 11208532131) (lf 11208532131)) (lf 1646665) (lf 958563) (lf 878297595318222876))) (node (node (node (lf 872488965) (lf 107215269593152) (lf 872488965) (lf 872488965)) (node (lf 11142112670088899641358) (lf 8707709969688055742500) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 51132995625029) (lf 17114603713)) (node (node (lf 113810124972175) (lf 9371702679952213475356) (lf 113810124972175) (lf 113810124972175)) (lf 3825541145) (lf 9298167940976811278492) (lf 3522875)) (node (node (lf 1515673) (lf 90169080578056) (lf 1515673) (lf 1515673)) (lf 12819325087) (lf 16175112393) (lf 3473785)) (node (node (lf 125906229436579) (lf 129751902421006) (lf 125906229436579) (lf 125906229436579)) (lf 13490495625) (lf 8389566517) (lf 954870333990141982))) (node (node (node (lf 1105927) (lf 1026938375871692886) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 108863462883376) (lf 35737416605737) (lf 35737416605737)) (lf 14967038163) (lf 3547567)) (node (node (lf 936828446616682632) (lf 9371729701549977747484) (lf 936828446616682632) (lf 936828446616682632)) (lf 1126004373065261210) (lf 1843297) (lf 3227975)) (node (node (lf 51131384569883) (lf 8191345235418162102280) (lf 51131384569883) (lf 51131384569883)) (lf 12953559225) (lf 1925347) (lf 109964249595915)) (node (node (lf 11745419427) (lf 120956614574106) (lf 11745419427) (lf 11745419427)) (lf 1794243) (lf 8389615723) (lf 1144021519011135528))) (node (node (node (lf 9740061028098481635332) (lf 138551552344184) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1080969475564880016) (lf 114362497499206) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 123159665344664) (lf 3326223)) (node (node (lf 14295474329) (lf 9371900838335818137628) (lf 14295474329) (lf 14295474329)) (lf 68723839311901) (lf 15504023779) (lf 3195229)) (node (node (lf 52228882915343) (lf 122055186694156) (lf 52228882915343) (lf 52228882915343)) (lf 8412670172896167502018) (lf 1135039063399416012) (lf 126456924602470)) (node (node (lf 92919941079177) (lf 129754184122416) (lf 92919941079177) (lf 92919941079177)) (lf 6376005711) (lf 14020088513050675216444) (lf 900827139535339566)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870335869190202) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 129757136912476) (lf 26941055082509) (lf 26941055082509)) (lf 123709085524113) (lf 210015244730430)) (node (node (lf 1206988891270258698) (lf 7895918118056491204636) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1515671) (lf 68725987057749) (lf 3211569)) (node (node (lf 14429708439) (lf 900806791724892190) (lf 14429708439) (lf 14429708439)) (lf 4362592287) (lf 15369543845) (lf 3285391)) (node (node (lf 1351717) (lf 120955675049996) (lf 1351717) (lf 1351717)) (lf 44535120437257) (lf 1666398940121808978) (lf 900827138327379996))) (node (node (node (lf 4630618117) (lf 963880284506996808) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 114360215797796) (lf 97318524477583) (lf 97318524477583)) (lf 14295916741) (lf 16175079617)) (node (node (lf 927837191354310790) (lf 954848888547016732) (lf 927837191354310790) (lf 927837191354310790)) (lf 12416622761) (lf 69825498701911) (lf 3408193)) (node (node (lf 85232590831888008332066826) (lf 114358336749576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 17114325151) (lf 131956832239816) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 96766553096206) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1646729) (lf 16980549861) (lf 1135014319085289502))) (node (node (node (lf 9597689991) (lf 1035951072684589152) (lf 9597689991) (lf 9597689991)) (node (lf 11216124826914795126824) (lf 107764756545596) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14430036119) (lf 3227913)) (node (node (lf 936845489248239752) (lf 8855274910680699322396) (lf 936845489248239752) (lf 936845489248239752)) (lf 35738222026781) (lf 193520556818512) (lf 3342667)) (node (node (lf 12684861595) (lf 129751499767816) (lf 12684861595) (lf 12684861595)) (lf 1597507) (lf 62129722712109) (lf 107213659177000)) (node (node (lf 15503515783) (lf 96768029491236) (lf 15503515783) (lf 15503515783)) (lf 14027432133) (lf 8255266875) (lf 109964249595948))) (node (node (node (lf 9740205152083657170948) (lf 1134992877669023772) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1387172460931514421) (lf 8191345275000580702288) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 1794139) (lf 3408153)) (node (node (lf 810733705035399300) (lf 9371909845535072895004) (lf 810733705035399300) (lf 810733705035399300)) (lf 68723570745373) (lf 59930162520133) (lf 3440993)) (node (node (lf 87421577519247) (lf 7231862344203410636812) (lf 87421577519247) (lf 87421577519247)) (lf 8412670172895966150788) (lf 62129722499121) (lf 9664659523)) (node (node (lf 101716705222821) (lf 120958896275516) (lf 101716705222821) (lf 101716705222821)) (lf 6375989263) (lf 16980599005) (lf 1080971124630487086)))) (node (node (node (node (lf 1597573) (lf 1135014320964337722) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 1933420) (lf 59926672416781) (lf 59926672416781)) (lf 8265082710607389065360) (lf 17114816703)) (node (node (lf 112159850864772) (lf 9297870667660967264284) (lf 112159850864772) (lf 112159850864772)) (lf 104465954029718) (lf 12839492374438441861204) (lf 3473717)) (node (node (lf 153933305790472) (lf 900825483422728236) (lf 153933305790472) (lf 153933305790472)) (lf 4228243487) (lf 196819494387750) (lf 3359091)) (node (node (lf 55528357437477) (lf 90169483231246) (lf 55528357437477) (lf 55528357437477)) (lf 14027399367) (lf 137455329886418) (lf 107212853674012))) (node (node (node (lf 11074084997) (lf 109964249989192) (lf 11074084997) (lf 11074084997)) (node (lf 855780697969049742) (lf 129753378816036) (lf 855780697969049742) (lf 855780697969049742)) (lf 16443482325) (lf 1144052859925168320)) (node (node (lf 97316511015049) (lf 85769960390684) (lf 97316511015049) (lf 97316511015049)) (lf 12416524441) (lf 105784551419033653416149022) (lf 3178821)) (node (node (lf 120409073901723) (lf 8707601867903835865096) (lf 120409073901723) (lf 120409073901723)) (lf 1441187619047702584) (lf 131956832010408) (lf 3473789)) (node (node (lf 3154452519) (lf 8191345238716696985614) (lf 3154452519) (lf 3154452519)) (lf 12175328519692063621130) (lf 16443547829) (lf 878304193193394216))) (node (node (node (lf 10134610055) (lf 1080989267981631588) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783057) (lf 122058407919676) (lf 106114751783057) (lf 106114751783057)) (lf 15101255833) (lf 3244301)) (node (node (lf 1269907) (lf 7822320292945868685340) (lf 1269907) (lf 1269907)) (lf 33539064438813) (lf 15101321425) (lf 3293521)) (node (node (lf 12684861581) (lf 7674539165976971395084) (lf 12684861581) (lf 12684861581)) (lf 1630403) (lf 68727060930605) (lf 107214867136570)) (node (node (lf 26940786647049) (lf 120957285662756) (lf 26940786647049) (lf 26940786647049)) (lf 14832738501) (lf 17114816699) (lf 125357412614188))) (node (node (node (lf 6198790635083801870468) (lf 131951059927084) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12685058213) (lf 129756331606096) (lf 12685058213) (lf 12685058213)) (lf 6241869851) (lf 3277083)) (node (node (lf 954862087519223940) (lf 9371954881531346681884) (lf 954862087519223940) (lf 954862087519223940)) (lf 139101174472891) (lf 64328208785445) (lf 3457381)) (node (node (lf 122608365592719) (lf 90169349013516) (lf 122608365592719) (lf 122608365592719)) (lf 98531217785703672605851654) (lf 1974509) (lf 107212584615960)) (node (node (lf 11342749833) (lf 120959433146436) (lf 11342749833) (lf 11342749833)) (lf 14966972615) (lf 139105067049149) (lf 878307492533633076)))) (node (node (node (node (lf 1335443) (lf 1008913531800387648) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 7674638258362913259556) (lf 1433647) (lf 1433647)) (lf 8855446076609772716176) (lf 17114833121)) (node (node (lf 9961593097067773902854) (lf 7822176177757792567324) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 8120639541) (lf 139103322218653) (lf 3506487)) (node (node (lf 10268893321) (lf 7674476113383164837896) (lf 10268893321) (lf 10268893321)) (lf 12953575599) (lf 127008761233574) (lf 3375481)) (node (node (lf 88255274414894044227608610) (lf 108861181181966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 13490512009) (lf 8121131093) (lf 878297595452440606))) (node (node (node (lf 13221601413) (lf 116561319755860) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688749) (lf 8707746005082144538672) (lf 62125695688749) (lf 62125695688749)) (lf 14832804037) (lf 3195139)) (node (node (lf 114908697043081) (lf 7822203199355556839452) (lf 114908697043081) (lf 114908697043081)) (lf 12685107355) (lf 9371954918371161194654) (lf 3293509)) (node (node (lf 981886983952621714) (lf 107761266884616) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691421873) (lf 8255283307) (lf 3441023)) (node (node (lf 6912598055) (lf 90170288537626) (lf 6912598055) (lf 6912598055)) (lf 1925325) (lf 206716307144760) (lf 1026927928699289640))) (node (node (node (lf 13356032135) (lf 126456924405862) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607889) (lf 8191345268403510935620) (lf 132504104607889) (lf 132504104607889)) (lf 14295834777) (lf 3162383)) (node (node (lf 12147957907) (lf 8265096193911231774748) (lf 12147957907) (lf 12147957907)) (lf 35738221977629) (lf 1843421) (lf 3408215)) (node (node (lf 990895282651873420) (lf 107761535320076) (lf 990895282651873420) (lf 990895282651873420)) (lf 55531042054213) (lf 13429788193594314358828) (lf 116561319952468)) (node (node (lf 10920688686960707141640) (lf 108863462883376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14832738445) (lf 68727732019293) (lf 139651063988268))) (node (node (node (lf 7379454317793767399558) (lf 1080987065535823968) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 516153) (lf 16846135515) (lf 3227941)) (node (node (lf 5838725143) (lf 9298239962830412316700) (lf 5838725143) (lf 5838725143)) (lf 106115557138589) (lf 15906676963) (lf 3424615)) (node (node (lf 999903581552459918) (lf 96766418878476) (lf 999903581552459918) (lf 999903581552459918)) (lf 8486466157489772093634) (lf 1974481) (lf 107212585238552)) (node (node (lf 6789194545579406164104) (lf 114362497499206) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1712209) (lf 16980484317) (lf 1026927929504596020))))) (node (node (node (node (node (lf 286725) (lf 1144021519816441908) (lf 286725) (lf 286725)) (node (lf 15704998050) (lf 129756331606096) (lf 15704998050) (lf 15704998050)) (lf 1513271053890756680) (lf 139104127525053)) (node (node (lf 1155085) (lf 6862900449926877265948) (lf 1155085) (lf 1155085)) (lf 1396149973103722518) (lf 14698569883) (lf 3522857)) (node (node (lf 10671546515) (lf 810734797835304990) (lf 10671546515) (lf 10671546515)) (lf 1564735) (lf 15906676901) (lf 3244397)) (node (node (lf 1351843) (lf 8117504218126684389388) (lf 1351843) (lf 1351843)) (lf 44535120453701) (lf 1007715) (lf 878300893853155356))) (node (node (node (lf 2483101701) (lf 1135014321366990912) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 8707745998485074772004) (lf 11879702695) (lf 11879702695)) (lf 64327672045637) (lf 16980517089)) (node (node (lf 927828394321764486) (lf 783712100156801052) (lf 927828394321764486) (lf 927828394321764486)) (lf 8120639529) (lf 9298154428528259072156) (lf 3195197)) (node (node (lf 12416393353) (lf 103363220307976) (lf 12416393353) (lf 12416393353)) (lf 17114325179) (lf 16175112361) (lf 3506553)) (node (node (lf 125906229469349) (lf 1163278) (lf 125906229469349) (lf 125906229469349)) (lf 13490495625) (lf 7852564565) (lf 1008913529518686238))) (node (node (node (lf 1006706695) (lf 117660831383638) (lf 1006706695) (lf 1006706695)) (node (lf 62125695672361) (lf 8707800048277673082928) (lf 62125695672361) (lf 62125695672361)) (lf 14430134471) (lf 3383707)) (node (node (lf 7674638247921714299016) (lf 7822257242551085383708) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1548349) (lf 53332690051153) (lf 3342663)) (node (node (lf 51131384569869) (lf 8707854069482969071624) (lf 51131384569869) (lf 51131384569869)) (lf 12953559217) (lf 2056427) (lf 107212585435160)) (node (node (lf 15503515811) (lf 129752707727386) (lf 15503515811) (lf 15503515811)) (lf 1925315) (lf 8389615707) (lf 107214463729708))) (node (node (node (lf 9740205143286557491204) (lf 139651063988344) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1080969475564830864) (lf 120959567364166) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 117661972889752) (lf 3391763)) (node (node (lf 12147957893) (lf 8265105201110486532124) (lf 12147957893) (lf 12147957893)) (lf 33538661785629) (lf 15504007331) (lf 3277149)) (node (node (lf 52228882882575) (lf 129751768203276) (lf 52228882882575) (lf 52228882882575)) (lf 7822338331541218279556) (lf 1135037413930598604) (lf 131951059927051)) (node (node (lf 11342766245) (lf 1441840) (lf 11342766245) (lf 11342766245)) (lf 5436465167) (lf 14020088513050138345532) (lf 954870335063883822)))) (node (node (node (node (lf 1106053) (lf 1008913531397734458) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 1802332) (lf 59926672416805) (lf 59926672416805)) (lf 132505178546321) (lf 210015244501054)) (node (node (lf 9887652997285959254020) (lf 8264852999531353325596) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1564839) (lf 53332555767837) (lf 3309873)) (node (node (lf 14429642887) (lf 1134993975837818910) (lf 14429642887) (lf 14429642887)) (lf 8523358271) (lf 130307497435301) (lf 3441009)) (node (node (lf 55528088969251) (lf 122055186694156) (lf 55528088969251) (lf 55528088969251)) (lf 13490512069) (lf 2056437) (lf 954870333855924252))) (node (node (node (lf 4630814725) (lf 1008916280780783688) (lf 4630814725) (lf 4630814725)) (node (lf 105015240155279) (lf 8707854084876131860516) (lf 105015240155279) (lf 105015240155279)) (lf 1745107) (lf 139654890127584)) (node (node (lf 79724190736521) (lf 1008892084880769052) (lf 79724190736521) (lf 79724190736521)) (lf 12416622745) (lf 53332690001951) (lf 3440961)) (node (node (lf 85232590957989897477251082) (lf 120955406614536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1581121) (lf 131956832239784) (lf 3375485)) (node (node (lf 8412526037914533249156) (lf 103363622961166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 745551) (lf 16980549845) (lf 107213658357800))) (node (node (node (lf 10134560903) (lf 1080987068958376032) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 8117459208518689669180) (lf 106114751783081) (lf 106114751783081)) (lf 999917328870719638) (lf 3326217)) (node (node (lf 1204243) (lf 837755300651417628) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 193520556802128) (lf 3178833)) (node (node (lf 14832345243) (lf 78074720927756) (lf 14832345243) (lf 14832345243)) (lf 565315) (lf 68726792478765) (lf 13087408172)) (node (node (lf 1384489) (lf 103365099356196) (lf 1384489) (lf 1384489)) (lf 14832771277) (lf 17114833147) (lf 116561319460908))) (node (node (node (lf 92919001391241) (lf 86871082631198) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685090997) (lf 120960238452816) (lf 12685090997) (lf 12685090997)) (lf 6376104027) (lf 3490073)) (node (node (lf 954848893111255172) (lf 8412724189696705167388) (lf 954848893111255172) (lf 954848893111255172)) (lf 95509714816837451367415836) (lf 55531981545509) (lf 3490145)) (node (node (lf 105014032031887) (lf 7305649320498383061004) (lf 105014032031887) (lf 105014032031887)) (lf 1630279) (lf 202317723697200) (lf 13087408248)) (node (node (lf 11879653541) (lf 129754989428796) (lf 11879653541) (lf 11879653541)) (lf 14027448519) (lf 16980598973) (lf 107214061633582)))) (node (node (node (node (lf 1204359) (lf 1144021520219095098) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 6936768495413189017636) (lf 33538124849165) (lf 33538124849165)) (lf 8855378520966094717072) (lf 17114587327)) (node (node (lf 112160656195725) (lf 9371657643955939688476) (lf 112160656195725) (lf 112160656195725)) (lf 4362543157) (lf 12839492374438441861148) (lf 3506485)) (node (node (lf 153935386189846) (lf 1035937872303685676) (lf 153935386189846) (lf 153935386189846)) (lf 8523341871) (lf 1612345298024710182) (lf 3391859)) (node (node (lf 55528894308389) (lf 96766553096206) (lf 55528894308389) (lf 55528894308389)) (lf 14027399367) (lf 2007157) (lf 1135014318951071772))) (node (node (node (lf 13221568645) (lf 1135017070347386952) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 8707709976285125509168) (lf 1450033) (lf 1450033)) (lf 1810645) (lf 139654084690112)) (node (node (lf 114908697059465) (lf 1134992876326191132) (lf 114908697059465) (lf 114908697059465)) (lf 1531963) (lf 140202699579551) (lf 3195205)) (node (node (lf 837756402579759250) (lf 7674638242969750470664) (lf 837756402579759250) (lf 837756402579759250)) (lf 1441187619047702576) (lf 131956697792680) (lf 3539325)) (node (node (lf 6912548903) (lf 120955809267726) (lf 6912548903) (lf 6912548903)) (lf 1695949) (lf 16443416757) (lf 878307491728326696))) (node (node (node (lf 11208351879) (lf 125357412778084) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849681) (lf 129754989428796) (lf 132503030849681) (lf 132503030849681)) (lf 14430052505) (lf 3260685)) (node (node (lf 1728659) (lf 8265042150715703230492) (lf 1728659) (lf 1728659)) (lf 68723570860077) (lf 1843423) (lf 3342673)) (node (node (lf 14832345229) (lf 90169349013516) (lf 14832345229) (lf 14832345229)) (lf 1728707) (lf 68726792429613) (lf 105562780491840)) (node (node (lf 31338833158153) (lf 129753378816036) (lf 31338833158153) (lf 31338833158153)) (lf 15906480325) (lf 16846119099) (lf 131954482479148))) (node (node (node (lf 7379382255801213173892) (lf 1080962876280012852) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16443220149) (lf 122060555403356) (lf 16443220149) (lf 16443220149)) (lf 6376087579) (lf 3490077)) (node (node (lf 954862087519273092) (lf 9298185919634883772444) (lf 954862087519273092) (lf 954862087519273092)) (lf 103916399665309) (lf 13134604257418382426148) (lf 3539301)) (node (node (lf 855771350710796430) (lf 6936768482219049484300) (lf 855771350710796430) (lf 855771350710796430)) (lf 98531217821735768159698950) (lf 16175177937) (lf 878300893584719896)) (node (node (lf 12416589993) (lf 122058944790596) (lf 12416589993) (lf 12416589993)) (lf 13893165199) (lf 16980549869) (lf 900827139937992756)))) (node (node (node (node (lf 1597587) (lf 1026927930309902400) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 8117360116132747804708) (lf 26941189316623) (lf 26941189316623)) (lf 5839167571) (lf 17114833089)) (node (node (lf 9961593105863866925062) (lf 8264898035527627112476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 4362543145) (lf 9298167940976811344076) (lf 3522871)) (node (node (lf 1253527) (lf 76974940848136) (lf 1253527) (lf 1253527)) (lf 12953575583) (lf 16175128805) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 114358739402766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13490512009) (lf 8121131061) (lf 878300893987373086))) (node (node (node (lf 1351813) (lf 1135023667417153620) (lf 1351813) (lf 1351813)) (node (lf 35737416622121) (lf 107763951239216) (lf 35737416622121) (lf 35737416622121)) (lf 1761367) (lf 3227907)) (node (node (lf 114910844559501) (lf 8264925057125391384604) (lf 114910844559501) (lf 114910844559501)) (lf 16845873339) (lf 9371954918371161129118) (lf 3342661)) (node (node (lf 1286173) (lf 108860778528776) (lf 1286173) (lf 1286173)) (lf 12953575613) (lf 15906726115) (lf 3473791)) (node (node (lf 11342766243) (lf 103364428267546) (lf 11342766243) (lf 11342766243)) (lf 1695939) (lf 25233924152) (lf 1080971124227833896))) (node (node (node (lf 7305658333200028598407) (lf 1135033563021803622) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 864788446912512144) (lf 120959433146436) (lf 864788446912512144) (lf 864788446912512144)) (lf 15101141145) (lf 3211535)) (node (node (lf 12147990675) (lf 8855392004271011168284) (lf 12147990675) (lf 12147990675)) (lf 68723839311925) (lf 15101305041) (lf 3424599)) (node (node (lf 1302559) (lf 108861046964236) (lf 1302559) (lf 1302559)) (lf 11953868501719538221060) (lf 9298240007368016167116) (lf 117660831580246)) (node (node (lf 10920724715757726105608) (lf 114361021104176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15906480269) (lf 68727732019261) (lf 878300895061114926))) (node (node (node (lf 7379454317793767399556) (lf 1080989264559079524) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 466983) (lf 14832853147) (lf 3309861)) (node (node (lf 10268893331) (lf 9372026939125384740892) (lf 10268893331) (lf 10268893331)) (lf 139101174472861) (lf 15369789637) (lf 3457383)) (node (node (lf 999903581552427150) (lf 103363488743436) (lf 999903581552427150) (lf 999903581552427150)) (lf 7896134315035445444742) (lf 1974449) (lf 1135014318682636312)) (node (node (lf 12550791331) (lf 120959567364166) (lf 12550791331) (lf 12550791331)) (lf 62128917192777) (lf 16980484285) (lf 1035935128759353396))))) (node (node (node (node (node (lf 155655) (lf 878307492936286266) (lf 155655) (lf 155655)) (node (lf 128655344124066) (lf 1704016) (lf 128655344124066) (lf 128655344124066)) (lf 114912724066449) (lf 9335178535360133824700)) (node (node (lf 1206980094170578948) (lf 7379409283991684235292) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1564857) (lf 16846119067) (lf 3408175)) (node (node (lf 14429642899) (lf 837756396002181150) (lf 14429642899) (lf 14429642899)) (lf 4362592315) (lf 16443547845) (lf 3260781)) (node (node (lf 1368227) (lf 114358605185036) (lf 1368227) (lf 1368227)) (lf 40136939708425) (lf 1007699) (lf 878304192388087836))) (node (node (node (lf 4630585349) (lf 1144021520621748288) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 108862657576996) (lf 12819243183) (lf 12819243183)) (lf 1531287651155091538) (lf 16980517057)) (node (node (lf 927837190414786694) (lf 837755296490553372) (lf 927837190414786694) (lf 927837190414786694)) (lf 8120639513) (lf 9298167940976408625308) (lf 3350935)) (node (node (lf 1269787) (lf 107761266884616) (lf 1269787) (lf 1269787)) (lf 12819226783) (lf 15369576617) (lf 3539321)) (node (node (lf 125906229436549) (lf 90169483231246) (lf 125906229436549) (lf 125906229436549)) (lf 1712329) (lf 7852564533) (lf 1026927928028200990))) (node (node (node (lf 4764803079) (lf 1135024766928781398) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446957) (lf 8707854091473201627184) (lf 62126769446957) (lf 62126769446957)) (lf 14967038151) (lf 3178761)) (node (node (lf 936845489248256140) (lf 8264979100320919928860) (lf 936845489248256140) (lf 936845489248256140)) (lf 35738222026805) (lf 1585320401457348688) (lf 3162443)) (node (node (lf 1279072875734867994) (lf 120955406614536) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 12953526449) (lf 1941613) (lf 107212853870620)) (node (node (lf 11745419399) (lf 1261594) (lf 11745419399) (lf 11745419399)) (lf 1925339) (lf 8389615675) (lf 107214866432044))) (node (node (node (lf 9740205152082650513412) (lf 756690508969213980) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1482805) (lf 122059079008326) (lf 1482805) (lf 1482805)) (lf 123159665246360) (lf 3490067)) (node (node (lf 14295670937) (lf 963856090218020892) (lf 14295670937) (lf 14295670937)) (lf 68723570810925) (lf 8634112179769926238370) (lf 3162463)) (node (node (lf 52231030431759) (lf 1146892) (lf 52231030431759) (lf 52231030431759)) (lf 8412634141899923931268) (lf 1135039063399366860) (lf 131951059927107)) (node (node (lf 11879653543) (lf 107764756545596) (lf 11879653543) (lf 11879653543)) (lf 6375989319) (lf 14020088509751603462204) (lf 1008913530592428078)))) (node (node (node (node (lf 1204357) (lf 1026927929907249210) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 129757271130206) (lf 33538393350157) (lf 33538393350157)) (lf 132506252353681) (lf 1720444884831944766)) (node (node (lf 85771571798148) (lf 8412426952121298173980) (lf 85771571798148) (lf 85771571798148)) (lf 1564823) (lf 68725987057693) (lf 3391797)) (node (node (lf 7895918115861830975622) (lf 7379508369780556333096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228341807) (lf 9003074083391570215076) (lf 3457393)) (node (node (lf 55528357404707) (lf 129751768203276) (lf 55528357404707) (lf 55528357404707)) (lf 13490512069) (lf 2056419) (lf 1026927927893983260))) (node (node (node (lf 9463472261) (lf 1026930679290298440) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 120957285662756) (lf 11745419407) (lf 11745419407)) (lf 14832804051) (lf 139654890127552)) (node (node (lf 97316511015053) (lf 1026906483658686492) (lf 97316511015053) (lf 97316511015053)) (lf 12953526441) (lf 69825498701855) (lf 3522881)) (node (node (lf 102815008792731) (lf 129751499767816) (lf 102815008792731) (lf 102815008792731)) (lf 35738222010417) (lf 1080990369708572840) (lf 3391869)) (node (node (lf 1026919682161262724) (lf 8117459183229922230286) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 876623) (lf 16980549813) (lf 878297596123529256))) (node (node (node (lf 11208302727) (lf 123158389522528) (lf 11208302727) (lf 11208302727)) (node (lf 97318524493969) (lf 114361826410556) (lf 97318524493969) (lf 97318524493969)) (lf 14430150857) (lf 3178765)) (node (node (lf 1234031379621265427) (lf 9297996768450533867548) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 33539064504365) (lf 15101321437) (lf 3211601)) (node (node (lf 103914386186381) (lf 78074720927756) (lf 103914386186381) (lf 103914386186381)) (lf 581699) (lf 68727060930661) (lf 107214061830190)) (node (node (lf 22542605918217) (lf 107763145932836) (lf 22542605918217) (lf 22542605918217)) (lf 15906513101) (lf 16980599019) (lf 117660831105068))) (node (node (node (lf 110511187435657) (lf 1080950781652107294) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622757) (lf 8707863116264642429008) (lf 12416622757) (lf 12416622757)) (lf 6241869907) (lf 3522841)) (node (node (lf 954862087519273106) (lf 1008892086491807772) (lf 954862087519273106) (lf 954862087519273106)) (lf 106115557187765) (lf 64328745918533) (lf 3514795)) (node (node (lf 122606218076303) (lf 7674584201973245181964) (lf 122606218076303) (lf 122606218076303)) (lf 56630687899719) (lf 202317723467824) (lf 138551552508028)) (node (node (lf 101716168319113) (lf 1540156) (lf 101716168319113) (lf 101716168319113)) (lf 14966989007) (lf 139105067180253) (lf 1135014320159031342)))) (node (node (node (node (lf 1335431) (lf 900827140743299136) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 7231916400593078714404) (lf 59926403915789) (lf 59926403915789)) (lf 8855446076609906966672) (lf 140204511576254)) (node (node (lf 112160656171140) (lf 6862945485923151052828) (lf 112160656171140) (lf 112160656171140)) (lf 3825639465) (lf 12839492372788973043740) (lf 3359031)) (node (node (lf 1261038683667218440) (lf 8412580087702768582708) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 8523341855) (lf 15504007367) (lf 3506547)) (node (node (lf 55528894341157) (lf 103363622961166) (lf 55528894341157) (lf 55528894341157)) (lf 114912455614601) (lf 8389599349) (lf 878294296917508126))) (node (node (node (lf 1155205) (lf 1144024269602144328) (lf 1155205) (lf 1155205)) (node (lf 26941189365801) (lf 103365904662576) (lf 26941189365801) (lf 26941189365801)) (lf 1745093) (lf 138554573062336)) (node (node (lf 114910844559503) (lf 1144000075715149852) (lf 114910844559503) (lf 114910844559503)) (lf 1414197357364871227) (lf 9371954918371161194702) (lf 3227973)) (node (node (lf 981871590655615122) (lf 96766150443016) (lf 981871590655615122) (lf 981871590655615122)) (lf 1441187619047669808) (lf 1925227) (lf 3359103)) (node (node (lf 3154436131) (lf 122055320911886) (lf 3154436131) (lf 3154436131)) (lf 1679555) (lf 1135041811574325428) (lf 900827139132686376))) (node (node (node (lf 13355835527) (lf 1135032463510175844) (lf 13355835527) (lf 13355835527)) (node (lf 106114751733905) (lf 108864805060676) (lf 106114751733905) (lf 106114751733905)) (lf 15101239497) (lf 3293453)) (node (node (lf 10403111059) (lf 9298059818845317169180) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 15101321425) (lf 3391829)) (node (node (lf 14832607389) (lf 96766418878476) (lf 14832607389) (lf 14832607389)) (lf 1859779) (lf 13429734148749317144620) (lf 107215269789760)) (node (node (lf 31339370061833) (lf 1343524) (lf 31339370061833) (lf 31339370061833)) (lf 13758931085) (lf 9372081034554964132026) (lf 13087211564))) (node (node (node (lf 7379454313395251101828) (lf 963880281084444744) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443154597) (lf 129757136912476) (lf 16443154597) (lf 16443154597)) (lf 14967087323) (lf 3359007)) (node (node (lf 2080579607) (lf 9371972895929856196636) (lf 2080579607) (lf 2080579607)) (lf 139100906021045) (lf 13134568224772871192612) (lf 3359079)) (node (node (lf 999886538786652302) (lf 7231916387398939181068) (lf 999886538786652302) (lf 999886538786652302)) (lf 127008023060679) (lf 16175177905) (lf 900827138058944536)) (node (node (lf 11879653513) (lf 129755526299716) (lf 11879653513) (lf 11879653513)) (lf 14966972559) (lf 16980549853) (lf 954870335466537012)))) (node (node (node (node (lf 1597603) (lf 1035935129564659776) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 8707655926492527198244) (lf 34637904994319) (lf 34637904994319)) (lf 8043744303020015894674) (lf 17114734817)) (node (node (lf 9961593105864873598986) (lf 756690507358601244) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4362543129) (lf 8265136760400524181660) (lf 3359035)) (node (node (lf 12416393353) (lf 78074452492296) (lf 12416393353) (lf 12416393353)) (lf 17114341567) (lf 15504023721) (lf 3424633)) (node (node (lf 88255274414894044227608580) (lf 120955809267726) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14027399365) (lf 8389566565) (lf 878304192522305566))) (node (node (node (lf 1613957) (lf 1144030866671910996) (lf 1613957) (lf 1613957)) (node (lf 62125695688745) (lf 8117459201921619902512) (lf 62125695688745) (lf 62125695688745)) (lf 1540282755446358038) (lf 3252619)) (node (node (lf 114910844559497) (lf 783712105122873372) (lf 114910844559497) (lf 114910844559497)) (lf 138001394393243) (lf 9371954918370892693662) (lf 3162439)) (node (node (lf 33537051025421) (lf 8707800026287440527368) (lf 33537051025421) (lf 33537051025421)) (lf 12953575601) (lf 16846266603) (lf 3506559)) (node (node (lf 11745435815) (lf 107762474844186) (lf 11745435815) (lf 11745435815)) (lf 1794255) (lf 2056315) (lf 107213658980392))) (node (node (node (lf 1122313) (lf 131954482544752) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880040) (lf 129755526299716) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 123159665344712) (lf 3244303)) (node (node (lf 10537345157) (lf 954848890963263516) (lf 10537345157) (lf 10537345157)) (lf 35738221912093) (lf 1843409) (lf 3473751)) (node (node (lf 17044242358287) (lf 114358605185036) (lf 17044242358287) (lf 17044242358287)) (lf 11953940559313576148996) (lf 1135039063399416036) (lf 123158389719136)) (node (node (lf 10920724719606218145800) (lf 120958090969136) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1695823) (lf 68726792364093) (lf 878304193596047406))) (node (node (node (lf 106507) (lf 131951059992688) (lf 106507) (lf 106507)) (lf 466967) (lf 14967070931) (lf 3375401)) (node (node (lf 10671562903) (lf 1134992876326813724) (lf 10671562903) (lf 10671562903)) (lf 139100905971869) (lf 15369789605) (lf 3539303)) (node (node (lf 1335331) (lf 7674728317161321299980) (lf 1335331) (lf 1335331)) (lf 8486430125394151096454) (lf 16174948529) (lf 878294296783290396)) (node (node (lf 12483674274) (lf 129755660517446) (lf 12483674274) (lf 12483674274)) (lf 1513262256791076936) (lf 16980353213) (lf 1080971125033140276))))))
set_option maxRecDepth 524288 in
private def p18751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4a551cb3700ca0a8c5514b618e0a155a326c6a70c992d6e1c4840080fb086c100407b80f6003403e4b578bbe12525a7c047166d2c461d3846694e305ac149447988f2164a36bc6d707ce29c254ac3ab00e91a7614286b10d3929e601e8b6893870abc1a449bd8a862d6a4a8c5350a66138c28d400380062c44534856b14c50f2e1a883cb06c9000e00189ee8e172564384c9eb028226f2372c6490ca31cac32844dd89ba104235cc355079112e61a8804106cd0ec6372870b0d7101a61188292800728041f483e7000626845b6806914020f9c00184b907620ebc53a8a79152a263225ccb6d09b212e2268c323058512e65b58b6c80072db450083e907be000c25c84d08e0f1c1c0a2814312a11c1e4b0813f1385134609e84d10e0e26941e880b102de2d5a383ca0d0dd3050c4e344d1941a05144b344b988ee269425c896701622a2a25cc13d027e271c0b78ac480072db450084b909a20fa400183d107be135c5784003942608440ae83af134a259c506816f0bbe271c001855889a32db42688b6a89732db450083e907be0ebc1d684b90dd20f445a789b9136a08442ef85590e0e1c2c372849509862bc2374ca1309721c2410886e88e13177c50644b996da28041f483df0e12269423b84d1097a0f340588417082612e430c849c8e13284c1088b610dd3259c1d785590e121ba432b8b6e96c32db42688477079a17645b04b738a8a164a390c18504091bee39086fa8e2b1c542c54b718c5622c25b7c3b101152db65008b1187c2281a034c4df00d101ae37186ce80d30f441ef8b10800301ac0008068887710ec1a8803f06d52dae1e683df15e315ec57846eb8e3e1baa588c0b116211b7639086dc8973113c25c4b69830a06b25b3c5450a86164a5b2c04b015a029a5b1c2a906912d8621a849c8daf299c531466b8cd61b5a5afc1550e012d7608880ec96b7062410347018072025a352c3570b2519c60c281fe85631cac352412b85620d22001c3b1075a1c0438487290dd219c432b812b000602325acc00f02712d5e052800d01212d3e1e880b107be2d3a5aac02f0cf52d4e01c8b51830a06a25a7c57b09ae105a5a6c0f1086a056a32cc6a70cb12d2e09e80968dc71cac3714b498df61c8439d4a6787c6299a5a3c26f03512d1602580ad01492d0e0698ac69683008c0444b3f8d1a1b4a59ec3af16492cee1098219146d2ce60c28020966f008c0334b3587c22802599c0ed05f603c2598c3e114c919ce3858672965f10d40ab84a0965b061410345f9806a01e22f6c5ed0bf2164a595c05107220dfa594c18503552c965928088964f10dc0764a958bbe08640a28559152a022a592ca950ab12c8e1f18a108d1b1ba43464afb80562bea590c00f163f0f7404b411f83f2047c03c4afd807e0f4c57e4ab387b22aca58ec1b514f52c6e374870896330f5c04b44bf80820da225dc4bf077e12ea58bc3c1078e12e258ac5c10c152c4e032865b8cb61ca43234b118af6105a587c9570282277a365c6cb07652c3635a86ce961700ac584c08907fe2bae32c86a70da9192e38c864a8e6f2bac39b47038e561c0a56dcadb04d52c1e3548b058e721cda581c47502c604aa580caf901112bfe32e86b58e561ad257ec43106c92bee043835d15f3196435386bc95ef0a440ba46af8d5e1ac439a4af5824201d2348c7210d211a7e39c869e95e713ec2c9417b82f609aa578c3a708212bbe22384b8885310a42c94add85362b7236cc59b01be16ec57586d8954707641428aa30cfd2bb639886d692bb25744ad838512bd2bae39c871a95d32b840ef46838e221a0a573c6ad0e3f1c8438f4117822e19043924ae583be2b8e2dd8ae18d061c443914adf854a16740c88add8b7609a40bdc68f0e3905de0bb828f02f51bf621c80f08c87190c35746df8dbe1c4437e466b8e6219aa389c6690229191632287130b152b6e355868f8e621a3a34bc6450d2e0a1256cc6ad0d031c8434046f78e721bda387c115050a2a8c334466d8e221c3a320c6410cd92b5e2e98592959b13845664ad5824201e2187c30f0b8e0ada569c6f70e7219a2568c19303b12b3e39c86d8959b0dbc28a4acb8a822b260c28200958f11f409b4ac581a604da561c03b01212b0601c867a957f00dc0484347868e0cfc1494abd888e0df255dc3dd151f00e404947058e0a1ade38c86b695170f6c01b815501211a2601d8a8a86ff0d4c1bf4223862a1834111873d0e221a22345c0290416022412586510e561a2a159c0a5014e01dc03a810b064e0acc547463f8112194c31f86b706bd2ae632a8ab78e161b9255ac34d09e200b41af4ab38a820f22558c1890b2519f6374867c883700a420d808980fe0222557c5750ac12ab601681d3070e2aae02380669553020404e4aa78452029a552c43f0b161b6c39887148d7f1ca435f4aa38e721a5a550c21b0ad2098254fc04901392a760f980769537193c54cc7290cb52a5e3948670952b1c2437486568cf70f44049441b833a194c38c867a883310641da841a9527122c2d085e28ddb1bbc3764a91860e0b2415b40df883a10fa06cc0d901be0082547c1c105252a3619285d305852a2e1eb836695130c2c19b4a878392146a48bc29b0542245a542c44d020611a2541c4e109e92a0614a819705b209a253fc1f503ce0a4a53ec295058e0cc253dc4e10a25) (ReplayFast.packedGroup 6 0x314e185833289a304bc2684c518616313e15085bb15ce0cca1d7c3af0da21002626c56b0e2d1b2e1f284010cc62aa223ac08102c611d4365809a88f701040c2850b08f5312e0148c49842e022221fc3ff039e03e421f4c35986a1c5a30bc32b0c2d30de26d8c368dbb2bec28945898bb2127221fc4c50ada1c3437d86dd0a26162421f44718c9611c2237c04708da11ba349c6830d25301e6038ac4988f0f1c2b04c45878e127a621c5bb15ce0cc2620c03702aa025a61fcb8d0c8d2ebe2828bae8877142c21d4c3d8a0610ea36acb8d0d99198e33186d49877199c3664c398c9a1b5231dc00b0c76199261bc5fb093930d634d86d098672bac0444c31979a164a617c519052530b600a80789857120c0be4c2987ae2e22365c6630d95309e01383e9070e2a8c57fcaff06bd2c6601d8b188d770d7c35d86bd0cfa19340ce800900cd305e1c38027182d2a560908a94984b17441614c238a060e843444c2187ba024a60cc0af1831307e0e68260983b19340334c1b82e2029260cc2290126029c1dd80170401305e55684f116b5305601b83d71715304e24083c8982300b4278836096bb01241f4809a954b112c1be4471804e0d745ae806488df11c42378027070e0dc403280f915492d762108b5c954b0d741af837106e610942708aa497170e845c54c01886e30025a2cb45064e2d925cfc541173d0ace1cd83f500a20dfc159837c981f01441a9839b0ddd303614d85ba824b04940344c0b80ae30261a983990ddd301e1918138980b1b1c2f04c03886230061c6836497ff00ec1eb843107420d92267c4cf09392f960928be496f702945bd80a697fb2f1c0464bfb86b6207256ac1f315a901a6117806897f305c40b9829296f70c9c5bd4bf78c92194456e45298a5215825fac1a3004112fe28584be97e7146c2964bf180a601541494a7182da29c236dc41d087e109c57686da97df0f545c44bed87aa2e2a5f5c01703592fa6091811d05252f9e0188ad497cb046c1494be380b60a4a5f0c0d3006210d409080ec8887110c20f4bdf81362a6c0434bdd8a2214c25edc04500c92f665e3808697af080410281bf064208ca5eac3dd0e012f4e28c838097a3082c0444bcf8312139a5e2cbc5153d027e1f58163013d2f3607585b501d92f2e2e884d0979302245e3caf906bd2f1632e865101112f0e29f853d0b252f0607580ed0b6a09e25dfc5fb0ac52ef6274835e9777121c160813897730fac5334b27807e2c9a25cc3d50a1a12e25d5c20b03a62eac5a740f58a0a07b429a40ef81ea003c0774bb796821b9459b4bb58a8208025d9c4850b252ec627081b50a26169435cc6f90d8613d2300c6010bde11e435c8592975f07b401e81ab003603b25d6c20b155a2eae3728b4097371ad43258b9b16810dae020850d06d52e660c281f317312e562a08b94972700d45c94ba98bea164a5d3c3d90bf615725d2c6370c6a2e8e2e68616864b0c942e9861695e714045794b9d8ad22e725d0c3b5078215825cfc5730ac12e76274856097072e0c1ae46598d7a19640434b9b80560e1c5a7819306bd2e66019850503552e5e19082c2971300d421b8b88972b0f542bb85030ac12e4e1c8805100e92e462ea84d0971f0a4c084c105021200825c6ca99013510ae2d8850e86cf0d9c1b2842b0b6213f42c94b8b886e0d925c4c3a306c92db6228837c86f7111c1bd4b5b97060d7a59cc039011d2c0e5b4807295870f5c5614afb8d921be2350c6a10d551d0610d8ac8825b11cc09646a38d461d02578c01104011a760b2869c80fb01f454f4add8046021a21dc3d308752af611282929547011404d4a7d84262d02533c04515511ce61e082008de30fd402b80aa800f058c378800701351cc61cc837e8e5f01143278a9915511cae028835316711ca60118aa28567012c159471980fe2bea31fc02b0c7d1c5e1f08b5a8e2b167456e4711869a2db2379c4df15e1047e018811e8de3020c58146ef87e62af21aec34d06b90d861a6836086bf0d341af4375869e0dd2096c08302590dce1a78372813f020404f409b8102026a1b8c34f06e11b5e1838a7c810f01fc043408b80fe022a046c07f01191ac636b86a787c2299a351c6b10d451a1635886848cdf1ac433746638d4e198a1d9c72b0765002e395800a819f1bbc06746e18dde1b8233ac6ef0ce91b9e38886f28d931cc438a463b8e6218ea363c7310e5d1b0e39886f08d431cc435046778e7219da31ec7190c791a6e38c86c28ccf1ca433346398e5218e234cc7290dcd162e38b858a87671b241d946678d8e0eca142c69b0509199634c8284819f199c067463b8cca033a005c63b001518f631e800a8c7318e40054a9f87d2020454f4b87806a0d9a58ac315162912fe1a884be86f70d4c1bd441f86aa107a1b2c35106c92a062d38a8087030d4c1c0437d86a60df2273c35709cd0d8e1a8836286d30d441b4436786a20d9a344c3510d112e1602b83f5154d2e0e35a8648970315f431a447b83da06aa23cc47b08f12bf61a9838d15f92ce60198b3896ff0b042c94aef87e62bba5bec3b5077e127a5bdc22b05252de6088846286d70f4c1a8843106d52dde1a883a115f92dd60c28b6f807a06aa04ec04901020d3c324865d0d820194033809b013a0dc407c831303662a8a5b6c02b042e13c431f4b6b8ba208125b4c04d009e)) (q (ReplayFast.packedGroup 6 0x1de02580ad005e01da131c22d01520c741314709834e2fd2383c0850e0e1c2260dc0531835357e1dc83c70ac52dee02a8b7a9abb27bc0a28a0c94eb0f8c53a4d5b80561126619840082e315042b0411d80a605c422480d1023a043a6acc3d90aba0f1c24e4d35876a34d2000c111039a00026abc5410452080a24cc49509320eb41ad83fe937705044dd4d55870a10026a9c38518f935462a0855c9a9f137c2084aaf879e2aba6a6c47d18c9352e2438bb29a930f642a085fb0ac92e5e1028b970401351e2a085649a8b0ee41e385649a871b3c6654d41807a09cc6524ab198da2ac269fc013003e06a21e0c3b50782159269ec5b304f134ee08582928c7318e43234b0d86be2c3468b4ab181a6052c2a08ab09a7309cc53c447587d611d21b3c3a106cd04061c5810098a3165c6284c578736315a67fc59f19fd28561098a1498c30c9c6304cf3853633ca666c0331999129e1f484a699d70c4467544d787de135a5c5c03f1715315617b8c54888711fc2214c01807e30025b0cb6106bd34de2a08720996b00ec65a4bcf8a862f3a69ac3c10ac534ce699840096ab0f645aa4d33961a0d7a5dfc3d90aee15045df4d3183ee15dc2828d2f875614d25f0c14d17c134a60288d289a5b0c6c119460587b218142a085629a5707cc03d44b388da12ca66dc15d19b52a560188a9499b7034c66d4ab198ca0aec2b185611776121410285ab156134a61cd8be69a4f0d3438c4d258ae6158a33dc0351992114403c40bd817a00dc33d4b43829a2d0a5c3c391170d32360238c8c9a470f841c48cc0899f11dc2674d2187de137268fcbe500f1347600f82009a370e1455a4d1981b6008268bc3e3098a0ffa5d3c541174d1a961aa86a498830f6c6204d15804a074c6684d1380ae1bba60fc21b183d0d9601a839106c9300e1e98c0297231acc35e86b7153219343688aa900ce08fc200413382662e42688c0d30275343e1f5809a983b307435e46a38622172415b86a30c15343606981349a17171c2f14d098b3e171c2a785e09a0f169c1354cfd8b3e33f2385c7070e15341625681189a0706ec53d4d01854a16ea67fc2e7032e09a267ec5550b8e0b542f04cfb854a16f2673c31119cd33e607c811499ef16746214cf58b2e16ea679c59d04d133c62d7827899df17043074b8d971a2b72676c6a9160a182a624c6c70e392be60158c4915f23042627c597189d33ae2e4860e97ef008c0228bf700cd33a62748a3499cf1724257860e99cb17f42b14ce38d020762031c64b00c52d5630285628ebf1d7c01040bb81762d5257ac03115e9338610781450115337e017804b015a2a5256ac03315a92f460148bd099bb10d423442b9852601a415c81fe99b70aec09a4c65829631925a8c273007a2d4266cc1af0a4a06a264bc3eb192d3346023838919a21c5a1bdc3f306f501ae035849499af0f140104c7386a631ca66ac12100f50e5e1f6839700a20dfa209c3ed0825334e1f280450802334661c8066999f0e2438b8c39169d33360f1818303512ae655c808a999713141f18402988f0ee46234cc9806a0da2663c1b51833138428a4af18576080a39cc0af04522bc4049800d00221ce40534af184520ed41dd8af118312d961e880bd151d2d16013838b06b901de5b28b4500ed3316270853b15f629ea26ec3cd09b9330e0c282bb0409104e1c984129983011c1b94cbf8426022259ec213167932f61e686f29977137c20c4cb98a0a157a2bcc4df08d1135e1e784d70af21042377c353071a1bba65bc34104bd30de2fe855e97c70f6461b427f8532045208cc0fb01bd044e08c827f022518262e0860897a7016c5e9405980b22f8a65ac3d706c92de621e8b7899670e2c02283e50c9e194c54c864b1552026c0338c8d01ee0c4c0d982a30e1d32c61d48caf824211a2656ca8508bd32ae023838700c932a600d801101e1329e57181d8994b06140d74ca3883a109a650c2530401327e02b83f506f93276361871c86c70e341b14c9b87160ffa5f5c00d17d50dc61f4837099330f941ff4c9782c62a8a046c215011932562cd85ba99270f6c0ac8096987f011461f80669923288c4bc4c8f8bee18da080c02716b6323207ec10101fa0082646c38b004e0192645c02b011132261f28aa8990f0f94589c04516262aa254bc5ff0941001e54b8a9907d6001a5ecc4fb08f128d60158bd8820f041c0104a158432085c50a4a23944628d410a8a1e9447083c1058a22990b08244b84ad9861208f40d98ad899070f942004969842608341088968981b16746064c818e3e1c3263fc02b16020d7263ec3e1080131ee022806698f30f1c1dc80970022081231fc34d0c7d31de5b4807886ef11341bb846898eb15ac2014b8d808a2e343274c7380ae1bba638c46d07c60eca253c04906e5128625083b9094d31be1e8841480ef01d403b81bf17c90dc60248370957f0f7455f4b3795d6100a394c023008a299c04d8b3700ca0c4c07b823703661ca2636c3bb07720aec09c801b040931ae023837098d32c341ae4c678056021a56cc29d15b1319606982bb0271159e2cc85b88abf157c1dd856698c700840e1829295b3077c56c833697db00fc1c68bec98c302840be4c5f862a182a62ec38507fd316e18c82c298b3015c1fa80a698af01441be845300e931562d785d105860a1c1908acb04f1) (q (ReplayFast.packedGroup 6 0x4a417b8b75005624fc1f280870ca224cc0c98bf7125d04a662a8129146715dc519400b8056002a61bc3e5140d28ce2748c36825304f45ba802b069a01fc519818f032624bc54b83e5025230fc66d89c494672dd45194c5589d20bdc4dc4b83933e0504632899092671ca4499493f945224fc0c98bf6962715dc5d049b996ea26e231cca9914cd17ce0f78592819b0214061400b808a002c03384211705002e07781110a8200ac1a6807f008a2f6c58986490436002c1018201019a31546aa42f78aee30da077c54101de3154102801b1b4504a60228c3f00ce04a431c427581de09d423c82f70602129415e83bb0b26369410042f781de09d42f982f70b2607fc6d2c0d51b4700440764d858a220eac29746df894e0dc45ae8a9f037629ec36f8d0499ab0eac66a4b759b0a2dd265dccbb0c7d2dd65ba863e9b43130c1d58cae98db0fcc61740b3816631b2235c46b1589367e00b8d6a9b3b07dc694425d844e0cec12e4d9b875233526cac3ed1b29366653f853499470e9c6514419874e134c20c4b9b80560224329864b18fe108431f84e9074e2e6a20ac57f074e10521cac3950821365e0e68c33874e30ca6cac39509b92ef65de86ce9b271afc3274d918afa361a578cc65078e2bc26c7c57d0a59363611486f09b172c143074d898afa14d25bac4e90e22275c0f68b749b0b36140f6821916a227ba6c3c34504bd361638889d6977b1ad45de4ca7854a329a6c1c28d0a3536061f586669aff005c0088074870301441c04bcf8a2e2f3a6b9c1ed16a1124e23684929aab004407947298c9219743944cdd873221e265dc4e916512f262748bc898d30f9422449ad96a226b209dcd4b0275138e6348400886710cc2d58534886714d429984e30a1d105e1de83b7082d10a62198428994715ec65d4c338af614d25fac6150c692e6e2bd84df00012dce10389bd16e52a5e50284f113a11cae0f98033073a1cac06d807882af055c54b4b3d870e2d3a001c003140d11962268464800727940018b2f8ad6284a49ec5ab0a1d13061c28a6886fb16f403bc7370c15000e001838b00ee24c21bbc385127901de03b802b142632fc32886cf0ca61adc32b8b1b0426000c1c1804b165e0fd4607837d06fe130450883e30806130c28c84450896303c4eb84f11822156c21083770bb22fd45f244c1965e13040014b2f80060e145004a6382423372000c469000214d2510cc3318f91cc6015808918fe193c32984210e61101636786d11736298a001c9e500ee284c2b5802b197e19443678405042631fc2008b3d091617642618c7d1442021406580030d4f0e64438400380061a9c5978a6496631514100466b81f204543358ca295ab0aa41494a2180ee2cc44f1871115aa2882598cb310096303c03b802b142615ac3888cbf0ca21b3c20083e31ada28c256acad51663012c03b8b3113c61c446b68a20966301dc0158d550ad6084c65f8c7f0ca21b3c2008405167a000c26185d909161a9c5988b2f88ee2cba6aacd5500ee012c1d58d6d1466082c6b2cc7f161610846b24a9d80662a725d8c43904ee03c2259c43d02ba12ca5bcc2110bbe156a569cb1d15a60452337c66f0229037e023802701be019a398c64b0d7e2de21b9c3f50e61037e6358373191a03e406f45ff8bfe18da03bc077140d15660ae8b42888707345a841ef885a110a03bc1ef00ee259c2ac89e495f71b4464d4a63808e0f8401386cf0d9a1b4435a86bf0c962d141af8cc11762019a2acc55914260ebc4eb46b9981228422acc9311426156402b83f518120e64531837c8ab315646268a008ab32cd401386cf0d6a0d7c2748b4508421ae42ac45dd89b6118a2acc0270d9e1ad41af84eb09de2d1436686bf0e0615ac50089ef1ae633446358cc10422156420e8b1d0bba2bea221c0d5088535e62748d789afb054c04b40df81be1b7c58e406980d208025bccc6b16f232326b9c0471ae535ee2748d769af307346bbc039165135d629b8ac88d7300e40a9827301e6006c0d7451389c21ae42894d7387c2009c36786cd0da21ad435f864b168a0d7c6608c6b00ce16940da841d19890ebe2b583ae99bf00f40104cc399860f1c63241ef99be07bc4c340d781ae00826b8c5370ab107be66f81ee9aab0f845344b3f88022cfc1254ab595c216f24b6c0310236034407641ef92da263a0f1c1ef03c60a4a4b6c97b00ee25b41f0856b1aaa1b3c35a8ab51ade25ca5b0c14b027125b62b58b6100ee35bc1d7896c9adf012c6b6c1f31ad70eac5f34d67804203440344131823603440874105820a04c25b0c967056702b401782b2875f2ad401684f1041a1adc1d78b60985f0e7408f8c2f06fd12d625a8630968f00cc0f78b4695ab0e6c56a4bf596b21bc418e832b0c612d66194831b0c61298e2258bf489830e0c56a407780ee2d646b38a6288a7130422984bc9ad3034406a844c96bf0f6c5af4a6394c60e1c4a04d6799be2d644c34d65898632ba63cc3c5040d2d661c2838b00ee24f466f8b5898db012c54a4b59870a260c03bc077140d053e15d814f18da31e45ac80969ac7034c0a480ec9a23120c688407780ee358a5fac039030a2fd403481f1168d358e1c5893097eb015c1a98039030a2fd40104d61864605e22abc4f1041a155a03bc38307ea01dc4b34ad580ae2b525fac6f103fe04c6191813102f1) (ReplayFast.packedGroup 6 0x34ea4b5c2170426285a32cc02b0cb20d821e5ca5f12ee08344b5439f873e10dc1e5448788fa053424f42bf890e0afa062c00301891a5601b8b1e80ff00ac1a6807f08e6199c32780868d2706146b346758166002a0a3c26b028e19d434a41dd84d21a4c0ee44e78a7a139a2e4c5c9056d1436121833083c7143402081aa81af00cc0d582ab03c62da406b40878282021a561c0451a1d2af661a8d229563015c1fa837e95530f94533468b83a61a2a44cc0b30005140e281889895432a1c2994929804e24a254bc385075d29e61c583ae94c30e140054a0387ae30024f6c50b12c527ae2d18d0a93a3168c56d49c187162dd215fc0d3057e2d824dcc5b30b25268653f895084e309c42848a788c2718d45d286130b25267e1ea8b8a8bff2e9c2ff899b8a022f624c8c1ab03062fca4b6c38516e9258e01f843707420da249fc1ed0a1634e2115c22b068d162623c8588926717ec6ac4929808e0e1436786cd0da21ad435f864b06be348c03384e90a220734296490f98fe022458584210ca6130c35b85fb06be13a46ac4899874214ba43bc0ab049e0292433c71f0acd1cc62f686368e53034c5b04719854a0762387c73912cd01d6561803100ea038c65a408d80520232383cbe500e91b7e3e281950fa51a9e0ca87148cd70fdc60d4633898a258a2ffc43517c517c659b808883d730ac09c41e183d6078414945ef87c23172202c1890a350e566318341838e0a4a08dc3d90abe357c08d84a284db1b3c328840481ab15fc6ca40bf96d62e5a021c3ed0729002e05f80430016035205fc00b00562f240218341008602fc0058085018609b4495826d00562d04329864b0c9e2a642bb899110e20fa41cc89fa84db0c0413686a712511376274855e817f010c00580d5017d135e027895081ab00ac04486530d6e0d7c27481f70aee34ba05fc0430016035405f43df874e135a06ac577079e035205fc00b008602fc2f7899d18fe00ac04486530d6e0d7c2d286510d9e192c32786bf07be345c4d0891f1336135426e45ef810a030c35344dd87c21cc21efc921135e0f845a78c8d18d60a8c33540d5805603521a0c577079e05c206ac0890ca61adc06a433b878e129205fc02b0112194c35b83df06bd010e0058043017e26e212ec251040102fe0fb80bf03ee2dd4015808918fe193c329865108421afc35b86cf06be13a412e83ab1ad601445308bdd094d0c0601580890ca61adc1af86510d9e193c35f8a9918fe1b7c64c427595321afc36f40bf817e366a021c04303da00f40058cba84db2d040158cb28087002c0218b9b16ea24ba0fec0f706261c3a021c9b900162dd4021892e831f0e642238876808700ac5a086530d6e0d7c6598a968017010c094800b042a275a094c03d03da17ba08dc13d19d103be2748c32819b0e9c21a84d916fa1372005c9ef019a002a06ac35f09d205c2066c043079e15fc2a08ce4813f062407f8c3080872dd4509400b8252002c0fb809f149e03542bb8043146a13a4697404383ee0f94018802b027a03344f5870704da034c6b58121002e010c0768bcd155210b410d8bc3040103362bb802b019903565ba89ec813f07dc0188b75013e28142bb818f13a215045aa8a03023604f40a08ab11381027e0fb809f0aee063c06a8a3509d2157c0fe89d705fa03bc13241fd946a07dc2bb818f13ae03bc0c9886681ab027c0fb80d50a820f94015826d03fa086c6cf820084db197454c86b50d9a0d742468c9883fb2aa40218d6a81ab04f40fb802b04ea15dc2a08b5503ee0f94018825f0436089c19d8c99098617f42af8303060218cc2b184fb0a0209b40fe83b715ae2da406a802086771b3c36686b515320d7c1ae8a9f155213a421089fd00862c4c4b68c2e813f00ac1a6809f010e1c6432884210d9e09766d08c98813f07dc66a813d03ee2dd404f8a0b028227146b58c650576005c1e38204813f2dd40fb802b04ba027c13ac33b06822da46b5409f9a9a27141f281f704be086c113809f1932130c2ff409f8d9e1b3435a8a9906ba2a7c04f8aa9084227fc507804312da31b212ec031005615a412a825b19061b3c35a835d0842048407682750036150c100411b81de0994130825d023503be1a68a350e3213a40cb81930842311c2af8c650a8203bc17f82f9121e08140378ca881df03bc0378898831f141469c4129932e2dd4094818e82370d04581811b1579063e5ba8a3509d20bdc4d14129934615dc2f840cd87b204a45de8170801703345278b7500560214005818b03da265c06189ed124a0f942bb872904c2063c328821b06ba021c6438421027a04445d745ef8a0a2ca2217c5e90b25002e0668a4f16ea00ac0428997018627344f6892507ca15dc0c7835f0326002c09e8bf6831f1acc35e8a990c9a2642005c02b09d2063c0c98c470016157a094c57707b205c427d85010251002e61f815d158a002a1efc4e90aee2e9a094c54107b211e42b185ef0b261a942178ab3093e0f7c26183fe819b35cc09480cd126624fc2bb802b06be1adc36886bd0c9a1acc54c899f125630dc4c8499f8aee326426183450bfa18da4c8cc7b183e299a49fc02b06be1adc36886bd0c9a1acc54c8b75125e28140228c7b07ca320c55481cd154124ce4dc8577146a17c62a08b551706267c6238d5f028213ec28085f117662642094c4e918aa)))) (q (q (ReplayFast.packedGroup 6 0x1c6c34b8161137d13962578889110e223c1ad84ad891627ca20fc8f1112612bc481433b8ad2294c25684e5083e23fc467890311ea0cec2b344e59286296c535800307160324434441f883e177c4a48a5f071629ba256c111070611541cc86b1095a13942ef8a0e89cb250c52d8a6b004e000c29489b2895b23fc44988a111d21b64470440591c623641ad88f6868318ac1a04379855a039c58c85b31a7a2f5404b808f076e0ee41dd83d101922b04202862b08ba0de2202c3d103d627d4525840500bb231c02e88f084070384101449f898a2772202c9f3098a27c21ebc5b906771cdc6754203820a072418e8d0c8397072418e8105027a34340e58629027a060c08280e70676080c1e283bb012e00340088c34840704140c182028683117429a433b827a1c2c19d8202839704f40e4831d0306041407382ad1a1a0d0438584a10a02072a1dfca0b14aa050c4e243418242101409e80e7077e128408281c9063a3434072805516960f741eb83410006032404744798ae618b21a0c9e7068227ca202c3bf0be615ec31643bf855a33c45af813d055a33c45ea85af020a181c2e787208683050c4df41eb876a0ee425e41cb965a33c20e4c055055a0d220c1c055055a05d618d834881f713941cc851a80bb0b54456405580aa0ab41a3833f1a7a041453f8d8f0392071463c81ca80ab05d402a818b01c2017411a810501ce060c07d81851869060e126867082eb0ab4469831b068103ee3bf878d01f6166c0e48ca7036a1e4207dc7830efe23ac3c64055820a235c56a805d020a038445788cd0f26039c46f845511ce117447780db030630d402a8175112203ec68284ad0dc21cfc67589010c3a23fc2d0848b0db501be3388d3c80bb15f4156806f00ba16cc69e84ff034604f445780e703d611e41df826106362b540e38c35076e117424f43bf855a01bc02e83bf1a7907ae03782ad00ba34f40f583bf820a22520f5c0db027a0414156826106360efc56a406f827a22bc08280e704ae07b42f3845d01ca128404781eb14fd0176296813d115e04140e4826100de0e9c1cc80e515c22b8c04b80af076e072c02e840518692b8e06d813d055a1c2c0618d0d027229c41e181ca95c30ab4457845d027a039c2508cf116de060c1a348eb83661c64152859b15c5239628d8530915f15f4457433b87760cea462c8ab118a0b54470411989620462457c8af0b6614d419f8a7e91a7041433848af915e136c46948d7863619c2469c0e701c222bc156810504f21404390441f91a6235c24588d486f309e429a853312a230dc27f8379083d22be156827903da041415680db01c2239413c80e5068e22bc0c182610356071c3a38c3691cb0ab413c8347067e036c0708105077e0414457c2ad112a09e21dfcb390e1604e409a83bf16f52256129867082eb0c740ba441f883e175c2c945f3863e2b520e4c31b03922b522a1c85f0e1105d609a817483d70c74686870a826b07ac09a422591ea232416a88ae839707140e5410586320ab408283488397072c61a4105863204141568ad5030e089469e81e70afa14b40e58c35078a080213bc7190b2e2b842dc4105855a0c641a48185020a0a4c1128b30820b0ab418c834904ee038444a8ad50d4a08940828ac90a8617ca44ac8e5055a0c641a48185044a2cc444a8c5a91cb0c6456a4895958a0f0c1e38c35038e2b22445c88b112a239425888f2912b12bc25688ea9117223444584ab11291b6607d82a50db130e622a837f0899041618c818502fa041402a8cde986f1c2469e4c3581ca3462581c1bf01422c0a350c3090d412f760a08bdc97cb0f745f24075874a012c03a4933884213a44994c3187a21bca617c3ef19792f1e0138bc716812a4601780ad01251a8611c8a910d420cc2615c3150b761cdc3064c1f886e32ba602c1ef17fb15cc0cd4bc3805605145fe4b97837e08ca280c3bb188913ee2ce8c0d085f301438e419f8a82080a0cdc19b178617d4280855e833715842b1850109f610ba002c19f000a066a2c7c5d5172d16362c6858f0a1d2e8e5d185ba9837182c2b7873d8cda1cf2609c1530d29301e146828703f52fce0a98b1897cb00dc0494bdd8056021c5edcd27146a19445e686cf0bdd11c635a847084e31a7c1384bd987de10425e6c2750c9d0d9e1dc835118260d9a5d1cc810add2b460d9823715a125de2c78591089a0a4428d45e7855633c22f2c1bf12ed16062f285810bcd0cd61948ba284f70ce413d833497930fc420848fd918608fc47e4bbd8b3a25d60bd8c0c92d329544b48a1512e92b060018b4f15812aae01281d315552ec601a839100a201e24f5c2d113d52ebe14f8c528af30e9c2bc4ba5807a2ec25a7c0b1169d17260698c0684e30c442e4413183e209c2026c04d02610dce02b837297370a9467a4b8b81fe318204ec3e9013913be2778cc48827137c2094b8387de1bca031c1d300462f4420d86530012018a57ac39b15e91b561f280450daa326a5bac051185d2db61c98c7296d300ac1c28a2096c30e4402881f30a1617e45c38cc9076a2db21d8c35f076212525a7c0af000514a62008c3917b50e861d0853283c714a40f1439f87da1bca01fc03f073d2c4e0c280be890f13641e68435090d139e2738592961711342334a2385e2081250aca15144525ae4b58a5e96070c9c1194977864e) (ReplayFast.packedGroup 6 0x319a39ec5a503a21afc39e489d8f12201c16b882486c70f4c21883628c7b007c10241b9804e0e2c58641b7837206dc31e44558b2e170422a448d81421234254860891370c741a4489795ce1102303c31b04a604aa141c5d10c0d045e2cb8c4f0b760a0c08b489595b609ea34bc0f706161a5a0d7c24d035d1abe12483308673154c12383390d5e1602449c5b508d1224615085bc82f70a840bd46e1825e0c8c2e7444186120cc20efc1b503bd0a1614286e1088102ae5f880aa83bb169c0ca81dc911f00b4271465b92ae15ac4b245838cb631ea27cc5730bd2157227bc4f70b0613e2446c02b197d055e21a84db02ad17c61f285f091172cdc5e84889997e2bac63a40638416018a0e4c5fd03911236145828702f9051e2468146910f122c4f54885883e208a441cb6b0b2521ae2f485f50d491aee01386ba845f061c1178bb490d3301c4e1486787ba15042b28bd5159634dc11881490b9d0ec62b185610bb213a41d84791820630e236cc31d02f91a8e0d9823d03b11a561848c4e8a8b07dc66a450d88da1b6225cc051073a01e2238c38917550f5602283e5004e0e2c5c843b98d9e1b440698149006e11c215ec0bf0ac508960a4869483c715041ee83c883970a7428641af855e06fc0fd410f83e634a2026c213009a284a083c545057a1c82026c20b009a03f628289d6809b0724105820f0bfa013206bc2bb040a0624112404d8a8208d44e68ac9030a34dc19080d70aca072c2af83cf149e00f40d581af055606fc14986a3020e01340df81cd0ad22494667852113d20dcc11940d78a822b2469b8321030a02fc0f189e7173e0edc1dc83cf149e00f40d581af039a0aac0df80d705261a8c49280d301fa041c562810f071604f40298bf7132d078e2a0818509720f540f1478b82a61c023bfc5411a6e2b2c1ee8bd50a0a0c842e785648e7f009c5ad8c7a8e7b144c691472f9b2e12b2396c0c119451c261e7839e8dd70f3c37946db87ba2a42131c1f701723352130cd5f18c90786053805304c2098c0f046d981023602349c03d0d251ac611480028d470c9c5c742698b460b741344481890212da2f9c4b1062e046467786e10e7d179e07b81688baf04bc086c0a102ed041e086810684ff03dc13f45cf85f230920acc159157d16861c3800a8b230e1c660437f87260dfa294c04508e91406210857886032a6c561422388ae18da04ec301013a1ad411144e58e5e2d02256c02301121b9459e44a18716334a24fc3330d5a11e638f85bc88ab123c2f1441f85362ef2111c389008a0f9468d835f0aa21004365822319a21b340d982a31532076404d867f06270c4c07b8696880b0e2c111437993c2127c4ef420386a20d5c1e2850f0ae60cea0d3c02b16020d820d1c1a7034616cc3848cd704060d062eb86a486770d441db85630a1d0ab65cd82a515d10a360648271018107fe05a889881cb312468540db8196226406340438086039406d82ef03fe0cf456a427187a2025a111c3e50a5107fe1118187038e07fa112c729057e2eca111c18719ae0812101c3c3004107ae0178c9283b700bc58f41cb876e0f142b241c98ae6157a02ac38b1ab5010e02a82ad008606861468348830712bc18b8cee820b16e437584c880df1e2c010405d83d62f62021c1050306010c156867119e1010e02180e10396072418e81830be60154082806f09d2076c0d0820300ba18ac2af8223116a23ec2a882248447088c2aa82258ce23242111c8b711622c542a7873d0ad9017607388c50b4a128402e82230916089444188b7114e12bc1eb88b2844b15540cf8a468447233c481841f07ae23fa101c1050306072c02180e100aa17cc03781db0342039c46282030422083c11d8237044618ac250805d044a122c450886b00da15ec0654225833e2622111c8fb05aa232a101c06f020a072c02180e100aa17cc0c181db034222d445b8203162a219c39d41db81ce088c45a88ab116e229c2e382710e5a2a4c68481da8447067c338896880df03840e581830be6041411182ad00de232435188f6844703840e58183020a0ab403782248407233447f82d51165076e5b888ac834322e446082d51149058639b85b8811f0a9456840439882072c0e4831d060a060c2f98055020a039c15681610b5e0384678818b17aa181c31486270b7e023c0d082030086222445d88e311be237444d8ce703660a9411f8ce30e75068647988db11de22742cd80771a01023e1568cf10072038419d808e808705842d780e1055a33c45ea86070b7e164431386290392062c0e5831d060a060c2f98055020a0684101833b00860d044488901117e23e444f8ce7036608fc39d8c1b04461a041fd809903b6017c06443418b360d02021c4a91116113409086f101920f4402143418b721c6c3918b050d0633ac46188a311fa06cc38c433b8b5e03841568cf117aa181c2c88039163201b404b83d103d603243788ac1089a222c4fa4203910a234446684af0c1e1cec38f856719f623240d2889683430ab467880e11671058609082ad03060154082816103f606840ff41618392039410180e101b6072c18e8305030617cc02a810506f20d040b084bb08aa111c4de88e482c3039c0708b1908f218b4619833b1116115420f816111c623cc20284ac82c3139447788db111a23b445e88d5113a159c152835b0366)) (q (ReplayFast.packedGroup 6 0x15bc22f84690bda08d43c8889b08a509360e08763014e18743b88019077a340c53d874f0502093418d8b970c1a1c8405241b58c4e029a0d9c2a5036a2b92053c0a70e9606cc12e875704861d3212ec76d0ede165c053874b054a16ec38d8b0505de097400f801300320074310862b0ee21d7c0c187490e9a19fc16282e711360aa43a8467f8b82165c15285bb0e3a1b1c56f8a9308aa1d443ad80e90e8d09de1c386c283671dbc053874b05de007c0098019003a15cc3b682a50b7a1c6c38e8727160a1b1c32181b304ee22943af87070c421dc40c187490cfe1d4c6758721895212ac085875c8cff1dbc17786210ee2097433f8a3708aa1c8233fc18b014e09741a882c5114e131c33f858d09a1229e18e8b628e0f1dbc3ab870704f522963b782ef0c56187c3ab8771061a0cc4383c2e10e990bbe1db83c50ac61c1c12e876f05de278a451c54709f51c1e053874b0ed209143a646c3870a24d233fc76f0ea20ba43a3451390ae1fec16e881c898f1d2c3a881950ec112be257874886731f5417387fe837f1f1438a87d6814f029c3b781bf05df235c3b4427d86ae0d4445241bf814e0f141db8563037d080e1ab8355137106fe0df82c50406029c3b782ef04ba0f141db8351003e004c1a980930ed21d5c3a68247040a0aec5208a3b12f229144e48003070a26a43b68bdd05420ce20dfc1bf14aa0bbc13e876f04ba0edc00982ab0126144c0fdc7c905ba1f120e2c8cb114506fe00c81c5037e097413e81fb014e0bbc009862f06520eac38342ef84ba09f43b780a7078a0edc2b1867f078a007c3a682050a260bbc3a884c70ed9144e52a8a15190a3242263c2e7083d09f63b7818b04fa06943b6874d0ea20b9c38a444d8006297a13ec1c503161dbc1ab83530ec22a1c2cf876315061db428986c304fa1c742de4203814e231a0e2c1c503821dbc3b8874f0ec62c5439d86fb0e3e340c3b0876d181a1d440d285b304050716053876f089a188c00c801f002600743a787690ebe1db42cb81c1038a1d8c25486110b721c6c39286f70dda340c3b084c707fa149c3ac44c786ae0d5426385930916229a0e2c597064a1d4c2dc871b0d3e07143a641c186ae0d4c0e0444d8ede029c3ab844d0e9e1da412083090eda0a842cb83250ea60b34621444d89aa029c31b410b86aa0d4c085844c91b70a9c2dd485d854e0a7c41148538b46165c40047cf864234da390c2f10e8d183e0df8d2c8797208c15b8810814f0f2c05386210ee1029e1e5876f0c1e0c64292852104ba17040538b970ec61d843a78d031692317a053c76f0ae60f2c3078319055e15ec12e83b7002600641de80a7014a000c2f28093069218ac1e183bd0c4212dc2b983b70e420bc43e787d10f02128c255848f1411183e1e582af0a4a148431586210ee2183c42e886310ae204c42885670e361bdc5828d0319d6339c3f784ab0f561794423460f8a4a0f2c157862b0c421dc42e08521003e004c00c801d0ec61db43b087530ebe0c442b3871b0dee2c14681860f03061d3c25587490bca1d721e5c25d076e004c2bd857310a6024c3a683c506a2007c1e5800317ad0ade2e38307059a0ada46cca3909e2291246ac2a1066e1ab438f85bb0b2e166442b44b586aa0d4c085844d09aa12d2469c35106a6286c50c8385142d214e0c585250a421dbc3b1876d0ec21d5c3a685970542155427085bb193a13d22a7c8530fb2153c3ea485390a6154c2a8885684bb234c3b7825d0ed2235446bc5530e99235646982350ede09743b685970b721c8c336856d0ed109761e2801f04b9234e3b7874b046a15f43b4876d17361c8c336874d0aa615b20d9c35706a606cc0da874f150e1d8a468c35706a216542cf85970a1e215236cc0ff0db1233e2cb8d010b820c5c2588d8b0e35233639386430d5d232e16e82cd0fe11abe14e8307059a1aba464c307059a0cc2463c4df082d0c5618a8c1a86830c7c1a0453f804e32aa27cc53f09f123162d4826a8d470a7435145e78616179a461c3a3183d0fb61538cf886ff00ac1af430f87da0dfa0e2c2d5061d03ee0e280fa918300dc6b148bb849e2c0a128c251117511be0088c20875b0eb4237426d870e09b2168c2d113a117fe2b985fe8e5701443954197800603220c8c1910f761ec40cb87ac917b22f441c48bf82c6271a175c35313f90b5e175878105ae1f1a175c2eb05aa1e1a0d1c2ef03450d061e283c306320d0241fc83d06b6215a3f4c83710b20d6c41f47e58fd20d6c3f247a38f4e0d6c3d148bd86b6212245dc329172d0be600f82f8914b16cc28747d3803e004c2d588a48a9f153c3e9472186a20f1400f801307961c841778cd891730f1468e43cb92d60f2a429c8530aaa218245bc2ef04091b7e1ab8353150d064636f819103261fea45acad704090bce179820491670c6410348af8b9a1a92134c29504d122b63eb886305c2208a455c4c31611229e2d8875a88a70f0c1de84528383070428d48a58b5e06b217cc2f90409228e3f982d1100d22865fd88188dff1bfc16482cd0fb11bfe3e482d5104918f61e2863c8d3b1a743e382e710251a7616782d10fb119fe1db801301250c4e5b586a481bf07440eb802707aa0d741af804907ca15ac6268abd0d961b343688b1d043e2a6435f864b01be1bfc34e8aa283b32d740d983130cfe076244fc38517b6) (q (ReplayFast.packedGroup 6 0x1dc13d8a89066e0b141848307011e1fbc3cd87df05c6174c2688782811f01bc30c807704f60cdc18388ad0b7a1c943768a890122095404783250f3e12d45c58466811f0d4c25484cb070a276a03bc06f0d5a1bec38f86810b7a01dc037885506ae0d441a9808f10b6148454387bf0afa15cc2bd87ed0d462b641c588d8811f02841c38cc7011d02860ef808f8f7e024412c83510ae615ec00182510fda06ec60c838504ee23640f988d280ef1ab438f85bd0d020d4c28e885b00ee077c29287be80ef0e2c1c3857b13f501be03b882d0142205c081810b1066186441a808f02320a841a985bd0e4a1bb438e86c70b2e15a43a183c3076e0d2c00f80130032007407184a300de123c17185e3099a13244fe85c30b8a0f8c61d8d52823320cc41a8817054220b4414848b192a1c94376811882eb12d422f4119905a0d541a984c9095232b2047c469102e186441a835706aa023c16e82cd0fea20242da8ad6811f20cc40b8619106a165c3bb88db0e4e190c3918683054202441ab835518a21a5419987a10fc60c1c40488bb15ae16c4047410b902e20dc18688330c620a8424f883710660a841e18355077a0d4c08581751052325438d8acf034203843fa82c710121b8425e87a1150a046441541a1803e004c00c801d00de0b7c3e54175803e004c00c801d01c6039c03782db0fe9042e1ab801f00260d5400c801d08d216b42c985d110120b1c16587f501d201ba081c0a100ee18d408180a100ee18da081c0a1102e20cc45785ab0b5e20bc3fa8c0d0e3a1a3c54087ca8143028431388310206042c3f1823b0f95042e05080ff077a01dc1db84110342042c1578174834302441db801305fa17f40a3c09701b5042e0508077077a0edc20880ff01220d5c0098355003221ac2f680030c0e01e40644103814201dc1de83b7082203fc1ab835106aa21ac2f680031356040c0e681c10a5613a42d5873f0a1e07cc49b410386a6254414481a081ff024412988b8814320d4050862110620edc1e285630f96154c50940a1906a01dc41680910786004c00c83bd106e170407f8103096e20ac25588330c5a165c12d85b90e362c1462f82f319d61f8c3d088091716175c05080790519040e41a88370b8220b4048801f0026006400e88330c5a165c12d85b90e361c7458286c718be060c3f187a116b2042c246834909520b14675845510120bc403740ff906a20dc2e08077105a0abc419859701fe040c38d8b0518be060c3f185e50f41040e60688db0fea1ddc081804281ff20cc2cb882b09560584304407780ee051c4198283106e097415082a70536205c3bb87f50c52116402188351052040c07f882b0be61e8212ec833106220dc048825d102e095c31482af106a165c2e085bb0e361c7458286c7162a1f8c18d8349058a0bba12ec833106220dc196862f0b7a1c9c321831708a620242e8825d059e1fd2229c2c90f950c5e1868331048e1f2a141c077106220cc30d88350c46205c2cb82a10b761c9c32187cb05c2091c13d4147906601dc29a87b7028e205c3148623106a20dc2cb8b9b0b821c6c38e8b050d8e2c543f184df05050bce18b84b119dd0a0e18d809104a620d403b883105060bbe2f085530f950a0e0488077078a0edc0098019058a04ac03c80c90ac6000a0a3c7b7054a01dc418835706aa09240a388350b56186c41b830d0b7a1c9c321833110d6164c2f582c50b560a0c3e582c91011097616c87ca828f0cb4152883106ae0d542ec8b9b0c5e1c74393868f0c861abc40485d315ae080c2d887f510520b74462408f90661edc41787cb011e1f8c36f853080ef20cc31586250c3e205c41a88370542165c2e0830d00ee16ea053c83b012720cc1ad885481230244053835706aa186c12e876d0542024c2d781470ee20c3417983310b26174417742f38d5a1c7c12e88910ed9051e12e80a70122189417940938122029c30d877104ba0244053862505e61d4412e830d0eda0a8467b82d90e99024605380910bd617dc352409180260edc0498147012208d405384530ea216bc4578b8088a702443ab876d0542029c60687270c862a2436b87490ea61b843a382db04f5105e141820487af205416487da85f30c34183881485e71d34123876885df1d341648752828f051c05382ef078a0be2177c0a70e9a0bbc4ab8a3710d608644f142ef809a256443582118422284a12ec0910ead051e0a380a706ae0d542f641478122029c00f80130032007412e812717761d5c3a3875f05de1d4414a82db0d4a16542d681470eb50bbe05382cf86ae0d542d7859284bb1c2c3a341b58e4e16f2048c0a7036a1d6c2d6825d0e8e0edc0098091078a007c179835706aa164c1e1801d0ba217ac09c870a84bb0bbc12e80e907ae1db43a287510ea61d3415382cf17790f5e053825d0b5a0d541ab85d10b250bbe0da80e30eb509760da875a849b16b445741b5836a073405383b706ae0d4400f801306aa006400e86270c3a18a43b48771082e1d7c3b682a50b36093461583d70e9e1d4c2e880930e9a091443585930b5616bc3e98761098e15445128a1f12e20d6c358800a849b1c8425741b58842029c00f8013003200743a582af038206d43b486290ebe1db42cd85b90e361c8c37b8b050cda09343b08527014e007c00e8013003218a43af861d06ae0d541de875907fa) (ReplayFast.packedGroup 6 0x1bdc162835706aa028428f87fd01ca16142e387f115ae16c408287c5048e0cc42b88281070a1452082c7f70b0e176c21340e5858a03942a987c4814320043ff835706a61ec42998249150e02843ee4103858a01dc03780e301c103962cb82a1085e16ea071c35706a62a1c0e080e31042217c3f587bd047a0282071c20303820d4c1ab8a870ba6038c3f087ed0fbe1ebc4668b9a81c707040718241047e1ed2071c35306ae080c28d81b10382174c2df80e310461ed42cb82a5055a0e2c5d140e3814220443df829d0d421f5a050c5970542225c2dd409380ee0d5c1a9886110c6200c04988250542028416280e1150e07043f787c1048211045738cfa81430284070c5b3078a0d5c19d81a50a65028610188250ba6204c430835706a62a1c0e087ef0482097c37f8a368127080c2e988130b6601dc430886306ae0d4c1548093058a09e40c581a50fb21f0429982d3048a2a1c3ca87ef01d223ac41e409380ee21840378091078a0edc00983bd0c46214420883fd149e023e1a282fb0ac6051a03bc6210c3e040c085809305ba0b3403b8801011e204203bc06f0216040c04982dd059a0b8c05082e100ee0cbc16287c50b2e038c2dd871b159e03a407040e38406174c3e340e18b2e01bc1aa8353117a06cc2e984d10f461f341ad848b020a34142548a85108502861ab83550f0a1e1c2e98ad7040616d40ba4093821601bc08180770142214c04980e10542038c4ba87f881c7040c03780770216028404980e105420f0c1db861909460d4c2de87250dda038c3c2848f099a0e1453240e380de040c03b810b0142024c07082a10b7a1c74347885304d503861e183b70c32128c429856906a6213c3c98801091e0a540708c5306661ea418484b50fda211436f885b06de0c0c52640e1852a1ab435586910d8e231413485e30b02170c072409382160284081835706aa024c0bd880101c2204456b85b110aa038c081809106160c243d487ed0dbe22ec29840e1860e038442a80e3852a038c683877b0d1e1aac0d040e1860e0d5c1a883550b62164c070818b04d21a3c35581a101c61dea0bdc10b0142214c08182a10b76024c08580a102060d5c1a883550e3a1c9c347864302f616c456b859301c2062c13481de82f71c9c321871d0d8e1c8c37381030542042c050885300ee02440bd87fb038a17842c284f503221f1411c87dd1176314c3ce41c589e207120efc7f1060e06840718774838b15540df40e598221c142ab409382160284429806f020618641ab8355038a0d6c0ef85b7117a024c48b8ad7091616f407281b283bf040c05080770a4a077c3d882430f89077e20f87bf04861f5a0e2c85310761fdc150897481c315cc2c640a1821601bc08180e1014203a445e81df10760a842cb85bb0e361c9c34f8643056e06cc2e981c483bf01bc049859b054216ec38d871d0e4e1a7c3638643056e2a4c0d985bf038b0bd42688c530f4506ce405835b101d0286070810b020602844278793011e20440498855091e0c1c41d859f1a16039c39a877b0c86068642e83328143040c30c80e102160a842cb85bb0e4e190c050889306ae0d5456b85930b7e0682050c2a100de039c62980a082eb1e341ad878e81c3042c03781030c320f0c1db851d040616fc30885d301c2128c0ba81a18366068440641b38b2e0a842de871d0d8e178c247878703430c1c6274175909e1e4c408848f060e068442d835500320ef43c8884506de0baa070c1030406174c0858077046a05d40708811060e06863bd885d06661aa434f83ca82eb080c2df85b301220d5c1a8801300320a842cb80e10b761c7436385e10a8e143c0d2857b00f2065a085c1030c32218c15085bd0e4e190c08581a1036605d440941b38c32174c101841f1005068630c86ff1026174c101880305b21f62085c06f0c32218c15085bd0e4e190c38e868f06ae0d5442b835b107a042c40185b515ae204c0ba82cb01d21e520bac3070665042e30c8a810fb1040e0378103104a093408c88a08207206c037882300ee17642cb8175103a0d6c2b388190e3a1a3c363810b100e040c0d081de821720741ad881906ae0d5456b85b5021505d640d85970bb20d5c1aa85b90e3a1a3c36381c50ba62b5c10185b10fe62064245817505ce1f220baccf30b0208343e4407780de0f0c1db835706aa0d4c03b881b104605d428e881f023220942cb85b90e3a1a3c36381c515ae16c440c849d091614942be87b5147e0e1c0d941c5904a165c40381c50dfe077e2e38a931a16206424780e90f11071640385c70fe6071445187f3100e0d5c1a881c5110e33cc40c818b085505d603b806f104620741ad88190ace1c7436381df06b6206412685670e3a1a3c0ba41df849a20941ab83550b6a2b5c4038cfd0f910686074889c82eb2094085c7f3053633fc3e441038fe6201c0e285c719e613c427d40a182ea1e8a03bc06f00ee213c15080a1020620e42cd85bb0e4e190c08541198b5622ba085c27b0c32214417087d08207213c150835706aa09342d8885115ae165c40685bb15ce2322050c84f054221241ad85991072093446a85bb05020c2c184871b0f4a1f9c37b84b50dbe2104566884a80ef186403b82a110ba0a54431877b1002023c40885c7059a09ec35586c71526039c41d408f86ae0d542e98ad7040616d405340778c32))))) (q (q (q (ReplayFast.packedGroup 6 0x23c03b85090a0a07cc0f8806100de029c31a406f81220edc1de86290822065a030c62f06820d22021c3b7078a010c4358562808708d4047807706ae0d54082810b0b6609f40c585930b7e010c31785d100c20a940da86430d0a1c640378281104e1f6c1eb81ca80df0a9438c828106f9018643288230fae204417c82c90c162c1c0e54043811e041408585b3046a0d5c1aa8077022e164c2df827d031614cc03780910026006400e835304a6146c14881b1008601e4086854310ca1fb43bd831500c20dda086c2a5156a1c62082c077011e045c037835706aa04143d687bf0f861ef42d9859302321f042a9810c823316fc3de8235012217443d981190c52094c3dc87af07fa0c5208cc3110f5a08d43da82a1059233b4198411781220d5c1a882570c5e16ac0f6850e820b0d4400f80130f5a06a43df87b108661f041738104821701dc04883c506a2007c00981cd035210cc650862e81430d5c1a98d830255025e047807700de025c050862f068a0b1404883c5076e158c08585091172183c0ff81ae821b0edc1de83530de604ba085c3b7078a158c1ab83530676062c0d281f3037e045c38a88630216043208bc35310061ffc2a9810d94d20e1c4a540a180ee025c317808f078a0edc1ab801306aa00740cd80a104fa0cec2d8863d05e203ca082c7c10f861eb43d887bd0b82154c27d40a78122137c0cb40a1803200740d18d3e812f023c1ab835106a616ac2fe850f012e07b45508d90812f023c2d5835706a217f428783b7077a1bcc2fe800301220edc06d80c90e0207cc17f8d3e812700ac5e2408f811e15ec1de808f076e353a047c0a7011e16b41e28357003e0d54441408f812601dc053809107860d5c00f8013077a0d4c047862d0c62096c2b98003020a017c04b845100da12dc29886d90a360a440d88043035a028408b810d10aa210c42b87bb119e1e9a08bc80310021fe43d8879d11a2060c39b8d00821b169c08687c10f7e1ee43cb81610305043614b81dc8143219442c88050d4e1f0a04bc077011e18b408c8077011e18c4048862d04b615cc00183c5003e183c4598077011e18c4048862d04b615cc15783b70026036c6be8348811f023c0378077012618bc2b9857d0122036c1db8013012e18bc2b9857d0122036c050838502a6293a050c15306a627a2049c077014e01bc04881170c5e043408c8259020a15cc0f9810500be0d4c04980a109e2051a050c3530141024e28980e90125051e5158385144d04be2608a728233004c00c80791b120412086c10d08b2029a08bc10d011f18ac047410d80ee18b4048863104b6041416283c5003e043430388b3025504361e1862d012218c412d801306aa00641de835300f20abc1a4828f063a12f458541058122040e06580c90ae62d3a053c08f0af6023c2b980770206029c037883f0b2e023c3f4857d0b72000c04880c90e361a7c5828105003235aa082c5c103d2317c3f282331a5a0c8445082b70365040e053806f011e189c450862500ee1fa41aa835308be2a14254830d0542183423c873a814327fc1c2857b1409023e081853480ef023c03b80a10207070429540a1811e01dc29a409390ae207442a87790f1e0a841718116811f046403b809107860d5c1aa808f0126188c05082c5025e040c42f882310c620ec14a85b115ae204422c877b09aa0b445d781050e521ea408687ec820702841628102825f0284162808f0126188c4428077011e02842d482c5052a04bc4ba885e825f023c050812f058a0a542d48894825f023c05082470fae0b1420f410584821102050c077011e024c31183c5076e158c050810514aa040c085c85f0aa61f5a082c26705ce07ea081c41f011d038e543820081c3093c10040a18122218443188250fb20a8412382d915be33dc51b87c10612093c3f74093811e01dc03783b7077a104431b809310c2218c42883fd0b3a0a6c606871d0e4a1a3c32080a101220f1400f8a4f0fb21a7417285d318b61e5409782010f56181c13f877c812701dc0478093109e038442683c5076e158c3e8855305ce2952070cc0d0e3a1a3c14d85a30141024e04785a300ee038442f829b0b7a1c7434780a100ee038442f806f011e0a6c2de87250c82099c1e283b706a6024c1c2838b0ac61f5419c8a5515be1c5449c87bd041a07dc51b40e180ee0ef41db8411011e01bc1fe80e101c6293c17387d681c718dc1a28091078a0edc00985631afa036a070c08f0b4601bc606871d0d1e0a6c1fe87250c82024c050c2c504d5024e03b8637077a0edc208808f149e0ba41738091078a007c34e87810ba6134410087990c0e09fc3b9408f80ee01bc1e283b706ae0d541de80930142188c208808f0ffe214c3fc880107fa16e4391871d0cda1b1c0708a4f0ac61f142a982d50ae21fc41048ad70a1228a2070c345058a1ffc04883c5076e004c2b187c501b6154c04b85e105e2171c3f8408f877a01dc1db80a10c46104404883c50026080c308808f055216cc1a98279034a03844a889770522010c23340a1812601dc03780a10fe6080c2e9880701c21bfc07140a18126028410185d300ee01bc07080e305c20b343e340e585120aac4a840a18126028403b87ff078a0edc2b187c50aa60b8452a40a18126040c3f980770ffe01bc4008853054216ec39386430e3a2bb4391866d0e36) (ReplayFast.packedGroup 6 0x1c5c36686bf18d6011c368864b00ca03e455e8cd1020a27e2050c73900e100e601c807108f6275a04ecb9500e100e64fc8039013a01c450080a1142502ae5fc80aa814325b44b3409d93ae04a40384039988227e4500807113ae02740f680270ad200e411a8047071228344948d17142202844d280af09d204041af873f05461acc54c81d9191102be0f681ab0a5a03ec6c440a1815e0fdc33581e10456099204ec9d703da27e41c483e1004e0282038ca01008e0f841c4807101be278c0858957004602740768114813b037c085895700e203a450089cb013a10ec4ec40ed87f6000c07940df80e22cbc5008d15140203b4074807101be03f421d895481db0e2401180ec81fb2804074807117fe037e1c483fb13f2284c013800319a2037c4d2407193ca03a461e80fd140203a4038864b0da2192435a81d3004a0f841c48cd107fe15a44fc84c306be24cc1ae40fd81d203f44e585051a9103f650080e9021603f41b589d681fb03f41f08389020602462b489f912ce024402688aa820703f402383e107121c5c36686d10d7e192c6358065087a0444076810312b5042e62080e88207138c21085dc81d3280402383e1071203a4081810b004a04344ab89e30e22045610b89d900872edc2248043039a15a428883a0821b009423881d30cb63342085c10b13c9027601189e307120fec001809d1329042e1f08389142615ac62686cf0d9a1b4432886bf0c9629f4635895513da2af402383e1071203f44ad8cd100ca075c07c8104820728040748c150206279401283e107120fec03881d30c92191c3258cd10d6a1b442b583ff13ee000c1af835d04ea268a081c10313c904165698d328207040c01389f882072cbc1c48cd10e2e073436786b513ae35dc27480ff86be27e2074c99f01d103b60268a2081d303a450080ed13ca11c44b340ed8a8e03b44f240fd8046009c4ad40ed808e0e244fc896700f201345e3864f176e1cf463f40e9984627e450080e901da03ce01283e1071227944d28aad03a60f54323864b0e7e0d7413a8afa81db03a45068a0101da15a41f0802503160f741c4805f13ca2ab432486470c961ad435f86d106be0d746918c6b0bde345c27484210a2210f42618a1109f2304c296846303de0474603886902460a4c31b81bd0bea139a076c3e1004a0f741c4834f1aa63344699888f0d9e1b3436881d303aa0654274819309e613b4210842305621ad435f864b18d60eb429f80371826044407c8a37118204542a08b1f138e19a42b2813d010619142ec82ed0b960eca074c05f07f603a40648abb13ad03a6074802701d903a60768a0101c60f742a3804707c20e2407e80e90ad215842af853d0bb2275c01c8bd5027a26440e681f103ca019c32486470c961b8c35a86bf0da20d7c63584991a2e10f42618a1117f22c5a076c0e1139d03a61f083891aa6334469984e3157a1b3436885a509c21afc32584f518d614fc37a80f9054619ba071c9d301c3141443340a7828a2d5a050cd7b1a65025e0598930812317ec08d408f82c60fac0a08bde80f301346454077853e1a5c389407187122aaa036cb0f138d01861c88c9e8087348c6c98b40803f136c5314019829e271a009c01306a227e2009c3b7078a004c03080190aba153c509401d804e101200cc57d00d9004e00985230031004e0098061003e088c00c401386ae018400f862f06aa004c2d980428027018400c801f0c6e1174009801d01e1007e048801f04b601b600c857300e1007e0308091078a0edc00f801900da1574650807080db01b400c807701d201842d883c506ae007c009833b0a4e06a203bc06d00ee018431683c506ae007c1aa80790b6222d203cc3c300ee01841db84a300da006403c862d078a15740478097068a01c204bca55012e028454682d681430f0c1ab8355003a04e456b85b50f0a0b9c3c0409794aa0f0c1ab8355003a0ba41df813915ae16d43fc848f1415023e030854e80f30184431801900da018422d877d054e16f4030806d0032116c3be844f108e1c9432083ec80ef01b422b801880df074c35d406d81fe01bc18f806d01fe01bc18f83c5003e004c00e812b00ee22dc079407781fe0f14037831f0256007c511407181220edc1de86f300e101be03780910032102c03b80ff00e101b6009801d01e201b45b1407780de01841e283b70c56158a037c01901220184037862d04b60eac081406f80c20244206862c80db004c00e8b3280c301841d3801880c301bc0368091078a007c0308635194221ac00c809100e30eac0cb406190d60184048857d032d01be0378019003a1174009845701d901be03785af09360bfc1e2801f10d6105a037c01908ba004c00e845701e101b600c806d012201c4435819701220f1400f80e080db1734167886b1a7e01b430c83c506ae007c1a980e30a5901b61ab8351127901861d5801880870f1400f88b48033010c2be83b7077a1bcc02185730122065c030801917cd01860218525011d010e03b83c5076e004c00c809700860184299806d0c5e18b42b180a100f2029a036c01f078a023c2d5831280c304340fc809100da010c04b808f00ee0d541a9806f0c5a018408284d50b620a3c232406f811e0d5c037835102150436037808f0086025c03b835706a2301c082810b8b5621ac2874105938618ba037c043012e)) (q (ReplayFast.packedGroup 6 0x280400d807100320e940fb857d009100664f2808d00ea012c1fd8019018e006c01c8931074600a401d89d68053006c01c893107c200a2046c01b007224c45f78a128027004c08440898026078a043c0130d25020e0098ab280ef004c1e4402180260082025c9e50072006c03a80771262012c6b683e113ae00a60148083111101de03a801b007201dc6b7808717de278a043c3e117de27545978bd10ca21b3c20180838986230a03bc99f125d00ee28581f3007634ac66480e717d500ee1d28a9c8037006c03a807712da27e2017c56b0891006e01c83fb00ea01dc00d803b13ed006e01c802f124e01dc00d8075016626640fb85770106197454f821b1b0d020e2bb80831a62273a041c651005215045aa89f3010e271c130860301ad00be03a802f00ef01d401c893101d201dc4fc407d89ba28d203bc3e1075627940268d6480eb00644b3402d89d2072200dc01b007200b201dc92f11322982017c3850072025c005402d94262e64498401b803600b44fb8039124e15dc034402d805a006c01c8075007600bc03b892e805f0e1433a8039124a0854017403b924627340598993113e04fc01d4075805a006c00c8bbf12c900b600d8019007200b44ad8927139e27dc4f389f3016605144cc808d0c9e2a6454f821b03ee35ac00b8bb4805b006c016807500ef0e1433a4075807224944968145113e025c48f402d8032006c4aa8019007224644b2802d0ad201a60fb83ab0093135c5f3402d81662534016838507c2354c69986cd09d21afc25381f70aee361200dc01b003201241c285ff13ed01264fc807500d201dc1f083fb005a01f46458b69161231fc32985690d6e0dfc2748bcd174e000c02489e280fb17fc4b24069939625544ea89cf009a00be5b483d90a820e145ce863e803700644eb8039005e01dc1fd893101060e0c1c2895d13ee00a404485410242195c327867d1532006c06389991afe01f200dc01302421504018804b045e047c5f381cd003600845e0817f0312056c0cc8a7104ce03c421c842d16fe04ea00dc01b01a201a2041c02f126201dc1fd8083018e0eac4384083805e24c41fd844d00ee08bc025809902420eac08f8881022619a433b8083024e29c448580f70bce05a448983050691020e385815b115101de10a820912ad00be017892480eb0f844ac8a3714aa279c015804d070a02445b4402f87c2256451b89e7005601341c28c7f161210846d0401980322a2c03a802f00321514038402f805e01c404189c7015e2792017c071005e308400cc019017201c2024c99913262a5c4d140199882006201dcbe1138d00664f2807717e6304c506809d140200ec23980188077020459a803b0091027601d89a480ef279403b803b07f6032404e80af9852280401d89a501022cbc59a89f91aa61b3454c814916ba01240ae846a815b00bc0a480d30242047c5e040a18cc6345a04ec22500ef271c01d83fb019201dc614808393ca2cd401d8a01010628342398049869e2cbc4d289f9142601241c283af1aa61b2c4eb86cf043635d41d9407780760fec064807707ba2e2203bc3dd138e00bc01d83fb0a822c7c09e809d00ee272c4ed89df13b211cc1c2802d0ae62ff41d881ef06f101de500803b005e2c7c04e8077141902760098acb1a6e06145a3832104660a4466680dd072901de009803b13de00bc58f83fb013a02840ae80ad03c60fe403b821b015e0ca44d2804901d2322432f8a990d361b341b88c99087a130c25d40af802615041198b970512070c02780bf01b234d41e0852318ed01de01d809d138e00bc58f8bb5033e005c0c381890a3602bc18c89a502be03a409083ab1102244c48a8911037601da057c5cf1a6a0f0429285231a3d02b60ae89c70a8202b40c380af043608cc19489a50092058c0748c890cbe2a6434d86cd06e2326421e84c309762842057c541015a062400d89c7033e17541618287134a058c0578d3d19e23512074c38513f102be508847f02421bf42c940a1805e2c7c2a080a101d203b4143831b06422424057890681db004c074823305220a240e18395069202fc06e8909121a0b7448240e9864e2bdc11940a1805e2c7c09e80a0815f0b34163890d19e22412056c58f040902864e3819f056a04b4339866116ba269204ec9ef0412275a01dc739007601d6614807080cb11b4262849480770fec01d8547000627e201dc0650072027401d8c2100ea24ba04ec3fb00e21b6c44c89f680e300e44984065807202b449840438a820af201cc09d00e2019401c80251402011c1f0838912ce085c021407180ca01c44b389c113f102760328039140202844d28389008e30544fc8d1b09e2040439f86b3039e075454c8a9f03fa2d72032ca1300e215dc04e80650072280402383e10712259c0578b41176e193c0e686bf1a461444074850313f103a6012890e815f085430289ee813b284c04e80ae81bf18cc4b040af80ca00e403882351402011c1c48967141a27e41368c7d015e15b427482f70e1a35744f786fb15ba08543278bb70d7e2c7469140659882305403240af804a011c1f0838906be040435986bd0d6e1afc32686d11a4631ac21f806680cb2804038803900ca2834509856900720094500838907ba05c427480af1a2e301450840af8d9e1ad407f4065804a33440ea8065172a284a032c38907c2) (q (ReplayFast.packedGroup 6 0x13a426a807c810f31a40488aa88093002c024804d071600b45e340498716302c6ae8add146a349c329865109d2108432586cf0092130c03ec3990ae60002024cb231935002e00589e4804b00f45658ca504de021a005c00b0e7200945df800b004a0194024801900fa0e6464f844508960dcc28b8519045206146c6867115920374598813307762d9c21484d101b101f607f8027071625944ea8a0f06e60e6428c8517193e112c222807d0ad2136c1a38c8f0c2501f61f18449042a055c52a404980ca0124046810714d10126605800b804a3104032838b0016259a012c0250e722694506802500ca0e2c02280491422028468b83b9138d01260248018804b0094082806512ce02ac5098019004e0e2c03e80c318ce35745088a331619030e1fa8057004e0e2c32986b706be13a41b983990a32145c64f844b088a030a055ca77011a2994055808d00fa2992055c57707ea36346ab822f06460e6402c8c9f051607d429a844501a205e203ec38b0aee08a46c68d57045e05bc0b98bf9015632dc3858bcb00f9030e2bb8d89068e366443b832b01850096032838b00160414032894f131e00944b9808d01ea260a012c98b011a260c01280491319041e4e0808a820b019407fc9c112cd03760c2810702260ae206cc5f7094901964fc806501b22ddc07f40d980ca2bf450640c38ae6025a050c0a1192d019603289e481370fec2b4803480cb24c44fc806500321c3c08a8d1314221314236809b13de030c49f89d68187312c11484c507c6193c32886990d9e0364086406580ca27e2053cb1706cd026e10c810480cb01945098bed003101961fd8c15018626944b38019008a0f94040838d086e258c25f850709fa275c625864f0caa194454c8ab70d9e026c0ae8117142222fc03280d3027a0372032c4c508da332c03280a70a9227bc33383450ed631443aa4117888e135422f411597da284a089c1310b2501262be84d500920e64604844700b62fa423340f58aee0e6407a40398a8200e2088c5210a4a2cac1da8b86818b0f8c06241098426069a062c3e5136d010607d8b28806b2794009c0350026297c0208c41002600d44ad80c5022600d452c80138026284a081c0270941004e0208c41002503a645f809a8027004c06d811112cd02be0198108802729cc05780c5032e0104508810300260f6c5474013942203140018197069a004c0bb80e910de21b4109854b123614a44a940139422010406281031686000c0c2847d007a05342e480128207065c5458003032e040c08a817701d221b208ac1031256257c2ac80fc821f0eac0f984ff0a6904260f984b8818b007c020409d821e0062020c04114250156256823f0125010602a8a070ad628440208003018a02740468109032e045449089af0716337208ac56b07c6037c496410983e62d4c39580ff811a299206fc02701460e2c6bc8cd2813b037c5038a110ad603141a68041032e1d9404e8b3910e604f42a6806a81bf281c02080c5003207cc3958b52818b28345038a11008215ac66586cf0e061ad406289d7041a13c4608855b0922054c45840c58ad6332c367870313de15ac5bc84f113ad02be00189b08083281c00c80550082014406d8a9480ab00d44fc404b818e035a020ca070ad6284402080c500960e6443c838b1239012e2b583e3042600ac02a8889098a251a020c03513022844503803514ba0f8c2628889004624ea01ac041006a281c0468a688083280c57e804118020ed44b18d290a3e2caa020c035131e0e3c503804b165e032c503803514220f8c201888b0d9e1944371887f0082295467080de80830b1438a8875008209cc516404193aa1d9c3b2809d06b20104285887d06d213dc21086e7015e1ccc2e1859f0bc1037e4c48945041e2d02025ca07006a28442628a0a806b3054503804b006a022e0468982806b045401a8c030116012c4b0408b80960454503856b0912037c063808b1725037e5088a07098a045c08a8391009615ac1f18ccb0da61b343468699021a037c106897281bf0184225821b049607340928bb08117031c01a80df021203fa025ca070032045401a8c03022a28445038119141a084c2b583e3098a332c44586cf0ca2022c67089bb0096273208cca070032045e5b0811592ce281c089c0cb022315ac1098872821b327c25986f0821718dc19a86348213116462b83b506c904160a28ab9014d040e106821312dd04060908b928147009c1c58d32812b054423e83d903b6025459080c9158e028c04440ff818e21ea07ec301168103ee56580f98f9e2e5a036c08500d903ce1ec860081db0a445bd40e9917e267202cc059154a0a4a04bc097175218ba06ecd4b026d009606e802481cf050c00340dd82c6131436a402587160d3401280450102131468b86d50d9e1b440b281670d6a192c5a2835f18f6108c0ea81cf031a18ea06cc3831a2d035e0288af481a30b0457940b9804e30741af40b39a822cea057c4c5092501a62be806881570fdc0f381f50155004e009817c813b31c46a140978bd218ba017c213005d01ae23684c500d6332a048c23f18f502361b68018803f0eac00f40839336020a038c57300e101d62748d4880e32e9c4cd8be280970484069814b164d012619f8bf4801f003c616403b89d2006a01cc5fd1a4900a61ee8b9e8037311c5d080888033) (ReplayFast.packedGroup 6 0x1404c85410042061400a8bd700e50016002804d13c90016016800513ca284c4eb888d0caa2adc3278a9900360ea409080af1ada07cc5008015002e2a7c5ae8ba5043605745a8800b142207bc269800916e62a342bd805c801727bc00d801d141a357423685df009500260908d6d002a2e9426983ef03de120c68884bd15ae15ec0874005805a00142788a12800b013c016812100622794509801b17a204241d4841b0cae193c210800903022c6c33e8a990d7e001413385a901e2034c4e380291422303c269800b1402118450683e9087a01fc211806506e9013e0e68121005a021464581a70ca6108435b837f070601ec06d8be7009e048403d8d291962103c4a8402d805a006a007cacb004203e4007403d9a52147c1cb402d807e27e2010cacb030a1f3c01081c7046500460088a0d003624c45088157005a121c4e3402d87d6058c5c6813f13dd004600d806f138e24c4035806f142200b44fc803d069a0fac01184890102284c4eb801109e22be410b86570c9e194c211842501fa139433e850d02ce059429d85390d92162c34380cf036e088433281d300c60a64002403d926201ac50889f9069a1224008864f153214345dc85370e81004604c807918ce27940088d5c805b1c245008931142201ac03a89f9013201c41c3803d046a00b203ac9f913ae02645d680718b422792037c931004601140478a1080d700fc00d40658a7214ec36e400b879a0fbc6908477099e01dc2b4800a80c30fa4015834d0102084c65f8c7f0c7e024c32785a509d6087435f8371094e107453d84ef0df22c9433385c50d91015e26f8ca3018204845884051827a108432c4001884213a4000404b8a02125a020c38707d2009c5518c27187e197c27481cd0d360104297404981321682020c5110b2100de02f803680770734077403781321cb201acb3b178628da017c153006e09c2008c2bb18ca0f1c102801101a6319457882bf02960aec1e38485044e04d4686809f040900b601580991596010410d84e915fe2ee2014c3eb01d1009614480ec803b05745a188be8007000c4c3401b8006281a00cc0031309004e0018940801b000c536400792fe000e00183ab000e00344d2400780320fd45588c9f0a2e11142258d2916ea1484009800706560c7404b400d801a0064003800307ba0e6c2b98bfd003611141c0851f1a51003600c8003005202641fd804a800f284c001800d07f62264003400d801a27e2003c007010a007411a83fb0006031c06b8018803b00a44f24007800e0274001400792ce001c001801905662692003c025005a026c4b3802f003a00d400689e5141a27e44eb8ccb09e2083436786cd0e061ad40a7855b1822271c2488006806b007400181eb12cd00760178025005a026c4b38003003201441ce801d000628344f785df00d602b4374402f804a2842016c96704c6000a014c0031b3a0062012c003181e006200ec01f0005003600c800317de003401483fb003a00341fd8029005a0094063402d8202000a014c00300a207dc6b58002804b00d40018391196a1a2402881110a3a17e42288380803b00d400183911562018402885210a3a19ea009c2310de100366078003800624c2005c5d91ae1000e0018967182a002a001c0850032007400180650016004c0068a7d0ca21b3c32b8b1b0426008c2b580c51112130c01283d306c610c427484fd0a0e16242ad40259422332c506400d80060194009801d00160fcc53e864f1532084c011856b0dde111c00689a507ca17c455184c302ba029c5774013801627b4012800b003a000c0328a7d0ca21b3c2b5823507f6004c2b58a3119962bf451740259a26002a00ec025011a00745344025933e000c0468a57003b000c5098bed13f1004e345821b01963162005c9f9000724c41fd800b046a00940cb8003003a004c08181d103ae00b200ec38b008a0f9404684a9165e040c00e840103a2075c3668a9919122a8c10f80f7050a284c0c78028805b0f941c584010d9a2a645518045191207f400e4029871615ac1f28027005e29e40468a2701be022a001c00b07f608d401280031349004e11a83fb0ad2004a012c9310032002c11a83fb004a00a4016803b0192056201dc02d005200940058235004e0e2c1fd80c900760d7c27483d90a8211bc6a38095017d00ee1ea89a4805b00a401280490016253c1ea8b45084201c2014c3f5004a020c1fa83d90a8215945e780f2804b01bc02480250052304c4c54029805a009601d8049001600944c58a510412038a012c03b0016009407089ef041200a460584e9037228c2012c0570092002c4be820912e61414012403b807601be1fd800b046a03240248be512cd00ee005803b00ea01bc6058a7480df01f41c585690bfa072465c84e900de28ba03ac03b005b015c01680868077283402b803b07c61ae201dc0490076259c1c580a309d2002c11a83fb00ea219c10d8b3f03a6275a01dc0490ad2259c02b803b010f06e435c407d805a028a03ac3f518b21bc406580890266067a024c01900160134024838b00ea2f1a024c00b046a012403e820f0416021c013838b07ca024464181030d9a08dc31c4091847609142c18a66810f269c07d89ac80fb009c1c58b410c9e194c54c864b010e26d41c58b410ca21b3c68b80270c9e2a64329864b010e26dc63f8421178e)))) (q (q (ReplayFast.packedGroup 5 0xe1c0198711003e13a402781cd009212b2027c4e91866006a00ec01b0032007201acca3003500be035802e8027006c00986ea801b006c1e680130de5000e00680028023004401a404b80222cea024c01101650116008806c80872f24001404196da000a01fcab1000500f664f800280731bc400140378022291a019c01113c500c600889e4805f004451e402b8022290a014c0b5000500960088a1c803f00444e5401d802225ea00cc0b10005005e1fa800280270fc40014011803615fc00180b707e2106420a83bb000602dc1f8801104522a9c054801700a635841034011803615fc00180b7170a000c05b83f10026004400180b707e200941d389a08027000c029816b0149004600180b707e208b40b680a8801b0fc40588c6e80171b9403c4005870e011c05c4003934a00c4620800b185e000c0028c411319001e1d38028800700c421a800302aa00cc0018007046a004c02f8011013200340648a8a800700140018007046a00dc00940078022001400f801d005600645bb80068057007c00e8005007e256a00ec02b003e004c00880050006262c00e857f01aa0e9c02089828057007c002897a803f007c015802e806713645be8c30805f007c05e80111491007e620803280270014009891d003e00ba009c0390026004400f800c807300ac05d8011128d00ce008800c80630044506402f802200144c5402b82aa15ec06640298af614ca008c029003600441e880991262011403589f9069a00ac4eb8b6513ca1e2c4f7802f142608442ef87010292271c5c18a1102ee22fc23a890d0a6e2c4a017c0110056275c112877e8057006c008802b017a2792015c06b13f200a4498801b00220f440158a13182e0e7c500402b8022006c01789ef041201ac4fc80291262074c01383d10a8208941ef8575155e271c0218a1109d2039c0bf8679033900a600880bb0035008602d8519061d00562bd801a802300144b3400f870e0d7a005c003000b0014498802d0016003c0248a00801f006c002801107be28044f28a13070e0184109805480170014008800983de111c1f9839917a60dec28b84d508be119c21c8be90b2618542404005800a36740348005803600b4002800b00121504015800f084201e432986b700420d82007c1210af1002e2a0803d155d00265218005079e00e4002857507be0db41e783a9024200c4004808501320054005800f1ad2015a007cb4d001d002e016800500120ea41e7836d0aea00542a081210062034c005802189d22aba00ac0e519e234f46a8400f81d603945e0400b81d6014407840098066001404c812100120ea400740098242021404c80c70066) (ReplayFast.packedGroup 3 0x44011800b00f207343298c330d6e003a00bc01b00420e4c00f833d0686005a013c01b004e1b0436286b50c9a0d7c01d8066805318d431b810b0b9a00a200fc03d088a137c2bd801f0e6100a630b8038803b007400d400b80162cf2012c00d1419007e28b803e8003134c4b3803100f2194c325804d003e00041c3804114010006204840718fe00045e3401f8af60e9c021401d805224c200bc01700b100460088034801f13a40074011801a0074009802b003600bc1c38011006e1c44012801f09d20124397401f805e1c440128a350c7e0114661804a8023011c017838700661c4400f804f0172110c008404f805e)) (q (ReplayFast.packedGroup 2 0x177c24b84210052008c5f48607063a00e2003c011003e00aa002c387008e006401385910a22001c29581cd09d20012009c01314250006000801a8007000c00d4007800e006a010c021003500ae209801a804715e400d400d801a357200fc3d1003500661d3801a8023006400d400f89be006a005c01b06da) (q (ReplayFast.packedGroup 1 0x141f3898c8013001c0058a008003006400a8003000200d2003c0310012004c0128021000e005400b8035001e259c53e8655156e28444f7800d08da) (ReplayFast.packedGroup 0 0x35003a00b40038019002a000c00489830012006400a80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18751 : (runProg 6 (evenMask 217) (s18751,get4 s18751 0) p18751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h55 h74 h80 h85 h86 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6341 u16 16) u55 55) u80 80) u119 119)
  have u89 := (R (R (R (R Z6342 u16 16) u55 55) u80 80) u119 119)
  have u59 := (R (R (R (R Z6343 u16 16) u55 55) u80 80) u119 119)
  have u123 := (R (R (R (R Z6344 u16 16) u55 55) u80 80) u119 119)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4460 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R (R (R Z7459 u16 16) u55 55) u80 80) u119 119),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,(R (R Z2034 u8 8) u38 38),Z3201⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4956 u86 86),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u27 Z1371 27),(R u101 Z2316 101),Z3510⟩,⟨⟨(R u91 Z546 91),(R Z5191 u124 124),(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1550 u86 86),(R u116 Z2578 116),Z3810⟩,⟨⟨(R u1 Z833 1),(R (R Z6999 u55 55) u119 119),(R u1 Z833 1),(R u1 Z833 1)⟩,Z1815,(R u57 Z2915 57),(R Z4132 u86 86)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4540,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1170 u21 21) u55 55),(R (R Z7510 u55 55) u119 119),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,Z2117,(R u128 Z3299 128)⟩,⟨⟨Z334,Z5086,Z334,Z334⟩,(R u27 Z1401 27),Z2378,Z3591⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z6742,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,(R u91 Z1590 91),(R u116 Z2680 116),Z3861⟩,⟨⟨Z911,(R (R Z7077 u16 16) u80 80),Z911,Z911⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z2952 57),Z4216⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4624,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z7657,Z1210,Z1210⟩,(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨(R Z400 u80 80),Z5113,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1493 85),Z2434,Z3644⟩,⟨⟨Z680,(R (R Z6861 u55 55) u119 119),Z680,Z680⟩,Z1643,(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨⟨(R u91 Z971 91),(R (R Z7299 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1896 101),(R u57 Z3106 57),Z4308⟩⟩,⟨⟨⟨Z161,Z4716,Z161,Z161⟩,⟨(R Z1250 u86 86),Z7773,(R Z1250 u86 86),(R Z1250 u86 86)⟩,(R u108 Z2271 108),Z3386⟩,⟨⟨(R u74 Z497 74),Z5163,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1515,(R u57 Z2490 57),Z3722⟩,⟨⟨Z737,(R (R Z6940 u16 16) u80 80),Z737,Z737⟩,(R Z1737 u38 38),(R Z2802 u86 86),(R Z4028 u8 8)⟩,⟨⟨Z1016,(R (R Z7429 u16 16) u80 80),Z1016,Z1016⟩,(R u37 Z1959 37),(R Z3180 u64 64),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4476,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1106,(R (R Z7474 u16 16) u80 80),Z1106,Z1106⟩,Z2053,(R (R (R Z3232 u55 55) u59 59) u64 64)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5064,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1380 91),Z2329,Z3540⟩,⟨⟨(R u91 Z555 91),(R Z5211 u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1558 27),(R u116 Z2582 116),Z3816⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z7024,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1825,(R u57 Z2926 57),Z4148⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4556,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1177 85),Z7543,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2144 108),(R u128 Z3306 128)⟩,⟨⟨(R Z350 u69 69),(R Z5092 u86 86),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u91 Z1421 91),Z2382,Z3614⟩,⟨⟨Z619,(R (R Z6784 u16 16) u80 80),Z619,Z619⟩,(R u91 Z1597 91),(R u116 Z2692 116),Z3866⟩,⟨⟨(R Z930 u86 86),Z7115,(R Z930 u86 86),(R Z930 u86 86)⟩,(R u108 Z1862 108),(R u57 Z2956 57),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4652,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1219,(R (R Z7676 u55 55) u119 119),Z1219,Z1219⟩,(R u108 Z2203 108),Z3352⟩,⟨⟨(R Z404 u80 80),Z5132,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1502,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3663⟩,⟨⟨(R u74 Z702 74),Z6875,(R u74 Z702 74),(R u74 Z702 74)⟩,(R Z1653 u80 80),Z2755,(R Z3984 u8 8)⟩,⟨⟨(R u91 Z980 91),Z7340,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57),(R Z4328 u86 86)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4758 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1329 u25 25),(R (R Z7794 u55 55) u119 119),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R (R u108 Z2275 108) u124 124),Z3432⟩,⟨⟨(R u74 Z504 74),Z5170,(R u74 Z504 74),(R u74 Z504 74)⟩,Z1519,Z2541,Z3756⟩,⟨⟨(R Z745 u16 16),Z6948,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1762,Z2859,(R Z4036 u8 8)⟩,⟨⟨(R u116 Z1025 116),(R (R Z7435 u16 16) u80 80),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u37 Z1971 37),(R u128 Z3186 128),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4504 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R (R (R (R Z7481 u16 16) u55 55) u80 80) u119 119),Z1110,Z1110⟩,Z2058,(R u128 Z3240 128)⟩,⟨⟨(R Z295 u69 69),(R Z5070 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z1390 91),Z2348,Z3566⟩,⟨⟨Z565,(R Z5421 u86 86),Z565,Z565⟩,(R u27 Z1566 27),Z2594,Z3830⟩,⟨⟨Z894,(R (R Z7053 u16 16) u80 80),Z894,Z894⟩,Z1848,(R u121 Z2940 121),Z4172⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4576,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1188 85),(R (R Z7559 u55 55) u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2154 108),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z383,(R Z5098 u86 86),Z383,Z383⟩,(R u91 Z1426 91),Z2401,Z3620⟩,⟨⟨Z656,(R (R (R (R Z6791 u16 16) u55 55) u80 80) u119 119),Z656,Z656⟩,(R Z1628 u64 64),(R (R u116 Z2697 116) u124 124),Z3875⟩,⟨⟨Z936,(R (R Z7150 u55 55) u119 119),Z936,Z936⟩,(R u37 Z1881 37),(R u121 Z2980 121),Z4264⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1234,(R (R Z7721 u55 55) u119 119),Z1234,Z1234⟩,(R u108 Z2253 108),Z3373⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5137,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1507,Z2463,Z3691⟩,⟨⟨Z706,(R (R Z6917 u16 16) u80 80),Z706,Z706⟩,(R u101 (R u65 Z1692 65) 101),Z2766,(R Z4000 u8 8)⟩,⟨⟨Z995,(R (R Z7403 u16 16) u80 80),Z995,Z995⟩,(R u101 Z1935 101),(R u121 Z3138 121),(R Z4344 u86 86)⟩⟩,⟨⟨⟨Z186,(R (R Z4803 u8 8) u86 86),Z186,Z186⟩,⟨Z1348,(R (R Z7810 u55 55) u119 119),Z1348,Z1348⟩,(R u37 Z2284 37),Z3441⟩,⟨⟨(R u74 Z509 74),Z5176,(R u74 Z509 74),(R u74 Z509 74)⟩,Z1529,Z2560,Z3776⟩,⟨⟨Z768,Z6956,Z768,Z768⟩,Z1787,(R (R Z2885 u52 52) u64 64),(R Z4048 u8 8)⟩,⟨⟨(R u116 Z1030 116),(R (R Z7445 u16 16) u80 80),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1988 101),Z3193,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4520,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z7503,Z1115,Z1115⟩,Z2062,(R u128 Z3292 128)⟩,⟨⟨Z300,Z5078,Z300,Z300⟩,(R u27 Z1397 27),(R Z2355 u38 38),Z3574⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),(R (R Z6716 u16 16) u80 80),(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,(R u91 Z1580 91),(R u116 Z2630 116),Z3854⟩,⟨⟨Z904,(R (R Z7072 u16 16) u80 80),Z904,Z904⟩,(R u116 (R u108 Z1852 108) 116),(R u57 Z2948 57),(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z7644,Z1203,Z1203⟩,(R u108 (R u74 Z2159 74) 108),Z3317⟩,⟨⟨Z391,Z5103,Z391,Z391⟩,(R u85 Z1475 85),Z2430,Z3637⟩,⟨⟨(R Z669 u69 69),Z6830,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1632 u16 16) u64 64),(R u37 Z2706 37),Z3881⟩,⟨⟨(R u27 Z953 27),(R (R Z7170 u55 55) u119 119),(R u27 Z953 27),(R u27 Z953 27)⟩,(R u101 Z1891 101),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z4288⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4692,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1246,(R (R Z7746 u55 55) u119 119),Z1246,Z1246⟩,(R u108 Z2262 108),Z3380⟩,⟨⟨(R u74 Z486 74),Z5156,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1511,(R u108 Z2472 108),Z3716⟩,⟨⟨Z717,(R (R Z6935 u16 16) u80 80),Z717,Z717⟩,Z1712,(R Z2777 u38 38),(R Z4012 u8 8)⟩,⟨⟨(R Z1011 u52 52),(R (R Z7424 u16 16) u80 80),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1939 101),Z3158,(R Z4364 u86 86)⟩⟩,⟨⟨⟨Z191,(R Z4864 u8 8),Z191,Z191⟩,⟨(R Z1355 u89 89),(R (R Z7846 u55 55) u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u101 Z2307 101),Z3488⟩,⟨⟨(R u27 Z522 27),(R Z5187 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1536,(R Z2567 u52 52),Z3786⟩,⟨⟨(R Z773 u80 80),Z6979,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1811,(R u128 Z2899 128),Z4100⟩,⟨⟨(R u116 Z1035 116),(R (R (R (R Z7451 u16 16) u55 55) u80 80) u119 119),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z2009 u119 119),(R u128 Z3197 128),Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z7462 u16 16) u80 80),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,(R (R Z2035 u8 8) u38 38),Z3202⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5058 u86 86),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1372 27),(R u101 Z2317 101),Z3512⟩,⟨⟨(R u91 Z548 91),Z5192,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1552 u86 86),(R u116 Z2579 116),Z3811⟩,⟨⟨(R u65 Z859 65),(R (R Z7007 u55 55) u119 119),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1818,(R u57 Z2916 57),Z4136⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4544 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1173 u55 55),Z7519,(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2122,(R u128 Z3300 128)⟩,⟨⟨Z335,Z5087,Z335,Z335⟩,(R u27 Z1402 27),Z2379,Z3596⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z6779 u16 16) u80 80),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,(R u91 Z1591 91),(R u116 Z2685 116),Z3862⟩,⟨⟨Z918,(R (R Z7079 u16 16) u80 80),Z918,Z918⟩,(R u108 Z1859 108),(R u57 Z2953 57),Z4220⟩⟩,⟨⟨⟨Z88,Z4628,Z88,Z88⟩,⟨Z1212,(R (R Z7658 u55 55) u119 119),Z1212,Z1212⟩,(R u108 Z2197 108),Z3339⟩,⟨⟨(R Z401 u80 80),Z5114,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1496 u89 89),Z2435,Z3645⟩,⟨⟨Z681,Z6869,Z681,Z681⟩,(R u128 Z1645 128),(R u101 (R u85 Z2745 85) 101),Z3934⟩,⟨⟨(R u91 Z973 91),(R (R Z7301 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1898 101),(R u57 Z3110 57),Z4312⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4724 u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1251 u86 86),(R (R Z7774 u55 55) u119 119),(R Z1251 u86 86),(R Z1251 u86 86)⟩,(R (R u108 Z2272 108) u124 124),Z3390⟩,⟨⟨(R u74 Z498 74),Z5164,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1516,(R u121 Z2516 121),Z3743⟩,⟨⟨Z739,(R (R Z6941 u16 16) u80 80),Z739,Z739⟩,Z1759,(R Z2803 u86 86),(R Z4032 u8 8)⟩,⟨⟨Z1018,(R (R Z7431 u16 16) u80 80),Z1018,Z1018⟩,(R u37 Z1960 37),(R Z3181 u64 64),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4480,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R (R Z7476 u16 16) u80 80),Z1107,Z1107⟩,Z2055,(R (R (R Z3233 u55 55) u59 59) u64 64)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5065,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1381 91),Z2341,Z3546⟩,⟨⟨(R u91 Z557 91),(R Z5212 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1559 27),(R u116 Z2583 116),Z3823⟩,⟨⟨Z883,(R (R Z7025 u55 55) u119 119),Z883,Z883⟩,Z1831,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4152⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,(R (R Z7544 u55 55) u119 119),Z1180,Z1180⟩,(R u108 Z2145 108),(R u128 Z3310 128)⟩,⟨⟨(R Z352 u69 69),(R Z5093 u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1422 91),Z2388,Z3615⟩,⟨⟨Z640,(R (R Z6785 u16 16) u80 80),Z640,Z640⟩,(R u91 Z1598 91),(R (R u116 Z2694 116) u124 124),Z3868⟩,⟨⟨(R Z932 u86 86),(R (R Z7116 u55 55) u119 119),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2977 121),Z4248⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1224 u8 8),(R (R Z7695 u55 55) u119 119),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u108 Z2205 108),Z3353⟩,⟨⟨(R Z405 u80 80),Z5134,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1503,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3670⟩,⟨⟨(R u74 Z703 74),(R (R Z6881 u55 55) u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1659,Z2757,(R Z3988 u8 8)⟩,⟨⟨(R u91 Z982 91),(R (R Z7399 u16 16) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1932 101),(R u57 Z3123 57),(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4766 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1330 u10 10) u25 25),Z7803,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2276,Z3433⟩,⟨⟨(R u74 Z506 74),Z5171,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1520,Z2547,Z3760⟩,⟨⟨Z761,Z6949,Z761,Z761⟩,Z1763,Z2875,(R (R Z4039 u8 8) u124 124)⟩,⟨⟨Z1026,(R (R Z7438 u16 16) u80 80),Z1026,Z1026⟩,(R u37 Z1973 37),(R u128 Z3187 128),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,(R (R (R (R Z7486 u16 16) u55 55) u80 80) u119 119),Z1111,Z1111⟩,Z2059,(R u128 Z3241 128)⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z5071,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2350 u38 38),Z3568⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R Z5454 u86 86),(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,(R u27 Z1570 27),(R (R (R Z2616 u52 52) u55 55) u59 59),Z3833⟩,⟨⟨Z896,(R (R Z7068 u16 16) u80 80),Z896,Z896⟩,(R u108 Z1849 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4580 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1199 u119 119),(R (R Z7564 u55 55) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u108 Z2155 108),(R u128 Z3314 128)⟩,⟨⟨Z385,(R (R Z5099 u86 86) u124 124),Z385,Z385⟩,(R u91 Z1428 91),Z2404,Z3632⟩,⟨⟨Z660,Z6803,Z660,Z660⟩,(R (R Z1629 u16 16) u64 64),(R (R u116 Z2698 116) u124 124),Z3877⟩,⟨⟨(R u27 Z941 27),Z7158,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2981 121),Z4268⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4680,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1235,(R (R Z7725 u55 55) u119 119),Z1235,Z1235⟩,(R u108 Z2256 108),Z3375⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5148,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1508,(R u108 Z2466 108),Z3694⟩,⟨⟨(R u74 Z714 74),Z6924,(R u74 Z714 74),(R u74 Z714 74)⟩,(R u101 (R u65 Z1698 65) 101),Z2768,(R Z4004 u8 8)⟩,⟨⟨Z1001,(R (R Z7405 u16 16) u80 80),Z1001,Z1001⟩,(R u101 Z1936 101),(R u121 Z3144 121),(R Z4348 u86 86)⟩⟩,⟨⟨⟨Z188,(R (R Z4809 u8 8) u86 86),Z188,Z188⟩,⟨(R u74 Z1350 74),(R (R Z7815 u55 55) u119 119),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u37 Z2285 37),Z3446⟩,⟨⟨(R u74 Z510 74),Z5177,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1530,Z2561,Z3780⟩,⟨⟨Z770,(R (R Z6957 u55 55) u119 119),Z770,Z770⟩,Z1788,(R u128 (R u116 Z2896 116) 128),(R Z4064 u86 86)⟩,⟨⟨(R u116 Z1031 116),(R (R Z7447 u16 16) u80 80),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1995 101),Z3194,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z7504,Z1148,Z1148⟩,Z2063,(R u128 Z3293 128)⟩,⟨⟨(R Z322 u8 8),Z5079,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1398 27),Z2371,Z3578⟩,⟨⟨(R u74 Z593 74),Z6723,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u91 Z1584 91),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨⟨Z905,(R (R Z7073 u16 16) u80 80),Z905,Z905⟩,(R u108 Z1853 108),(R u57 Z2949 57),Z4200⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4612 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1205,Z7649,Z1205,Z1205⟩,(R u74 Z2161 74),Z3319⟩,⟨⟨Z392,Z5106,Z392,Z392⟩,(R u85 Z1481 85),Z2431,Z3639⟩,⟨⟨(R Z670 u69 69),(R (R Z6846 u55 55) u119 119),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1634,(R u37 Z2708 37),Z3883⟩,⟨⟨(R u27 Z954 27),(R (R Z7293 u16 16) u80 80),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1892 101),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4292⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4700 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,Z7754,Z1247,Z1247⟩,(R u108 Z2264 108),Z3382⟩,⟨⟨(R u74 Z488 74),Z5158,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1512,(R u128 (R u108 Z2473 108) 128),Z3718⟩,⟨⟨(R Z721 u80 80),(R (R Z6936 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1726,(R Z2779 u38 38),(R Z4016 u8 8)⟩,⟨⟨(R Z1012 u52 52),(R (R Z7425 u16 16) u80 80),(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u101 Z1940 101),Z3166,(R Z4368 u86 86)⟩⟩,⟨⟨⟨Z192,(R Z4885 u8 8),Z192,Z192⟩,(R u27 Z1363 27),(R u101 Z2310 101),Z3491⟩,⟨⟨(R u27 Z531 27),Z5188,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1538,(R u116 Z2568 116),Z3787⟩,⟨⟨(R Z774 u80 80),(R (R Z6980 u55 55) u119 119),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1812,(R u128 (R u116 Z2902 116) 128),(R Z4112 u124 124)⟩,⟨⟨Z1036,(R (R Z7453 u16 16) u80 80),Z1036,Z1036⟩,Z2011,(R u128 Z3198 128),Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4468,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z7465 u16 16) u80 80),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,(R (R Z2037 u8 8) u38 38),Z3204⟩,⟨⟨Z247,Z5061,Z247,Z247⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u101 Z2320 101),Z3515⟩,⟨⟨(R u91 Z550 91),(R Z5209 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1553,(R u116 Z2580 116),Z3813⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z7010,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1819,(R u57 Z2923 57),Z4140⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1175 85),Z7528,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2134,(R u128 Z3304 128)⟩,⟨⟨(R Z348 u69 69),(R Z5088 u86 86),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u27 Z1403 27),Z2380,Z3599⟩,⟨⟨(R u108 Z611 108),(R (R Z6782 u16 16) u80 80),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u91 Z1592 91),(R u116 Z2686 116),Z3863⟩,⟨⟨Z924,(R (R (R (R Z7080 u16 16) u55 55) u80 80) u119 119),Z924,Z924⟩,(R u116 Z1860 116),(R u57 Z2954 57),Z4228⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4640 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1214,Z7664,Z1214,Z1214⟩,(R u108 Z2198 108),Z3341⟩,⟨⟨Z402,Z5129,Z402,Z402⟩,Z1500,Z2437,Z3651⟩,⟨⟨Z691,Z6871,Z691,Z691⟩,(R u128 Z1647 128),(R u101 (R u85 Z2746 85) 101),(R Z3976 u8 8)⟩,⟨⟨(R u91 Z977 91),(R (R Z7304 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1899 101),(R u57 Z3111 57),(R Z4320 u86 86)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4728 u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1253 u86 86),(R (R Z7785 u55 55) u119 119),(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R (R u108 Z2273 108) u124 124),Z3403⟩,⟨⟨(R u74 Z499 74),Z5165,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1517,(R u121 Z2529 121),Z3746⟩,⟨⟨Z742,(R (R Z6943 u16 16) u80 80),Z742,Z742⟩,Z1760,(R Z2804 u86 86),(R Z4033 u8 8)⟩,⟨⟨(R u116 Z1019 116),(R (R (R (R Z7432 u16 16) u55 55) u80 80) u119 119),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u37 Z1962 37),(R Z3182 u64 64),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R (R (R Z7477 u16 16) u55 55) u80 80) u119 119),Z1108,Z1108⟩,Z2056,(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨⟨(R Z272 u38 38),Z5066,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1387 91),Z2342,Z3550⟩,⟨⟨(R u91 Z558 91),(R Z5220 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u27 Z1560 27),Z2586,Z3828⟩,⟨⟨Z887,(R (R Z7029 u55 55) u119 119),Z887,Z887⟩,(R u108 Z1846 108),(R u121 Z2931 121),Z4156⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z7554,Z1182,Z1182⟩,(R u108 (R u74 Z2147 74) 108),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z380,(R Z5095 u86 86),Z380,Z380⟩,(R u91 Z1423 91),Z2389,Z3616⟩,⟨⟨Z642,(R (R Z6787 u16 16) u80 80),Z642,Z642⟩,Z1606,(R (R u116 Z2695 116) u124 124),Z3873⟩,⟨⟨Z933,(R (R Z7126 u55 55) u119 119),Z933,Z933⟩,(R u37 Z1879 37),(R u121 Z2978 121),(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,Z7699,Z1232,Z1232⟩,(R Z2222 u123 123),Z3359⟩,⟨⟨Z406,(R Z5135 u124 124),Z406,Z406⟩,Z1504,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3689⟩,⟨⟨(R u74 Z704 74),(R (R Z6886 u16 16) u80 80),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2762,(R (R Z3992 u8 8) u86 86)⟩,⟨⟨Z989,(R (R Z7400 u16 16) u80 80),Z989,Z989⟩,(R u101 Z1933 101),(R u121 Z3132 121),(R Z4336 u86 86)⟩⟩,⟨⟨⟨Z184,(R (R Z4769 u8 8) u86 86),Z184,Z184⟩,⟨(R u74 Z1345 74),(R (R Z7806 u55 55) u119 119),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u37 Z2278 37),Z3437⟩,⟨⟨(R u74 Z507 74),Z5172,(R u74 Z507 74),(R u74 Z507 74)⟩,Z1525,Z2551,Z3762⟩,⟨⟨Z764,Z6950,Z764,Z764⟩,Z1765,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨(R u116 Z1028 116),(R (R Z7441 u16 16) u80 80),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1985 101),(R u128 Z3188 128),(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z7501,Z1112,Z1112⟩,Z2060,(R u128 Z3247 128)⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z5072,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,(R u27 Z1395 27),(R Z2353 u38 38),Z3569⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R Z5468 u86 86),(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,(R u27 Z1571 27),(R (R Z2618 u52 52) u59 59),Z3835⟩,⟨⟨Z898,(R (R Z7070 u16 16) u80 80),Z898,Z898⟩,(R u116 Z1850 116),Z2946,Z4184⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4584,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,Z7640,Z1201,Z1201⟩,(R u108 (R u74 Z2156 74) 108),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z386,(R Z5100 u86 86),Z386,Z386⟩,Z1447,Z2427,Z3633⟩,⟨⟨(R Z665 u69 69),Z6821,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1630 u16 16) u64 64),(R (R u116 Z2699 116) u124 124),Z3879⟩,⟨⟨(R u27 Z945 27),(R (R Z7161 u55 55) u119 119),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1889 101),(R u121 Z2982 121),Z4272⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4684 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1237,(R (R Z7730 u55 55) u119 119),Z1237,Z1237⟩,(R u108 Z2258 108),Z3376⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5150,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1509,(R u128 (R u108 Z2467 108) 128),Z3696⟩,⟨⟨(R u74 Z715 74),(R (R Z6932 u16 16) u80 80),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u101 (R u65 Z1703 65) 101),Z2771,(R Z4007 u8 8)⟩,⟨⟨Z1003,(R (R Z7408 u16 16) u80 80),Z1003,Z1003⟩,(R u101 Z1937 101),(R u121 Z3150 121),(R Z4356 u86 86)⟩⟩,⟨⟨⟨Z189,(R Z4834 u8 8),Z189,Z189⟩,⟨(R u74 Z1352 74),(R (R Z7835 u55 55) u119 119),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u37 Z2291 37),Z3456⟩,⟨⟨(R u74 Z511 74),Z5181,(R u74 Z511 74),(R u74 Z511 74)⟩,Z1532,(R Z2563 u52 52),Z3783⟩,⟨⟨(R Z771 u80 80),Z6971,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1791,(R u116 Z2897 116),Z4072⟩,⟨⟨(R u116 Z1033 116),(R (R Z7448 u16 16) u80 80),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1997 101),(R u128 Z3195 128),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z7506,Z1154,Z1154⟩,(R u57 Z2067 57),(R u128 Z3294 128)⟩,⟨⟨(R Z323 u8 8),Z5081,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u27 Z1399 27),Z2376,Z3579⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z6729 u55 55) u119 119),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,(R u91 Z1585 91),(R u116 Z2674 116),Z3859⟩,⟨⟨Z906,(R (R Z7074 u16 16) u80 80),Z906,Z906⟩,(R u116 Z1854 116),(R u57 Z2950 57),Z4204⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4616,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1206,(R (R Z7650 u55 55) u119 119),Z1206,Z1206⟩,Z2170,Z3321⟩,⟨⟨Z395,Z5108,Z395,Z395⟩,(R u85 Z1482 85),Z2432,Z3641⟩,⟨⟨Z671,(R (R Z6854 u55 55) u119 119),Z671,Z671⟩,(R u128 Z1636 128),(R u101 Z2732 101),Z3884⟩,⟨⟨(R u91 Z964 91),(R (R Z7296 u16 16) u80 80),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1894 101),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4300⟩⟩,⟨⟨⟨Z139,Z4704,Z139,Z139⟩,⟨(R Z1248 u86 86),(R (R Z7757 u55 55) u119 119),(R Z1248 u86 86),(R Z1248 u86 86)⟩,(R u108 Z2267 108),Z3384⟩,⟨⟨(R u74 Z491 74),Z5161,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1513,(R u128 Z2475 128),Z3719⟩,⟨⟨Z724,(R (R Z6937 u16 16) u80 80),Z724,Z724⟩,(R Z1734 u38 38),Z2800,(R Z4020 u8 8)⟩,⟨⟨(R Z1013 u52 52),(R (R Z7426 u16 16) u80 80),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u101 Z1941 101),Z3167,Z4372⟩⟩,⟨⟨⟨Z193,(R Z4890 u8 8),Z193,Z193⟩,(R u27 Z1364 27),(R u101 Z2311 101),Z3495⟩,⟨⟨(R u91 Z541 91),Z5189,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1542,(R u116 Z2570 116),Z3789⟩,⟨⟨(R Z775 u80 80),(R (R Z6990 u55 55) u119 119),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1813,(R u128 (R u116 Z2903 116) 128),Z4116⟩,⟨⟨(R u85 Z1079 85),(R (R Z7455 u16 16) u80 80),(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2028,(R u128 Z3199 128),Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4472,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R (R Z7466 u16 16) u55 55) u80 80) u119 119),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2050,Z3209⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5063,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1379 91),(R u101 Z2322 101),Z3538⟩,⟨⟨(R u91 Z554 91),(R Z5210 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1554 27),(R u116 Z2581 116),Z3814⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7014 u55 55) u119 119),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1822,(R u57 Z2924 57),Z4144⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4552,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1176 85),(R (R Z7537 u55 55) u119 119),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R (R Z2140 u10 10) u44 44),(R u128 Z3305 128)⟩,⟨⟨(R Z349 u69 69),(R Z5090 u86 86),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1404 27),Z2381,Z3613⟩,⟨⟨Z618,(R (R Z6783 u16 16) u80 80),Z618,Z618⟩,(R u91 Z1596 91),(R u116 Z2689 116),Z3864⟩,⟨⟨Z929,(R (R Z7093 u55 55) u119 119),Z929,Z929⟩,(R u116 (R u108 Z1861 108) 116),(R u57 Z2955 57),Z4232⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1216,Z7675,Z1216,Z1216⟩,(R u108 Z2201 108),Z3351⟩,⟨⟨(R Z403 u80 80),Z5131,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1501,(R (R Z2456 u44 44) u64 64),Z3661⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z6872 u55 55) u119 119),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R u128 Z1650 128),Z2753,(R Z3980 u8 8)⟩,⟨⟨(R u91 Z979 91),(R (R (R (R Z7305 u16 16) u55 55) u80 80) u119 119),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1901 101),(R u57 Z3112 57),(R Z4324 u86 86)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4752 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1307,(R (R Z7789 u55 55) u119 119),Z1307,Z1307⟩,(R (R u108 Z2274 108) u124 124),Z3408⟩,⟨⟨(R u74 Z501 74),(R Z5169 u124 124),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1518,Z2537,Z3750⟩,⟨⟨Z744,(R (R (R (R Z6944 u16 16) u55 55) u80 80) u119 119),Z744,Z744⟩,Z1761,(R Z2805 u86 86),(R Z4035 u8 8)⟩,⟨⟨(R u116 Z1022 116),(R (R Z7434 u16 16) u80 80),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u37 Z1969 37),(R Z3184 u64 64),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4492,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,(R (R Z7480 u16 16) u80 80),Z1109,Z1109⟩,Z2057,(R (R Z3237 u55 55) u59 59)⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z5067,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R u91 Z1388 91),Z2345,Z3564⟩,⟨⟨Z560,Z5342,Z560,Z560⟩,(R u27 Z1564 27),Z2592,Z3829⟩,⟨⟨Z890,(R (R Z7034 u55 55) u119 119),Z890,Z890⟩,(R u116 Z1847 116),(R u121 Z2939 121),Z4168⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1186 85),(R (R Z7555 u55 55) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u74 Z2150 74),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z382,(R Z5096 u86 86),Z382,Z382⟩,(R u91 Z1425 91),Z2392,Z3619⟩,⟨⟨Z647,(R (R Z6790 u16 16) u80 80),Z647,Z647⟩,Z1617,(R u116 Z2696 116),Z3874⟩,⟨⟨(R Z934 u86 86),Z7139,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u37 Z1880 37),(R u121 Z2979 121),Z4260⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4664 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1233,(R (R Z7710 u55 55) u119 119),Z1233,Z1233⟩,(R u108 Z2251 108),Z3372⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z5136,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,Z1505,(R u108 Z2462 108),Z3690⟩,⟨⟨Z705,(R (R Z6899 u55 55) u119 119),Z705,Z705⟩,(R u37 (R u1 Z1672 1) 37),Z2764,(R Z3996 u8 8)⟩,⟨⟨Z992,(R (R Z7401 u16 16) u80 80),Z992,Z992⟩,(R u101 Z1934 101),(R u121 Z3136 121),(R Z4340 u86 86)⟩⟩,⟨⟨⟨Z185,(R Z4780 u8 8),Z185,Z185⟩,⟨(R u74 Z1347 74),Z7809,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u37 Z2281 37),Z3439⟩,⟨⟨(R u74 Z508 74),(R Z5175 u124 124),(R u74 Z508 74),(R u74 Z508 74)⟩,Z1527,Z2558,Z3763⟩,⟨⟨Z765,Z6951,Z765,Z765⟩,Z1773,(R (R (R Z2884 u52 52) u55 55) u64 64),(R Z4044 u8 8)⟩,⟨⟨Z1029,(R (R (R (R Z7442 u16 16) u55 55) u80 80) u119 119),Z1029,Z1029⟩,(R u101 Z1986 101),Z3192,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4516,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z7502,Z1114,Z1114⟩,Z2061,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z5076,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R u27 Z1396 27),(R Z2354 u38 38),Z3572⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5602,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u27 Z1572 27),(R u116 Z2623 116),Z3840⟩,⟨⟨Z901,(R (R Z7071 u16 16) u80 80),Z901,Z901⟩,Z1851,(R u57 Z2947 57),Z4192⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4588,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1202,(R (R Z7641 u55 55) u119 119),Z1202,Z1202⟩,(R u108 (R u74 Z2158 74) 108),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z389,(R Z5101 u86 86),Z389,Z389⟩,(R (R Z1469 u21 21) u25 25),Z2429,Z3635⟩,⟨⟨(R Z666 u69 69),(R (R Z6827 u55 55) u119 119),(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1631 u16 16) u64 64),Z2700,Z3880⟩,⟨⟨(R u27 Z947 27),(R (R Z7165 u55 55) u119 119),(R u27 Z947 27),(R u27 Z947 27)⟩,(R u101 Z1890 101),(R Z2998 u124 124),Z4276⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1244,(R (R Z7739 u55 55) u119 119),Z1244,Z1244⟩,(R u108 Z2260 108),Z3378⟩,⟨⟨(R u65 Z443 65),Z5155,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1510,(R u128 Z2469 128),Z3708⟩,⟨⟨(R u74 Z716 74),(R (R Z6934 u16 16) u80 80),(R u74 Z716 74),(R u74 Z716 74)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2776 u38 38),(R Z4008 u8 8)⟩,⟨⟨Z1006,(R (R (R (R Z7409 u16 16) u55 55) u80 80) u119 119),Z1006,Z1006⟩,(R u101 Z1938 101),Z3155,(R (R Z4360 u86 86) u124 124)⟩⟩,⟨⟨⟨Z190,(R Z4860 u8 8),Z190,Z190⟩,⟨(R u74 Z1353 74),(R (R Z7840 u55 55) u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u101 Z2304 101),Z3460⟩,⟨⟨(R u27 Z518 27),Z5182,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1533,(R Z2564 u52 52),Z3784⟩,⟨⟨(R Z772 u80 80),Z6972,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1799,(R u116 Z2898 116),Z4084⟩,⟨⟨(R u116 Z1034 116),(R (R Z7450 u16 16) u80 80),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1999 101),(R u128 Z3196 128),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1156,Z7509,Z1156,Z1156⟩,Z2112,(R u128 Z3298 128)⟩,⟨⟨(R Z324 u8 8),(R Z5085 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u27 Z1400 27),Z2377,Z3589⟩,⟨⟨(R u74 Z605 74),(R (R Z6733 u16 16) u80 80),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u91 Z1586 91),(R u116 Z2677 116),Z3860⟩,⟨⟨Z909,(R (R Z7076 u16 16) u80 80),Z909,Z909⟩,(R u108 Z1855 108),(R u57 Z2951 57),Z4208⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4620,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1208,Z7654,Z1208,Z1208⟩,(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨⟨Z398,(R Z5112 u124 124),Z398,Z398⟩,Z1483,Z2433,Z3642⟩,⟨⟨Z679,Z6860,Z679,Z679⟩,(R u128 Z1641 128),(R u101 Z2734 101),Z3885⟩,⟨⟨(R u91 Z967 91),(R (R Z7297 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1895 101),Z3105,(R Z4304 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4712 u124 124),Z141,Z141⟩,⟨(R Z1249 u86 86),(R (R Z7766 u55 55) u119 119),(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R (R u108 Z2270 108) u124 124),Z3385⟩,⟨⟨(R u74 Z496 74),(R Z5162 u124 124),(R u74 Z496 74),(R u74 Z496 74)⟩,Z1514,(R u128 (R u108 Z2478 108) 128),Z3721⟩,⟨⟨Z735,(R (R Z6938 u16 16) u80 80),Z735,Z735⟩,(R Z1735 u38 38),(R Z2801 u86 86),(R Z4024 u8 8)⟩,⟨⟨(R Z1014 u52 52),(R (R Z7428 u16 16) u80 80),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1958,Z3178,Z4376⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4898 u8 8) u124 124),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1365 27),(R u101 Z2313 101),Z3508⟩,⟨⟨(R u91 Z544 91),(R Z5190 u124 124),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1545,(R u116 Z2571 116),Z3792⟩,⟨⟨Z830,Z6993,Z830,Z830⟩,Z1814,(R u116 Z2904 116),Z4128⟩,⟨⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z7458 u16 16) u80 80),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,(R (R Z2033 u8 8) u38 38),(R u128 Z3200 128),Z4456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18751 ok18751)
