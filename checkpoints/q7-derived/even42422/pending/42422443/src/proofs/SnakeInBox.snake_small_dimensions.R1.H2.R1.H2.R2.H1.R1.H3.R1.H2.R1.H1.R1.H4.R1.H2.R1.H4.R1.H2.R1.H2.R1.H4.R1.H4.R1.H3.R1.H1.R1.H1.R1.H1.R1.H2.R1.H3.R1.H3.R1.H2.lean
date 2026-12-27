import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s28118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 55528088969251) (lf 139651400097918) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 1071971072536854608) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 130851414065166) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (node (lf 1532083) (lf 1135030259721961516) (lf 1532083) (lf 1532083)) (node (lf 1108007568553853078) (lf 7231817306008113594376) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040562678857908) (lf 1062937483325308954) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822230218758660702340) (lf 878300893987373086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738222026797) (lf 1071933685114978316) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 8559928838321111941132) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 1071977668331552860) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 51131384569869) (lf 13423370286) (lf 51131384569869) (lf 51131384569869)) (node (lf 7822338331541218279556) (lf 122056528871475) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8707908163813707907236) (lf 140746884644876) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424537) (lf 122058944790596) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1035951072684589152) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 17180917879) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908945) (lf 8117261028144852451348) (lf 1908945) (lf 1908945))) (node (node (lf 1216014783430770703) (lf 83572212203544) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759956) (lf 2023475) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 7674584199774221926408) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 120956614574106) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 1044933529370951694) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 84671790792716) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808609) (lf 107763145932836) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121508719763613) (lf 1026919680415924276) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486466157489704943750) (lf 12013830180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 8559955861018387841038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424553) (lf 127556637229126) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 3959808045) (lf 1117019164512288870) (lf 3959808045) (lf 3959808045)) (node (lf 14698602707) (lf 76974940848136) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 8781388850795878055956) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1144021517937393688) (lf 1543675923) (lf 1543675923)) (node (lf 1564823) (lf 891787497708085256) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 108860778528776) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 1062939682751217700) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828746454143238280) (lf 138551552344104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523358271) (lf 9932529684) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 6936714439023520940044) (lf 15504007331) (lf 15504007331)) (node (lf 17249050849) (lf 140748495257636) (lf 17249050849) (lf 17249050849))) (node (node (lf 122606352326811) (lf 1135014320964337722) (lf 122606352326811) (lf 122606352326811)) (node (lf 876623) (lf 16577429564) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 1044923084010487822) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 8707854109065387671632) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 8264952078723155656732) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470204565) (lf 8781289765007005958152) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566565) (lf 127553281785876) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858458776) (lf 738667308125552652) (lf 136351858458776) (lf 136351858458776)) (node (lf 1826911) (lf 8707854069482969071624) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 1153029267484835908) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 102815008792731) (lf 125353654517804) (lf 102815008792731) (lf 102815008792731)) (node (lf 565315) (lf 990890334647713818) (lf 565315) (lf 565315)) (node (lf 128108474425541) (lf 8117450174931155845132) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178765) (lf 127555966140476) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954585) (lf 138551552344128) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925339) (lf 1071964471440556100) (lf 1925339) (lf 1925339)) (node (lf 1639370194860933164) (lf 8560172033800502018062) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522881) (lf 129757942218856) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 1026937276360065108) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302181903) (lf 14898937907) (lf 5302181903) (lf 5302181903)) (node (lf 1958125) (lf 8781641049076476379150) (lf 1958125) (lf 1958125))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 33538661720085) (lf 136352864600110) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869907) (lf 8707556831907562078216) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 90170288537626) (lf 974935) (lf 974935))) (node (node (lf 2080579607) (lf 109961767116830) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504349) (lf 806229005224329230) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 720657313635139596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358756543) (lf 1071984265401319528) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103914654638235) (lf 125357412614190) (lf 103914654638235) (lf 103914654638235)) (node (lf 1630279) (lf 130852622024755) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8707863078881247084556) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 140750642741316) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3277149) (lf 1204363) (lf 1204363)) (node (lf 6912548903) (lf 1135030260728823904) (lf 6912548903) (lf 6912548903)) (node (lf 22549241934) (lf 1062977063395098728) (lf 22549241934) (lf 22549241934)) (node (lf 958515) (lf 882793497827508244) (lf 958515) (lf 958515))) (node (node (lf 1319055) (lf 107212584779800) (lf 1319055) (lf 1319055)) (node (lf 466983) (lf 666607515064238088) (lf 466983) (lf 466983)) (node (lf 16846119067) (lf 8707601867903835865096) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 130852219371546) (lf 2056315) (lf 2056315))) (node (node (lf 1261021641035644936) (lf 9328656424) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916399665309) (lf 1071955127135223822) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890896033) (lf 738678309214519308) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889590849) (lf 8117459195324550135844) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 121508719730829) (lf 1144021519816441908) (lf 121508719730829) (lf 121508719730829)) (node (lf 128107132035271) (lf 1044933530847346724) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500754985) (lf 7305604285601620901902) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195179) (lf 8560280150977884684358) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 7181033507) (lf 1135043458626453624) (lf 7181033507) (lf 7181033507)) (node (lf 51132995625029) (lf 8707493781512778776584) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 8707709960891962720276) (lf 2056419) (lf 2056419))) (node (node (lf 82814444134824463330082835) (lf 107212853018652) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543157) (lf 9127223304) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 8560226073697495678984) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 12617777212) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 17044376608787) (lf 98965375057964) (lf 17044376608787) (lf 17044376608787)) (node (lf 4228243487) (lf 1062930883906732052) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520133) (lf 90169349013516) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195139) (lf 9445804912619148918820) (lf 3195139) (lf 3195139))) (node (node (lf 87421577519247) (lf 116557561364544) (lf 87421577519247) (lf 87421577519247)) (node (lf 1486246157188972610) (lf 1044938475629772860) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8255299691) (lf 6936714440123032567822) (lf 8255299691) (lf 8255299691)) (node (lf 3522871) (lf 9445777915210640457808) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617368583) (lf 3473779) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 1117002669220626460) (lf 3154436111) (lf 3154436111)) (node (lf 1098995421161226388) (lf 6051198663690790535176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852564533) (lf 8560280123490093989908) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840616371454885892) (lf 1008913529384468508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228341787) (lf 882803942651101196) (lf 4228341787) (lf 4228341787)) (node (lf 53332690001951) (lf 8781650052977196253192) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653501) (lf 999913477223727184) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8043618171440365453450) (lf 136348770959404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 90170691313700) (lf 1614019) (lf 1614019)) (node (lf 125909316706469) (lf 9445615748240659480588) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293453) (lf 8560280145480326545468) (lf 3293453) (lf 3293453))) (node (node (lf 15100813469) (lf 116561655914580) (lf 15100813469) (lf 15100813469)) (node (lf 14027432133) (lf 13289021510) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639781) (lf 8117459183229922230286) (lf 139104127639781) (lf 139104127639781)) (node (lf 3227973) (lf 140753327095916) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 1144030866671910996) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027448519) (lf 15838576691) (lf 14027448519) (lf 14027448519)) (node (lf 2105583) (lf 8781713106670514438158) (lf 2105583) (lf 2105583))) (node (node (lf 147337511141389) (lf 3211649) (lf 147337511141389) (lf 147337511141389)) (node (lf 93091568007182266614972436) (lf 136352864600128) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376087579) (lf 936836692550746120) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 8781496940485470027802) (lf 2023639) (lf 2023639))) (node (node (lf 10268893331) (lf 1008893187278503966) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 882803942785318926) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 7674512144379207122956) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106302) (lf 7231970443788607258660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 121506572230805) (lf 138551552344110) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486189767) (lf 882803944261713956) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 720657313769357326) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440927) (lf 8560289157077627813956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1035953267949748324) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712329) (lf 5239505895649074839560) (lf 1712329) (lf 1712329)) (node (lf 811091) (lf 999887088139354132) (lf 811091) (lf 811091))) (node (node (lf 1319053) (lf 1008889888743620632) (lf 1319053) (lf 1319053)) (node (lf 1564857) (lf 806229004821676040) (lf 1564857) (lf 1564857)) (node (lf 53332555816989) (lf 8560136001704948105224) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523833403) (lf 9445723842328297963546) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261038683667202056) (lf 117660831105064) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 138551150198964) (lf 135800424661012) (lf 138551150198964) (lf 138551150198964)) (node (lf 1153045214564843680) (lf 936836692819181580) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14167680482238421270592) (lf 8560226089090658467876) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 8117414157133615890572) (lf 109964250529850) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 114912455598217) (lf 1112519960850972708) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257893) (lf 8559982882616152113166) (lf 15638257893) (lf 15638257893)) (node (lf 3440943) (lf 9445804931310846591046) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965354530) (lf 1144052856904466556) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12544308438262509879364) (lf 720654014831771656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859763) (lf 8781532965983954173972) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 878300893853155356) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 1112511162878771208) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 120955406614536) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366077) (lf 1071960076145508412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 32437673615379) (lf 9328656428) (lf 32437673615379) (lf 32437673615379)) (node (lf 17114325151) (lf 806234503587856410) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971973) (lf 8781388846397831544844) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326211) (lf 8560172059089269456956) (lf 3326211) (lf 3326211))) (node (node (lf 122608365592719) (lf 123154631229504) (lf 122608365592719) (lf 122608365592719)) (node (lf 1925325) (lf 1112497972765573188) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 8191093037137563779086) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 127558113624156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585039) (lf 123158724870184) (lf 61027123585039) (lf 61027123585039)) (node (lf 52232641470535) (lf 8117233999950018412552) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114389) (lf 8781713109969049321492) (lf 16712114389) (lf 16712114389))) (node (node (lf 99516339658901) (lf 1116999920441557020) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 9396215820) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364418591) (lf 8781713103371979554824) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 14899478622) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537051025429) (lf 139647305891884) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 107762877915204) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 8781541968785162420236) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244303) (lf 8191246189211708604484) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 125357748478052) (lf 303139) (lf 303139)) (node (lf 13758931085) (lf 1062958375723958342) (lf 13758931085) (lf 13758931085)) (node (lf 61030076833839) (lf 9445624756539425865742) (lf 61030076833839) (lf 61030076833839)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1135024763170685014) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893165199) (lf 15972810803) (lf 13893165199) (lf 13893165199)) (node (lf 17248919761) (lf 6051225691885624573972) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603750407) (lf 13422911555) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915996881045) (lf 1117019164847833190) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967087323) (lf 1062937482117349384) (lf 14967087323) (lf 14967087323)) (node (lf 13872496543863466164280) (lf 108861986488346) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671546515) (lf 1116999920575774750) (lf 10671546515) (lf 10671546515)) (node (lf 35738221912093) (lf 12013649934) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337444088922204) (lf 720660612170072076) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105473) (lf 8560136017098110894116) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 109964250480692) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489772093634) (lf 936838887815667748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407143526599) (lf 7305577264003856629774) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309861) (lf 9445804930211334963268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440740) (lf 1135032459752079460) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6107586579) (lf 6051162634893771505672) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 6936714443421567451156) (lf 2056437) (lf 2056437))) (node (node (lf 1712265) (lf 1116999920173121560) (lf 1712265) (lf 1712265)) (node (lf 1564851) (lf 806234502379896840) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 8117450172732132589576) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 11007164452) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349909) (lf 126456924258344) (lf 101715631349909) (lf 101715631349909)) (node (lf 138551150149788) (lf 882803943187972116) (lf 138551150149788) (lf 138551150149788)) (node (lf 15504023779) (lf 1044923083876270092) (lf 15504023779) (lf 15504023779)) (node (lf 17249067257) (lf 122056797306916) (lf 17249067257) (lf 17249067257))) (node (node (lf 10551960982613777399830) (lf 1026922978950807610) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560226109437932765320) (lf 936852081955274803) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 882793497424855054) (lf 15638241481) (lf 15638241481)) (node (lf 3473717) (lf 129756331606096) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 1116978477548273692) (lf 7315234853) (lf 7315234853)) (node (lf 117112149942421) (lf 7305550239107557474312) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 8560226080294565445652) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944596496403) (lf 107212853215260) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120639513) (lf 1112518859460280328) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 130851011411976) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768237) (lf 999906880153960516) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10404368998033204142098) (lf 116557561364524) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1441222253865320508) (lf 936833390257528858) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 59930162274341) (lf 8117414146134136815628) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178761) (lf 108864268189756) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 126456924258368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1925327) (lf 16577495108) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 8117414147233648443406) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 127558247841886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 483379) (lf 837768490630152236) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 8781316786604770230280) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 936836693758705690) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136348821) (lf 1144021518205829148) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126003273486450842) (lf 1044933529236733964) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 7231763265011608305676) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345000124) (lf 17181180032) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569883) (lf 107214866432046) (lf 51131384569883) (lf 51131384569883)) (node (lf 11953940565910645915652) (lf 1310839) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497435301) (lf 122055186694156) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227925) (lf 8560226106682844512324) (lf 3227925) (lf 3227925))) (node (node (lf 15235063971) (lf 136352865214584) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898083468) (lf 1044949470746050640) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 120955809267726) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1008922874092453972) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465167) (lf 1153035862406725683) (lf 5436465167) (lf 5436465167)) (node (lf 16040960233) (lf 140747018862606) (lf 16040960233) (lf 16040960233))) (node (node (lf 900803497552822404) (lf 3391869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466531) (lf 1035953265466703916) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 84671522357256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 6936714446720102334490) (lf 991351) (lf 991351))) (node (node (lf 7822230220957683957892) (lf 837756401438113822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026781) (lf 1153019920293822476) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194702) (lf 8781289767206029213708) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747966) (lf 1062971568588423262) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10478164998020038606868) (lf 123154631229486) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412634141899923931268) (lf 127554087092275) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 8191345237617185357836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 1117015862219309152) (lf 2751782947) (lf 2751782947)) (node (lf 1712209) (lf 1062971569863491678) (lf 1712209) (lf 1712209)) (node (lf 2105553) (lf 8707556838504631844884) (lf 2105553) (lf 2105553))) (node (node (lf 927828394254614662) (lf 83572212219928) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9002839869819446395028) (lf 806221308240166920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846151899) (lf 90169080578056) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 122056126218266) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13745439023113) (lf 9328492584) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570810909) (lf 1112516660839645198) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490641) (lf 8117261023746805940236) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023808577) (lf 8117450188125295378468) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 103914386137229) (lf 1026927929504596020) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455614661) (lf 11006828580) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 8707529813608332689422) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 129755660517446) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 7181033517) (lf 1135033563021803622) (lf 7181033517) (lf 7181033517)) (node (lf 14430134419) (lf 8117197971152999383048) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 7231970434992514236436) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 711654512359882780) (lf 1812111379) (lf 1812111379)) (node (lf 2023615) (lf 1112497968739041288) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 8781541966586139164680) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 1071946882005975076) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278472) (lf 139651063988264) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341807) (lf 1044916485397217300) (lf 4228341807) (lf 4228341807)) (node (lf 15772442787) (lf 7231862344203410636812) (lf 15772442787) (lf 15772442787)) (node (lf 17249018081) (lf 8191345250811324891172) (lf 17249018081) (lf 17249018081))) (node (node (lf 122606352326807) (lf 1144021520219095098) (lf 122606352326807) (lf 122606352326807)) (node (lf 745539) (lf 990895284127760444) (lf 745539) (lf 745539)) (node (lf 7449976939) (lf 1062937482520002574) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 8560289163674697580624) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 837755296893321244) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653364932) (lf 9445372551661757775880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566549) (lf 129752305074196) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 806234502648332300) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 8781641045777941495816) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719085) (lf 13288865862) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6862900449933387776138) (lf 125357412614188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 581699) (lf 1062947928685772826) (lf 581699) (lf 581699)) (node (lf 128108474425509) (lf 8560172032700990390284) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195149) (lf 129754989428796) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 139647305891904) (lf 15100813471) (lf 15100813471)) (node (lf 1794187) (lf 1112519962998456388) (lf 1794187) (lf 1794187)) (node (lf 1639378441399517228) (lf 8781532962685419290638) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1117009268907638868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449862223) (lf 15570108467) (lf 7449862223) (lf 7449862223)) (node (lf 16040927441) (lf 8781650056275731136526) (lf 16040927441) (lf 16040927441))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 139651399532590) (lf 64324987297813) (lf 64324987297813)) (node (lf 8255152219) (lf 846764700003172360) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 7231970438291049119770) (lf 2040055) (lf 2040055))) (node (node (lf 1677910023) (lf 109964250300446) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860085) (lf 806234502782550030) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 6051198665889813790732) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824415) (lf 1153049058694135912) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 121506840682651) (lf 136348770959406) (lf 121506840682651) (lf 121506840682651)) (node (lf 12027736550504854511682) (lf 130852622098542) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731273482311) (lf 8781650055176219508748) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277083) (lf 8560280149878373056580) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3342685) (lf 1335435) (lf 1335435)) (node (lf 6912598055) (lf 1135030264486920288) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 1071984266676387944) (lf 184724396580942) (lf 184724396580942)) (node (lf 974931) (lf 891800697082265620) (lf 974931) (lf 974931))) (node (node (lf 1712271) (lf 109961364463640) (lf 1712271) (lf 1712271)) (node (lf 466967) (lf 806225706286743560) (lf 466967) (lf 466967)) (node (lf 9224371956933029675162) (lf 8781388844198808289288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 140747824168986) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261038683667218452) (lf 13086752808) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021045) (lf 1153019920428040206) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474209) (lf 846764700271607820) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889394241) (lf 8191246171619522560036) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6936696433977169445004) (lf 102263910039610) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912455614601) (lf 1062939679261089828) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738601) (lf 84671925010446) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244331) (lf 8781641079862801956934) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (node (lf 1342104577880981538) (lf 1144050654123114616) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 46734814781461) (lf 8781280757807751200776) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 107762072190996) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 85771235459100) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 12013600776) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928845) (lf 8707800026287440527368) (lf 123709890928845) (lf 123709890928845)) (node (lf 70926889492541) (lf 990895282852692028) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 32437673631771) (lf 107214463729708) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 1112518860265586708) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520101) (lf 8117306059743079727116) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227907) (lf 7305793462074738245692) (lf 3227907) (lf 3227907))) (node (node (lf 105014032031887) (lf 116561319460928) (lf 105014032031887) (lf 105014032031887)) (node (lf 1695949) (lf 1062952873400696883) (lf 1695949) (lf 1695949)) (node (lf 909419) (lf 7305649321597894688782) (lf 909419) (lf 909419)) (node (lf 3359035) (lf 8781713142954398154832) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (node (lf 4228243471) (lf 9298167905236374257692) (lf 4228243471) (lf 4228243471)) (node (lf 9003002017000365523092) (lf 6936642379230459625480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 8707854076080038838292) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 1026906486276390940) (lf 99516071190675) (lf 99516071190675)) (node (lf 8254873627) (lf 936847138179645452) (lf 8254873627) (lf 8254873627)) (node (lf 69825498701855) (lf 9445732839631948070920) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224522429) (lf 1044949473497514064) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8043618172539877081226) (lf 136352529055788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630403) (lf 103364830920755) (lf 1630403) (lf 1630403)) (node (lf 130307766132933) (lf 108861046964236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326221) (lf 8781641074365243818044) (lf 3326221) (lf 3326221))) (node (node (lf 15100813465) (lf 117661167542358) (lf 15100813465) (lf 15100813465)) (node (lf 14832771277) (lf 16577511494) (lf 14832771277) (lf 14832771277)) (node (lf 16980484325) (lf 8191246159524894654478) (lf 16980484325) (lf 16980484325)) (node (lf 3260741) (lf 140753461313646) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 1026938372113596502) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040730831) (lf 15839158380) (lf 16040730831) (lf 16040730831)) (node (lf 1958097) (lf 9445795893325266255886) (lf 1958097) (lf 1958097))) (node (node (lf 1206988891270258692) (lf 3309953) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103916265447589) (lf 1117015866312949856) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586587) (lf 10738532360) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 107762474844186) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 1026907585788018718) (lf 10671562903) (lf 10671562903)) (node (lf 35738221977645) (lf 891811142040076302) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 81373255860236) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 7305757420083579682852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386186381) (lf 139647305891886) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023060679) (lf 1112496871106445348) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 6051198666989325418510) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522847) (lf 8781695121958818873412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 1035953271707844708) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843409) (lf 5460866824533992112136) (lf 1843409) (lf 1843409)) (node (lf 679987) (lf 1044923084413141012) (lf 679987) (lf 679987))) (node (node (lf 1712269) (lf 1026904287253135384) (lf 1712269) (lf 1712269)) (node (lf 1515687) (lf 1112473779482869768) (lf 1515687) (lf 1515687)) (node (lf 68725718605909) (lf 8707709954294892953608) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114833147) (lf 846766900637040676) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929301) (lf 123158389325864) (lf 88520954929301) (lf 88520954929301)) (node (lf 1135011022429913244) (lf 806234503185203220) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1153045214430625952) (lf 10738565132) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304359002361) (lf 8781587017975575740452) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302559) (lf 954870335869190202) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 1153019921904435236) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 8707556835206096961550) (lf 16712016103) (lf 16712016103)) (node (lf 3375413) (lf 120960238452816) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966965370914) (lf 810733698323677212) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 12544308438262509879316) (lf 6051171642093026263048) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1728691) (lf 108861583835156) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 837755301926486044) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 1044933528968298504) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 122054918258696) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 936856485370658884) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 50029859659795) (lf 13086752812) (lf 50029859659795) (lf 50029859659795)) (node (lf 1441187619047702584) (lf 846775146571595802) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 59930430971941) (lf 9445471633052583362572) (lf 59930430971941) (lf 59930430971941)) (node (lf 3514795) (lf 8707746011679214305340) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 123158389325888) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1679499) (lf 936856486645727300) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 9445471634152094990350) (lf 16040943843) (lf 16040943843)) (node (lf 3277117) (lf 129757136912476) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 125357748158504) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 8191020976244990836744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 846764701211131930) (lf 16712114357) (lf 16712114357))) (node (node (lf 117108525703317) (lf 1134992877333479452) (lf 117108525703317) (lf 117108525703317)) (node (lf 855787295844221082) (lf 16577036300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186958) (lf 9445804897225986129928) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104127525053) (lf 15570567272) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237069845) (lf 139651063988268) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221260487139394) (lf 114359947362355) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108474179749) (lf 114358605185036) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293455) (lf 8560181070686570725444) (lf 3293455) (lf 3293455))) (node (node (lf 319523) (lf 125357748936804) (lf 319523) (lf 319523)) (node (lf 15906611405) (lf 13960110160) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324271) (lf 114358739402766) (lf 69826438324271) (lf 69826438324271)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 1135024766928781398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040845519) (lf 15973376110) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 6936669407425293664276) (lf 2105581) (lf 2105581))) (node (node (lf 43433863667727) (lf 702645114081869848) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 1144050658216755320) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853203) (lf 1071944681372106760) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259417144) (lf 8560181047596826542106) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 1134993976845107230) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 9530433550) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585337444088922192) (lf 6936669403027247153164) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70927023841401) (lf 8707709969688055742500) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 121506840682645) (lf 954870335466537012) (lf 121506840682645) (lf 121506840682645)) (node (lf 7896134315035445444742) (lf 936847139790258212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 81373390077966) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326245) (lf 114362497499206) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1409359877) (lf 1409359877)) (node (lf 10920940888539839889416) (lf 1135032463510175844) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14430150867) (lf 6936606350433440595976) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 7231862348601457147924) (lf 2007267) (lf 2007267))) (node (node (lf 1712289) (lf 1134990678310223896) (lf 1712289) (lf 1712289)) (node (lf 1466535) (lf 846751500763291656) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 8707745983091911983112) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 990882088713158692) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715094446217) (lf 136348770959400) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592315) (lf 882786898811584532) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 1062937482385784844) (lf 15772459235) (lf 15772459235)) (node (lf 17249067233) (lf 127554355527716) (lf 17249067233) (lf 17249067233))) (node (node (lf 88521357615255) (lf 1116994971498381370) (lf 88521357615255) (lf 88521357615255)) (node (lf 1044949476249747592) (lf 12616958003) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 10738581518) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506485) (lf 130855843250256) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 4094009357) (lf 1008892084880785436) (lf 4094009357) (lf 4094009357)) (node (lf 134705007206597) (lf 78074452492296) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131109) (lf 8707800032884510294036) (lf 8121131109) (lf 8121131109))) (node (node (lf 46730922074131) (lf 109961632899100) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622745) (lf 1071955126732570632) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 140746616209416) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 1044942876427747396) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10404369013426501156891) (lf 117657073008684) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1441222253865320504) (lf 10335182874) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 107598678076773038304280612) (lf 8781496932788888633356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 114361826410556) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 136348770959424) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1695883) (lf 1044942877702815812) (lf 1695883) (lf 1695883)) (node (lf 68726792478821) (lf 8560136005003482988558) (lf 68726792478821) (lf 68726792478821)) (node (lf 3408193) (lf 129757271130206) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 417827) (lf 98960341893164) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 9445399573259522048008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 10738679834) (lf 16443547861) (lf 16443547861))) (node (node (lf 6641530511650192507012) (lf 86870747054110) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004372998078618) (lf 1044912087350706188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 78074720927756) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513899808129212) (lf 999920074293493852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537050976269) (lf 9328656430) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111747322053) (lf 2023584) (lf 117111747322053) (lf 117111747322053)) (node (lf 134705543946405) (lf 127552744914956) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277077) (lf 8781587035567761784900) (lf 3277077) (lf 3277077))) (node (node (lf 1017911383462019235) (lf 138551888011388) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695823) (lf 1062963868517138483) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 122055320911886) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1008922877850550356) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 1153035865829670992) (lf 6375989319) (lf 6375989319)) (node (lf 17248936173) (lf 8560280120191559106574) (lf 17248936173) (lf 17248936173))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 1466515) (lf 1117018059967332396) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 8117261021547782684680) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 7231862351899992031258) (lf 1040503) (lf 1040503))) (node (node (lf 7822230220957885309060) (lf 86870747250718) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723839311931) (lf 1153057303689166860) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265145767599913156766) (lf 9445372553860781031436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634616894) (lf 1071978767843180638) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10478164998020038606860) (lf 123158389325870) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670170696942895236) (lf 129753110380595) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 8781641047976964751372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522841) (lf 129755526299716) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 1117015860944044099) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580942) (lf 1062977062656868403) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153052362330144976) (lf 8781343814799604269076) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1171597) (lf 878300893584719896) (lf 1171597) (lf 1171597)) (node (lf 9002857884217955877012) (lf 1112466082901360648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070875) (lf 8117306057544056471560) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 127553684439066) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31337759285257) (lf 13086588968) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570745373) (lf 1062947927880466446) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025113761) (lf 8191048000041778364428) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023611969) (lf 8781532974780047196196) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 121506572181645) (lf 1116999922052169780) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147973) (lf 16577232932) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 6051225688587089690638) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506473) (lf 130855172161606) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (node (lf 7181131821) (lf 1144040762276560998) (lf 7181131821) (lf 7181131821)) (node (lf 8043744303020015894674) (lf 8190984947447971807240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 103364025614356) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 878288799225069596) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 936823494652878856) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 9445624753240890982408) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889607277) (lf 1153011675298791460) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 828750302635262088) (lf 9328508972) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341791) (lf 1062930883168067604) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 7305649320498383061004) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564759124410592) (lf 8781713118765142343716) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 122606352326799) (lf 13422911552) (lf 122606352326799) (lf 122606352326799)) (node (lf 876611) (lf 1044938474622779443) (lf 876611) (lf 876611)) (node (lf 893035) (lf 1071944681774759950) (lf 893035) (lf 893035)) (node (lf 3473719) (lf 8707908152260916215888) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764803079) (lf 3391859) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 8264979100320919928860) (lf 59926403915789) (lf 59926403915789)) (node (lf 990909030104334484) (lf 5682263782215928414216) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566517) (lf 130851816718356) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 1008892087766876188) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124059) (lf 738667312688955404) (lf 4094124059) (lf 4094124059)) (node (lf 53332690034719) (lf 9445723832432693313544) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224719037) (lf 13959954512) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043492070650799079562) (lf 126453166161964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 680003) (lf 1071955127940530202) (lf 680003) (lf 680003)) (node (lf 130307497681093) (lf 8707745985290935238668) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244301) (lf 130854501072956) (lf 3244301) (lf 3244301))) (node (node (lf 10805813401) (lf 139651063988288) (lf 10805813401) (lf 10805813401)) (node (lf 1925259) (lf 936857586157355078) (lf 1925259) (lf 1925259)) (node (lf 13429788191944845590572) (lf 9445615749340171108366) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178821) (lf 140753058660456) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3260753) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1135023663659057236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989263) (lf 15570722920) (lf 6375989263) (lf 6375989263)) (node (lf 1958121) (lf 8707908115977032499214) (lf 1958121) (lf 1958121))) (node (node (lf 147336437276676) (lf 3539327) (lf 147336437276676) (lf 147336437276676)) (node (lf 93091568025198314593337380) (lf 837768491032854580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 882793497022201864) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 103364428267546) (lf 2089207) (lf 2089207))) (node (node (lf 5838675991) (lf 954870333990141982) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 1112479277443743758) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371950412022486253726) (lf 6936642381429482881036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 1071986464424575084) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 136352529055790) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 846775147242684452) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273482279) (lf 9445732841830971326476) (lf 57731273482279) (lf 57731273482279)) (node (lf 3293467) (lf 8707854102468317904964) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3162463) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 1144037459983581280) (lf 15503515811) (lf 15503515811)) (node (lf 22549364817) (lf 1071986465699643500) (lf 22549364817) (lf 22549364817)) (node (lf 1007715) (lf 10738630676) (lf 1007715) (lf 1007715))) (node (node (lf 10805682313) (lf 109964250251288) (lf 10805682313) (lf 10805682313)) (node (lf 93696104730989123072213014) (lf 1112470480947937288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 103363220307976) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 8191345245313766752282) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428896601853558792) (lf 13423370280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100905971869) (lf 806229005626982420) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564942032) (lf 882793497290637324) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926620958785) (lf 114360215797796) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8117414157133615939724) (lf 107214866481210) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595147913) (lf 1062947929356861476) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598311524) (lf 8117261024846317568014) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309867) (lf 8707863110767084290118) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 1342130966160048162) (lf 1144050657881211000) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 64327672045637) (lf 9445363544462503018504) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056371) (lf 8117450179329202356244) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 85771235475484) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 990866690986631176) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 8781587002582412951560) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 1044938478381236284) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 50029859676187) (lf 102263909990444) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 87971265404954) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 8191093036038052151308) (lf 55531981545509) (lf 55531981545509)) (node (lf 3252619) (lf 107764756545596) (lf 3252619) (lf 3252619))) (node (node (lf 122606218076303) (lf 117657073008704) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679555) (lf 1062952874139287612) (lf 1679555) (lf 1679555)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 9445804936808404729936) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 9371954881531346681884) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653250196) (lf 7231790284410349322248) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980582645) (lf 8707863083279293595668) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525670547) (lf 1026927927893983260) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 9395658764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938719) (lf 8707908112678497615880) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104664527069) (lf 1062963872007028816) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 138547794247724) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 103364831404092) (lf 1728707) (lf 1728707)) (node (lf 130307766132901) (lf 8560181039900245147660) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 8781713131959281877052) (lf 3162383) (lf 3162383))) (node (node (lf 1008894837821505688) (lf 123158725222496) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14832738501) (lf 1112511167039520838) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930598604) (lf 8560181040999756775438) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293509) (lf 8781650099156684619868) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 98967120789636) (lf 1026938375871692886) (lf 98967120789636) (lf 98967120789636)) (node (lf 14966972615) (lf 15838666860) (lf 14966972615) (lf 14966972615)) (node (lf 17248919785) (lf 9445804900524521013262) (lf 17248919785) (lf 17248919785))) (node (node (lf 918820095354028164) (lf 85771235647516) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103916265447573) (lf 1035953272043389028) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255135771) (lf 999887087334047752) (lf 8255135771) (lf 8255135771)) (node (lf 113643749955258445950943288) (lf 8560172040397571784730) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 1026927928028200990) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977629) (lf 936847138313863182) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 8117234002149041668108) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 103365099356196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 121506572230797) (lf 878304193998700596) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007083520135) (lf 891802890870874148) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777095) (lf 6936642382528994508814) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 9445777908613570691140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1117018061242564708) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839167571) (lf 5682227753418909384712) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 1062937482922655764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319049) (lf 1026927927625547800) (lf 1319049) (lf 1319049)) (node (lf 1515671) (lf 87970057445384) (lf 1515671) (lf 1515671)) (node (lf 51133398294557) (lf 8781496930589865377800) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 882795697656070180) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 125353654517800) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551150198940) (lf 846775146168942612) (lf 138551150198940) (lf 138551150198940)) (node (lf 6913040483) (lf 990879888347725836) (lf 6913040483) (lf 6913040483)) (node (lf 17249067261) (lf 9445669804630327558180) (lf 17249067261) (lf 17249067261))) (node (node (lf 34636696870927) (lf 1008908580441292858) (lf 34636696870927) (lf 34636696870927)) (node (lf 1044949476249747652) (lf 882808885621522483) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 738678309348737038) (lf 15638257865) (lf 15638257865)) (node (lf 3391797) (lf 122059750096976) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3260781) (lf 11074117765) (lf 11074117765)) (node (lf 4094009381) (lf 837755296490553372) (lf 4094009381) (lf 4094009381)) (node (lf 121510330785989) (lf 6936615357632695353352) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 8560181044298291658772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 878304192388087836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 1112516660436992008) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 127552476479496) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419772) (lf 13154648132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738740763) (lf 13422911532) (lf 50031738740763) (lf 50031738740763)) (node (lf 11806492703664705601592) (lf 882803943590625306) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731139018789) (lf 7231970430594467725324) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 8781532987974186729532) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 125353654517824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1695939) (lf 13154803780) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 7231970431693979353102) (lf 16846282987) (lf 16846282987)) (node (lf 3309885) (lf 130856648556636) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 126457259802664) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8559955857719852957704) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 882793498230161434) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 1135014318951071772) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004373065261234) (lf 1112511163147206668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 720654015100207116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131228) (lf 15839002732) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537051025421) (lf 98965375057966) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463387459588) (lf 1310771) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 134706081079493) (lf 8117504218126684389388) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326223) (lf 9445624786226239815748) (lf 3326223) (lf 3326223))) (node (node (lf 811043) (lf 126457260564582) (lf 811043) (lf 811043)) (node (lf 14832738445) (lf 16577593424) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 8707800029585975410702) (lf 69826438291503) (lf 69826438291503)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 1026943867054456899) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966972559) (lf 15972884590) (lf 14966972559) (lf 14966972559)) (node (lf 1941713) (lf 7231817312605183361044) (lf 1941713) (lf 1941713))) (node (node (lf 1216014782356905990) (lf 878287699444989976) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702859460757) (lf 135798813253640) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846135515) (lf 6936714436824497684488) (lf 16846135515) (lf 16846135515)) (node (lf 141303956283577) (lf 114359544709146) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429708439) (lf 1135014319085289502) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311901) (lf 990890333842407438) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025212113) (lf 7231817308207136849932) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841377) (lf 8781496945983028166692) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 103914654638221) (lf 1008905281906409524) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486430125394151096454) (lf 1112503468176310308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 8117234003248553295886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375401) (lf 9445669823322025230406) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 1144039659006836836) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14698586323) (lf 7231754255613330292744) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 7305649324896429572116) (lf 2007251) (lf 2007251))) (node (node (lf 936836692953890952) (lf 1135014318682636312) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1466519) (lf 846775145363636232) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 8781532959386884407304) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 999889287967916068) (lf 16846250171) (lf 16846250171))) (node (node (lf 720660063086346376) (lf 136352529055784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592303) (lf 1112496870032703508) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 1071944681640542220) (lf 15369789603) (lf 15369789603)) (node (lf 17249050873) (lf 129753378816036) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521357615247) (lf 1116999922454822970) (lf 88521357615247) (lf 88521357615247)) (node (lf 1044949476249731208) (lf 12617932860) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016073) (lf 990879888481943566) (lf 16712016073) (lf 16712016073)) (node (lf 3522869) (lf 140751448047696) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 7315365933) (lf 6862999529118679597084) (lf 7315365933) (lf 7315365933)) (node (lf 121510330671253) (lf 8117206978352254140424) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131093) (lf 120956211920916) (lf 8121131093) (lf 8121131093))) (node (node (lf 46731190509587) (lf 109964250284060) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622837) (lf 1153057303420731400) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 8191345235418162102280) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 1062957274937262148) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10404369013426366930962) (lf 123154631229484) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1441222253865304120) (lf 10335739930) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 107598678058756990325784612) (lf 7305793435686459179020) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227913) (lf 120958896275516) (lf 3227913) (lf 3227913))) (node (node (lf 10805829789) (lf 136352529055808) (lf 10805829789) (lf 10805829789)) (node (lf 1794243) (lf 1112516664463523908) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 7305793436785970806798) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440961) (lf 130856782774366) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188963496369373188) (lf 3539321) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 417811) (lf 102258876825644) (lf 417811) (lf 417811)) (node (lf 1108007568553951382) (lf 6051225685288554807304) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 990879889287249946) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822122132367603810436) (lf 86870747086878) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 1062947927746248716) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 8117206980551277395980) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 1044956070567280732) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237020685) (lf 13086752814) (lf 51129237020685) (lf 51129237020685)) (node (lf 125908377215173) (lf 120957017227315) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229124) (lf 129751768203276) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375385) (lf 9445669822222513602628) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 138551888470140) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1062963873282097232) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 127552879132686) (lf 17114718439) (lf 17114718439)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1026937272601968724) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 1153035862407045200) (lf 7449731143) (lf 7449731143)) (node (lf 16040960209) (lf 8707854072781503954958) (lf 16040960209) (lf 16040960209))) (node (node (lf 1171595) (lf 3359103) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 13422297134) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 8191047997842755108872) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 7305649328194964455450) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 107212987432990) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 806225706689396750) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194654) (lf 5682263784414951669772) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887647) (lf 1062977066146562152) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521223397525) (lf 125353654517806) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 129753110470764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 9445723834631716569100) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162395) (lf 130855037943876) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 2751782919) (lf 1117015865977405536) (lf 2751782919) (lf 2751782919)) (node (lf 184724396580942) (lf 1062977067421630568) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007733) (lf 846764700808478740) (lf 1007733) (lf 1007733))) (node (node (lf 1171593) (lf 83572212367384) (lf 1171593) (lf 1171593)) (node (lf 516153) (lf 806222407751811080) (lf 516153) (lf 516153)) (node (lf 14698569883) (lf 8191093033839028895752) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 129752707727386) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330428896601853558792) (lf 107214463729704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 95509714816837451367415836) (lf 1112518859862933518) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345490593) (lf 9445426597056309575692) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889590881) (lf 108862657576996) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 121508719730837) (lf 1135014320561684532) (lf 121508719730837) (lf 121508719730837)) (node (lf 110514274869385) (lf 990890335318802468) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498665) (lf 7231817309306648477710) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162411) (lf 140750776959046) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 3959808035) (lf 1135043454868357240) (lf 3959808035) (lf 3959808035)) (node (lf 1744981) (lf 8559919828922833928200) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8117414150532183326740) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 85771235426332) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361316282518) (lf 936847137911209992) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 114358336749576) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019261) (lf 882808891795603516) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 13086605356) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1062947928283119636) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 7674584201973245181964) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 9445795905419894161444) (lf 3162371) (lf 3162371))) (node (node (lf 122608365609119) (lf 13423370304) (lf 122608365609119) (lf 122608365609119)) (node (lf 876635) (lf 1044938479656304700) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 1153009475067576334) (lf 7449960547) (lf 7449960547)) (node (lf 3506487) (lf 8781695128555888640080) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 1008916278163537948) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269653364884) (lf 720657313366704136) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 140747421515796) (lf 7852564565) (lf 7852564565))) (node (node (lf 83417800140907063963435012) (lf 1008892084880957468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67624059232283) (lf 846775145632071692) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825498701911) (lf 8707863076682223829000) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653533) (lf 990906277968969808) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618172539944263818) (lf 126456924258348) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 811075) (lf 1112519960179884058) (lf 811075) (lf 811075)) (node (lf 130307497681061) (lf 8781532961585907662860) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 140750105870396) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938201) (lf 116561655455828) (lf 123705863938201) (lf 123705863938201)) (node (lf 8634058124478226382986) (lf 13288128563) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980484331) (lf 108861181181966) (lf 16980484331) (lf 16980484331)) (node (lf 3195205) (lf 130857722298476) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1135023667417153620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7449731087) (lf 16577790056) (lf 7449731087) (lf 7449731087)) (node (lf 17248936145) (lf 9445777878926756741134) (lf 17248936145) (lf 17248936145))) (node (node (lf 147337511018500) (lf 3178881) (lf 147337511018500) (lf 147337511018500)) (node (lf 93091568025198314593337364) (lf 1035937877941076026) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255168603) (lf 891800696276959240) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 8117414153830718210074) (lf 2023655) (lf 2023655))) (node (node (lf 5838725143) (lf 963857191004717086) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860077) (lf 846775145766289422) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 1153052357229019246) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103914386186389) (lf 138547794247726) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736546106338197510) (lf 1112492473059868708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 5682263785514463297550) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490077) (lf 8781641078763290329156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 126455045701766) (lf 1144037463741677664) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206729) (lf 1153051255569743923) (lf 15101206729) (lf 15101206729)) (node (lf 1007699) (lf 990879888884596756) (lf 1007699) (lf 1007699))) (node (node (lf 1155209) (lf 954870333587488792) (lf 1155209) (lf 1155209)) (node (lf 1515699) (lf 693629112828510216) (lf 1515699) (lf 1515699)) (node (lf 53332555817045) (lf 8117414143935113560072) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 8781641055673546145818) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261038683667218440) (lf 116561319460904) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 103916332548252) (lf 87970862751764) (lf 103916332548252) (lf 103916332548252)) (node (lf 1013431976714698912) (lf 891800696545394700) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14167680482238421467232) (lf 8117504231320823922724) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8117414155484147122316) (lf 109963646165050) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107132035269) (lf 1071955128611618852) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760168) (lf 8191048001141289992206) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326251) (lf 8781650087062056714310) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965370924) (lf 1144052853146370172) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 51132995510293) (lf 5460875831733246869512) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 8707745989688981749780) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 810733704162213916) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 999873890375589896) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 9445669789237164769288) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366109) (lf 1062952876890751036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50031738724379) (lf 107214866432044) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 738675004706947098) (lf 17114325179) (lf 17114325179)) (node (lf 64328745951333) (lf 8707601870102859120652) (lf 64328745951333) (lf 64328745951333)) (node (lf 3318163) (lf 8117450201319434911804) (lf 3318163) (lf 3318163))) (node (node (lf 122606218043535) (lf 117660831105088) (lf 122606218043535) (lf 122606218043535)) (node (lf 1794253) (lf 1071960077420576828) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 8117306060842591354894) (lf 15906726115) (lf 15906726115)) (node (lf 3440955) (lf 122060555403356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 125351036813352) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 81372987424776) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8707908119275567382548) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136283283) (lf 1116978478823964700) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 12013633548) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 9445777875628221857800) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527037) (lf 14765260892) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15944730714125) (lf 138551552344108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 107762877497395) (lf 1859779) (lf 1859779)) (node (lf 134705812644037) (lf 8707754992490189996044) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 123158725681248) (lf 1335331) (lf 1335331)) (node (lf 15906480325) (lf 1112516664597741638) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 8707754993589701623822) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 8781713156148537688168) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 125356406513826) (lf 1117010368419266646) (lf 125356406513826) (lf 125356406513826)) (node (lf 16040714439) (lf 16577822828) (lf 16040714439) (lf 16040714439)) (node (lf 1941737) (lf 720660612706942996) (lf 1941737) (lf 1941737))) (node (node (lf 1171471) (lf 9328681004) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1117018065336205412) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961242) (lf 1044923083607834632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 8781532969282489057306) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429659287) (lf 1116979578335592478) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 9529876494) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 8191020978444014092300) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 8117414159328276348964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 121508719730843) (lf 107214463828020) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023044231) (lf 1112497970618089508) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608413863) (lf 7231790287708884205582) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 9445795923012080205892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1117018065000661092) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107619411) (lf 720652915320127496) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1071944682177413140) (lf 2023669) (lf 2023669))) (node (node (lf 14027071625) (lf 1116976279800709144) (lf 14027071625) (lf 14027071625)) (node (lf 2023609) (lf 738665109102297096) (lf 2023609) (lf 2023609)) (node (lf 68725718605853) (lf 107761266884616) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 936838893184614436) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520954912905) (lf 125357412614184) (lf 88520954912905) (lf 88520954912905)) (node (lf 1135011022429913244) (lf 882786895388893204) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6778806307) (lf 999887087602483212) (lf 6778806307) (lf 6778806307)) (node (lf 141304359002337) (lf 120957285662756) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 52228882915343) (lf 1008913531397734458) (lf 52228882915343) (lf 52228882915343)) (node (lf 936859236700815496) (lf 882808889044140092) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712016101) (lf 846764700405825550) (lf 16712016101) (lf 16712016101)) (node (lf 3424565) (lf 127557308317776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 85766202294300) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785941) (lf 7231763262812585050120) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 114359142055956) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 85771235622940) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1062947927477813256) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 129751499767816) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658288700) (lf 990899680899203140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404224882845128286226) (lf 13423370284) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11806492703664705601592) (lf 891797393312735258) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 64328745918533) (lf 103363488743436) (lf 64328745918533) (lf 64328745918533)) (node (lf 3383707) (lf 9445615774628938547260) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 125357412614208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1794255) (lf 13154312260) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 103363622961166) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3350935) (lf 140752253354076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 434227) (lf 136352864600104) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 8707529810309797806088) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 891800697484918810) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136316053) (lf 1144000076588236828) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029082) (lf 1044912086343639052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 6051171644292049518604) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131196) (lf 15973220462) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51129237069837) (lf 102263909990446) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 1466528) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 134706081079461) (lf 120955675049996) (lf 134706081079461) (lf 134706081079461)) (node (lf 3391763) (lf 114362363281476) (lf 3391763) (lf 3391763))) (node (node (lf 11208532131) (lf 136352864755832) (lf 11208532131) (lf 11208532131)) (node (lf 15906480269) (lf 1044949474772582480) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 9445669792535699652622) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 125356406513796) (lf 1026943873429831776) (lf 125356406513796) (lf 125356406513796)) (node (lf 16040714383) (lf 16577839214) (lf 16040714383) (lf 16040714383)) (node (lf 2105577) (lf 84672327663636) (lf 2105577) (lf 2105577))) (node (node (lf 1216014783430647814) (lf 83572212170776) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759972) (lf 98416223772692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 7305649318299359805448) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 8560226083593100328986) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 1144001176099864606) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 1112511163281424398) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345490653) (lf 7674539165976971395084) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 7305793448880598712356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 121506840682637) (lf 1008913530995081268) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466154191170060422) (lf 11006271524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 8191020979543525720078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408169) (lf 120959567364166) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 3154485283) (lf 1144039662764933220) (lf 3154485283) (lf 3154485283)) (node (lf 14295916691) (lf 7305541231908302716936) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 90169885884436) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1143997877564981272) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 882803942382665736) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 9445615746041636225032) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 1044925284241702948) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278484) (lf 138547794247720) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592287) (lf 936830091722645524) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 1153009474933358604) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751841) (lf 130852890460196) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 105014166282395) (lf 1135009370007896122) (lf 105014166282395) (lf 105014166282395)) (node (lf 745551) (lf 12617441340) (lf 745551) (lf 745551)) (node (lf 1117020816129425608) (lf 999887087736700942) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359031) (lf 8560280156475442823248) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315234829) (lf 810733699129049116) (lf 7315234829) (lf 7315234829)) (node (lf 134705007206549) (lf 8190993954647226564616) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131061) (lf 122055723565076) (lf 8121131061) (lf 8121131061))) (node (node (lf 29139004497941) (lf 954848892238331932) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 806222408020246540) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976408625308) (lf 8560280116893024223240) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 1071964474192019524) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87421711769747) (lf 123158389325868) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 16577151002) (lf 1597507) (lf 1597507)) (node (lf 130307766132963) (lf 107761535320076) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326217) (lf 122058407919676) (lf 3326217) (lf 3326217))) (node (node (lf 10805829785) (lf 138547794247744) (lf 10805829785) (lf 10805829785)) (node (lf 1925315) (lf 1071964470836232243) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517284) (lf 107761669537806) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506497) (lf 140752387571806) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188972292462395396) (lf 3187075) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482931) (lf 126457259802668) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 6936669400828223897608) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 1044923084815794202) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309074) (lf 86870747103262) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738222026805) (lf 1071955127001006092) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610245099679) (lf 8190993956846249820172) (lf 122610245099679) (lf 122610245099679)) (node (lf 2089087) (lf 1062970469076795484) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569877) (lf 13422911534) (lf 51131384569877) (lf 51131384569877)) (node (lf 8412670172896167502018) (lf 135804451291228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041039229092) (lf 130851279847436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408153) (lf 120959433146436) (lf 3408153) (lf 3408153))) (node (node (lf 24741763391523) (lf 139651399639166) (lf 24741763391523) (lf 24741763391523)) (node (lf 6376005711) (lf 1062963869255565392) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 129751902421006) (lf 140203773485287) (lf 140203773485287)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p28118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c28783cf079643a41f890d51bbe1c1c28481c51da943a6200840319f6143c1e783cb1a6635fc0e290e38e0e1422372c05101051b6e36d86e50ca9382603883a707392dee6fc83ed1bbd0fe6308840121ba435c1fc90d507da3f5234ecde307da38221fcc08b0802100c1e083bf0a1e108c25683f921521b0c25e83cf0796438c34e85090e0e215e0548ef68d3b01cc1e883cf079a0f4c1e581b3038a073c0e881cd16ee2dec77b8ef51cf61c1c86d825f10ae140c77980910bc211d43b085470aa621fc75c878700ba056c0ac82e3017e030c36080351c5a07e40fb82990caa0b1c230869d0d01438e3088e00a1530f3c1e590e90e0e14240d990e31b7637fc0e08dab02ee215c12f85e290af213c42b887f105e1e1c3b490a8a1c707140e68ef51cf605dc12f90e2a1d33bdc0548e00a1cf437c04750e58da6099c0c090e38bc6401404850e1850a0a0c01a50dfa00a178a86ec3ff1de202a41ff84031bf5436e2ca83a50739435e86b83f307de3dfc86cc5171f11435e1f7860521ab10047c350d3838a1412850c0452141434602d83ed08ba0e02867c2291fe143360208093216740142f0506b905e215a82fc3f10129142e02e83848a0f142c1eb85068237046c23e4a4f8d1a0d3c83547138d1a1c4a523c27f01e20b6c15049e381120bce14082f293bf291c52789df0e36278a527c7230e52293a815c55520551db603e876d10fe1d62511d0cd03b342cc0ec905f144543360f190cb920a246c3948916a193148426d4805900a0f22863c7e71011431602290c3811e430621390bf8ed61f5c40842f3869a0bca351c68b0d4542f64a6814b11f91d76437875c8d4f1a2c3534903919a232c12088d291ff23fc47e8241120542ee4408850a1731c6423690218d16408285bc2df2041410e016802b003200841ed811720850bb613c814b05d9247e13c82ec83a7022404382b50562074a444c33b0682240c3de891e910f222444350b5886614c2859c1d913b542c624881b702b142be351846ca15b030c0ac50ab83c607a446150a9811a000c0ac47e791021f9a853c85306ed429637984daa147402c3b050a1811a0dd484fc76b0fae1fba84ec7f510de1dc284dc82d10fe201a3dbc8770f6d4266071828e8f9722243e5497786760cf44bb5089a11225c284bc1771c39423e044832b20a142264a8872312d141f63ed8352a03319d42f586f493a319d483e446d93a211b240dc6830cba3ffc34c908f103528b611c82ad20321e724e8c9d11459348e0bf8d22845f08bc163493f927e1ca449447bd869e42223aac7550f790a3e13b828ea12b1a34359870ea127221440a509191e61ca446b47bf855a1a643df908f911221c2831d06302554236112898e8f4721843d1508b8112021c27e81d4a113022414086bb05f5243e0868109121d286608681091432076c48d4a2d93c61cb451650878fba21d643b8874a10b0c4c83c422f805600842fe822ea1071d4c43d42a584fe0a924e8c7210e462742840c6b30ded41fe3d1886110f141f62f586f6a0f72544396895ca0f30b5c34182770cbe080c34c828d20ef1ed443941d983b228a439489d083b31c9c39689de83ab075416081d8a0eb05cc68c50738c921bd20edc35103b5386e70d81771c8d1f863aa87e08f0321dc3c041db8112021c08e81da9093218442450718d1619cc16e86a090c722143bf47578eae218c31a506f87c60f4c0d084d6a0db1dfc3dac8850f6941ae35d8712a0d31d5c3df82ac8f4321dc3d048439112210a833c12b20cb0ab480c877ca0c71e0443b87dc8f0705dc71747538ea61e0a0edc50103b53fee1408ffaa0c30a0434686bb0ca9292e525820504062682525c961040e252214fc27f053d0a8e13f82a2948f291c525871f13b53fee35d8ffaa0bf1cac523505d840a08e282dc25f0b8a178a82cc8891035415e3598710a0ab045c0a0477b90ba1dea829c43b08d11bf624f81648c8306fc0dd816905020bd432082c68df71bf431c86faa0a30a0435c82f8a09f1a4408b843b08f9413614082f2a0970cf41ad82ad20321f622c3c68f045a15042cf45818c72192c23341458b0218ec2c3413d828a0ad409e50498336117426b4ff78cf615f2426c143038e0b1a3a7c74f1099214e42987e990de1fa23d8c0571fed09ce13982ad0f6221dc3e1439d86d60e72236ca4b14461c944ed446588ca18f423650478c72192c2315045822e050a821c113022214141f18034a08303dc234503f85be1a9a81ec66f0d3d40ee43f87a6a0730d842a8803f06ed40de2a885e0a06b1d9c414c85d105140ce1b0855900960dda818c03d046e01fa3d6c74f0f5940be2e683e6a05b0ddc3a6c74d0fd140ae025836106ee083c3f68799905e1e62814c6ed0ca91ea644087a8a04f027c803d0070f51409625283e6a007010c801808ea047019403f50218cda1a8a80fc4730c6a207480ec88510c91d363a68765011d1fc643f87f0a0370ab43d9901991121efa80bc7a710fe1d8280ac06b013d3ff61a886b31ff9404e04f901187820932807c761201b21fc3b6500b90fe1e1a804c789200f22043b7500590ae20bc3b45003841a1d943cbc86f0f2d40063ef8837907220da7ffc43508e53ff634684fd0e6e1c4a7fdc34f05f53fe61a786bb05ed3fde1f883829feb0cfc1ad4ff3822e11f27f8c5350b21) (q (ReplayFast.packedGroup 6 0x4546805848d22a205628a9d00b091a05748a8c0110f85440e2469102a29f163c1c7514d871e452e2fc885f0fed45260668164a28f00e4046512d87da016c22e8386a2470e94868413980c60272099c13302720b1a888c417073543de031809ea1c7106403980a2a1bb033407e50db811e000404f50cf8d760d3c17a50af836e42c4004809ca08300bc07d502d8b2a0e727ffc0730ffd3fc604f800b0499224e1f6913e910b00e4896464181121902441c719215d2136089884c91030114816487f87fa448a43bc3fd085121be1b0911090db1c64351406f86c201ba435c41b21c51c3620d870c90d31a1c867478382de1e0a433c67f208121963438ff08b231a1c2c8437586c20dd21bcc36106f10dce1b0837286ef0d841bb44738d1211ca430c6891ffd1a5e34186968d371a0c34d46958d061a5234cc6830d311c1634287048e071a14381438b86c60e2a1c7c363071d0a3613b828c852309dc148438d86c60e3241cc28121ed1ffe20b90da8fc7106c86e47938fc61e4a3c2c7e30f091f5e43b87fe8eef21dc3bb47518fae1d423d7c7d70f5d1e6e3eb879a8eeb1f5c3ba47c791021f1a00ac88100291e564408794904320e441048179072205a3c7c8390f1d20fe430883e90b7221443240c9910a032241ec885110520be442883c8f9b22143e6482d905e224a3eac82f0fa91d2e437874a8feb21bc3fa47c390fe1f0a3a3c87f0e8d209643f885a900721fc416463590da18d2400c86b0c691ffe43386348ffb21a431a4497904a125a1e4c80107911fee3ff83c88f8f1ff41e447c590060f223e1c7fb07910ab63e382ac8f831f1415647778f860ab23a4c7c1055903263bb80c8802b1d2400a47518ea200523a5c74b00291d1e3a38014a2530d842a8803f225140562049014a27f01441c150b78d1642da82fc08520bd046e221811aa0af1a3482b450b86d2142a37ec0890df940fe345903ea07b1a2c81e41678112059a0b1c08902c505a6044816882d702240b543a186d60e821ccc36b0731028e04380a28e1f1a3438742fb85020bea17cc28105f11c5e34687168e231a34388416581120592222c36d0889025604280948d4b1a2c35246a18d161a8234fc68b0d3d0e061b483808e2b1a3438a40d5850a0352150c27f0541168634785a08b3b1a3c2ce459f8d1e167a1cfc36b073d0e6e1b5839a8a8b0dbc2a2437f86d20dfa1c3c369070d0e161b4838487070da41c141fb850607ea7f9c6911fe511ee348847a89071a44241447d8d2211f2240c69109011e1e1b4913e8c8f191c3c350d186d24342444c33f11111ec61b487b0a28b111c26b5143858e04e414b80faa2831f9c3ad513f80ba0fb422d857b070d44f620b83e6a237127488d513b8a8e086289cc3cb07ae135a42fc82f10bd15be2b0856f0ca944de1f6913586d20eec1c150cd8b8a097c86651338e0217ea869c41d09321484869513180b20862897c06b06c61d6c3b787f300fa01fc04e809f071a04341a48225225901be02282650ab240b2036c06d00de0b1a896c69d00fa28b616a8a2ca257106c24c85210a0944a61bb912790a61782892c0452241448e01c91208ebf1f5c3af51218852447e404876301194076032869c843f0ab431a901d0f81085e10f801d042d44760e482c6a237126c32a47c9855a1f8c3e4478991021e22739cd2b1d9605dc73950d58eb61d8e44087629eaf0da402e83829e9f3d3c3648f569ff3022486a4ead85023fe26c1c9d313ca1c844ee4d259d5a360c0bc8d249d5b05d40c08eaca2031b4c2f147a7a2021e9a17bc281069a0bda88cd119030205e468c51199a6a05d473e484790ee211a88bc15d001e094288ac43b0ca921964328634a227009410c5111808a1544816510f904e2022886c42d10a321444408808a217111c26e510787da441a853d0370aa2429a883c369220e1352884c45b08aa43f2883c45b08aa43fa882c0e90ef321bc3bc510381860572880c87f0fc9207e43b881e85eb0a0417a50c98932432287fc3e721fb17542e9865490c70a5c163481590c6205287dc19b09ad43e609080fca1c7149c871470d8e1a1422824c3ed209143de35c82f4a1eb0dbc32a50f38a261312878c45d01f943be1df90ac90bb0da41d890d08fa721743e9476b8fae1daa876c1750121209e440882688ff1a4423f50eb8932142286ec4990e0e4372874c49921bb147c28450d78112033437e4e75807239d286ac0cd094a0592854c039011d39d61e090e69b5b1a44346850c96f71a4434685028f0f0aec328859e82b71e1c1f6815b080637e43c383ed02b61e2e0548eee8f0f056c2018ed501522dea0adc15b0806145c70180a91df11a7601c807e82b743740ad83fd0802100c7d283cf0796143c38385091bce071477143f990ba1e2a0adc78721ba43541fc90d70802100c1e083bf0a1e056c34e90a91fce1b4c7b2469d87da1a740548f0082b70fb4201850f079e0f2c38385091cea43a46d6817502b536b66d68dbd039a39f26d6c1c5038236b273acec9038a375a0adc3bf07960f3c28787070a1206cc1f6840321d2056c73a50e988060f048728ef5038a37fa73aceff038a381a3c3c4031bbe4374200850f079e0f2c3c385090e0e3e1a3c3d0d521ae43741fc83bf036607140e68edd1cea3b1c0ba815b84ce02443b0887f0f0e0b940ad50d5a1ba) (ReplayFast.packedGroup 6 0x1ad635a86b707cd4ae62d28864a56f005c012821c875b0eb4038902ca56b0da41f683e6a567010c2a9925e91030d8444047378d661cdc37a52b18cbe1a6284dc6b1123d420e33184bf0dad1c0e35587028d373c1c78586c91df918a632e812b21061a5a119c6830d2e1a6c0978629046641a254cc71f06820d5a54bc6390c7a13e423e82c10e252a562fe871494ef0fa489f4a47865a291a53ac10905ef038c095416182c20bda539ca9514ee29d42d28a72952b2a5c2d585a915292a5e54c85a7152d13ce1ff8425213613ca843c72905a6421c34b52af901610a2956c40308524aae939809ea5531acc38950f3890e43ca953c49908360f9a89bc05d226d4a960218265011d4a8e2008428a4df0d8c93752a180ca1fde94f914e8b5f16bc3a787f6a53f498443b529d8a2e1092423c847103e16443188472a53707c494cc1f503e61e7a943d28704314a5e3ae90f8a03f0194243901ea52b1e8c3dc522ba45645223cfc2390f3e156a949c63308e520be0c5849f09ad1e7e417879ea10f421c1aa405380a6069404a515f88c2457a948c0570ae60e1c10b80f901294a3e0d982f502d54a369358426a50b4a14945c0b11d91460620d9180a2f745ec3ac5285a50a32b291bc7a90ec6171412f87c7011e1214002923702d1053e3d487630b8a097c3e38091011e053c0028250a50b3d649428d56a513061c0e09148a50b3d6c94283baa50f07bc00a5285807221dc4048763011e097c941c6171ec54a063b1927f901221da93ec74b0ec949ee746816f1c8949e62e885cf08b649de22a8654a01f403c8cb52758152375a939c775102149c63e188068f3709642e285530bc208343cd8858a4df453c2e1923aa4db00f48f7d1ef10ee49ae3af8810819303243a452698b8a01941fe88771012201c40590bb0fe21d742f09253a4a60e3a933c2571c71400e11b82572005499637384d4a4c715e410b51378af244da106c1f1041949863fa880aa37346e487e525f8bc24014047525d8072496e43b9259a17e023a92bc48d0f8d4956020808ea4a7169c811525186d614f429c8035073e0e7420a811aa49f105482750ff86d643fa926c4150739492e3f290f89ff307347fc5155a2aa1f12924c3bb0f61491e36185eca48b101c8e252438fce0dda920c4a30942489a91fc5c50f8548f60358409013948ee3fa87faa1f300fc1ba90f900f9407e2458489007e0e3403e810d203d43e622390f8a03f0dd41bb838d071e113429a901ea47317143e351dd8766477287fc41721fd09362e2824ca46f0b8c128483982d220e40b25235859a1a52919c26d202948c63a887ef06ed48be2238374a45b1aec1a78710900320dc400522b869a05a2813c26d204e45928cec049233948a625484a7244f15942ba8654a44b15cc10d422d845a15040fd5223874e4342910c7e906e9487e08e8480a43b102c3e1521b85b60a8290cc45723a1485e0e781d1058d48561f381690d7a0bd2909c75b0ec6451a908c0cf241f11d4222520d8eca451a108c2110069482e2e5824ca29f101c8a7511d83964472904c493092a114c40bc8171001481e8e883e6a04b43f481252058b8a097c12890170121480e3838532a4031f2441151ffa00e028289ec36b227947f60278082a3f701dc16350efa1de02728fcc09d201e02328fbc5c30bc147d61f986ed08be1372812c089204920e61a68838a3e746e432a51f18af244b28f7c237204547b612f886ea3d70e9c02d845d01fa040c08982db028547a6031807ca3a7474c04650cda19a151c1c3502d882e40b28f3c5130981479617482eb043d0fde1fb91e380aa025289ec5cd22794786046877b0ecd477e33991baa3bb0fbc2b5913ea3b710340db80a0a3b303ec33f80fca3af14ac26d51d588de16241d051d3a13e0dda8e8c5d10b9e19528e7c0fb01fa19fc14f51cd818605bc85851cb84ae45962e581f122c940a61f983e709b6174481451c9a23619542e883e6a38f172c3e151c58b961f1a8e1c36907de0f9a8e0c64f08f946162039184a37f0fbc89851a1881a46828dec1f90b2615128ddc2dd0d4546e60678444a36f00bc10c51318af23d5a082d131054103fe082801b01fd46d685490d50d3946ce01c82372316450434e41bd837a028a2f4c3ef0aca15d41be911b09ba17a41f351b1894e19528d7c5350452164433391ad908a20bc2ad51ab80b2086401780fca15b05bc85651a9a1aa42a28d3c17d089e42828d2c7e70eba46268c490a8a3471d943ae807ca34306dc04e4ff18ed21d843d6900d1fe1467e1f783a70af244fa8cec44f06e9466e02e8579070d466629c859e8ffb156c41f87fca023404487b5197881e09b487b5195887611f28c9c6170b054646246815ca31f1dac04651858aaa46128c6c7f10fc9462e2aa8376a313011480e9187840a0dda8c2c3770b1e1f943f8838e8df319dc37c51838fe21d6206ac43f01a946063838502a2ff030c0b98158a2fb06cc3f2917ba01a02728bcc6c30bc945de0f8824ca2eb16541cc51738fca12343e15025883640928b8c67b0afd45be0388034a2db413c1cd516b849a45a63d78804a2cf061c8a4516584da09328b1c487100945860fb8034a2bf116432a515d82fa0104049515b80b60e1a8acc3c7098943760c390dca2af15a42bd865490d71294435514380b2450a8aac85f0bf1))) (q (q (ReplayFast.packedGroup 6 0x37340db8f38948f3d7414c88ff84ae3cda09ec16f02ee3972004c13d0176002209ec13d001114166dd81b71de104f605c813c828302140448d21010e33ec6bc92a9036e0d4447f400985b6022404280091a26348473381410542355c31c82e502e20be40f288d28283399c04280890012348468983e307a6291c0b681731aee05040f584da828302140048d130112348452381731aee399c16d86eb1b020f8c1ed81df03d602d485c90550282141416092a8948f399c004828702424e2452381e5010a022469083e307b60cd40ef81eb0f7a230c28481b71af1291e33c8a47211e240a733c0851a6600261438121271202240048e1f1d3a01042018e672241410e0f5906e9ccf0b6c044816d02fa05ec73d8ea11d1a07ac04483e307a6136c33c86f30dd63a9c75586a304be004683d896880130a1c090938905b6478472b8403001205dc7168e5d1cce1d848069043013a018c0085043836e397c2909043016a0502852c0a1013e002c0a5824a9ccf05dc72e81751c8a38b40b690a5011e095c12f8e3f1cc60a6c30b86f30d4a0cd43de861b13be399a852c039002302d46374009850e04848f0802b0032002495f808d0122392c021825f1c7e398c2bc821880130a1c090938923c2395c2018761201a38b485280090022027404f81530f86090c9c650a5850e04848f08761214a398c12f938ca14b0a1c090938923c2395c20190a5271b079446550a5a15e397c805900d04b639148528e5d091a057412282410f864e2e006809ea14b0f8c1e98521034242929c4c089010a021c6cd8cfb1b56478602080c302de478407349e793ce12e44fd538782e63482506d387097612f4506538791be12e447953858e664082384c709038e1422418c83109e94e0e9688806a703013c1498214a6ff06a48f1537d832a02529b1c6f10ca90316062810902b14bce80692f2a6171034985502380ca408c43b43c780e6203c9b1885f078e17da9bdc2e50b96454a9bcc3df006949c69388424a6ef018c01c84291012201c4058763201a1d748a3809d00fa05b47a9c1b3024207b26b2cd6504b63d4a9bac0cd22ce129c37e91d908c603f2889c01722254dce012858707394dc62039342a297101c8a59342875710441d5807107394dbe29c859c906320c43ba809ca307100c0318429204749ac03f478d885249ac34e43c380ca408c8c1914e83770f0c00883c503760b943c687ad04a106ee172817902b9034606881bb02c94db614c8214a6d7063c7fc536983320ce29b3c17702b115de2bb85670ca916b634990710b5a151c10b5365a1824b1a9b1c419100e200c27b81b301454d860f180a2a6bf14441ff842a82b710a40ad842ca6bb09b497b535b80a20e129acc6d30b86437a9abc401233a431c94e535584f20d143e45353883e01cc2cc839ca4a700fc404880710161f9c3f8875d24a60dda9a8c40108554b4620492d09eaf0fa47ab47fd8b8617243fe488b91161c121fcca6525d90f262e2825d05ca0f243e283f90f5a057400792c8a69f21442f0534d807e0dd29a5c04506e94b463f8900d00d64b4404e846f25b94d2603192cf040a1a729a3c06323654d161f983e10bce13729a1c065071d4d0636185dea28b05b48a2533f823a11f28c7c3e907460e02415c4c5231e20aa222c0d308894cf633b8466a67715e41de52658932147c93242f7874a3d5a155c2cb05ed04c60878860825304c41558128a6730b3434b51fb80724a3203ac07523f54cde1f88380a66b42bc3b0533381763bd2998c0b51de9140e24c84150a054cbe03184030ec21d94806875d013e027403f92fb02120d2411282d520cd4cb60548dfea65702ec7dc532982ea42ba946c06308064a3403e532787fa4b12992c40707194c8e11c907fa0fe1a62990c43508a54c7e17a8168901b2034213511f82de447a98ed0c101194c6e0398419073545d620b9174a6330b041588142a62f0fb41c3531580b20404989c02f04354c4620492d0a61f01943a3530d8806109a985c1b702714c260bd808ca60f0fb41bf53059ec615647a653038de61bc42be53018cba1a5a97fc4cd0cee1bd2926c4fd06a21c528bdc3f503520252546c47f249a11f252bc68305b204243bb4a55a2ae01741c3431f86320c7c1868a8c94a7295453d8a5305fe295a53dca5506060c2453d4a7d80c645ec03f4a7984be392252aca5514f20c5453e52e983420cd208ac0f725d1044608a811100694bf60cd845d00b6040a97dc03f00f94be6201809ea5ef100c3b6c0630eda027a97ac1a10dd61362979c807085142be805900d081a42ba978c76325df202421452ed8aa20dda8e9c04523a54bae2cc83a0a5d319fc1514a6b880610a2532d0c7085129865308a65061629aa91ac65f24691d36022874d06e94b9e031807ea5cb01d41ce52e380c64ab2970c05901f542c680490b0a5bf170c20087c2a5bb06cc28252db82fa4b1c81a84c2a5b3123426252d7890e0ffc3e352d5a17e4afa26fc06b071d136626c83cf09bd437e86f8092a5a7062c37e52d180d60e328bfc48d22fd4b3e01c806321ee027434e807d069204241128884a59b0a5407d52cb8ed21dcc047800101394b262e28250a58f01040be808ca58b01941c652c3a18e0dd2960c177257f011404652bd842a08642db9070a57712940b346b78cba1a5c43e87e11fe9) (ReplayFast.packedGroup 6 0x1a40ab829305362544168812f0efa1d4c83487df0d060d5c436896882af03141688ba320d21df4097415183ea225c073874b0186054447e809d03ba100c2078e2d05323cfc3098f2c818309e417e80e701122d7448f8e890f9e0a6470f80670e9603043bb82692025019e03380690eed031e46580091142039c1438089010a124c0d580f912b2055c73d80930ec20314063415785aa248a062d00b201a0312063c0930ed21eb40ab8089119602140d684ad0356035c44b80c70255055e13582e90495031e3bf909301261d84805900d0eca031c33187d31d91031e22986310c5618bc31980c702ae01a43a544939196225c00488a10126039c0f481dd12a2257447e888905a20424249872b0c0a1b4409787530fbe0d6a368c2d10eca018c3a580c320c60d6a302c761201a1da43d680891d1a15347558305232e4b2475486051d4d124e00488a102120b4444b876501ce0a1c044896d211e253413c849316ba153435282690eee412c3c880bb0372145474e46a58ec240343b487ad2021153605a8c82892709e408487d302a22efc3a58063025e01a4832444b85ca39ea113c2dd0541042e16e86a4818b042c062420b850e024c3b48799041e089c465851f12da25440fa833b05fa124c4b4828701261da43cc820b041e089c465851f12da002445082d5089625440fa833b112e0bf42a381fd0ec2402c80687ad0eca039c1e9801905ba1a8c151871901ae03e41c3854d0d8f1f6c1aa454d8d5e09e433087cd107a247c36a8559049a152c5eb826902ad124e3309086889725440fa833b0cc20bf4339908712d1089e04987690f320a1c1078547041607f4073800907ca0f4c04480191142232c16a82eb12d216ac113844b092618e433f867905f20e1c2f6894d05ca4c12249c54703fa0f4c0448019053e0a9415880f9209a0e1c4a682e5260a3d843018f648897039c04987690f5a472a113c7690f5a459411342eb85ba19cc14f422781123aa42a383d3003225a432d85ab0d323a94438860310863a9c434855912ca3a4c2da838282af055c031806720ca04b20abc74b018a031c10f40e7850e0f941e98089010e36ac85c81571b9a07c402180e71bae05d417287d301261b0c3b487990f5a083c96485470bda37fa073c087217202246d58009003200a4073816d02de05dc6cd8df901fa1174223874d1bbd039e04381571b9a010c0f890b9050e024c28f87690eca1e64105820f01ce366c11380f91195089e2a383e507a6006404383871bbe17b42ac8dfe81cf151c3bc808703e22c6c0448dab162e0a1c1e98019018603a407384470cce0b54249838705d20bac6ef8361089615343a5885b0216089c3a44157a172021c0448dab07ca0f4c0ab8dd70532366c0b7851f0d8e37fc82185ec8d8f021c0448dab02ae375c14c8d9b02de0a1c061902b2172024c3b2877901d2111c1e980190d8e37e422790bc8d8f147c04383e307a613740d08dba8a3f0cb44654493919607d6194894c82af42e40438b1b011236ac58b828707b605d417288d31bfe43b49028761000a003c0fa900b0fa605740ab86c70da61b443658491092606cc6fc8e031bf61f5c28f90e9106a1ef428c89b491a7021c0448dab05ca05d485c828707a6006482190cd0d86423c3e988d3008a01046ef8d9b01f20e1a866c087011236ac0ba904307ca0f4c2f65043810e410a3e9c17505ca024c19387d30ecd42f68668ddea173021c0448dab04b6097c12b8dd71bfe373414c8d9b02de00ac00c80870432410e2a3857923a6377a815c0410086366c14c8dcc9453095c81540c582120314506c3bf0139280e807914691bf39ec0bb8eee8d6f095c8f0451d82ea39ea078ce7b02de38b2004c00901e203dc1f183d3011202148218d211a661adc28e81df03d6135c6bb88c3211e42f2461ca0d145212fc501451da0861adc00480851a660224690851d1ae603c407b82db07c60f4c0ef81eb09ae35dc0bc8d57053a0a646a482591afa186c6c086a30a2e11b448887bd029626d235bc0851a660224690808719f614746b9800901e203dc16d83e307a60f6c46f81df03d6230c46b84d711ca06dc6bb85171af22834284938511de0b4c35b5043801203c41f183db010e42e482191a304ae096c8f081df03d6230c73385090f7a4e2646982411199468e85c9043001203c446550b98012048404480871b5639ec09b8c830072018c85c906f84ae096c74482991d19410e004817502ee410c837825723c2468c7ae82991e6d478676482991d71468e1f1800901e203dc1e981eb09ad41be0bb8175001203c407b83e307a6468c26b906f053207ac76451a382423bbc09b8cd10072448603190b9a346023a837c00901e203dc16d83e307a6135c26e8679211e0a7c37586a3129a052c47e8ffd03c2422477c5043801203dc0438dbb1bae410c6fc452384ae430a28ec2db0a3a044c29181df0a39148e05c81428a3b02ec83791e1001202140438d330a4605d40bb8ec91dde0a6428e8eb90a0a095c47e452381760214699906f23c2002407880871186141428e85231dde3be489088f30d9a42e2890c0851a6600240789120a3c3002407880f707c60f4c04284d71a663bbc0bb88e5141a448684788d305ca42e676482991d72095c465506f817641560448e7a9ccf095c12d8e670532375c0db8f5e9ccf)) (q (ReplayFast.packedGroup 6 0x1bac094809b24f605d40bd8e1e81370f8c0b683d309ae111c044845d013605d43a68e9281371d347a6409980220264007816d001209fc01580190052477c09e816f02ea052404d81b501fa115c1248bc104ae097c78a8f6304321b742bb42498de60a640fac25704be3cf20dace4504be1bcc731414987c60f4c26d81e31236241448b888901cf1964843409b801e04f40ba816f002205b43618149036a416c0078011027a05d48ef84ad0132039c004906b2596103447e896903c641ec04d4149801e04f40ba91df002202640a441b5a3be002400c80291ec63fa473186e101fa25a497f907a82931bcc0fa8f66827b477c0088099001e05b407383e307a6022401083db036a3aac0f184db08da1b0c0ed83510d661c442fe83a11d3201ac204809d0ede42ec82d86091d4d004600780890292477c09e81b51d423aac0f1817d1c3e41bc008413d8292477c04c800f02ea05dc09e8f5d1fae0a6447f81f591fa25a40f1907a8293026400780e7029207d40ba8177027a3d747e78299081a23fc79b8043011e05dc3b0900d013a018c05a8cd083eb052404c800f01ce02247508ea302fa06042068e1f1d1a41bc14c8e890086023c3b0900d013a018c2a64149801e05b40738009050e09fc1f283e3011200ac00c802107b600a4293870902922d7c750817d0302387c74691d901fa41bc14a829903da3a240e1804303e20b1c04787690f321eb410791650a8e3aa48c08707087611fc23187ff0b36042c2a286db0e8905261ed852707c61c242708719001e05b4004817502ee04f47ae829911fe026c044895d12a20cd428c87bd05f620cc4b886a9110e0d04382409ba11e25744508951129a1464168833b20020d5a04cc49301ce07d40db800f02ee05d40b781b302da002404380990136114c523813c8137399c72f40998926039c0fa81b7001e05bc0d9816d0012026409e84531cbd0266073800f03ea026c24981b7029a05240a5817702ea06cc0b682491eba0a6479b804303e2023c3b487610f5a092c12883c5013109260148019001203f422e84531f01026e0a6814902960d84022808f0ed21d843d6900d013242941e0824e8133026404d874704921f0a249c00f03ea05240a5817502da039c0048089003200a407888df01fa11748f08ed50086095c0f88361011e1da43b087ad0e8e026412541f5836602240fa8e7b036b022405d8e9d016a320c01c81b523be3aac5ae8b5b001e05b40738009003200a40f6852d09263a340bd825b1c3e42a407e845d265e3a4a249c00f0012124c4ef87bd25d1124e044816d003200a437984cd1d4e03f412f8e1f114203844ac41b58112003c0b680e7001202d405d8c831d3a07b4201850f0a4206d2229c52103d907d6073800f20aa02240d9816d001202d405d81ed19063a74287852b080606d6750817d1c3e41bc86090a8826312349b390a30121003e09881b51df2003c0da81f51195112e00c802921e1003e09881b507ca0f4c007825b03ea3d9c196825704be3d047f485ed0a8e15e48e98f8883eb186c229400f826206d40448085001e0bf40d68ef903ea112c4a641f587b61ef44f190e903e9003e0da800f06523b22225c089089504a612d8f670dce097c7b1400f826206d40048089114225444a682d1067639ec1ab800f0fba00e402087810251114e12f8ef485d31ac438241f58112021c47e85051cf504c638c91df0262076484782e903ea25a44c5824113750ba64a889ab048225ea0fac72d12ba260c12089b4826306d4004871923be10cc29980c7211e134448140c78e3210cc29985310112277c3de908b09f2432c17484cf026224ec4ed898b116e26ec4448225121e031a098c719086614c427c908b0f7a13840448683127e04c44448729117626fc8468a19018f09e40638e7a826307d445389ab12f627344e4890f04f20d14112920102610ba684888ee848f02ec1de41b5836a039c0048923118e227c0ee892911f62224168810904b60d4c3ee8781025e08ce01c8063242601fa105c67f20a5003e00488a1001e25420dac1b50416077446d420b836a236c0f48233059e00640108009036a020c07388ab12fe27b444c89551212089404c820b0212091c174904b0d0a1a0c61089ff0e7227da174c72d13ee0b74339886c848f00e413d827d0e964832105c25f04ae096c66b8ca3195a185c30d829b065a1a7c1054233836a2712105c1d919b506d605d80e7036a07ca0fac2d5059e229a0f9c0090056006445088cb05aa07a40ee895d12a2222447e815102120d6c3ee87d910ea1e04119812b12d2035c16e867302160a8c2dd8218836b097c12b80b503e63ee40da8cd683e703046518f2d036b451c0acc763018b202453540c18056006410c8617267501a62a391d2801f039c03480930ec24034805800b001e03040da80c482af19cc08540c580d2024c3b080e7215e402c00781f305a2031413d8157129a05743de908f092a25c44b686850e3e1ddc445415791960b4407380930ec203148068069215e09ec06381e912ba05440ab82e506ad055e00587df106e146c12392f882a31c64395872d12da25a433c91ba818f0b445bc87770fba0b941a940c1941a0562034c0930eca1d8480687690f5a039c004820b1142225c46580c705fa147c0fa896d12a209e419d86af05a20304062815100c6) (ReplayFast.packedGroup 6 0x24d44ea8987059e292c189833d035628e40e1c66502160a320d5c00f0cda1a7c2de89f0829309044dc410b8f6a41f2007c00f1372042c4ea89610112414451c831b0292003c4dc808902160be431c904d056200ac00c8219053d042e0d5800f13720ca447582fd0e321ef451e908f14721aac4ea8341126a0b3c1aa87db107a420c503867f0fb2221c07884e10e06261c2fa861f0c4628c40858a350e8a196436b84ad13e214bc0f180b512260eec2788393142506ae00789b905fa05264ea87bd147a0d0438c89a105920d543ee87b7126a292c0e1828d146a199439e8a38801f2754004802b003208744b0830105c6186c0448085029206ac489800f03ca23ac197814b1a36095c741400f8c360b8c4b08301001205240d5891306762684164871906ae1f743c088750056006410e88b3021207d409589a10e3207cc145800f267228d20f9c02b003208740428d48835726844b08085003200a40ef81dd116623ac19780fb01be29e468641498012186c4b081ab0291076e112823883b3199414741c385ae268452581b58cbe0a320a4c0850056006410e8d29005600644b0821d029106ae12b808502a3096469d414984be3b020a0c02b0032086209ec66d0d3d04a6357891e81e31c7c073c6ab0e09031e8ef821a813300ac00c821c802300241f183d30112021400c80291afe3aa4008816d02de05d40bb8ef71cca3d947ea80fb25fa3e1c02281eb09b61b0c3798fe704be023c033c76920d6416a008c01119b202d477b401180ce00244a480891d52021c70080851afe00e40498761215e3f743b2875d00c6004428783e3005600641ed895525a201fc7d282151e7e081c11b91d31fc60e947c34067810a35fc004802b0032095c12f8f3f1fce08742bc854723a63e1a008cef70022021c70080891d5206dc7ee80851afe002400c8029013207a40f5852101f6233c44d8fd51cca12340334099810e38040448ea9036e3f740d980851afe00241f183db11ca14244ce81e50f7a22c44da82e502aa3d940cc81a11cca3f54033c0e325b5004685588e503ba2442007c73d010a021c67d87190012184439c861b1afe35f4136800f12f625d44c78993128a0b24332801104b20a32008c3410f6a1b1a007c97b12ea0c5c4c74009801205b4008800f010a34cc49181f312a9002600480111195002604c8067211e00440428089001e3484004809b85ca2532004d08f00220214044800f1a4200246ab88a112ba25444a682d102a2052c19d8d8106ae23f437587dd0fb235dc3c0888702e612ec0958959020e04344ad81db087625c423e84e105d10266033908f00220214044800f1a4225340a588fd1ffa02643a08d8081331c648ef908880cf0214044800f1a42021c67d83d300ce1c648ef809902f234cc6bb90c91af206dc5114099810a003c6ab80670e32477c4ef87bd0669019e04c850f010a02240078d21010e33ec5768af10012360439d87430136031c29585271aee35e40b9848d036e019c45d88a7117e22dc1a080e680cf078c206890511120b441ab87dd0f02019c095810d1061031e042800f1a65026e0bc8d330a5635da04cc0850112003c69083e307a6136c6bb817302f2230c6898d571a6619fc14a8299001e02146a48011010e33ec0048099013636040f681b30c2235fc20791ff22c9026e43681d881330214043800f19f609b46bf86111b02477c0ec4011810a02240078d2107c60f4c0088d13013602640b6817301e2136c6bb4099813602140078099010e33ec06388f3119a0cd446b826d0f7a35fc47b86110e3e3602063c085001e026417e808719f62bb457880090652031c6c086230c2235cc6bf826d12f6228c168897706aa4ab403387dc818f026c004871923be07640f480c681370264847832d271202641968011211e003c042809b1afa09646a482930536344c0448d2115e6002413f81731a6635dc3758d8101e2220c0f683510282415c0e1822e81e3021400780111a26022469081731aee34cc04d8d7d0b8a021c67d850f0a5214846b98d79036e1244201842b1012201c3e3900d001a027204dc61b0c12187404d8085001e35fc2e5808719f609b42078d7323be36040ec89df0a1e1bfc2fd80c190be203c215409b810a003c04c861b0c1235fc2e5808719f609b420786171af6477c0088d13011234842f5832d0de635dc0b9848d112a23bc47585a522a902660088085001e355c12e8d7d010a003c0448d211aae344c0b8808719f618246bf826d119a0214043800f19f618246bf826d0c36477c6c08089035607a44bd898b0e5a260a008c085001e02646be861d010a003c04c8d7d002234ca04cc25d04b20262008c085001e00440438cfb0136352412a8d57033218246bf826d1199026e042800f0112348400482990c2e355c17280b5013635dc06088db135e07a407c908f13ce27b204dc19b08960ef446d40999a920a646ab4011810a02240078d2100120064014816d01fa34cc0088d5702f2097417283251aee35f422e8617016a02ec1de89af211e27ea008c00f010a34cc14c8d4904b235f40078085053235240438cfb016a02ec6208d73007a185c6bd82372305003e044800f002203c428e86b70052003c0b680190012022400880f101fa111c46f845d0e9a3b52008c00f02da0f8c1e980890022026438c852b09b6)))) (q (q (ReplayFast.packedGroup 6 0x95c2aa820f1065232e1f986f303424322412c825100d1e5e2059132841f1eac3cb820e8eff2df43bf8b2e8ef701143bd88769187143c2164405880a201a45dc0a7117522fe863935e91770de458b48b78532085a459d2a316e51f4e12d87d2916305e49bd48ab84ce4d62321c64324a1229e8f590d0835719840d548a38806436a098c17702610c7e18f8a7a8c530b6431448a1859629d244fc2652565226e200929c9133012c8c2428b859a0a2a0ddc0130375225e0249308912b0fc4948488f8096462a445c03d231522261b091a6836b0b340da40f1868203c226fc40909bd21b620b92ea90d714ac97a4869859a4ac21a3c3472135218e0e0886a906b05cc88147d78b4e21a23e2d12706ed014e1fa80528f030fd49bf47598e7e42da3a5c057266d045616d811482371a4408d43798eb201d402283610c1230642078379159a09b4031874a8eb31d641bcc3790b9a30641f085c10fae1bcc1f9804504f209ec13682530f561eb43f48769257e05b491784dc8d6305b488543798fae1bcc1f9804506c209e413d85ed0a8e18743048c19081e09b42e582530f561eb43f487690ee61f141bc92bf0142053422386b10f0120ce13c827b0b960942418c50f09b51fee32a829b04391f6e3bd8428820b041410b46ab8b961aaa3ebcbbb0fae182460c47d7808a09e413d825b0b96023c80b82508f030e3c5ac477ba18e0dda3a5c27d04f61d2c3b8809e8eb301d405a8b7c8d5709e413d825b04a1104e24f818b09b50ea637986b0871f0ddc05bd0c7254501d603a838f0fd61dec2098b4080eb0e3c3f2900b016e2d6c1d4838f0fde1dac95f816d0fca403403a8c1906e22dd4026840f026e4dd40d9826d01410ea61c787ef0ed64afc0c08361008a09f413d87e50e8e018c035900b016e01d460c8aaf15822ad455d846d159e121c1d444f5890e13d21c7c38f0efe2d021c7c045106e0e3c5ad8b75245e20ca1d4c187019a022454e840f06c209d413d86ab07522adc2e5826d04ae45aa209c44f0fad0e3e1c78ac8875301643c0438f80ea3064022836104fa09ec031874b0ee2465a05bc177106101d603a80b9106901d6022836104fa09ec03a806b08121d1c3a5880d0ec21dc4047901504f60d8413e87470fca1d441ba84b50486201203ac835016e0e3c41b877f06c209d45a08aa117ce2d6c5648863019a018c00b8077101a05b40c08bbb16ea1aac03a438f97ce0ea460540b7816e0d844068063106a02e456440b78efe20d4022838f0eb20d8413e827b165e104c1bb87e50e8e018c05b8aa88c0f19f42be44138aa2181c5a2438f906a104c022836104fa09ec03584090fb61d1c3a580150fca223c3f9837506ee0e3c25d84bf096a16242d287fb0b821804303860f0dfe1cbc617475982da20dc41a804506c209f413d80b910da222c4448aaf00c646cc3ac8747169e00bc3f2913b06ed222e022836104fa09ec02c888b00c646cc3a387e5207218245d5488b84f609dc4454889819a05b4022827b04ee22243ac888b94522ada3acc36104fa09ec03187470eb2492a444c0cd011206040b6804506c209f413a827b049e220c9a587e50e8e018c54e8abb156a0a64355813301f5220e223810305322eea436c04506c209f413d8ac116ae018c8d980cd0e8e2e543ac87e500b243e2431cbe7205a302a41bc1772582428c4184835906e218c0bb817d10da220c9a584471069220e3f4880b26be2d045ad8b7508da3022436c83710c606040bb817d02da2dcc59f8b59177204dc02680cd106603ec22382990e9a095c5cc486382ee05f40b6804506c209f413d88630e8e1d843ac87e5100e023c9a5837709764c3459f8b59158a033487c807f00b208145cc486380c62b2241bc361106e203495f877f00c61d843b18ac51552402c404935f10622b3c55a846d155d20de1b090a1257e1dfc2238761201620c441acb5b16822dd4419c04d026e4372418c27d04f24642406c27d04f6011493e92be8fbf013c10c47db86c609f413d80450aa248c23ebc27d04ee01040be80e880eb01d409992cc8f9b12643dec52109ad1dfe022827d04ee4b1c227877e8f3701649b647818532093c09992e08a1715cc285477f82fa44143b24777a696451495f470986c24282383c40306c209f413d8063007e10a43a888108e07015c82f46d78322435a36ac3a7227d0ec61d88a768da3127491346c780ca4bea35bc3fd26851ac624f819709b91aae0c482ef037e058a34fc1c1094a06240b24695890e4b6a319d09f22b918be16f86a28c5710541f3460587e6135a075c0eb006917d612788628b7707c42aa90028a9b0f9c294c36d21e9149e1df84268a3f4d3c43b44f1807a13c228ec6710d3d14661d785731ead10161b18487080a1f0a282c4fd0e2513c611b879a892b4a14898449380b644d2236c4a52511114e1f783af0ad60e0a225c4c307fe20a440643c587de466a1c9c051074e0e021abc237007a460a174c40d01390a561b090a6851706d483b9234849f0dac03b9160849705f40bd8cae8493045c09f422f8cd20a3a0f9d1191ce506ae18d85dd0da9052632d85ab05ae1a52007c935001e0024525400f82920064015821912c2003c04381f31ba618247a4826d130d05260d58a3512c227544c38723147a1ef40a441f3810a3d1c12f8d528357003c8ef89a112c2) (q (ReplayFast.packedGroup 6 0x85c83887d301c2036c52c822326451f4e5358e588f5745cc8ce429595aa2b4c16340ff8bb6019c03a825f052a21bc07f8a4701763f2207fc7ab008a28f43e980ff11011f4e365851a81ff151c07f8a7b008a05b404987650fd20dd4223875d0f56061c51e80630fa6277a07fc045147a1eac02c80ff14f702d466a40ff808a44843a68121088e03fc86e87d3850e02ec3e98f5a852b097c02289f10b8a0a524f8c0671bf91eae022819905320ce419786c305c601642e289f10a8e087401781ef0206094422392210f551f7e5e28bc903fa01145358809100e202c3f3900d0eba0ddc96785470fbe32c24e6c5c30bbd176e033825f0bb62202375c4870981176e2ac85511e75146e05d8f5a898b145c262406784be019a133c7e7100e202c1bb900d0eba4d2200ec02f003a040a037c75b0ede4b3a033c067008a1bac441860d1c01019e05d851b1102151c05a80bb04ce22dc0228a3d008a023c3b2875d0ec21da442f88810e9a01bc2d18361198e018c30680671f76176c20785f704de09ec06d8b3e84cf011403a80bb016a01bc047876920d6168c3068a3d04ce27347ad495d84fe0a041974801880629ac93980a08fc742a465147d5819a450a369c6cb02f6437a2e4c9690d3d146e523806f1e590de68c684de822b127c068811480cf019c8544267999e300c6038fcd04de42a208ac19b00b2022424f9167019a0de203ac0b50c3e2aa453d8075017601142e483770fda41ac30881151992328455a8ccc822b01141bb87ef0ed61fb483587e506c2018c854806f23a6099c79981150b86103c79787c3096e177a226d00f21510c9e806919685cf097c854426f881e018c3b08765201a1d7404e809f04de01f203ac61f155229ec8f6825f0fc61c6405d863300ea01146648bf91cb242a403180590ed21d843b2874d11021f543ae8447089a11242a3854900fa277c0908287053243747ad8e9f03021b4c193895d215e0b9c400851a8fa71f4c74f47e3817633247df90a90ed21d843a6906b201a402c22387e3232e3f1a3f1c52b156e07740cd818b0fc6396474f91cd1f852ade2e284d90d86178a55ac2650b8640da557c5c322512aa653d825f148d2a862cc865494f7187c0228a7b0fde1dac54ec25f011d29ee02292ed1bf929e62078a7784da29d67f8808e94974b0c2144a47808a28f620189109157060445545718ae219e410b46eb817637ca08ac52b1eb63ccc0d086eb10d60ce42078447022a0dd48be81ec910b06cc0f6426f82120d241378884926b4a8c70047778ec61f9c3bb4685808a135426d844702da24d22fbc6850d0e17da51cc49f032e136a51acc79089e338a4b6c29912d928c60b7808c9453170c92f4a238a4243aa4e2c48d24111e0e0c587828197032c4e240db81b601f250cd11d21c5284e1b781f9006917262ac85511e61123e2e4848f0f85283633a858485c31b0c82d429385260b8247dc04507f11ff6404880b234a23ea2e3c5c70ff9205609588152641281e89d877a93ff05bc71a470d8a421264386441d883a071405149fb8d221a3428343c9891a0f224f8c37710a617924f6c43b1fe603ea4f3c3610fe2407c3e149e38b86101c3e349df80fa048498a45f580b217d24edc511084a4b5c40449d58b8a09744ba49cd8b8a25d22cdc59b074123ee03283fd007e2024403880b11f61f9c3f8875d269a0ddc9a191af00fd27262278eee938b03340eb49bf8236040c07e82db208926ee0fc8544902f10d440b93209373170c2f149b58e161b024d5d3130205036e06d87468b2314d48d68590934313b43e3499d90b621143eb497f908621c434c413b827625fa4c9c48d25bd0a2e18b828a92f715644bd498f8f5209324c5c04907f1261e15f81d6843f1ab410f4983831e05a24bfc29725c125ee2e187c492ef12340bc83c886e7111c1b945f5810e064436b80cd020607240e585f492a310644a849758d96178a4b8c3f526f925b6066818f25c11e0e24f816684271e0c109817d1cf9084e3c18e168423084c1084969803646da4b2c27f050608724b0c297042d25760228177098a40d404944c5891a05dc262495b85324da24acc25b19692546347869100e60e824a6c94d02ea0604757494d9d2205dc7b5494987e64d142f64945928a06040be8e26928b3b2c0bd8e2e927f3b440c08f00927705d40bd8c64926b024c84f83749253095c12d8f1c924712342438c86923f10041ff8fec923710041fe8cc2922f144428b8cea8c6718cc8ce4913808a244692c8428921f3c3c28a8f0492133bf40be8e32920b1a3c1d0490383e2482a47fc3f3239123f620392c491f70ff447bc06524a523ce12d8cb091d7096c65748e584ae3afa46fc4870b96487246bc065229d234e142828102d1233e066818f00b20a6408148cd895246c245fc375218e10b245dc3cf07c217b2355c80926bd0de60df824f2285083e1bc8b170c12187410780a916d62e245b986ab10234a8c3d7881091670ef41ce4883811e1dfe20092f08d63007c0198214841f18743048617117602a4022836117122ad41078b731166172c3bf840110120fcc37987630fce1f1c046934d090a1ac241bc3cb07b217b214fc67d053d083e5c48b83041e2da23bfcab516e60bf45be877f106e01645a680cd031e220c7fc934d117e2e02419c555071d083e13d8277008a) (ReplayFast.packedGroup 6 0x77c73088891fa1099e0378b6903be01bc5b98bcd1de6099c05d8fb684cf100c1078045147a29ac4048763011a05b44188267112e3d82133cc751686099a5f3c37706ea25262a3844712912f360378dfc96e701bc5b94bcb87fa109a591c0bb1925279e12d92668ea3096c59140dd81c203748f4875125ed01be30b806e84cf0114133880888930ff421383fd008a2024403880b0ec61f9c3ae91890ffa0ddc1ba89e70cce11242e34bc584ae364a58bc25b1eb52036437863280df07fc05a806e8c67096c7b1406f80de07fe4378ef480df02ec0ef806f04de21bc0228361011e1d343b087650eba1fa41bb866703fe332c72d912100c64b9c16a863283ff21bc66b8045011e1d343b287e906ee199c3ae876106c2448403192e705aa07fc319d29b01b507fe5a28b49265d01be0ef826f10de07fc58b806f1cb622247e0406f80c621bc0228361080618cc8e990a1011a08cc4068bc50ec608145a4806e8c6721bc3194b1798ee2224670463382da100c022836100c622141bb837517ce100c0228b45169239ac5ae84bb269249ac98641ff90de01141b08b1703fe332c72d8f5b02f6474c5e290a083ff21bc0228361080607fc8e990a1011a1d843b2900d0eba18cc5e2825b19652f1604687650eba1d843338063046647a406d8205178907fe43781ff196605ec63b41ff880621bc022836100c62f5c0bd8bcb179a07fc1ba8be781c203748f4876d0ea31d6c11f801483ff018c02283610fde1f9c3af806f23d24b9c0ff80d90ea12f5e4378bc984b639225e2c1252531221603187e50fde1fa4806875f1016221258bc86f008a183458b91d3011a1d843b28763201a1d744048a6b17fe2fec6658fcb081e4d2258bc60d10de011458b8bff17f6332c72d8fcb081e095c136806f0eda1f9c5c0c0e106e92c5e306886f008a100c5358809100e202c3f3900d0eba0ddc1ba85470c6605bc07091e919e2322412b826d195202840d986fc8c6731dc5a28b492691077e58b81df170218cc05d8ef2977305d46414b6d85aa018c87b809d044a2db25d5c91719ba145467246418c8205925ccc3f323ea137436e91f2972b0efc1e0911697032c5c6fe47bd8932066c3de4b7d830236da58bc617162d1e163c2812a96eb10047054b1796b62c5a53cc5cb14f12c5e4378fe10c422c5a5b6c1090692419a58bc26f03be21bc58b8cd6968321bc66b4b17a152011406b886f1f723054608932e83bf096c0ef406982da01a2137c86f1bfd077e0ef80b904dd2ad60c380fa84df2ad4437804516ea322c6db8ecf16d62db458b816d23a608cc046820504de18247684b1790de2ad47678db716da2dac0228b4103fa1824768840f04da1db403781210fce2c5a5bac0bb03bd2ad60ef80b903be188455a816d0332325c6e0823323a6151c10288b71d7d2ad60ef862116ea188405d8c97156a23925bac0bb1b812dce4378fe090630114418854706ee1fa44058a6a83bf077c5afcb5f16d302d47794b6790de3d8a5afc61716b52d763b7900d0fce201c1ba84bb26192d6e4379330969b095c760456d8ada22da3efc0b51b8115de12b8ca883bf077c7ad85771962376c5a6804508062f145e481fd00de1d8c046816d0fce01640318a6b0fbe202c0179296969b095c78c457783be15dc6eb8f5b0c2e2d325acc4b10f852d3620181fd10de01145e68cb3179601bc3b187e7011a05b458b812126ba18347b64b4184ae3aca2bbc1df0c2e15da591c257193915de43782571e35077e5a08b4d053221bc04580bd0332256c19786b912ba2d6437486f303be15dc55a8cc88aef066414c8045042e151c1bb87e910164c3455a8b5a83bf022c05e80591646381410b85770a8e033c8e992e1020605dc0ef843d229236c25acc1fd008a33b46128c291f8a383410b84030a8e490c0374b4d808a0a6410b854706ee1fa4405856d10de022c05e8199169a2ad466b4b4d969a37d25a0cb4116b122168f48403261a0274090850f11092d6e66f851719dd2d6612b8f3a90631bcc1f98b57165e0f842238831117d2d5e37983f30bd92d3e3228462969b18349518e109683185c12b886f1e7929ee2e587e714f61f1a59fd197201a201c9514b2f8de6252258dd1df0d4619bc10d4b1786ee0dd456ac547088e46aa569c18f229129e60228a78959f09fc1418214959b0ddc1ba8547088e016414c81a7135521be8f6886e959308dc1064ac5a0421a8c33884dc90df2b14310886e956b011445b82990f36151c017837725c21fbc090875f23d121be55a825f10de2b160338ef29583016414c88b70f3600bc0fc8ff702052aee20183f88dfb065c4b486fc956b2ad40338ee4956f3f740e68ea8956b097c306804511063bdc033c0a900cd240e25583e68f4f1e9c48147d5830e1f52554c2d7264529ee25a837490a7214c4e64a598a2a10922edd0a90b86176a4f8cb6516ce0b1a440c40d0f851f4e7f28cdb075a3e9a369c1b32575176e2ac90b2844719f490d40ff816a32b203ac071073d019e12f886f0176088c12f80ff00ce01d402285db0c67011451e8fb68bb7383c6d08ddb0b8a1b4a111c25f10de02ec4f885db04be03fc0338075008a1f4c31980b51102088c0d08a471f7d220651e8cc88fa728f472c422383fa01141b0806321524484440874d0ec21d943b185470aae1d74404807f05aa))) (q (q (ReplayFast.packedGroup 6 0x2b6a672c28104fe1bcc0d08336999302a45bb46958a221a52451c809100e1d8c80688a2992f4ab40008a3c985f01745eb4c23810a0da402b90e096c7015456749c984ca2722541c281050a2d8c5418c229563108c05e49f185760ae415782bd16122ac44f84c298dd20cc25ffc25b14e92d4612d8a789563465c8e58ab1150a2d425ebc28304fe15e410e4bcd850609fc912489987de0e9444c4bc987e644f25c3c25704b62e325c2c86f15dd2df6020931c959b0a0c142836b22dd2a0e252816a93bf127c46942db81fa0b6c08149b984ca4a9480291f6932740c46a44983801a4b7a472c54722f21352455c0cd05e2260a418c25f0d86439a406c3a50f891fb6404876305cd14fe29f859e8f8b15cc610479580722ffa0ffc0a503fd0f261e48efc8893264c73d43c99d9a0f2473f420d8af2124a0ffc0a719262f241c480a703fe1f143f6820d179a4a8412d8ecd08923c1c1f784930af22392224d2a100724a8c664887f10163afc0b68c96841b0dc45e480a71dd608347ad844918522dcc75b4449871216bc5be8eb7089231d4773420d9dd6235c3f9879500720dc45e48389014e203477683ef0926151c2bc8eb7046e0984106480d9dd600e42d788ab1d6e30bc77347ed8f8a34e446b87f5101621dc69847c583fe2f246998ee5179a1f143f68c8717ad1fb612f8bcc8f8b097c4064449890e1234774936b1cf10dd64dc906b101e21da0ffc7ed03fe4a8477941ff8fda2f243e281ff159a277c41883751dba095c2b68eb486eb0dd42b682571d710dd62d18065080e0d8c5c38b851dfe2d341ba85cb089222dc3f285470f8612c48e949df979a34d420383630b962a0c9b58d19091a277a541cd35150634dc3e386aa99bf187c69f41ff8f8a1fb45e48acd10622f340ff8bd78c2e2d320ffc039034e185c14c8c911dba45040ff4acd8f8a2b343f64bcd80722f32566cacd1062203630b880c959b101c4188a7f80722442418c6171a751f163f68bc914fe1f1412f8d328f8b170c4418d2d007e25ec3e288311a5129fe53f825f17ad29fe3f68d33110700e444147ed97920d8c1c485ef014e34c476980390fda016466f8eeb0772332c2c788d714fe1fcc12d87e7248a3d6c1338acd031e3b9c2468e788fdb1fb475b4cdf9da634c443786171dd933764c98806892f1f2424b43738a8e0dca666c7e704cd332e9b785870431147e2e1851e99930994441479b80b20a643cd4cb387de0da40d386f321a2117489685e919630f5c26e4ca18af20fbc2494c978eba32423cdc103005e1e6a648c03905320164032807d024241043cd4c878ae622da63ad0d1225a15cc1dd49dfa48a4bba1bac299007e0ddc1ba82670a8e111c0b689df21aa4afa5e4c0a5179130be1c48ed31dd6235c3f990bb226e3bb42e18c2f0a8e097c2f04c2f87763082614c389014e3b4c5fd8eec984301741f6838297932f247724c0ba5462024403880b0fce1fc43ae901f24712f265e48d3297af09746954bc997ae302c6108bc8984b1bcc4a44c21a542101c7198c070851302e5eb886f1813185c77a4c079012202c3b187e70eba451c9a680e10d8d2f5e5eb8d329807202c43b4bd797922f5c01c8ef517ff097c4414bd7a5422f5c1c480a70c2e3b6c5fdc3bb237d1bf61f986fc97af2f5c75c4bf98a8e4d025ebcbc917ae3b92368c49b0da12f5e5eb82571a652f5e699803d179b101c4884bc9814e324a44cc56b06fd1fb67bb87ed1792019477688990c2e3baa5e4c0a719212dce01e8b7296d3029c65147ed81561fb45b44b7d80ca101c9374b73846e0f0a5b4c0ab1eed273636489cc8b5f163c11b85530b5e4dc25aec2d704711fb6796855920661fb412c906b23ed2d2e8e88b569693033491b45d78b0e07ec8e083a08a7714ec2eb86390afd2d1e12c825f1a852d164a5820712c52d0e12d82571e21011e5a18d0f008e350a5a1c043008238ea428c85123ed2c5e5a58b47058d20ce0258832816f02dc819497b809625ea542c04f159d2a0e69b84871a6929be2888d3694d32a0c53785a91509291e0b78e8e9473386c0ba81811c41272612b8bac929301143b187e7011a0ddc1ba816d129124ee4e48e2c90d705ac0b2818905e91e9e1038f3a8e9f1e9c44746fd8de628e2319c6e126c516b673b816f1c5515de0cc8299065d146e12d8c8a84df2df46de4267853207fa123c3f321f508ce49d8c7f02de31aa0ffc0590aed037606e80bb03fd037606e826f10de291c7dc41158336045206ec1ff016a18cc0ef826704de07fc4378cd7008a03740468763101229ac11980bb162d08ce022808d0ec62024535886f168622247e9836121420114046823323a616ac2d387690e9e111c2d1837110d606842d6824714d103765a086fd01ba2f5c0bd851a81bb21bc5e4816d008a22141b080dd06e91bf637e886f26552d0e05d8e5a8dfb05b4437804506c2100c442837501ba2d145a486fd1cd62d7425d930d23f6202c5b6875d25cd037603180dc8dfb011444283770a8e100c031886f14d6201c405900d0eba02748f481b302421bf40f68e230a4206dc73641bf837e0bbc3c1480d84b63b3a319c1f503be168c437863323a6151c45b880c8c670dc40b68ac10c6526ae76781811dfd20c62a388b68aef0ddc1ba8547088e26aa133c26f03be21bc2bb886f268e3cf20efc26700de) (ReplayFast.packedGroup 6 0x1fd478a8bb3a502095c85447f58eba4a2c6ab807b250232b43fa86b70fd2025c211838900724074854825f1ec62ecc7a6849587de12525d9c3770b4e077a547c3ef151d1ef61f687bc810701441d3807101052ad61f98ab4946301045184baf86c649124aec19d12b92eb6066922a827719ac09d470d894248420e3c1c70e192c6608e8b18975301a45fe4ba7881244ba5c6c08924292e1e13c91e48bd30da42f443c788160f1a5bec5cb2476235a5b2c0cd245601b25b0c49f00b6117436b904903c243725aac46d1d152d4e022925a969f0e9c03885730dca2cd636a935b079645b2599c42924d647a2596c03f0eba1fa48c392e69657193c31d846696531174592c05b231d0ebe1d790d094ef097c53b4b1da5ca465258cc4fb23292c5e8ef80fa962742749884b0f8cea41cc2c24b0b9abe097c7c24653857a194c23e4b099aba01ac67c4b0780c601fc577cb6d23d122ae25488aa95b71b541d380710c861d9a55ec041215a428c5184ab9819a229a55ac6e723ad036e01d80da955717441ec807107262a3c21d839a954f02a40ff462b894a02241b5862a94c749e495a47bd88ba1ef200bc01700ee46641c14a5d83824b4a4ced10912111d9e36a9171072517960bb9146887b0fcc932429181221da43b3906b105245642f2428b8e520a2a09dc2cb01c60a4209ac6870a6a2672036c465019a04ec0448a5f14ba411c027806d087a03dc09a82c703ee086c01a867b0a5110f623280cd208e47644b68463087a4c7a52fc637169d2976329863f08c5294e0ba817b1b1d0c7e529831f14c629741808a5e94c70c4c1838a62953f016414c821c8a27356468681731a35057e0af8fd70a223ef20afc5130a2a3eca08ccfdf1f6a145c7e740ed8b9e151206ac11902be03b406a498f931e1dba547d2270da924261b483ed254d220e4848d388f5f05dc04642e980c60ba2351c6710d450a260218a3c850b4a7c35b404d850a2ddc034804d1652097c44180b5154d0a16026806904be100c1428a6b192e20241368275029e2d92026c611009a2a0c5bb806900ce29ac404840300d20a141448275029e2d4a144c0690b8a100c1428a6b21ca20243b18275029e0a245b0404d96ee01a4033827f050a2c442e28b2b15062c3c365804d02f6060458392fd16390136034905b10b21dac3d7825f16ee437c8a3800500822a9c9648b0705ca01345844a8380d217645bb864d0c7e0a0413f895d03421bd419849f18806053c3b785c504be2a7404880050002001c04e814b029a45a4964488580ba2f32144cb770b9a01a413f828516aa4bf412f9255165909d63b1840304be2a74048800702da48da0a7c763153a001c0a741378086099444f83c11221041603984190739026e547824122950136026827f050a04dc55a4069813601a45ea406f880643da034cc130ad60114034828900de222466481df020a023c3b287e9111e2e8413a828304fe2a1410e805915562a7c9978b06820b0a0c13f8b87043a016412d8b3480df15ac03789f1182601a4144856b008a2ddc141827f150604145e38bc30b7617345c6860916a608745e780592546447c59a4105982601a42b5825b051215ac5bb8885008a023c3b1880925461d943f4888f020a18245d741058c7e0abc14181049507011455e825b011e1d8c40492a30c122b6a4f8cc13051215ac0228a85014e27c40ef8555171a2c2c12d8a3c851315ac0228b7712ba05b4046876310121d9c4148a6b01520a22037c06f16ed221605481de80d32214034856a93e315ac02283770fde1dac5c3808e910b2ddc4ae85470ad60114140827f13e22a141bb91d3063e2af444280a9161d27c65bb809b0ad6194431f858300df168c054806e93bf02c45bb486ba4e648ca3bccba9239630aa2e6c18b13bd03a62e683f3254d026e6098617181a03a404d86a50ef22b2c03182370ad6095c8da456b8ad62dda3bccb770ef202c45eb8ae28ef32b2c2018b77050209fc3ff8bd704b62e34672832f03321de45d3816d16662ecc28b8b7c8fff00e451e4779850209fc61446a5816a2dda262c3ef0989026e664809a8ad702c4577409b81d22c9404d8bd71615026e5bb80b115be0da414182850086095c04787650ece1d8c3ae882910120a24587809b006a15ac03888771625026e12b82810112026c584456b954e0fbc15d82bd00c201e48188b21098b15ac1d2838285132ddc140827f051103a666480e916310a266728331065e2c7436186e903122cac2628b0881d3014407482890ef22b5c03182bb057a0ae4157805b162e01745d68403006e005c12b81f1011e1d843b287630d4a40343f8875d101209b404e9031185a06cc61387ff17e20d8c9888747084e13a40618a828ef30174028877904da185c3048adb175e0d5c615477980a2100c01b828104fe0cbc0b6808d0ec2403487b8aca8513015c57740e980ae2bbc02e8ba119922c6401b8257011e1d943ae8ab900c603a48188c0c81d32ae4201803704ae023c3b0900d0eca1d7402d827501d22a7c9738b6d224103a65de8ab91992304c01b817b0512100c031808f0ec2403404e81b30eca1de43b487ad002e2ddc301887f0c9a0ae415e828517d222641d2844701d2030c4f8886b07ae12948ca839a9573332402e805100ae00dc5518ad715722af4130808f0ed21eb43048aa72396)) (q (ReplayFast.packedGroup 6 0x2052328c2d30cba228483690988c9b197421a885a862f199418b828c8c8f19c4317413b827641b415542278ce6089a312c67305ba0a8a096c10d0259188e21d8a8c8aff100c2008d02852b2ddc05d82948ad713342314295852a277c5c242bb84ae29e215cc26d0086095c53a429580d22fca141c0630137095c030d1a9206100de03080370c3a277c04d828304b22bf2141c061006e187404d81fd1391026e01b861d0c420a0c04d8f3a850700dc31082af0c7e188c35086130c8e18743288431013615fc539409b8ca218fc141827f042a085c02e857c806f018401b809b0bb201a45cd825704aa2bac7ad895d16ed026e4ef80371752018404d825f15c5026e0308259175100de030828304fe026c306861f0c2e2d8c4428ba9042a085c01b85470ad62a0c14a8aff15d22c0c57383770d96214a14ac86f0571026e14a86090c8e026a14ac06117520aec14a8b77159e00dc02a805d01520ae40268abb15bd0aee5d482bb0ca218fc141827f0afa2f6c10e886f00aa2be215cc25f15d10a5615c82948ad7097c57542b99752194431f828304fe0dc4437857d15d6015410e409b80c22a14326863f05720abc14085d90c12186c617806915ae1c443508c0518022fdc04d8be5077a15aa2edc03f232e1dbc3b887e70eba388c1bb456b9802041458a826d15162a243918a868137172c1c4858f0772026a15ec073083222ca030ccc900c101e62d387a680c301e405c806080f315ac5f940618ad6306c0308079162a2b1c57582bd173616be8e59007232d0af660d856b00f22c540308aeb14f20a5615d8bd280f301e414a82bb80ba2b3a14ac61d00c20a547c280dd15f90a563108c0d00c2306c2e1829522522ba42268b10852b18740308abf01ba2a8a03cc621055e2594323863f0c461a8430e86510afe306c0308079052a10c4539429585760ae415782bd184e2f6c14a8af90bb63cea03cc2bb0c420abc30e863f0ca215fc31186a105722594323806118360af403c8a7316420a5457c90a90ed21eb43bc4079874630346098ba1159616bc5f440618ca218fc15d82bd0c4a015c6118079159e018431083a30f6218742bf40618c4a015c567856b173615ac58a86251836103c6118061204d18962b58c1b0c4a185c3108b63162a2f4c5d48b9b0b861564534c5e1109e40ec8b246258c4a02cc5e946258ca218fc31281fd1c1e0abc312863f155e1a844b28647181a15545344625955e2594312861d16c62e6a56bcac70c3a2b5a312c0b30c492abe60d86230c362b1c5fb8aaf175138ae13692ac8ad701342b54e238b4e4b9a60dc965183538862e290e492cb2ddc058896492eb401c97c49658d4a184c3048ba919921834308896516062bac56f84030b8a25d4214496597522594026886f17a525965d4804d17ee2b1c2e290a9113e1da45cd906b00ba17842a3896492eb202454190bb12ea2b9a70dc50106a20474389864b09050d6601f8063080610a49568b332306201c11282d5201a0d6404e879d1c2f0d24084906895df018c201808f15de46d2675c57519d5384628b8ed293ff097c4ff4e0fa32616124ffc9ff1d01382e7058d2c9c1b084c7068d349ac334746b081731a1d191632284669c1b41d46844e0b9dae05f47144b4d84be2d32702c8730d3118c643c8873107e424c2ae863108a12cce2018b329beb0f949bc415182a234a26f2c3d307c613726edc4330a65367677e8ea502ee34e2692cd13270e35da275c3cd07be17b21a5c3ef070d0bb61a282ec81cf13ac1a580e691bb236c46e8034872b0e545094d0587de456a680c2d706b132c61e58cb0995f07e432a4c859b3a05ec6ec4a47990a310c0ba8cae879f0f2c1e785088b3734947af415f9ece3d7c28a8f5a8233057c08c407780ee105c2cd4a399bca077c68248ef814e34045af8de08a2723bc2898a3902fa291a289c8ef0a252aa61128aa896bb08945ae82d70cba41fa647c1ff191d34be69e81ff1a5d29de20785c314ed374e03a839b082e161a366c6cd1e9e3d8a366c6cd0d963e32691c25d1aa923be4778d231a0e05e468a4d2382e2348a477c17b1471231e47785ab118d12f625f84bd14091fd66eb8f590fea32b207acd5716ce3d32075c0f501d52bbe3b2875d0ec2403401c8aee9b6305f443f4da190ee49849884d5982ee339253ec6c921e5214642892a289e700f411b8a7c878f01cc20c85150e024a8c27991d5078d354e80687c3013a121496e4bfd80d62ff48a744e988061f943f4900d0fe2202c91e931109d2109a69fd00d0eba2db434e4d3184be497268dc4cd08c934661b088de9a1b455c52a86550cfe0872677c087083e40ba676c0dd07e61dda564c5590aa63e2a327cf1105ca3a1229ec53d03f5192627d921e8957193c32484aa920700f45644481806607ec32786490a86240a1cbc64f0c76118a089c11309fa075a08fc11b006a0e5c08f8480971b413417a80cd09522e3253ec1b714f933ae1b49241240d33961fe9124992f48f49398bca8a9b1b742f386ed0a9930b65b6807c98570fbc1c94c2980b6489c1c14c0380b613125fed26114d52fc68e6900926152f5e4289350979f43f44844bcd8b2603b25e3c7af02ee4cd21aed2e70eb61f9c445428b8b56081c1454359844a4172153c35d054e0d625e1c2b3058a050a56dc05115b51fd6601928b1aae) (ReplayFast.packedGroup 6 0x3e7466793471e6a24b42d180450066007c358821920e2151c4fc83770b520de2204c409224928e655f808b01760da41b580b50152019c6318df7147237c470992a10c12385255fc0bb06d23df41b58f75016a32fc55f8f970c2e3e5495086091f312afe05d83691efa02c46b480b5197e0dac6988f74957719fc2344aaf86d60da41da431191b226b418889e086bb0fbc6754237846e0d72093c109024d05ce68f8d1102e635d2553c0311071296626a80f909b5264623e862b08fd25161ff8a588fd71fac84b8e4c8e0b077c62346278c4e1c1243cc3a522e920161b08804907b101c8a647338d6619b439986f68c5b16ac68041ab840a177433085ab029221e4439883f107a156c31681aa82ff25145538d0902fe34d24c6c9910e522632553c9451a552a8e0558aa6951f37fc0538cd6899700dc1be867b1512118c26590fe8eb719ec3ad4a8d8cb21c9c34b48ed8cca080c146929503b50aae08682aa83074bc404841298252060c3c787d0830b060c07a81848ee7349407a8772914b039407088a491932324468820711d92a2e0708e5c951310bc543c5b907692a161f78c2887030fbc1c04a839f1a2b247914a758b8a227a374c6e912b52596896896522ad127624e86b509b920562238299003a2a7a36fc6df0dde0f142bc8459195e2a7a321c403218505be1a782fa81eb03d40b78c8302de02d473d43e387da0e4c22a845b0daa01c41d3805107ae0f8c24e856f159a190c32a46d1a07a147498b40f581ea05bc3688e9c901b22ec26d46d182de02ec73d456f8d221a3c1cc449b8da222ea1f0c0671ec503d63f5816f1cf605ec07a816f1cf601041f08ea704be28f40548daa87c3232c75183ff0852201c80686091d5202a48cb8daa804b0fb424d849d0ade0dfc22d83d707c2446c2c98545004a0e723fecf5301391fd62cc89ba8fe7446c22a90fd25691fae0b7817d1d411dce72e81771c3d1d6e1be9052851f039414746e38346478a36cc03f0fb5197641c905089d717e427546038db21b8c29445f98dbe1bbc29445db890e1b248f345c78cf20a82293c1930e050fd61fa809489ff13fc99f444b8fd61fa4414880b0a4e13021e3c511090e112a126c5c30806097c1368a75000a00044ba824c81ff0f1c07f43fb91ae1fe43ba9196878f02ec7644327a32e1dcc42f85cb04da103c2ed85f881ff3b2407f8f5a85c3127c0668838835f033413a40ff81fe056676480f581ea02c46ab40f580f62a140d7876310124a8c7b284170ed241ac0ac80f51e9a0da45e08bbd085210b453583ff0a1e375c7af8087093203a488382e11ec506be0d783fb082e10642148f651bae06f61938806835f2a0c6eb8063080600e40d78f6102b203d47a68bc1177e2eec5de835714d63c54403880b201a1d747648815013a28c40d98e8d25a61e0c044849f12d2034c95a86bd22ad06be764807b035e02a43fa41afa50603d47a68159101a3c549528761201a02a46eb860d232e3d920acc15908062a0c6eb41599eba00e40458ec9078e143c0de8e8d0bca1d843b2815920161d7472281af22fe06cc2e341bd9d9206f47af83c70a1e145c7b3860310c64a8c7b246038072202440587630eba02343d7816d1d1a07042e3c1ed015204848f48dd682b31d943ae8761201a3b2401c8bbf1776035c0ac43c7837a3d7c764803926ca109c722880908da1d8c3d78e8c837b3b2401c8bbf177614449af9365100e202c806875d02b3205493a40f581ea375c76481591eba2a1c544841900e606f4746415981ea375c0ac8d5716ce3b2401f842317822ef41f9875b1ebe0ffc3f98809101e201c40587630fce20b43f8875d257e4d341bb816d0cce2f9c36186dd0dce1bb47b385290a2a0f1c3bb8cef1eca1c04398872f05a6171c7ac86c7258a301c32e45c7883201cc9b043c781ea375c0ac8d5716ce00fc3ad8f5f0fe620243b187e7257e05b45f386e71ece1bb41ff85d906e20d8403d842317822efc5dd8bbd090a446c3e385c71eb20f1c7b28603077a4d4a2e3c03f10121f9c1bb934d0cce202c3ae88070fe21d8c1ff806524a64b143fe918908e2171a3f9c3ff08511d6e07a8dd702b2355c5b383f31d92021c8698521093211bc3bb87f310124a8c7b28bc9264e3d620acc0f5014a375a07ad28b1aae2a2c7ae80630eb63b240ac8e8d093e022403d80970fea100c01f837101ea077c5e491b325e63d9478a809d071e06cc2a3896925a505660ac8a308eb72a347468bbf177600fc5778e4515163d7404b8ec903362a3c3b8880b261620549868f5f0eb6143c24c8cec951f00fc3ae87e9165a47a49a683771e2a048456a4a8d977e2eec01f8aef1c8a2a2c7ae807b012e1fd4031840317822ef436b81b3013a1dc47648b2d022a3c52545c03f177e2eec54488891d1a3b24722846d1ebe4d7c403880b201a1d7440a4a89807e2efc5dd8a831bae4a2c6ab85e511124cba543c07b150b1fd4541c0a91d9129e691e927310ed277e35782ec82a32d340a849c9a1624c2a3fdc05d22ae1fea4b2c0cf00b2069c14c845702051f161d191be8223044409f43b387661f124aec5c504ba4402264c4cf0992134c88348a184ca42a2442c3e9076214e43b348538a2e10b240ac403160d1e9e1f78a8f08b20e4a3bcc3ef00b60d2c3868cea8ce709dc19f901b062d1976086852d095a))))) (q (q (q (ReplayFast.packedGroup 6 0xda47918289068e24948ef8b068cd30de4394828906d225ac7c286c904b23c8a146c36906f20a2436686c30066007c10c8b031629076e1b48eb483271cdc14382890df600cc19682fd03260da400f8215161e076c5858669033a0a32334c033003e08544938693126d0a361b4866883b725ac4a5892512c60b4c32f8b070b560a343dc89470f46076a39bc1930e6e0a1a180c1fd06f229243918a5105a60a241b783690066007c1b689410432085433e857d20c2168c2d889c115ae0cec180822904720d4e3d087dd06a51cde1bc8afd145607a46ed472f86de0da41018205134e28ec33e85848ca319c4231434786de0da43284193832600cc00f92bc8327064c4b7828705120dbc1b4862f068e194633785848c5f0da4175862503462c2a1a3c193147625bc143828906d2269c18982090d263c420c9c28705120da4019801f06da1bec33686f50d720cb43178651043a064c1a389a3143e258c3ac8b0b126e22d40d1820308d638ec0718a08868f0cb4019801f0cda194410e8369068e252c5858927033a19a65838eb4868f0cb4019801f0cda194410e82fd06d20b243348b210d26253c4928b071e460a342e287b30bc61f2c42a834710524b62349c369161608240ce8eb48ca30dbc1b486b10b09064e33682890dea1acc14386fb065a26a44b980330d260de41b4801f0e5e22447c28827257a250c5a3820303263a1496c8f228c5f19b414486f500661bec359837906d2007c39289731f0a4af45a3819d01662b22143c28906f223645b1865111e20a1c395872511ea23e433686b30de90a1e32888f1050e477c468428791d219444788b630512007c01882870c5e227407d873711ea1bec33688c98dea1ae41974737850e19444788b6311b20a241bc836f06d20db4361871f0d9a23e41998f8520c21b243388e4d01c62382317c65111e22d8c144837906d200cc00f87590c5e23d43378f850d92086c4648f228ca32d8c46c828906f21ca4396872311ea23a447c86fb0e6e3ff417e86770cf2231447088d10ca222746ed81eb11d12d8e46c837907ba0dbc1b4836d00622d345b188f10e5a1c8c47488f9099a1a347fe86b3006e23840b288c50c6614a4756867911aa234417f8651113a07ac7634b6391b22d34144837906de0db43458b6311d21c9447c8b67806e18cc3994b6391b22d343ac889d099a2384018801f01fa0da48ef88d101c6392a5a6c37907ba0f341b4801f06da00c447a84dd0e5223c432391df0ce22c425a2c67708d12ce659c8632968713f45274adf86de0dac56f4b2d9aca097c6914b2186d23e1258ac36f06d200cc00f81450afa0a6c10a47eb8fd63582588c0fb08d12c261b48eda855319dc235423d82963a2a11dc23d055208ea583cb45040608144d14b038b7216dc5674aff95fe29443928a2a95ff1cac38f8a2e95fb1cac3968a4895cf2b9c524872d145515ae33b856a95f3293438f8a4895d70de44f089dd0e361c9c4f2924d13a52ba639389d295cf1ca43958a2695bf17f42ce497d92821c7c4a1447b89f211ea49cc68d107b1acc29446a193ba16944eb431785920c5a2c7c43107690c864c6897c85131a8414485eb06d6185c1b786090b3a20f41bc83690b062b1c2c78f51060224e419089530e5225ba190c36f06da0c844e089e106261c8c4d38adf14a10c861b7836d06420c6c38d8997135a279456fc67d20c124e649c896a8b1f2b9c2c785a912712b1e56f89409273292418d89dc8b1f0da41b58f4b0b1e3d52350c2890bd60dac30b836f0c1216741bc8ad70b070dbc1b48033003e4af433785828513185c41e836b06de18242ce86a1051228cc30e83690066007c1b589390432259c1028b4313ea350c05783b88d430da4019801f06d63d447c98f7315461a8410c894704aa3cea144c617158e1874304883d05122b8e0198acd803e0862563c61d06d20dac05783b913e6169c496428986d20a244b18b43159a3552144c36906d6169c14480a7158d2b56019801f20e20852350cf9304da378231fc2af0c7e1a8241ec61706f20da441e8bdd15aa18245f14ad586d20dac5e8868d0d161a3c2c78a41148a1c8c4ec483d8c2e2b54571428986d20dac41e8ae90b1e3c7c7b782891bb92ba61b48f7b1bc60a247924ad795ae290a41ec36906d635746b3883d19f12b8e1ef83cd006e17e42f6836906de160c337867d06d618242ce861d076a2b8a573c96b12ce16a4492483d9612172c136858f107923be1b48f791e76358c477828984ae0a22571c957125a27e44cc89f50b52080c79d4ad58c2e00dc2fc861d0066007c95e8ad495bf24ac394893c95af290439489d895ab0dac1b48ad5076a27f256ac36b06d22b541da89f895ab0de41b4836b0e520ed44e34acf938e27e439489fc959b09546a14acb807242a43b18ba69593384476b4abf933e1c944d4476d87fa23dc214465d80721db2191c3dd00622364191865d13c10c3e26780f308c90c061878301060a25ba187c953061e2782183cabf12a60c1c4cb4abf86020bfc4a5437986f23be251cce170f3a08e21bcc379016236021bccabf06d628e404b80b501ba0de42018ac9198a4bcc8cb86091f612b261bc80b51472025c55f81df01ba01ac3fb8ac90c1233ca564c06b0806494c43b4ac7877224b21bcc36901760dac05a8a39012e2afc0ef85a30772) (q (ReplayFast.packedGroup 6 0x4182312c3dd006205a45a181648c0f2be4394872314a115760b683dd079a0da41b687eb0a6f2aec26e44518b460a3419882a886bf05b41a9c3cd003e0252198c289008e05b41bc83cd06d2007c198809516161c8c4a9433184fe19e449c83cd06d2007c04a8b0b12e50aa6023816d06f2007c01882a9020619dc19184cd06620c5c34686b3006e14a2198c36913a61c845ea8bd9107a2792191c04702da007c01881030cee0da41b684628553011c144836906da0cb44cb82cd0cbe0c2437d82fd10d221cc3da828f0552272a184c379008e00dc0b683690662279439089d3099a272c07282eb1c860c2419189ac86631acc346816d07ba0f341b7836906da00c431985290cee272c26b80e51ffa390c0b283091d5a26b2196c37906d20db43918b45008e05b414483cd06d2007c19686fb06620c041a980951c150d4e023816d07ba00c41a381690d3e293a198c04702da0f341b4801f06620a241b48e4f0df6011c0b683dd079a007c018816905de02547058d0f0d3e097c9548972868f0da40b683cd003e0cc604a87ea865b011c0b683dd079a0da426b832d0662390c18a83031c5226a44ca8521149d0cc60b683dd06d200c41808ffd02ca3ab4198823d132a03944d9423d860608f2198c90101ca2432196c36f06da0bac180868d006e18ca180ca1101ca26a2175c36f06d20db459e8b38853719e435c832b0ded0a36144804702da0f341b4801f012a0cc2143ca0b0512011c0b683690066007c01886f5203219e451b89a50206039410e896b0353082471d40c781ca3932023c0470d62011c1448033003e031c10c819386de0da430340c7808e00cc00f80c70cfa0862063c5a305120da41bc80c7050e064c146829b1f0a011c0fe836f06da2b1c1678ae30b620c0456b87290d9608a457c9061137a08e419d8352818f011c1448033003e031c0d3c36f06d219bc2db857c808f064c143804703520bac0d386248353011c1468193050e0a241bc8369003e06a43948723053629444b78b0b22f6065486789c112821cbc327429b86f2134419683468353011c1468193050e0a241bc81a9053613441a3c67921020c5a0d4c36903520cc6585896a85370de414483691f0a29243658f1104b225aa023c28906d20a6c02383471f0a0cc452485dd12d50cc6023829b0a8e0d1c143819306f20a3457384cf0d020dbc1b687290e46269c528906113820bfc19883691e22081c4a0434786f20a3402382870326134418b868d09a60a6c1b7836d006e18cc1a3872d134a0d7c103823a86bf0c5c1e683691e220bfc75a89bd105e3ab21a3c03706f20c5c34686b30a52195c4cf8a27130a24cc10385ab15510c5e18b8a2f0e46289a18bc72d0e4a293211dc9330e5a24f2023c28d03260a1c1448379008e134411d83170e6624cc3928942862f1a2c0c9836f06da18cc15790208477011c143819309a20a6c2a3828d05120de41b4823b160e2e4211dc66d0d160dbc1b4836d0c6614a439986b9157e081c78882ff136e1c944e140478536011c4d389fd1282064c103823b0b7a3cea11dc3dd079a168c28e866909a9011e14d828d03260a1c144837907ba0f341b4872b068e3e142ee86cb047613544cf80470b46147211dc28906d23e1414d85dd032f19a44ab40478cc20da41af836b040e3c7c7888317034e065c0d487b91c763a140238d43107e1e8c06180930aba08ec3b08537261d0d1e14d8661051a0de43958193095a0a1c14483691f0a1b14493893312fa09dc267847b125e24c4344843508a2204c40c87570eaa152c18b429b851a064c143828906f21a4c14d8ac7068e28ec3958a1f0cd227ca349c36f06d213443498a0d143e1cb451b469386de0db43458347143e1c945b38a3e85370a340c984ad050e0de414d8a3b13461cac38f8665143e28fc267847b1412285421a845110322c1c3aa83168cd30da41b585bd0c5f10bc1da429b851a0b3c144837906d205141a385a31f0a0a6c52489a50d962634476896a85370de41b48289028a0a342d18729134e42144b7428d85120de41b78369051a0a6c2c281450cea2c0a14dc92b13ae19a44f0828906d23e1401b828d03260a1c1b7836d053618bc3198b0717250a6e14381930cd2278426989cb0cce13444e9828d095a1a4c4cb82070e6e27742d5829a8e6f0da4146866913c20a1c0c984d113a61a4c4cb82071e220a2433686f70d720c1c4d6469385120de433c82eb0dee2774359872113c919a614483690cd10a36019828d159918be196862f13c119a63178f848c6300cc00f821a853718c4434428d83260a1c144837906de0da4146829b09a219d437b89d30afa1acc4f287210b6e277214dc28906f227841b48f850d963d32146c28705120de41b78369051a1ac414d8b030af90a3619686b083270a1c1448033003e064c14689e10df60cb410a828d13c20a2437d8953065a265c1b48b0f1616275c0ce820903b50a36144837906d20a34334814513ae2a0c3648f848cd30de414483690d863e143178b0313ad18be2ee8952851b0de43618033003e0a343178b03043118be1bc828906d21b0c7c286c913ba1c6c4f28f8b15be27642d48ac6851b1b0c8ef8ad506f200cc00f8b030435064e143828d032511ee1b6836b08f50a36146866905120d1c1bc83691f0a1b2479186930c5e177458389368d27) (ReplayFast.packedGroup 6 0x2b9c3948b43137a0396190824112d502b61bc8729003e00c40b6831d015a035c0d38ae70c0e189408580fb23b203f414e89bd067604a448c835109fa2a54072412986d20db40a58129095a118a085c16d06f2069c57386070c4a035c18e8729022624640d4833f01ee2694164810b03b106a606b831d02da007c018810314160a7425f89bd0676052c09441a782da007c01881a70c8e477c08141a782da007c0188b1681cb2b5c072868702da0de457386070c4a035c18e872906de0db4256845f20c226f413c833b034e03dc45c82d10252052c48c8b19142e0c84086822b20cd069e06b831d02da007c01889a501f60b240ec87b30f96277c48c811386a2078408940e58d0e0de43038ae70e520da41b68463208e19fc54b89a5142e0c8413b82c903b20cf411587b320d2043c48c80c786a21412056c37906d20dac05680e515ce031c143862f159d031e1bc8729018e069c0d489a4834f0de418e872906d20db40d3428782da0de457386070c4a1ca41ee83cd09ba282c25f83531c1a345414386171cd50a1e0338046847b07ac299422f86d20dac31740e5815a477c0b6829b018e0c741bc872b06d20dac072863f045e391c7348333047a18bc345804706f20dbc1b68aff20c219bc50f855109d639aa11ec31d06f21cac4f7899913d2280481f82c903b211ec45687bb13d61d4c155422f897a12fc33489e881cb02b40b6829b018e039425f85bd13d103960b6829b1cb902b607291df02da0de41b4836b15ce181c31281a9159e10bc1db8533015a1dca0e1c67f08d506a60b683dd079a0da41b6853681cb0c740b683790e520f741e6836906da039426e829b134a069e234867b146e0c84563833d0592081c0e140e586f21cac0d380c70352267c0728a04835319a44f480e51331069e3948369134a03942328a0a81bf22944cd80df115d031e1b48464808f0de41b48289008e05b40d480c7047a0a1c146829b1f0a069c52886c91c9a119418041a7851206a41bc828d055e069c023823d0e3e0d044d38a3b05920c5417588bd01be042c11742eb851206a41bc80c7051a0abc0d38a3b047a269c143804706d200cc00f82df0c8e283c58d80e512fa081c71d42af808e05b40d4828d050e0a6c11e828906f20da44f089971f0a1b2472680df01ca22a432389ca85532bfc4f289e10e3a274a146c28703521a2c023816d07ba0f341b78369003e0db4018866d051a00dc29486330d7205a404a82a901ea35540b88d1c8553390c70e81751a1d0a360d4866d047a011c0b6828911921bea143c23d0352011c0b6801f00620a1a063c23d0352011c0b6801f0062031c143c1030c8e03ea063c28d050e265c4f081a9008e05b4144837906de0da41b6829b0d9a0ccc8308671139612fc063428d8352011c0b6828907ba0f3433686b312721bd41578ac4850f06a4023816d05120f741e68369050e191c26e828d008e05b400f823d006206a4143864702060f341ee84dd06d2269c50780e51c9a12ec5158625068d0a1e143804702da06a411e801f006203ec14d828906d20a361468f8485370f741e6836906da13743388468851b011c18e823d02da0da419c8f4e850f011c0b6823d003e00c407d83cd06d222f44d380df062a390c7148333149e1a7c8648346847b477c0d4c28d05520a1c0d4829b065a09fc33c893883530aa41bc8729050e08f41b4836b15ce2b7c56b81a90b4a28ec5448ace83530aa402381a9138208f41bc8ae7006205b41ee816906d23a540a58b0903c62472154c2870062011c0b683dd035205a411e828906f20dbc1b4836b13ba26b43418279055227841888f8515be196436286c90e4e2b5c4e9864f120e2bac1a88e1b09fa17bc4e78713064218e4115857d13ae1a8429a88651ee63e44422847110b50aa64ee8287006e24e433a867913ae0aa42d5892a85370a1c023816d06d2007c0188331020619dc5ea8938850f00c4023816d07ba06a40b4837906d20a1c4ee89e50e36278414d82eb06060c8c3f54303850e0bac4cb89dd06f2279438d89e1062e011c0b6801f00621334081830885d70de414389dd13ca1c6c19889e085370d7c023428786f2011c0d4823d06d2181c146872313860c0c01b82871e9a0dbc1b4836d0c664c0c3478bdd147e1694522428786620c8c19641a9808e05b4144837906d2007c0188451062e06a430386b905364bfc081832d141626940728315050e0bac72141a986f2114418b804702da0a241b4801f006227744f2871b13c21ae414d92ff132e040c4e5830901ca406431889d70352254a18bc3171b0511461bc836f06da418452784510aba2b9c4ee8ae913c11576023816d05120f741e68369003e00c414d86770206135c37d80950fd61a7c7054451808e05b43128ffa847b011c0b6837908a208f44ee89e10e361c9c4f289d30c4a3fec023816d08a208f44f0837913ba1c6c4f2828906d23e1436586c50d921c9c4e986250c9e241c57584fd0c161572327c9ad02960bb43e8878f030908f6023816d079a007c04a823c8abb078c298423d808e05b41bc845115ce181c3128ffb0aba1144023816d066608f22aec04702da0de42288ae70c0e18942ae829d066a08f6023816d06f2114457386070c4a08f4306924c847b0da43278729137a08f448c464f86d2270411e891c853b0dbc1b68ead053a))) (q (q (ReplayFast.packedGroup 6 0x271c500887d05160d043f0899906aa061418e88dc8357042c4fc89f3040627f40258719138e06ac4ab4203821627e44f489f30b5600dc3a08379138e1c8c5008939130219e41178b5c827718cc299410b8a1e00cc00f80310e86042c0cb91df0276012c4f98999043627f410387590202080c456429d8bd616e42be429b84fe19e432a428f8626253a146c36f06d217ac2c242898d161a3418b42878cda24e213cc36906da15aa13bc677127109ce82c8860845f081c4cc4221925209546a84209946e16a451941eb86de0da41b585b50b3a183c1da41e786d20dac30a86190769078649e85a5126d07661b6836b023a120a03cc079009627820eac33b060a0d520e1c2cb213106d60388dd2835301141bb40e78e3a039a0d3c563237905ae2b982f6826b110427f404b8d86012a097c3d1155504562e681148253102c247411386c6278a063c081076d02b65838937124e0824492404b80f2012c05689d303c2031c1ee83cd138e039426a81a6815b012c03c80ac820f06dc73d404b80f2012c1bc89dd0e4e274c09790b4809701e41bc89dd0e4e274c0638997059a199413b812913ca04bc27084f909fa273c483810f022626b4357830b0096041c4548acf02d621844e584cf026905ae03c89dd059a1a0c09489e50d1a011c1ee836d005a207441188210f6a4d5443d81b5213206a443485551396132c4eb4113821e01e44ee868306f204a44f2836f06da418491685ef0bfa0c8456b834904561f04156884910424ae443089d70cf6272a083c079025227941bc89dd0e4e274c27c89cf09fa241c08784e1018e265c166868304ee0da4025830f1396218440d881d1046168c326935515be163456b404b85c601e4483837913ba1c9c4e980c7132e0b34332804711b20ccc17687cf0f6e10cc0da828f1eb6012c45f40c7825201e44f2837906de0db48ef89dd0cb21c9c4e980c70386418408384fd02d5041e03c836d06de04a44f281c320c226b413c812f23be277432c83790e4e274c06386250d0607644838aeb06a2044c0ea85ef0bfa075c454809706422b5c08382d9068608ac13941d986da0dbc094807913ca070c83091df13ba19641bc872713a6031c0d9816a838701e409791df13ba19641bc872713a6031c1ee83cd0cfe13745678135885e14ca063c07906f204a44f2836906d606144e58acf085e11ec4e781c30c7219f406389d7120e043c1da807913ba0de409489e50b462b1c16b8699103621c42708843026a1c3a0e1c9dd159e11ec4e7868304fe1a341b7836d0a52418435489ad04f208bc2d18b030b6a275c5638ad70a6a0b5c3268e04830b0da41b680f9099e070a097c079025e061483885bd138d061603c812f030a274c0f081d9034d078616f89c70b7a1a9a0d3c997003e00c445481a71396040425c80e31cb9076603c812f030a0f741e684d5034f03944e3418583d201e4097810b13960f741e688d909ba12fc0f588d91396007c01888a901fa2a2a097c379050e1c9c03c89d303c601e414383790e4e274c0ec88a9030a04a403c89e506f2293c9168b4309c213e429285fd120e0c844e781a715ae04241a4822b025d07661bc82870e4e01e44e9812913ca07840f386251ff605aa097c68305b204bc3be9059252641a20d3c36906d601ec1db8ace830b07a40b5c03107ba05ac03c8907135a1abc1b488d906220bb40a587cf0fa21edc3c78185095a12fc4e581a7115208844cb8465059a035c0ec41a7868a09e4094807913ca0de40d38a56850f01e44ee4129825201e41bc82870e362772143c07913c108861b4836d10cd080e0718e3e827727bc08589e882531bfc03c8379055202b633489c680f30de403c86ff0e3e0aa4303866913f901e61bc80ad14a201e45248129147604ec2d185a515be2b5a09dc0ad14a20de403c8a4905a604a451d865b027625fc09a413b815a29441bc807915ce29241698129147611ec50d865b0d064934916891d13820cfc13c810f03521efa09ac5ef0bfa0c8456b822b10c904a603c8379159e01e41bc8ae706d20dac5444079832e01e2085c369003e0db401886470ce21a8c08582dd162101e605680790b7a27f203cc0ad14a204a45219071134e28ec019801f1282086c03c41298b662b7a072c5bd0a3902b605680e5025204ec11081350cd2280209ac47b1686493406386a90cd2065c2f7892d13d227cc4f589b10bfa198c21a8279026a27d209dc3790e5604ea094c0ad01ca0de4395812902772bfc101813b032e287a101c5bd13dd04ee2a389330066007c8388adf0436267c03c8a20825302b40728129032e0c6c334813b0b4616cc1018989126e0b3c47691df1345080e33085dd040508861b4836d0ce2042c5a68462840724b44c089f5059e089410285350f3d04ee056812901ca065c334903f20e2147409d831b140224b44c0899915be0b3c47685a713e904ee5048915116a24dc4d18109040604ea0cbc5b70b0504a6056819701c9042e1b4836d099e1942072c3790e5223c457386070216246409480e5137a1aec527834f09f21c441908a170bfa043c56b822b12d6181c39490cf06522694164867304062b1a072c3790e5203941bc41a7835217f40d341a984420de41b7836b0b42069e56b822b064104a61bc836f06d61a1c3448ad7142e17f42d084f9057e1c52085c3790c0e) (ReplayFast.packedGroup 6 0x205a0cfc06507fa0d8c43b87db1012151c943419d807e00ec0298e28832f1f6c52586670b21064e1fe83631815061601c803f1a5905ce761820d1c6d05be3fb8eda82c30ff443b88f707fa21dc81187db14960a14403880b0cce113c29a87f10eba156c96286c71082043416a878482970ff443b87db14960a14403880b0cce14d411487f10eba156c2c888fd0d8e20ec086827282931b2428b8e75085505160318403007a460c5998429255a08c411a8809100e42ec3d4900d013a04241a4874903e209642e292c90bc6178435786610a96216c1b28015087248e209dc26d12ea4592096c1b3039a45fc73d412780c6100c403880b201a1d7404f809d25ce47a41358269021228b2085c07b08462fea07dc42303fe3b8a078c0a7191e326a073c3ed03161372071c219042e07e433f865481bf007c066805b0069031e13d827d0e8d02b617e82f9063d028e0db840d02ee47e203cc1591959012e2e791c3072d011e33d91148067454c403402da21e1302013c49f0c09005e20883e907460e6c00b8398803f0dac1b4804b003e16f42c7401f80f2012c013804703d6028c4b3802706d23e14019801f005a031a051c04b06d20dac0518431150d028e02584310146009c1b48033003e0dac05683b9043202bc47740c78432009c1b4825d018e096478840c7879a007c0138369161602540ce825903b502b6013861f008d028e2c480c703c100b602585b9005901e6025802703ce011a013c36906d6012c21883b5004e187c03c4081807e2cca018d35f1a32201a016c3690215009e01384310095009e36183dd079a0da4019801f005a0f54018836b0096039c01380a306f20c5c14485bd032e039406f8037077241c410d8081015a052408081450a9a17e478b8f5b02c238e206fc2810d7205ba063c2090b56169c52040a380960da41b5861f0769009e02580e7004e028c0718031018e007c13c80fd079a025433c827f07ba0dbc019836d0e8219a4093837901e205cc06f8219054a0a8c19582b702d218cc70681e3027604b439188b9137a25ac07d8a36825b270c4608973147e03ee0a580e1040a3862071c0270062028c02580c7003e09e407e83cd012a19e407388d91152254c4e580e101c60de48dd80fa824f0dbc1b4829c81f700cc00f836b1cae394c6898a070ef6037c1028e3e81c700c4063801f04f203f433c827f06de0db41b5873f13ba038c4e7869108fe1b6c15a82a081c722a408688d90e32272c070862881bf250c49e87231255009e01380a389a207a43a08532804f012c0638369003e00c41b5802701f6028c35c8d1b11c2234446c889d0cd606ac16481c301c61eec3a9818500f6049c09688c50c92238a051c3690062007c07d8d1b01be009c35c8639065e1ac414680a28277246448387231241009e14a804b06d20dac1db80e702de1d041bc80f1004e04ec02583dd079a007c01683d50062020407d81930bd602540a4832f0d6202b42898b8f0a99064e018801f0096020407d80e702de1d041bc80f1004e4bfc06f832f13a2028a0b9ca1114161c8c4e540a38066007c10d8149015a38e2013c13b004e0de4140836f06da0bec17c82c30db5009e140816f0276039c36183cd06de007c1b6802707aa00c407880950d620bec17c82c3069a14a42fc8633014619dc33a80dd020602b40b98d4b02c2342a09dc74107ba00c40b281e30366143c09d86370d1e039c1ef83d506d61804358828d015a2ec45cb8b9d192e07fc586413b87ba234c018816503c60dbc1b6813b07ba2a9a0b7c68b0cda14a20a4c307135a0a3c4ca40e7832605242d1868d0d66039c02583dd079a00dc39a85b90b7a14a413b86b106f202b432b816f03b21bec86784d7033e07541838979155226f20cfc16d06d63c4c7ad8ce51d66067c6a041d982de1a3435980e7009605242dc80ad0e6a0de435880370b7a168c1b7836d05fa18cc0ec8f2d07ba009c1ea836b0a2e14547a18f291d76107443b93831b9d07664af899f126641e4513416f8d1a1acc0738735006e0dbc1b681d90c6605bc0f4853282df18940b7832e83b30f540138ffd01461a3435980e7009605242dc80ad0d621cd40c985a3003e1bec86784d107ea077c18f8d4083ab08ec49541ab862a0bfc46a41938c2e05220c2c36b06d20eda063c36906d6031a0b0c44f233a145c2254149955e012a0a2cf3b06d6029c05780dd1a9e35146858d4707fa262a085c14503261ac2078c8f911e21c8c46c40e786de0db414d404b809627bc4e380e713f21cb4169837901e21cd44fe810b0fba21d4546410b8066007c013803103aa0a9c7fa89b105fa0c7448586bb02c22372078c9c713de039c4fc872d06f21d14500834113de27e4396837905a600dc1b7836906b61f7443a87a1260227a433b80f10d22180c30f857d021503c63ec88870fba21d44fc89eb09ce189c34b40e7938e03c4500872501ce0de439e81ab13f903c601b8739050e01e2073c72506f21cf44fe80e7111a1f8454c82cf1259039e07880e709c2139c48581d913d5042e4fc892d13e6255c3168980809724b408589f905ae05240c289fd0096196438c873b138e28041a0869710fa1f841aa81ab8636255a0c2c0370e8219d41bc893914021c8c4e34149821627e44f981ab029209e44fe414985ae00cc00f80270062012c38c873b0292)) (q (ReplayFast.packedGroup 6 0x3aa08fc01f023d076e00f8b8c8387007c10841bb803e23fa0d7c01f0d6906ae00f9028834b007c812419f803e0f9a01ac01f006905ce8ee8ef4827704ec089886f1da9054e0a781af1cf504ee00a8113027605cc76e413b9daa044c0a9813b030b1bcc0ab413b8c12044c0a9819f16be029c0c281a5027606aa0d2c1a5116d061602283fd1496061430d8bfd1b8e36f49ab8d9083573b0c5fe8db4833f18240cf4157929249fa0a9ced502a6005408981730c12055a0d2c5470ef5055e0d28b5f009e055c2d18ccb08461dec2a38217044e06aa0abc1a516be33940b685a3009e332c2d1804f008a0ff4211877b1496281c2a38447003a055c0d5c3b514e5069600a851b16a5067e00a842301e2326c6288bfd03bd06360e68e7a830b3c042278e3682a73b5408981531d7105ce5ad8c9882a7054c00a8c8b04c22d4a0a9cb5f027715543bd411381f634ca086ccdd2545042e45b83730f3503ee057803c812b10a440490bb12b901fe857880680af06ec4bb403d99260056771801524da3bcc306819f0c1a025400a803d1dc601941fe836301f612b405280571dee4a8c1ba851f20460a1440488071016080411882350d0e40343f8875d258a01f40868dbb255a48f408980c70e8e09c421b815309da1ab424b405784c6042c05b92a302b245ec02b807f1b71042e5c48b8b028a371207dc095002a00f4771806507fa0d8c07d82591dee25ec95183750a3e408c1428809100e202c330854b046208d434387f10eba4b1403e810d02164ab408980c704e210dc10f410b87fa0d8c6de818d1b71025604a801503fa3b8c604810b1a76054492e410b8c120054771813b021605cc5b985af1a7105ce5d98d3c82773b8c00a8423176634ba095c255027501fe01e806507fa0d8c404880710161f9c80687f1018e1d7480a923d0d6e4b1403f822b0692043c3438235055a1f24410884b025617c43e1843709da11ca095cedf0fae0dda04ac095002a00f4771812b23de3c1a095c6091dee2dcc779410b9b822dcc6e24095812a3b8a06dc0a51b7502563068877100e40340528dbb24663bda00acee3012a21dc404876305ce005469940958386061406d807b0846025489b8ef4812b0764771801500ca108c03d80db030a070c09587f702160252095cbfb1e0d042e69e8f0d1b620fbc0b940959dfa1fdc78040158386036c02e83f1012a02940c28ee300ca0ff41b1807b0846076c43b8809217604ac085878112e249240d28e7b0a8e06ac9718a790b8a48e42f0815304ba08fc00a803b1c4d06ae0d58db682573b8c0ed8285030a070c06d83f1014a017404a812b0b160ff443b88070fe24b1440490bb0d0e0d8c0c692e314f20d2408781e10a8e171491c895d13b6177c21b848b091a1b3c73d81b90a4e1e4c5b5863483c33b8c43b880921760ff41b1807b08461ec491c895d091a078c942418da17648e44ae848d03c636da085cee3014a042c0ed83fd10ee201c3f892c508de20240328363084636f453c85c5247206cc24284ed1df6106c6a992030a1904ae142868702da0ff41b1812b034a1b8c0c683c883b7042c0ecc6091de9042e77181850386036c02e80a507e2025408581d900ca0ff41b18877101242ec0ed87f703c2151c2e281e70bc23c0412e87811da1079e85d895d24723b4424681e38a4e39ea0f0c18501b601ec211924883b70a143438877100e0d8c784812b034a06342248efc83b3019478387f71e19042e0c281c30216036a095c877100e40345c18dc11c664054095923c83873b8c0c28f3b00ca070c69487f71d86497430481508387061479d80db1dc60ff41b1807b0846070c0528db50c1221dc53c8da11012007c76083f1010a48e424284ed1d7a106c1f385d3249245c41dd874a838701943fb8ec2830b18340c2819f80f6108c05e80fb81f63bda0c2c0db1dc63ae405288950b46183443b82850d0e06146dd819d90d621da095c03b025506165c48dc51c6e00ec093412b850a08ac8118b3305aa28e206dcee300ca036c09581851db634b492e87f71dbe097c3048edc830b04ac06d81851dc607543b6886f1a7104ae76a80db0c2e03a677a886f1a65036e77180e901b604ac0ce8edd1d6a3b6c3c080531d8e38a401d825d24d106761fe803f1dea0fe4779412b81b63b8c2d18053014a04ac5b88b6f1c5236e401d812710ed04ae06d8eb900aa25c473d8ee3007e01541fe836310ee0a143ed8a4b033e075440486870aae152413e80c3138a48e206dcee301d23ae403283fd06c6108c43b8809100e04ac06d8ed71dba3b6c3fb8edf0b8a48e44ed84851db2106c0528db925a2184429940db8eda036a095ceb90b46036c76b812b1db905be0dc84890f22207c239412b96de168c43b8807201a202485d82850d0e0ff41b180a51b72257491c8127247a3b1c242848d007606cc73d8ad31c51036e1fe8877100e1fc4962880b0eba0a1402a806506c600fc3ed8a4b0d8e408c2a382d5021a08a410c823903de1e943a980db025503a600f85d9010a3b8c03281c3033a014c0ea8eb51c5201541fb80a512e205b46dc8e7b0186272476c80e91dbe185c0b741d587fa1f6c52588770eda0a1481185350cce202c114875d0f3e0b5436341c38bb23b8c032861703861db43fb86091dbd070e77e8edb02c300fc0b041ab8b8a09742f041298252) (ReplayFast.packedGroup 6 0x43c14583fd06c620244038763201a48f40d9815d02761d8c12f89f124720244242816d2292320a09dc8090ec6055c131828b021e0ff41b18c710006097c2e28a9d18ca0244101800502da04ec63941578c12055a089c00302260224644415d80822a720abc28b19ad0536635818118e1042604481088297335c094c617226d044e3b192c718ee2b640018c890212079c7b14109819a00dc02e8299053a284c2b492b680071e243b18177091a495c3d78091048a000c0ae40d9990605dc523406ba502043c03582e7025103261fe80c78852019608790a9228e00e403283fd06c62024403880b201a1fc4063875d202a48f408992c50d3a01f4112810906920b54121823f0f8e1d1c21b814d01b20322094c14b02523e120a5c6170c1201ac0948f8325423e1a094c10f10de0a54035c271021e04a404b80dd021e04a4204816d012e01ac145818502ae077c5fe8609196a05ec0ba8c7905c2320a094c12905162d04087412980d6043c5a9810f05160614304895904b62a8c62a406b83aa052c0358f7f021e025c06e810f0bb2083c094406b81e201ac087814b055a05b41fe816119221d74957416180d6064c08781d502960ab40be81611a62393a035c10f03aa052c156817d030205841c483fd002a01ac1468bb7176a14449af91fb100e34fc4054193821e07540a582ad02fa05b40b0838907fa005401c80f103fa065c59d8b370c120a845fe80c5024e09ec5d7416187fa043c01c806b06c610246ac82af046e1fc4063811302c223ec0c98359051206e20a5c1d500d6025c145810f029632e406e81df0fee1824671414b83aa0a2c65b80970516043c2048889030203740ef82a50c1232d40a58c78846f043c3f28807269612ec5e541d5846e043c4378269008a0752134c2c9051609a462e42c9821e21bc131816181e207f40b042858152316a0cbc10f01e20ff43748c910eba202c86c84268297043c022816d051603c41c48177002a099c3f787e90ebe202c648935f190611b4669412980ca043c02280f103fa0ff41b1842914961dec142876d100e301c3338687032e14d43f8814b02524c92157c74d09764312156c87f021d0aae12f89108553368c0be8e06854f096c48842a587fa4a8c40487f70002292c25a8bae85433e3c0be8e50853b22ac8af88ce83cf06040f341e3878a118422c91d107de15e40f1429b9156457a146c18102fa05dc7af8b551c850a2627481a885030fcc1d4426b88be48620d2c49907da02240d2899d0889082622e911b23724ad20cec6cf0a9e177a087c877021e0a04144819d071200541048807201a1fc491e9311036611bc8958d78821f21dc1048d77051a0a041fe83631012201c80687f1202a48f4988826b021d0a26146820907fa0d8c134828919f50a1e143930d100e40343f8923d09da4c42143c4e509c60a1a14ac03f03ab03c40fe81d4851b0a540ce422b8f0e017498b89bb24ed05be28886ea821f043c2e2923924ae08c40b7419d84562a8c104819d19f5059e0c482f102cd09de22a83c48403174410042278b9e26ea078c27701e2089a13bc27724da0a3214ac209051f18246be428d81e20824620828b87120952143cb13247903c61438277254203c4146828703ea4972143c287051609dc5fe80f1051b182479f428b85160a1c07883fd1e723cf40fa88771222060c404800502da053c09d8e88851709dc1438bfd01e23cfc14586091e790a2e1fe8363051321dc53c85c51b422684404428781e205ca13ec52b0df909e624d84dc84ef09f410482771a92185c143827904ee08246be8aed15e20512143c27705030e2400a820904ff02a467d427d841209dc6bd4279871209dc00a8209016a310213bc0f104f209da13dc4b1084d09e61c4801504f23cec5cf8ba31596097c30b8f3c84f302d465142778712005407880a91b9909ce28b864284e30e2412a8cb684c70e2411d826284d30e2411d42638712316c12ac0b5002908de1c48237002908ee0548014846f02a46ef4235a01a2db2118d2d70d5508be28a8cda845708246bf4229a17e4d7a113c2091a91087e7f488631fb506e680687f10371086e24c841b16f62672108c03f046d01fe03f935e837348f480a84df26220d24115810f0372211c3c841a383461c0a106c485033d08261c4820781620052102c0d10fa9080e202935e83ff106c0ff42018946067a0ffc4a30baa067a0f8c3c719a5065e01f83fd204608a40cb417396d237320a5c03f0296408a0a9c52701fd04ee40488070f524034964923d05c61b4a089c6870d120e2a07dc0af1aed00f69198ce2802b3b8c00a813b07fa0d8c07d8b77007a029c0898d3303e218240ff817307da1e1c100887714f23684404876304be053c91c81530306495473d84ed166238c40b6923701a60692100c015007a029c0ec81f083cf096c048417387fa0d8c77a8877101242ec0f3817283ff0ff41b18dc310ee097c40489110306053c020816d1cf62d246c841f19de636ec5fe8ef683df0fb41e2857908aa49e42f686dd01c5079e12f923920b612dc0c141738ec6097c0a992551c5d044e07d8d331d7203c6021825724b50056306813b03ce005421180f1022605cc6dd824d1ded07ae28b931c83cf005421180f101f602f20f1c6df0bd90786347868b0b7d007e00f849c8223007c08840eb803e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c1f8808510f20b240ff804682a739ec0a984031b75054e04a81528487187c37d4033806605260588ed480af097402b40338066357a032c26114fd00ce65b8033064a019479085af1bbd04ce12b8a7e80cb0c9401980650c12378c79282830c2e3e4a032cb0b1f0a42a43b18809029204cc7c340338066357c0328cb6818b170c8724065864a01947a681810646451a032c3250486182459690a90ed21d8c8358809018a06040328f6284873d540c080c4826718447c440c5a28e1d8c404876920d6214c06286090c363e62062cf8500cb29ac4ae8dd48067031401b84ad006630f4696895b033215dc35c80a919f20a2c2018063158218246b3826d25564a8a019c065006632346dc8133167e3b7a099cdb90806323430483291db900ce4ad86c30aee0b8c099824318ae3204201817705de32ec30486e9197a32fc2e5803311350bbe2e2825f240a0014873424384864a8c40488070ec640342f2831a826700f4256846d119e04cc7b88447021d090e4ad85770d7212b4121828b8ada15c430f86f48267016404488cf019a25b4177824f14be04ca121c57705c6066406b82430c122b02121cbe117be378c74b840302ee17943b0900d22a60a2c121806e80cb01940548c8c80cb0a6401c832b015201942b682171dba151c12f8a2880cb005403985ef0072016421192a310121d8c06380650b0e0af2195c03901523b7c3048edd04be2a743b188090292184477040c5818a357a194c25f14fd0c960548ed486471d840c9d00d232e377a062ced5015203140c98e4f1b2e31b4190c25f0ffd064e0c984031bbd064e97892c6818b12b406281931c160c820c9c0a9032605f46cb8b3f18d903163048edf1ca24b1c0548763018a378a190cc8d063b1dfc8a3419383261dfc963431b9902465c6d341939b2e280c636406d8532233c0c7819300da0e5c46682ef0dde0cda0c9c29903250c5e0d084992192148420d8b7b0c650b3e1d380711c1201d431182ce862b0ffc7ee430187fe0c02189c797104a251211ac517046901de03b811b049d0c4601e8f26861f100c1ff8cfe86171bec45586f4861300f46f34307857e4662182c3ed11ca4c5a181c03d1f3d0b461f7805123ba0e9c1c986d500e215d4233843b05a20f6c1cd430188062dd217fc80925450bf696a92a285f3171416c8a9c85ef1a3c1cf42ed87b614e470442eb807e460a173c00123410b8601e8fa285bf144477f42dd8c6e191216cc00704610b5e01e8d6a85a72ae436b4205975a0812168c071087e10ec0da8034859f0f2c1c942cd823627b408142cba1fa1fd2164c3a50b2a105c58e8878823f4dcc08f4025804a226420c8a62855f17a41be8de4853f15e414f4221844224a46ad40c181821e5a156c3bf10550a9619283190e6104ae031812a8543018c13692f8853b01245254185830a4134044819e849714741e241c592a2286206cc08b01b10536125814c825b0714096422185fa088213dc40704f508de81e823683c730bc0f140478d22011a073c49f01cd0a56250920e83cf17540f340df8112037a113c567044d0a3602e8d0c851700e457742898aa20d62143c0370a9909ee1b18b7c84e30d843d5426992a217d2012c3a50049098e44283aa825f0e9c09742459ebe0f1c7ad423f8dba1bcc896822b056e171a105c4d514b2082a11bd071042d012601f8049008a30ca11ac5111b19087e1ff92f32615083e01481008407033432041e7894626d20eac691120906e60668164834b4c6408041979ece06940cb8d86834b06040ba8eb082cb23340b2419782f2349a0c9c0cd00b22d9408141858d7e0bd2087c10f26bd05be77885111ddd05860318cfa82bb201c11a918282af320c0bb931c8297010c2018522811f095c021808f0ed21eb48bb83c1218504ee015848082270fbc02686d4821f2024413816e81e303d45298d948193127c1c1837f0036134c41c40c78f5e39ea035c4ab033d019604480cd006901360449229033d00f6087803d1a6200f40269281019101361c48015265a03c4035813b0516108c1c48129009a3f545518df8809b00f41fe804d2502031a026c03d07fa043c01c8363009a044c156404d80d60a2c08780f108460e24026818100ca052c64384951ec5052e0328389002a01ac14580f1084632849964065821e01340be8389002a019430b80a91b450196087804d02fa01941c4806b051603c42118bfb007a39c49508e6e80cb019401e810f055a0d8c1fe80390227097c2e28a9d21862d643b04065871200f41fe810f002a00e409d928100ca1ebc213935f0a2e1824089413b87120054304932c8227087c753404d855a00f6035828b01e2108c1c4803d18ea0134145813b02260134131810f051620243b1824d02ba31e2089c389084603c4145806b029600f61b183fd021e0a2c131811302ae20243b181610079055e026828b02774a8c66c4113821e098c062806b051603c41fe842306c60e2409d811319c104ee8df8617077500f602682630516043c40488070ec6403409d92c7007904ee131804d051648cc63c404d90ee01ac078813b02ae043c1458423071220243b1815d18ea098c40387f1262211bc404876300d603c409d878702ae025c087804d05160ff41b18aad13e248e46328287034a31ca0b0c25f13e202440b68b49190504ee43b815704c6) (ReplayFast.packedGroup 6 0x2b630d8ef880d735e49638e3080af12b40b7895100d6109c404876300ae34ea035c05b083201cc4a8808707de185c0f180ad21c601ac0eb82bf027600d408d80ef074102b6871818f0392037a03cc0790159037e20c80731ff2037c0dc931b07420e942c34079815201e40628d3281df167c29f84ab238501361f78575009902b605480ad01de438c95181b3095a05fc20085cb100e454473d406b858a04741d0859f0a7e01aa077c0a9095a05fc0d8842321c607340e5816f0a5e296c0778ef50832254404384ad07de02fc0b491c30036034c2e891d1244e0e1c223867f267a298412240ef91ce072c0e684010bde1214254871714da17cc93840bf85ea1af40c240ad815201cc4a88087095a016c0b181ad03e602b41d284c5020a4c6c7b180bf21c60bcc07e8035026203bc18f41318b620e1207ec501026a164c02d84c5005e08b407e816b22be0f4412186c0817f108c0b7852f14cd02b625680a902c606b402d8073010e17bc0e290e30366050c01a80bf015a3d8c69d8e7b04b604c2056c08700e6016c01a84ad035a10644a8877901de01e41f782010159050e02d841900e62544043802f0b0e4dcc1d0813501fa0dec1be819f0a86076c01781cf242e050c0fb91ce83b70acc4b081fa81fb03f416d8bc31099012e1f782010ef2012c8af41c5895a07cc0d6805b083201cc04384010bde108c0b7852f03d6239c01a811b084e0e844048763228e438c0658a5b057e0d442cf853f14da12ac8e185f3046236220dcc05b137e116423e416380b602a42f784ad037205b40b184c5135634ea0b1cff9019a01cc06f805b0832161c9b983a1137e0dec22c847d058207240ed8162837317bc20080a900e6037c0dc81c5074a0414116850b0ae603e410b41c582a601cc06f840101520334256816f084e20243b19147041a01cc06f85ef0832100425680a902de07dc0e280df0b0e0e8406682b505620a5c23e92630c96129c94781e0841b17bc20c8401095a05bc2138809104e01cc4a88087045234ec1f78101088e118422c84c323a20832080c05b1a0a14f414f8bc3020108a615a82b30bad06e603980df00b625447fc81eb074a041498d8597045a15044df82cd052e118488e81b883d712b40b7805b083201cc2c383a1084e26fc40484470ec60f1c8a38d3683c3161c1d0842708de202440387631006451c27a8d88801b003459f81a2834f4adc0ea41a3816236ea0aec3c71b7d04ce22c870c801b003403e4125919a459a006c00d00f2060418e410f880204cc6e4400d884602f4006879500f90036006807d967e33ea006c5cb024a0514200803702ba2cfc6fe842914fe202440582570ec61d742f292c700fa15e430d911304960034087841502ce07540f18d8e821f367c58f81e2801b12b421184e10a2208c4296800d143a28942d5878c80fb0fbc01c8b0d1b4a364c23688ab00b6068c118800d00fa048486e844722be043c2e78565248d057620084ad02ba10a440488070ec640342f29147232e36cc59381090551068e0998dd0824b051401b84ad024a185c0aecd7d1bfe16bc79e4145847605740a2803d02fb09346f34145828a057600a803d016235aa0a2c03d084600dc00a817d07760b848df92a310121d8c0ae92a310121d8c8a38181007a108c1dd91bf0bca05141f7805b09260e042b28459034611b47af8bed0535068e01e8de7084617bc27084210aea0fbc01e803900c6028c0a281a3009b474402641a3972e0d5c5f7417d8c2e0b820aed2c71b3238f41ab8e54828b3a6c74383571b51007600e814510ad054e0e690e2828b00740548123028a054c0528d3282a700e4871815d02fa39ec0bb81530c223be20bec1cd1de1057601c82291539051611d801c824702a40ec4057807212b48a392c7018e38d402b81091355015e0a890a8803b00cc02b817d003a30640918d7e824b05ac1e881a70ae60e940f0850b0796321c10b91130b020e6c33f911482470c846bf8fe7183a025430d8fea803b007409186090c22304460a80951fd1048e190801c812b00e4201851710a647ec9b2815c803b049402b8095051e0074091860d15ee2bec0a28f3a82470d5c6a4401d8c12184400e403b9af24c2c690401d884612b42968235080610a4403900d1012209c01b85c5024600ec0d1801d1af20b649858a7d0bb62ccc0708d068247100c091403b8806018c2148807201a02740d9818903da0484946803b05b2345c57a8108834736349858d26812b182402b8d7d024a015c04a860d1af5059e0e084a50d3e36b40b380d322ae172204ac03706ae35243088609012900764ad8577003a1ae40cec2c305f502569718403012a355c2e28af3080610a44048789217612b46c0801d0d92344c2f185df0482151c41a85c91a4105f6019812500ae05f200ec19912b60a642bb86b90dea18f431d8461003a1fea0bec2611c0233ec0be860d1bf905f609b803906520f040be8dcd21ca00e46cd8dd71062256a0bec17d02a6184470141538a2e1b2415681ea824b015c5584123812a355a02bc0b10516054c01b8dbb0246100c71681a300ae01e2091cef7002a0974779803b080612349718b33230610a41128123024a202485d8789106a2de42e29239033a0d9c1b28b8682a7054c145c1d91ded0a0e6e186091b89098670086091bfd09761d287b10ac2)) (q (ReplayFast.packedGroup 6 0x6620a84990032026c76183571e11026e03184150932006404d80391196088451e409b9fde026c7a24019874a15bc00c8fe682772cfc7ea411981de046419080ee80330fb42628899003249e40cf412d83821e0a07cc05d03dd00b6001802d05ae03e4184803d023b09347d240f9807a379c18182d701f200f42118fad1f5e04a42d78f2a81f300f407c8fa5060206f421540f98a2a3e8c30d8fa6805b000c01b80f9005904663ca8e0081fb0fb422e912d17f2137207cc0ef06020ca2077ccfb167e35fa064c69105ed02760b690c1228d00b6016809d060210a4403900d1fce0a846ff409d813a108c05e86f307de0c040d0861b06724ba4064803901de143c98e842b1012201c3b1900d215203e413b87870af2444c08140f983421bcc07380f5003e2f14037826d04ae390200fc3ef21a211748968cb11bca0abc00f819c81df0fbc096880c81cf2d8414082f108b6115415182b7244e2d2a064c1a10de603e41f7850f0286126c26d409d813a0c0421184291012201c3b1900d228e05b405e84230c36046430d811c813b33f459f8d84805b00b46be8f6300720c04153402d819200b4211809d0179019621180fd00ca057a04ec0390602108c073809d0c3603ba078c45d033644b4824801d227215d42b2911b0046075204ec03907de4c74215816d1012201c4058763201a1d74854813b23e209dc3c383c50af203c48898063013a47a408181b3024213340f6413b81ea05b41f789e708ba44b400e85750aca008c2f5813a81cf00e418084230316127c55a80e701df0a9c0af40e78316127c5b0808900720c0498e842b10121d8c85480ef00ba46fc2bc911301ce20e42f3802f256a08741c8823e81cf0fbc073845b08aa040a077c9e701de08840bd810e805b032401c8301005a05bc98e893f167e09ba016c0c9005a00e4180842308522444404880f0ec620b48a3894d0b36186c0cb8701023204ae15280fe820717b441b81d523a100b6211802d0c360462016c617005903266bb80c901f204ac30b81028257017430d814303dd040e18081031ebe362c67f812b1a9904ee26e8cb101db075488d40c9956235dc24f83ef03162ad406880f90a1e20bc20984550dba20e423e8023005e04ec06480ed02872bd428a8b0481db115422d849f011249e432a92b5072203b209dd22706fa0bda098c49b09a904b61f784db09b20f5c24d837d0add047618084230a5a37e403187fd23f504267538dff1cc62fc47ed41039a4235ec6a484f319f503f676285151d7903be01c8643167e0882016c039123e4c7421590c302da201c80680ef005a0f1416e8b2b190a0f142bc8063013a06cc93189690cfe0592016c5790112016c066801d049e2584101861b095200b2077c25b01dd03e62168807201a33ec1508d7e81df376478b83571ed1037e0b08992801b29548ab84610596457a001c00d000601e206cc03d198501e601e8cc0806709b43cb40038066003400180a9192500a6601841900e608a42bc89608007006c21180bd006e000c03c80291882336462d84170806335c06c80df01ca202421585170c22336a072c14f1905037e0b388631946010c132827319b5036666b8cd300ff4d7c404876305f101e60148cad1882388466b40298c123362001c003003702c46494003806e310421180bd00f200a406c801b000601fc200842710121d8c9638c6e8007000c03fc5170c36336a001c41500fe1004001407f83c60a642bc81a68007055c2158007008620240018c7c8037105404484a50d3e06240e08dad0036034c03f80d999ae093462d407fa3860d748e8834b0bce19fc19c407980fe00a403c8cd3080203649b28c4e81b3100403540c5995202b62e582b880f301e4491807f0802055c2158007011f471c403407f8a22334a03ccc5b00f209341368ad919ce0424288808f195101e6200861b122e334c035c42b00af201c025d00d04da4e2c46f40298052012c620840118de4b1c3b08c83116232b2025c0291882012c66b8cad07de015c31585c1080231bc0208c5b04da2ffa02bc4ad029a10046698511078e4d9498e844700860f146344029884600a405e404b818a32b2014c029188203141268c548053015c66b84ad005246fc62080d90ea21dfc048402980b610042568c4101b200a4035807901f20df4951818310121d8c046800700fe186c025407f805608743a84079882a016c0ee81e903ca27ec3bc8009041d01ae0f892a3088e20241e28763011a010c6538c5300fe31f2014c06b082a01e43868d05003a008c01481d506b901e6035837d095a036460184010c360394951818310121d8c04680070096003c46388f2809710541f784ad04021be445d85ed0096170492b8ab280d712b406c840103e2111c1e287510305015e66b8187019a11b400e8447188232b46698181078d00b637c88ba803b016c68282db053e040a006c033003a00340528033003a00340a2803700f200b402b800d028a02a487181cd254639ec40487630f1217940968d08805b0034054806b001a02a40168517015a3bd2016c145001a015c01b80a9083225440438ef5095a1de40258447090a490445d86c3005a4a8a02bc00d0152015c035c7951a65015e0a2800d015210042f7805701523bd425680a902de100487181b3254620244038763100601ac24384f70e02) (ReplayFast.packedGroup 6 0x75c0e181a48047310404b8609151e025c3068cd5026e05ca00fccd1003e310462d86090806335c01180410555008e3048c6f00ca335c2018022803f316c6688c410c12007c6378cd7008200ea00fc60d0c12007c53587bd16c22024403802515b2322467380cf26523d8a012cb6100c1007e3048cd5194604dc66b401d801a00741428c92803b00dc006800319a2007c6498cd918820074012802919ae010403b87870af209dc30d8a6b1012203c3b1885f011a05ec042809b16ae2d2c2e0803315b9026e7b385cb006502165688b4b1ebd01de020840319a601dc98e864302da03d43a886f3066a039c19c40778c3608ba014c4150052026c465875124aa1da43d69165194500a60208403018a29ac51e880904b61d8c7b18a3102ce3222012c40318ee172c1368a6b101e228c42f825b0bf6186c6358c7b11961c04639401f801a31041268cd8801709b42e1840325464ab4404880700161ea4806898304a60554050401d803a009400f8077193247c40148c5080ef117420a8c9918b6021c4a88778804b007400f8c37004a44b42a3912318b6032c0b6825f10a2060c1ff8ce8804b04cc24c84150bb244b42a3912308ba00940438951256a170429d825f01de1784287910c804b318412f8850803f0a1400ecc93004a2d840cd87bd003a01dc04286f3003e4ba2042d1f10f7a2d8420180f10ea2143c86184270086201c64e8c7d2652329a03bccf11912339c0db826d100100763de819b225a11745528c49028615d42b2801d2236046c5cc402588060094620802300cb0644169406188060392012c40316c23104011ca6b01ca2022006c00d040e0034012800300460522017c98f013d008e01180b103b1008e1f8802f01620194011819523c63ae2011c037004602c406d402381623ae41f891e30f0e100c0588417010a39ec2148807201a04e403081b3121212646d68bcf099211d414a850d004617fc1d0406581621834052806506ae3bca032c4f11b81009600680a5004a0032030d30b1de100be0588eee804b02c477b8b3f1b75006659f8df8801b00bc192802f0152005400c802f0152076400c802f21c625447ff8073006e000c01280a9083e021c006806106520ffc7ec813707fe3ce43c38065026a21b488d406182de1fb4216400da1c6254420f80870c12073400684991212170403080658072097c54e8e750ec61b0c40488c3220d018653f842910121d8c85d914702da03f44ff400da1c607340d989511ffe021c01c8329077e3f4409b8e7b1d762af454e8e2f0ec604cc404815b03fe0032017c02f1bbe0064012802f0c120c847c2402f80060064012802f007a00e42118609060601841dd80651bda37bc09b8dcb1842151c2e2825f24bd019601e860906423e8a030c60d003100be21180bd006e182401780651bfe1824306809d1fc200e4030805d182e1ffc12d8f630342033c30881090da2022424f80d1037e01dc1638b3302420a4a030c0630c123cf40fa8060813b18246ff85210139019601b802f00ca0c8412f8a7f07fe37ea067c9650dc2256a032c3ed082e00e424c8521038e2dec03280cf0f0e171412f8a9d21ce1da4361906b2192104c88384d50bc2068482683e508aa151c0f38aa10455033e09b8dcd013b100c9bb40658c1a0c846fe403b84be28f2017c6091fa600e412f8a3d1bf1009600180191abe00b416b8d33006e35dc012830f0c1a105c1f68d7b0852201c405900d0eba037c01d8089093e4ad42ea85d3005e4b4c0d9813919f500be011802f01a60754146403b807633ea012c41707da12643de852116f600940d090c90f9a1bc422a899d062e43f4010802b0b3221b42a2875b073900961478025080609fa012c429101242ec3088d8113aa355a00cc019064a009202fc3f3083201cc043849908ea08040cf85cf23a2438c37684fb023a082c0d580d504d6011c6fa821700bd009600c80251f0d009e2009376804b00649518193100d006600c823b0032000c01b878b021e009409d802d023202a44a880f90052019418a80270c36243a032c08700e610644a880f9019e1004013850f0c3601941f686f30261009e211808700e610644a880cf0202186c298809d004d04064a88419010e04a408293072332438c1628986819f0fb422d845524f206ec95a8565098e040a065c41900e6438c02d845d137e229c06583a08053254420c8073010e016c22e912d196615d42b281bb019e00d4014810082870fb437981a104f104ee1f689510832021c2708499256a00b408c82010b9e49e48718779087a06cc0e881cd023a1c4498d85030a1e04a41df84011cca2af455b4129878a00e4861842710121d8c8a3816d01ea17a459789e6823b126423a84fb03761bb426a4025810e2544012811981523bd2087c02d01521e5477b40cba25a0c1c06540ef87da29540d784d4805b02a46994019800600640168309007a03bc0878fa5007a108c08c81291f45046601e85af1e4d043e01e8063084635c46b78129054235143b8875d2062185c6b640ef807a047401e80631c5635c2016c03d1f562cfc6f44019805a000c01b80ef023200646fc8e010072105421184011bfe2444087809b0179043e08788cb1b75043e12d810e8033000c016811901de105401b813b09322cfc00c8fe7078a004460f8a62813712642908b7b01f1))) (q (q (ReplayFast.packedGroup 6 0x320c02492a310121d8c30d801f188630cc9ab8c4c803f1ebc5188c70803b100402282fd071e05dc5258547102a329200dc8330039003e007800d1925003e0068003003e003c00d80b1005a062c24f84230c122ad4054830100423d7c62a8cb51ece057c2e5826d01810086054849f03162ad43048021188a30c46258c4d0b9609b41894021808a096c51e8c5a803702c4007800d0006006c63f8f5f00660ffc2488609196a172c40287750152315413691da8037003c006800318822ee402280a901ba1824180825b01261d8c404861b147a109462f851518c5003e00f84990a4203fc007818b038204b452e80d101a6433c1e785090a0e0f644c8400f8162000c007800d00ce3102007c0b1003e00340018037001e312405480dc801f1824007803b004602a420a84230a42006c12d8c408037310424c8b7b07e60dc40ef86850b460ef44aa8286801f0fcc304852109320dc4054819b048e47d486484570dba414400780590036105430b80351996089c32a401b87e612642118b7b04d6185c0cf83bd12aa236c18689ae801f18240078c3918a62d44655400f88461824007891b00360362007c45707e612641b8841516f609ac32a800f033e157c29c80211165003e20a8b7b033e1954015800f179a1554382403b846630d40b88c32806b00f4561401f8162007a019c3e11875007e001800d003e00b2018cc4300ce3382016c0a900530374620401f8162000c006801f01521824014802d1886312c0188c44805b1824180802d0066338c0c08cb4806701144888a4b11d612d4013402da57e0bf43b18ce30d5633a2014c46d18820534014401f801a000c00f8c8280531c2417e8a34804700f461f82fd1985007e304801f19b20bf4620401f948e05dc0bc8c3a803b077c620400d803e029400f800d000600dc011823b003a182401f802d0c3602a4014890f1e0a0ffc48886d914964c7412d8547088e05b45978ed08053007401686170c3602a421183710a620ef498d83f32546438c40481350eed007611d84230c120dc44a886170039009e1b0808f2545008e00f8003015203a200fc0230346008c05880270c12007a013c02301623bd400680530006009c02a8971080639ec977803f00c60d843f383770a8e38b40619286804f100c53290331d71008e0068003084600a401180bd01ba182418081df007a009c48984290db2202440785550ec6252441692bf0de600cc06e86091c02037430d86f31c061454380812a80674afc6f58b1f1ba23d7c44b81751b3e04546d7402783be00cc10f842301ba182418092f3027206cc03782110c36168c01f8371077a009c79f823714d60bac04086d9149620242d585470ec629cc4b4911313ee4afc2c392d3006a038402c8e24804f168c304803f06c20e3c95180271012201c175852b129216ac84a813d153613bc2f988808067077c06e85a3084618241b883bd1fba1ffc2d1803f071e4a8c40482eb0c361d8c4a485ab257e1bcc09e8f5f06322a42014c00d0006108c01180dd005202f41f98609093214843bb8809126900a621180bd080603741f984990a421ddc977402399f6008c59f828f1afd008e21180bd0006008c437827e8047000c437803f08060fe401481fd00462bec57b81270851008e01481fd000600fc20183f900c6008c437842905d6020438392ad100e089416a900d047204e43ce8e170c1a2c02014c00310de00fc20183f908521b64383855915ca049a011c00310de01f2006c00d014a008c0d1800c8047008c304800d005202c477a4029800600fc201802307f200a43068ef2805302c40064023801a068c00680b1003f2cfc77b400d80060034304801f10de048c06e401f805a34cc0068003003e35dc30483611afa35e467d848726be17144408806803f35dc00680030c1235f40118cfb028e11b4201801f089e0a72011c3610b8a33ec6908403091a25dc138923f1aae344c3f281992066042c6a44019890e09ea006c019001a000c01f80230f16222408c8617005202a47328015006600ec0b6893f1e123c142dd935f1d863334404403ba57e1d8c404935f1e0900ce1b88423057a161c0a988891cca00fc06387650fd20ddc2a38033153e3c244458ec2806700fc063876120161da43d6893f006639ec76882e504b62e52019d2f1018d00a601f840100524a8c404836114f500a62008361257e1c243b087631012109c25791c6804b05b40f982670425008e69980a90033000c00c80231faa380421180bd03be306444487ff004a037460e8e6504b602540ac86e91fd500961088f3e804735fc00cc401000600fc1b0807d254620245258763257e006425a91c4801b000c006886f00590036001886f1afe000c437857f007e0fe400681fd0b864a8c407885f0bee00fc67d8aed024d007e689846d1a410036001800d10de35fc05b80a91a510036001886f0afe35fc01f8361016e170c9518d4b19ee2b8457287db1496202414490bb0f8e12cc2f140038006003465b401d857a0ef42c3805f2635000e006800300f1006e01e8c3f18b202b464f40038006003400d4003801a000c01b8cd1003a182400f809700462a3c05490e3188200940d98c670082097c54e89110ec20efc1ff900b215a063464a402580ba1e1c4a88073010e105c1f6845d225a09a42b4911b041243fc23b84430266) (ReplayFast.packedGroup 6 0x2e0018ee4800f35cc001c003000e029c00d8dba800f001c00786090021001e00f8023001a011400d808b08064a8c17e8a4b1012111c3f3800b004a24ec0038181119e3b22003c00d0036008c00f800f0bb201a4003800316fe01b45a88eca8017007c001800f009e008c0068045071e151c10c81f90806292c22382fd02da4a8c404801b002a01c42ec806908460fcc010800b0dda1b9c2988777227203b2010c01b002a000c038841503aa126400783f3003e008c0068045071e002c2a38141050d007e011801b003e0084007860905763bda010c01b1d71007e00d80230806003c30480071dbe02b475a400f803e000c05380dd000602bc0078d7c803f003c0038f84801f008c437800d80363b54003c00d0036076400780070006029c006801f075a1f7a00fc003014e0c24007c0070046000c21186a5001a182400784ad004e00841d680b50106007c2a3857b04be184411e84ad01163c2c34d851705222a04441830b1b39009e0078023007a001c001800d00f600841d68f3b0086099413986110fa5003e003802900061a94006801b001e009c1d6808300563bf2013c00f007a001c00680270c1a3ea2013c003007a001c1d98fa0801f006c0038003001a182401083ad001d001e00180a7016a36ec001802d074e01c401186a5080600c48fe8033095a007c2a385c504be1784427885920d61dac4078a9d012210ac00384b1247d007e00f80268067000c00686a5005200b41d38071016a00c48fe8eef005701c41d39111022e105c704859901920fb49118787072604fc3f9802b270100c60118003016a171444f8eb8805b00b400180a7061100b6014802d0036008c01e840314d6202485d85c504be17840c18547116e25a413a85ac805b008c09b8310805300a40118e2101fd00a6014800d0042000c03883a7075a1a9405a803123fa00b47e84031800600343048021075a02d4014800f801e3bf2014c003004201c41d3800d016a00a48fe86a51dde00b603883a72222045c20b8e090b3203241f6922307c6224c3c38393027e011c3f9904f0562074c2ea870b017e142426686c08053008c001800d075a18240078a751d750036006801180363bda006c03d00220034010c25500050036001800d07da488c36a85650726477405a801d81060e9c0288021003a092408b82b30b3e0b3a00ec07100ea0e6c8cc83db003900460088fa30022000c0578d6b0006029c0be4011800600341f68051074e01c491183930daa02bc05a8029001e47f4010801104460852014c003014e10041d980291b863b040568d3a8053000c1f683b30daa151c0538029137209346da40298b86000c1d983ed0daa151c0538cf51a5229a400183b3006100869b9924f0369004600883db082a413c0da938102210046038839b26e64e04124400f87da1b5456d82ed0ecd003600d80150006029c00883010036003c00680211dfe36f4780919f00690086019800d8022000c053801b001e00a400682831e1a3c148cf8511004100360148003014e0044180801b005a00340018c2b088e2ddc1d38071019236fc0ae869502ee09bc6c8803f1cf50036001919f001a00ea01fc8ab0f4d00ee0568ebc805b000c05380110602006c0078dc31e060b7c0354029800602bc6bf8011000602bc00d8a6f014e0c04016402182963b0a008c01b0042000c1d38071082a0e6c23a8b77019200a41f782d1150a004410040298036003c7f380218006029c00d8401005200cc0108dbd006b02b475d402180360082019c0fb000500a60118003074e01c420a839b08ea006c0078b7701923bd40978c2b07de0b445428113040239ec0bb86e501e6236a011c003015e006c699401d8566044200dc0b50005003e0078f01001e000c057801d1a6a09346de400f801e008c00d8003015e34f2011c01d001e008c01980290a2209346df402980062d3c12f80288067000c007801d015e0c04537802da6a2201c69b804b19e9008e00e8023001e007401685d9000600c401485111d7a36fc4089164806302bc0a8402d800601c41d380af0dca34dc013935f0a8e202485d89cd19bd00a60018071074e01445eb8547227e0f2c1e98e09023e0e6a013c071074e2cd2007cef7001e0074011c24d1b75008600183a700e210541cd84791c122ddc02891fd003e14e42b993730b3e0854159813f01ee03ac1e98392803f0e9c0388415073611d4064805126b6038c10b80f70b01003e001800f1a6500760538002803701fc782400f874e01c420a839b08ea1ec43a5867b08ce1b940798702801b015c9af400b92920bfa001c00d192602c4007800d0006002c00e802d0152006c379827d11960c0400f88091292310200dcc410152006c18081df0b460dc421183bd0c362eac296801f10121f9c0d4888f194608dc54985ab14e1006e2368cd1111231ba005c003001a003c00d801d0152008406e8c831862312c0058c488043068437988cb0c360c04641801f1012201c3f38949201a2f9c61882e71889007e951842719d21454679401b801a000c00d801d81521824014401b801a000c00d80310152008200dc00f001a000c00d80a91906007c0cc801d188615fc625848d004d0076022801d19c632ac3d7909f04cd006e00680030152006c66c402186c203746418c4b021a312200fc01f1896338c4448c78803f)) (q (ReplayFast.packedGroup 5 0x6cc0db802100761b5c05d8002804300240258026802f00542f780330ede005c07f80210016187402140218176019c612802c802f2d4400ac0171dee02ec01240098012005200fc5af1e710026004801e802b002400a80211de5008e0008ef480431884010401580a60084004801500aa3ae40008ef50f8a3b541938050802b168c02980210012035c0fe80570046324c131801505a1008e0048ef71daa09b401140578b5e01560048ef680a7002400f80091dee002402b8ef300a60fec02a405780a6002402b85af1d71015e2d180210012146404b81df1da9014e0048053192501560048ee280a702e4010402384ae1d3a010c00b001302ec004802504da008c01080bb00930004016402381760094004c00900a5008605d8609004a02ec010840f21ee1dbc3b192c7001a00842078023006e02ec014803101f201062d7801c806704e4174840f1fb900be0008f848047010487b865d0ede1d8c3f38b81257d008605a80bb0035007e30480091de9005e00480530c124cca007cf3901463a22004c01f0176002400785d903ea004c01087690f32183400b8c9280434a943f1401f80260024007801d003622843b48799005e183401040179d7200bc7794013817202d40054009801202ec02a4009801e002402b801b001a00e401986110045002602b8049006e015402e800f017600c400d825f0b8a018c85487690ec241ac3d6900d2016004c015841b0a421ef424c8017060a009c00180f508aa086c87780090366288c38591570131004e3f8900d0036018c01880490f0e0fb420682e9261606cc00187830112127c96982e301a6094487f8013003e1f0c276838c80af02d402ac6130015014e304802c80a302e4649404f8eea0d848b1404d81763b52025c0bb1c59012630480490096012476a404b817600a2024c04b0176012477a404b805a0126437800e808f02c40054045817634ca021c09701b900ce2e2825f0d92439a00bc3ed011220bc00b85d30085005e044849f033d001602d800507de10441d18b250ade005c1c184590ca6013200ac033002900be2a982591205001602d84528003103c1368a7704be0014000802e8087116c3f9403f830e081201ec57508c2341201dc1b30dae041a01ac41107463d5c02e8017231e15a421d847d058a167c9724033876216c41d5400380063a72018c00317e900b60018fb88057000c7da402980063dda013c0031cad00960018fba8047000c7de402180063eda00fc0031f3500760018f2c8037000c6634011800637ca007c00f002202cc699401587560fac42e83930daa14e400e40118176003e0018ee50162001a006c0031f65) (ReplayFast.packedGroup 4 0x1800b01560004001c0a90176000a000c0011b75000e0088001800202cc001400180020114001c047000e0006009800f003600e40048027000a005404b8001000616bc8cb801d0ede1d8c3d7800d23e200a419381de8003003c00980010012009c236800a801f1874002c015009202ec011400180022c8c00d40018002113400a4001800a00540128015002e001402480210072018c2078009001e00bc1d78b290002304460a8fe1005a3e8a007c005002a005c0178015000a01242f781f50a3200d40008fd31fc200647d140058c2e001400b804d0051001601b80150056010400f803900c6103c00480050746003c79d8b9f17463c9c016c8d707861fe43af87751859003e2d78014800b005401090d1005601042f7800f000a00c40168ba5181e2dcc5f54031802a3ae47798b731dc5003e00a85af0072018c0078f36805b016c1f783830aca4344020803d0bde001409281b300661dbc2d78f371e4e121c5d7402b804200f402d91f1185e46fc30e802b006200b41dd8089019a093c005803f119a0e541134017802a010c00b83270c2e3f62016c039001a2f1c00140178086005c00a802d081e172c0279196805b0c9c30b8fd08047008c00a402580023f6a00bc017005602ec7784017802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28118 : (runProg 6 (evenMask 217) (s28118,get4 s28118 0) p28118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z887,(R Z4588 u36 36),Z887,Z887⟩,⟨(R u37 Z1961 37),Z6622,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2858 u87 87),(R (R Z7156 u44 44) u108 108),(R Z2858 u87 87),(R Z2858 u87 87)⟩⟩,⟨⟨(R u72 Z185 72),Z3868,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5492 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2221 u108 108),Z6769,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2998,(R Z7304 u16 16),Z2998,Z2998⟩⟩,⟨⟨Z509,Z4204,Z509,Z509⟩,⟨Z1502,Z6095,Z1502,Z1502⟩,⟨Z2427,Z6897,Z2427,Z2427⟩,⟨Z3219,(R Z7477 u16 16),Z3219,Z3219⟩⟩,⟨⟨Z691,(R (R Z4384 u36 36) u87 87),Z691,Z691⟩,⟨Z1760,(R Z6329 u16 16),Z1760,Z1760⟩,⟨Z2590,(R (R Z7021 u44 44) u108 108),Z2590,Z2590⟩,⟨Z3434,(R (R Z7749 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨Z2009,(R (R Z6651 u44 44) u108 108),Z2009,Z2009⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7182,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4062 u86 86),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1356,(R (R Z5926 u44 44) u108 108),Z1356,Z1356⟩,⟨(R u101 Z2313 101),Z6798,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,(R (R Z7377 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1518,Z6154,Z1518,Z1518⟩,⟨Z2465,(R (R Z6925 u44 44) u108 108),Z2465,Z2465⟩,⟨Z3270,(R (R Z7524 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z713,Z4446,Z713,Z713⟩,⟨Z1817,(R (R Z6374 u44 44) u108 108),Z1817,Z1817⟩,⟨Z2646,Z7049,Z2646,Z2646⟩,⟨Z3510,(R (R Z7778 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1044 21),Z4700,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2102 121),(R (R Z6724 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z7213,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4120,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1388 91),Z5993,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),(R (R Z6849 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R Z7408 u16 16),Z3155,Z3155⟩⟩,⟨⟨(R Z615 u108 108),(R Z4308 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1560 27),(R (R Z6205 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z6948,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3304 120),(R (R Z7551 u44 44) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z754,Z4508,Z754,Z754⟩,⟨(R u37 Z1880 37),(R (R Z6508 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,(R Z7078 u16 16),Z2700,Z2700⟩,⟨Z3574,Z7805,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1112,Z5120,Z1112,Z1112⟩,⟨Z2163,Z6746,Z2163,Z2163⟩,⟨(R u57 Z2951 57),(R (R Z7274 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨(R (R Z1446 u84 84) u96 96),Z6045,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2382,Z6871,Z2382,Z2382⟩,⟨Z3194,(R Z7452 u16 16),Z3194,Z3194⟩⟩,⟨⟨Z647,(R Z4346 u86 86),Z647,Z647⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6270,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2570,Z6995,Z2570,Z2570⟩,⟨Z3372,(R (R Z7714 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z810,(R Z4548 u96 96),Z810,Z810⟩,⟨(R u101 Z1901 101),Z6563,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7133,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3619,(R (R Z7827 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,Z4600,Z901,Z901⟩,⟨(R u37 Z1971 37),(R (R Z6633 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u88 Z2889 88) 120),Z7161,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3881,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1324,(R (R Z5548 u36 36) u87 87),Z1324,Z1324⟩,⟨(R u37 Z2281 37),Z6776,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7313 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4214 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1506,Z6106,Z1506,Z1506⟩,⟨Z2432,(R Z6902 u16 16),Z2432,Z2432⟩,⟨Z3247,(R Z7484 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z700,(R Z4400 u87 87),Z700,Z700⟩,⟨Z1765,(R Z6341 u16 16),Z1765,Z1765⟩,⟨Z2594,Z7028,Z2594,Z2594⟩,⟨Z3443,(R (R Z7753 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z945 27),Z4666,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6691,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2918 57),(R Z7192 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z4080 u96 96),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u27 Z1364 27),Z5961,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2322 101),Z6803,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R (R Z7381 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4270 u84 84) u96 96),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1532,Z6162,Z1532,Z1532⟩,⟨Z2476,(R Z6932 u16 16),Z2476,Z2476⟩,⟨Z3277,Z7533,Z3277,Z3277⟩⟩,⟨⟨Z717,Z4468,Z717,Z717⟩,⟨Z1850,Z6386,Z1850,Z1850⟩,⟨Z2656,Z7059,Z2656,Z2656⟩,⟨Z3519,Z7783,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1055 21),Z4724,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z2122,Z6728,Z2122,Z2122⟩,⟨(R u121 Z2939 121),Z7245,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z429,(R Z4128 u84 84),Z429,Z429⟩,⟨(R u27 Z1395 27),(R (R Z6001 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z6859,Z2362,Z2362⟩,⟨Z3172,(R (R (R Z7437 u16 16) u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z619,(R Z4318 u86 86),Z619,Z619⟩,⟨(R u27 Z1570 27),Z6223,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2547,(R (R Z6952 u44 44) u108 108),Z2547,Z2547⟩,⟨Z3319,Z7566,Z3319,Z3319⟩⟩,⟨⟨Z761,(R Z4518 u96 96),Z761,Z761⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6519,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2714 37),Z7084,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3579,Z7814,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3839,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1160 21),(R Z5154 u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2167 u108 108),Z6750,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2955 57),Z7279,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z484,Z4164,Z484,Z484⟩,⟨(R u21 Z1461 21),Z6062,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2389,Z6876,Z2389,Z2389⟩,⟨Z3199,(R Z7463 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z669,(R Z4358 u86 86),Z669,Z669⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6293 u16 16),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2577,Z7000,Z2577,Z2577⟩,⟨Z3378,Z7719,Z3378,Z3378⟩⟩,⟨⟨(R u72 Z818 72),(R Z4556 u36 36),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 Z1932 101),(R (R Z6574 u44 44) u108 108),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2784,Z7139,Z2784,Z2784⟩,⟨Z3635,(R (R Z7831 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z918,Z4620,Z918,Z918⟩,⟨(R u101 Z1985 101),(R (R Z6641 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 (R u88 Z2894 88) 120),Z7170,(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3888,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1331,(R (R Z5714 u36 36) u96 96),Z1331,Z1331⟩,⟨(R u37 Z2291 37),(R Z6785 u16 16),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7351,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4226,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1510,Z6130,Z1510,Z1510⟩,⟨Z2437,Z6909,Z2437,Z2437⟩,⟨Z3259,Z7512,Z3259,Z3259⟩⟩,⟨⟨Z704,(R Z4416 u87 87),Z704,Z704⟩,⟨Z1797,Z6362,Z1797,Z1797⟩,⟨Z2616,(R Z7038 u16 16),Z2616,Z2616⟩,⟨Z3463,Z7759,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z4674,Z992,Z992⟩,⟨(R u120 (R u72 Z2056 72) 120),Z6713,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,⟨(R u57 Z2926 57),(R Z7197 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4094,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u91 Z1379 91),Z5966,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2333,Z6835,Z2333,Z2333⟩,⟨(R u57 Z3118 57),Z7387,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4284 u84 84),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6176 u16 16),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2486 u108 108),(R Z6938 u16 16),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R Z3288 u56 56),Z7542,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z723,(R Z4476 u36 36),Z723,Z723⟩,⟨Z1857,Z6396,Z1857,Z1857⟩,⟨(R u120 Z2674 120),Z7064,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3539,Z7796,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4732,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2138 u44 44),(R Z6733 u16 16),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2943 121),Z7255,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),Z6012,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R (R Z6863 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3176,(R Z7442 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z630,(R (R Z4326 u86 86) u96 96),Z630,Z630⟩,⟨(R u91 Z1598 91),Z6238,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2553,Z6957,Z2553,Z2553⟩,⟨Z3327,Z7693,Z3327,Z3327⟩⟩,⟨⟨Z770,(R Z4526 u96 96),Z770,Z770⟩,⟨(R u101 Z1892 101),Z6536,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),Z7090,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3595,(R (R Z7819 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,(R (R Z5375 u36 36) u84 84),Z1168,Z1168⟩,⟨Z2181,Z6758,Z2181,Z2181⟩,⟨(R u121 Z2975 121),Z7290,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z497,Z4180,Z497,Z497⟩,⟨Z1483,(R (R Z6075 u44 44) u108 108),Z1483,Z1483⟩,⟨Z2401,Z6881,Z2401,Z2401⟩,⟨Z3203,(R (R (R Z7469 u16 16) u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z677,(R Z4366 u86 86),Z677,Z677⟩,⟨Z1712,(R Z6311 u16 16),Z1712,Z1712⟩,⟨Z2582,Z7007,Z2582,Z2582⟩,⟨Z3385,Z7736,Z3385,Z3385⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4566 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1938 101),Z6590,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2819,Z7144,Z2819,Z2819⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4642,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u101 Z1997 101),(R (R Z6645 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2899 120),Z7174,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z317,(R Z3935 u36 36),Z317,Z317⟩,⟨Z1350,(R Z5780 u36 36),Z1350,Z1350⟩,⟨(R u101 Z2304 101),(R Z6790 u16 16),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3076 u44 44),(R (R Z7363 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u91 Z550 91),Z4244,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1514,(R (R Z6142 u44 44) u108 108),Z1514,Z1514⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6917 u16 16),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3264,Z7518,Z3264,Z3264⟩⟩,⟨⟨Z709,(R Z4432 u36 36),Z709,Z709⟩,⟨Z1812,Z6369,Z1812,Z1812⟩,⟨Z2632,Z7044,Z2632,Z2632⟩,⟨Z3495,Z7768,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1011 u24 24),Z4686,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u57 Z2083 57),Z6717,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2931 121),Z7204,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4112,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u91 Z1383 91),Z5974,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z6842,Z2341,Z2341⟩,⟨(R u121 Z3138 121),(R (R (R Z7404 u16 16) u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z603,(R Z4296 u84 84),Z603,Z603⟩,⟨(R (R Z1552 u86 86) u96 96),Z6194,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u121 Z2516 121),(R Z6942 u16 16),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3295 120),(R (R Z7547 u44 44) u108 108),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4490,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1867,Z6501,Z1867,Z1867⟩,⟨(R u120 Z2685 120),(R Z7072 u16 16),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3568,(R (R Z7800 u44 44) u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1102 21),(R Z5099 u86 86),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2152,Z6739,Z2152,Z2152⟩,⟨(R u57 Z2947 57),Z7268,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z460,(R Z4148 u96 96),Z460,Z460⟩,⟨(R u27 Z1404 27),Z6020,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R (R Z6867 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3186,(R Z7448 u16 16),Z3186,Z3186⟩⟩,⟨⟨(R Z640 u5 5),(R Z4334 u86 86),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6261,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2560,Z6986,Z2560,Z2560⟩,⟨Z3351,(R (R Z7698 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z774,(R Z4536 u96 96),Z774,Z774⟩,⟨(R u101 Z1896 101),(R (R Z6544 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z7122,Z2753,Z2753⟩,⟨Z3614,(R (R Z7823 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5431 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,Z6762,Z2214,Z2214⟩,⟨(R u121 Z2979 121),(R Z7299 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z504,Z4188,Z504,Z504⟩,⟨(R Z1498 u85 85),Z6086,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2414,Z6891,Z2414,Z2414⟩,⟨Z3207,(R (R (R Z7473 u16 16) u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z681,(R Z4376 u87 87),Z681,Z681⟩,⟨(R Z1737 u38 38),(R (R (R Z6323 u16 16) u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2586,(R (R Z7017 u44 44) u108 108),Z2586,Z2586⟩,⟨Z3415,Z7744,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z866 65),(R Z4580 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1957,Z6615,Z1957,Z1957⟩,⟨(R Z2829 u56 56),(R (R Z7152 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z4594,Z894,Z894⟩,⟨(R u37 Z1962 37),Z6625,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2886 120),(R (R Z7157 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z191 u84 84),Z3874,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5494 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R (R Z6772 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7309,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z510,Z4206,Z510,Z510⟩,⟨Z1503,Z6098,Z1503,Z1503⟩,⟨Z2429,Z6899,Z2429,Z2429⟩,⟨Z3233,(R Z7480 u16 16),Z3233,Z3233⟩⟩,⟨⟨(R Z694 u16 16),(R Z4394 u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1761,(R Z6333 u16 16),Z1761,Z1761⟩,⟨Z2591,Z7022,Z2591,Z2591⟩,⟨Z3437,(R (R Z7750 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z938 27),Z4662,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z2011,Z6678,Z2011,Z2011⟩,⟨(R u120 (R u88 Z2905 88) 120),Z7185,(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4066 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1357,Z5954,Z1357,Z1357⟩,⟨(R u101 Z2316 101),(R (R Z6799 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),(R (R Z7378 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z567,(R (R Z4254 u84 84) u86 86),Z567,Z567⟩,⟨Z1519,Z6156,Z1519,Z1519⟩,⟨Z2469,Z6926,Z2469,Z2469⟩,⟨Z3271,Z7525,Z3271,Z3271⟩⟩,⟨⟨Z714,Z4448,Z714,Z714⟩,⟨Z1845,(R (R Z6375 u44 44) u108 108),Z1845,Z1845⟩,⟨Z2647,Z7050,Z2647,Z2647⟩,⟨Z3512,(R (R Z7779 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1046 21),Z4704,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2106 121),Z6725,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z7238,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1389 91),Z5996,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),Z6854,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R Z7409 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z616 u108 108),(R Z4312 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1564 27),Z6219,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2532 121),Z6949,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3307 120),Z7552,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z757,Z4512,Z757,Z757⟩,⟨(R u37 Z1882 37),Z6510,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2703 37),(R Z7079 u16 16),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3575,Z7808,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,(R Z5127 u96 96),Z1113,Z1113⟩,⟨(R Z2164 u108 108),Z6747,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7275 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z475,Z4160,Z475,Z475⟩,⟨Z1447,Z6046,Z1447,Z1447⟩,⟨Z2383,Z6872,Z2383,Z2383⟩,⟨Z3195,(R (R (R Z7454 u16 16) u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z665,(R Z4348 u86 86),Z665,Z665⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6282,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2571,Z6997,Z2571,Z2571⟩,⟨Z3373,(R (R Z7715 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u72 Z812 72),(R Z4550 u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u101 Z1902 101),Z6564,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7135,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3620,(R (R Z7828 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z4612,Z904,Z904⟩,⟨(R u37 Z1972 37),(R (R Z6637 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2891 120),Z7165,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1327,(R (R Z5550 u36 36) u87 87),Z1327,Z1327⟩,⟨(R u37 Z2284 37),(R Z6782 u16 16),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7343,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4216 u36 36),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1507,Z6114,Z1507,Z1507⟩,⟨Z2433,Z6903,Z2433,Z2433⟩,⟨Z3251,(R Z7485 u16 16),Z3251,Z3251⟩⟩,⟨⟨Z701,(R Z4410 u87 87),Z701,Z701⟩,⟨(R Z1786 u36 36),(R Z6343 u16 16),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2597,Z7029,Z2597,Z2597⟩,⟨Z3446,Z7755,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3749,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z4668,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6694,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2921 57),(R Z7193 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4082 u36 36),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u27 Z1365 27),Z5962,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2325,Z6804,Z2325,Z2325⟩,⟨(R u57 Z3106 57),(R (R Z7382 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4272 u84 84) u96 96),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1533,Z6166,Z1533,Z1533⟩,⟨Z2477,(R Z6935 u16 16),Z2477,Z2477⟩,⟨Z3280,Z7534,Z3280,Z3280⟩⟩,⟨⟨Z718,(R Z4470 u96 96),Z718,Z718⟩,⟨Z1851,Z6389,Z1851,Z1851⟩,⟨Z2662,(R (R Z7061 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3521,Z7785,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4726,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2126,Z6729,Z2126,Z2126⟩,⟨(R u121 Z2940 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1397 27),(R (R Z6002 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2366,Z6860,Z2366,Z2366⟩,⟨Z3173,(R Z7438 u16 16),Z3173,Z3173⟩⟩,⟨⟨Z621,(R Z4320 u86 86),Z621,Z621⟩,⟨(R u27 Z1572 27),Z6224,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2548,Z6953,Z2548,Z2548⟩,⟨Z3321,Z7688,Z3321,Z3321⟩⟩,⟨⟨Z764,(R Z4520 u96 96),Z764,Z764⟩,⟨(R u101 Z1889 101),Z6521,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7086,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3589,Z7815,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z5176,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2168,Z6753,Z2168,Z2168⟩,⟨(R u57 Z2956 57),Z7280,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z488,Z4166,Z488,Z488⟩,⟨(R u21 Z1467 21),Z6070,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2392,Z6877,Z2392,Z2392⟩,⟨Z3200,(R Z7464 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z670,(R Z4360 u86 86),Z670,Z670⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6305 u16 16),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2579,(R (R Z7002 u44 44) u108 108),Z2579,Z2579⟩,⟨Z3380,Z7721,Z3380,Z3380⟩⟩,⟨⟨(R u72 Z821 72),(R Z4560 u36 36),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 Z1933 101),(R (R Z6576 u44 44) u108 108),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2790 120),Z7140,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3637,(R (R Z7832 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4626,Z929,Z929⟩,⟨(R u101 Z1987 101),(R (R Z6642 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7171,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3891,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1344,(R Z5771 u36 36),Z1344,Z1344⟩,⟨(R u37 Z2294 37),(R (R (R Z6786 u16 16) u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,(R (R Z7355 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z544 91),Z4230,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1511,Z6134,Z1511,Z1511⟩,⟨Z2438,(R (R Z6910 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3260,Z7513,Z3260,Z3260⟩⟩,⟨⟨Z705,(R Z4418 u87 87),Z705,Z705⟩,⟨Z1799,Z6364,Z1799,Z1799⟩,⟨Z2623,Z7039,Z2623,Z2623⟩,⟨Z3467,Z7764,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4676,Z999,Z999⟩,⟨(R u120 (R u72 Z2057 72) 120),Z6714,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,⟨(R u57 Z2928 57),(R Z7198 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4098,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u91 Z1380 91),Z5968,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2335,Z6836,Z2335,Z2335⟩,⟨(R u121 Z3132 121),(R Z7400 u16 16),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z592,(R Z4288 u84 84),Z592,Z592⟩,⟨(R Z1549 u96 96),Z6178,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2487 u108 108),(R (R (R Z6939 u16 16) u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3291,Z7544,Z3291,Z3291⟩⟩,⟨⟨Z724,Z4480,Z724,Z724⟩,⟨Z1860,Z6398,Z1860,Z1860⟩,⟨(R u120 Z2678 120),Z7065,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3563,(R (R Z7797 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5089 u86 86),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z2140 u44 44),Z6734,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2944 121),(R (R Z7258 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),Z6014,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R (R Z6864 u44 44) u108 108),Z2374,Z2374⟩,⟨Z3178,(R Z7445 u16 16),Z3178,Z3178⟩⟩,⟨⟨Z631,(R (R Z4328 u86 86) u96 96),Z631,Z631⟩,⟨(R (R Z1627 u16 16) u24 24),Z6250,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2554,Z6958,Z2554,Z2554⟩,⟨Z3337,Z7694,Z3337,Z3337⟩⟩,⟨⟨Z771,(R Z4528 u96 96),Z771,Z771⟩,⟨(R u101 Z1893 101),Z6538,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),Z7094,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3602,(R (R Z7820 u44 44) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R (R Z5376 u36 36) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2193 u44 44),Z6759,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),(R Z7296 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z498,Z4182,Z498,Z498⟩,⟨(R Z1494 u85 85),(R (R Z6076 u44 44) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2403,Z6883,Z2403,Z2403⟩,⟨Z3204,(R (R (R Z7470 u16 16) u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z678,(R Z4368 u86 86),Z678,Z678⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6317 u16 16),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2583,(R (R Z7009 u44 44) u108 108),Z2583,Z2583⟩,⟨Z3388,Z7737,Z3388,Z3388⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4568 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1939 101),(R (R Z6602 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2821,(R (R Z7145 u44 44) u108 108),Z2821,Z2821⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z4644,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u101 Z1998 101),(R (R Z6646 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7177,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨Z320,Z4050,Z320,Z320⟩,⟨Z1351,(R Z5787 u36 36),Z1351,Z1351⟩,⟨(R u101 Z2307 101),(R Z6791 u16 16),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3077 u44 44),Z7366,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u91 Z554 91),Z4246,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1515,(R (R Z6143 u44 44) u108 108),Z1515,Z1515⟩,⟨(R (R Z2460 u16 16) u44 44),Z6921,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3265,Z7519,Z3265,Z3265⟩⟩,⟨⟨Z710,Z4436,Z710,Z710⟩,⟨Z1813,Z6370,Z1813,Z1813⟩,⟨Z2639,(R (R Z7046 u44 44) u108 108),Z2639,Z2639⟩,⟨Z3496,(R (R Z7769 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1012 u24 24),Z4688,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u121 Z2093 121),Z6720,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),Z7205,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4114,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u91 Z1384 91),Z5985,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z6845,Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R Z7405 u16 16),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z605,(R Z4302 u84 84),Z605,Z605⟩,⟨(R u27 Z1554 27),Z6195,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),(R Z6943 u16 16),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3298 120),(R (R Z7548 u44 44) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z751,Z4502,Z751,Z751⟩,⟨(R Z1869 u108 108),(R (R Z6505 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2687,(R (R (R Z7075 u16 16) u44 44) u108 108),Z2687,Z2687⟩,⟨Z3569,(R (R Z7801 u44 44) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1103 21),(R Z5108 u87 87),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2160,(R (R Z6741 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u57 Z2948 57),Z7269,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z463,(R Z4150 u36 36),Z463,Z463⟩,⟨(R u91 Z1423 91),Z6022,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,(R (R Z6868 u44 44) u108 108),Z2379,Z2379⟩,⟨Z3188,(R Z7449 u16 16),Z3188,Z3188⟩⟩,⟨⟨(R Z642 u5 5),(R Z4338 u86 86),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6265 u44 44) u108 108),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2563,Z6990,Z2563,Z2563⟩,⟨Z3352,(R (R Z7705 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z776,(R Z4542 u96 96),Z776,Z776⟩,⟨(R u101 Z1897 101),Z6554,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2758,Z7124,Z2758,Z2758⟩,⟨Z3615,(R (R Z7824 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5432 u86 86) u96 96),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),Z6763,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z7300 u16 16) u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z506,(R Z4190 u84 84),Z506,Z506⟩,⟨(R Z1499 u85 85),Z6087,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2415,(R (R Z6894 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3208,(R Z7474 u16 16),Z3208,Z3208⟩⟩,⟨⟨Z688,(R (R Z4378 u87 87) u96 96),Z688,Z688⟩,⟨Z1749,(R (R (R Z6324 u16 16) u44 44) u108 108),Z1749,Z1749⟩,⟨Z2587,(R (R Z7018 u44 44) u108 108),Z2587,Z2587⟩,⟨Z3417,Z7746,Z3417,Z3417⟩⟩,⟨⟨(R Z878 u85 85),(R Z4582 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1958,Z6617,Z1958,Z1958⟩,⟨(R Z2830 u56 56),(R (R Z7153 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z4596,Z896,Z896⟩,⟨(R u37 Z1969 37),Z6626,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2887 120),Z7159,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3875,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5496 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z6773,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7310,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z511,(R Z4210 u96 96),Z511,Z511⟩,⟨Z1504,Z6100,Z1504,Z1504⟩,⟨Z2430,Z6900,Z2430,Z2430⟩,⟨Z3234,(R Z7481 u16 16),Z3234,Z3234⟩⟩,⟨⟨(R Z695 u16 16),(R Z4396 u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1762,(R Z6337 u16 16),Z1762,Z1762⟩,⟨Z2592,Z7025,Z2592,Z2592⟩,⟨Z3439,(R (R Z7751 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z4663,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6689,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2906 120),Z7186,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4072,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨(R u101 Z2317 101),Z6800,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),(R (R Z7379 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z579,(R (R Z4256 u84 84) u86 86),Z579,Z579⟩,⟨Z1520,Z6158,Z1520,Z1520⟩,⟨Z2470,Z6927,Z2470,Z2470⟩,⟨Z3274,Z7529,Z3274,Z3274⟩⟩,⟨⟨Z715,Z4460,Z715,Z715⟩,⟨Z1847,(R (R Z6376 u44 44) u108 108),Z1847,Z1847⟩,⟨Z2649,Z7054,Z2649,Z2649⟩,⟨Z3514,(R (R Z7780 u44 44) u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1051 21),Z4708,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2112,Z6726,Z2112,Z2112⟩,⟨(R u121 Z2937 121),(R (R Z7241 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),Z5997,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),Z6855,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3160,(R Z7410 u16 16),Z3160,Z3160⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4314 u86 86) u87 87),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1565 27),Z6221,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,Z6950,Z2537,Z2537⟩,⟨(R Z3313 u96 96),Z7564,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z759,(R (R Z4514 u36 36) u96 96),Z759,Z759⟩,⟨(R u37 Z1883 37),Z6517,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7080 u16 16),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3577,Z7812,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z5131,Z1114,Z1114⟩,⟨(R Z2165 u108 108),Z6748,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7276 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,⟨(R u21 Z1455 21),Z6047,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2386,Z6873,Z2386,Z2386⟩,⟨Z3197,(R (R (R Z7461 u16 16) u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z666,(R Z4350 u86 86),Z666,Z666⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6286,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2573,Z6998,Z2573,Z2573⟩,⟨Z3375,(R (R Z7716 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u72 Z814 72),(R Z4552 u96 96),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 Z1903 101),Z6570,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2778 u38 38),Z7136,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3632,(R (R Z7829 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,Z4614,Z906,Z906⟩,⟨(R u37 Z1973 37),(R (R Z6638 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7167,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3886,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1329,(R Z5587 u96 96),Z1329,Z1329⟩,⟨(R u37 Z2285 37),(R Z6783 u16 16),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7346 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4220,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1508,Z6116,Z1508,Z1508⟩,⟨Z2434,Z6906,Z2434,Z2434⟩,⟨Z3257,(R Z7486 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z702,(R Z4412 u87 87),Z702,Z702⟩,⟨(R Z1787 u36 36),Z6358,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2598,Z7030,Z2598,Z2598⟩,⟨Z3447,Z7756,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z977 91),Z4670,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6702,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2923 57),(R (R (R Z7195 u16 16) u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4084 u36 36),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u27 Z1377 27),Z5964,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,(R (R Z6832 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z3111 57),Z7383,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4276 u36 36) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1545,Z6170,Z1545,Z1545⟩,⟨(R Z2482 u108 108),(R Z6936 u16 16),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3283,(R (R Z7539 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z721,(R Z4472 u96 96),Z721,Z721⟩,⟨Z1854,Z6390,Z1854,Z1854⟩,⟨(R (R Z2668 u36 36) u56 56),Z7062,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3524,Z7788,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4728,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2134,Z6730,Z2134,Z2134⟩,⟨(R u121 Z2941 121),Z7251,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4134 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),Z6005,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6861,Z2367,Z2367⟩,⟨Z3174,(R Z7440 u16 16),Z3174,Z3174⟩⟩,⟨⟨Z622,(R Z4322 u86 86),Z622,Z622⟩,⟨(R u91 Z1591 91),(R Z6233 u16 16),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2551,Z6954,Z2551,Z2551⟩,⟨Z3322,(R (R Z7690 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z765,(R Z4522 u96 96),Z765,Z765⟩,⟨(R u101 Z1890 101),Z6523,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2729 101),(R (R Z7088 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3591,Z7817,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1164 21),Z5177,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2169 u108 108),Z6754,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2973 121),Z7284,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z492,Z4168,Z492,Z492⟩,⟨Z1470,(R (R Z6073 u44 44) u108 108),Z1470,Z1470⟩,⟨Z2395,Z6878,Z2395,Z2395⟩,⟨Z3201,(R Z7465 u16 16),Z3201,Z3201⟩⟩,⟨⟨Z671,(R Z4362 u86 86),Z671,Z671⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6307 u16 16),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2580,Z7005,Z2580,Z2580⟩,⟨Z3382,Z7730,Z3382,Z3382⟩⟩,⟨⟨(R Z826 u96 96),(R Z4562 u36 36),(R Z826 u96 96),(R Z826 u96 96)⟩,⟨(R u101 Z1936 101),Z6584,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2804 u86 86),Z7141,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3639,Z7835,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z930 u84 84) u86 86),Z4628,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u101 Z1995 101),(R (R Z6643 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2896 120),Z7172,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z298 u86 86),Z3903,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1345,(R Z5774 u36 36),Z1345,Z1345⟩,⟨(R u37 Z2296 37),(R Z6788 u16 16),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3074,Z7358,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z546 91),Z4232,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1512,Z6138,Z1512,Z1512⟩,⟨Z2443,Z6911,Z2443,Z2443⟩,⟨Z3262,(R (R Z7515 u44 44) u108 108),Z3262,Z3262⟩⟩,⟨⟨Z706,Z4424,Z706,Z706⟩,⟨Z1801,Z6365,Z1801,Z1801⟩,⟨Z2626,Z7042,Z2626,Z2626⟩,⟨Z3489,Z7765,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,Z4682,Z1003,Z1003⟩,⟨(R u57 Z2067 57),Z6715,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),(R Z7199 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4100,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u91 Z1381 91),(R Z5969 u16 16),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2336,Z6837,Z2336,Z2336⟩,⟨(R u121 Z3136 121),(R Z7401 u16 16),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z593,(R Z4290 u84 84),Z593,Z593⟩,⟨(R (R Z1550 u86 86) u96 96),Z6190,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u57 Z2490 57),(R Z6940 u16 16),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3292 120),Z7545,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z738,Z4486,Z738,Z738⟩,⟨(R Z1865 u108 108),Z6493,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2679 120),(R Z7068 u16 16),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3564,(R (R Z7798 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3814,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1100 21),(R Z5090 u86 86),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2148,Z6737,Z2148,Z2148⟩,⟨(R u121 Z2945 121),Z7261,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨(R u27 Z1402 27),Z6016,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,(R (R Z6865 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3180,(R (R (R Z7446 u16 16) u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z634,(R (R Z4330 u36 36) u86 86),Z634,Z634⟩,⟨(R Z1628 u24 24),Z6254,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2557,Z6982,Z2557,Z2557⟩,⟨Z3339,Z7695,Z3339,Z3339⟩⟩,⟨⟨Z772,(R Z4530 u96 96),Z772,Z772⟩,⟨(R u101 Z1894 101),(R (R Z6542 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z7118,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3603,(R (R Z7821 u44 44) u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R Z5377 u36 36) u84 84),Z1254,Z1254⟩,⟨Z2207,Z6760,Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z7297 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z499,Z4184,Z499,Z499⟩,⟨(R Z1495 u85 85),Z6084,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,(R Z6886 u16 16),Z2404,Z2404⟩,⟨Z3205,(R (R (R Z7471 u16 16) u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z679,(R Z4370 u87 87),Z679,Z679⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6321 u16 16) u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2584,Z7010,Z2584,Z2584⟩,⟨Z3390,Z7740,Z3390,Z3390⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4572 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1940 101),(R (R Z6604 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,Z7149,Z2824,Z2824⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z934 u86 86),Z4651,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1999 101),(R (R Z6647 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7178,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4052,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1352,Z5874,Z1352,Z1352⟩,⟨(R u101 Z2310 101),Z6795,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3091,(R (R Z7370 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u91 Z557 91),Z4248,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1516,Z6146,Z1516,Z1516⟩,⟨Z2463,Z6922,Z2463,Z2463⟩,⟨Z3267,Z7520,Z3267,Z3267⟩⟩,⟨⟨Z711,Z4442,Z711,Z711⟩,⟨Z1814,Z6372,Z1814,Z1814⟩,⟨Z2641,Z7047,Z2641,Z2641⟩,⟨Z3508,Z7775,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1015 u24 24),Z4690,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u121 Z2096 121),Z6721,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z7206,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 Z401 72),Z4116,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 Z1385 91),Z5986,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,Z6846,Z2345,Z2345⟩,⟨(R u121 Z3149 121),(R Z7406 u16 16),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4304 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1558 27),Z6196,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R Z6944 u16 16),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3301 120),(R (R Z7549 u44 44) u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z752,Z4504,Z752,Z752⟩,⟨(R Z1870 u108 108),(R (R Z6506 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2690 120),(R Z7076 u16 16),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3570,(R (R Z7802 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1104 21),Z5115,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2161,Z6742,Z2161,Z2161⟩,⟨(R u57 Z2949 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z466,(R Z4152 u36 36),Z466,Z466⟩,⟨(R u91 Z1424 91),Z6028,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,Z6869,Z2380,Z2380⟩,⟨Z3192,(R Z7450 u16 16),Z3192,Z3192⟩⟩,⟨⟨(R Z643 u5 5),(R Z4342 u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z6267 u44 44) u108 108),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2565,Z6992,Z2565,Z2565⟩,⟨Z3353,(R (R Z7712 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u72 Z805 72),(R Z4544 u96 96),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u101 Z1898 101),Z6556,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,Z7128,Z2771,Z2771⟩,⟨Z3616,(R (R Z7825 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3864,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5443 u86 86) u96 96),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2219 u108 108),Z6765,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7301 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z507,(R Z4194 u86 86),Z507,Z507⟩,⟨Z1500,Z6090,Z1500,Z1500⟩,⟨Z2418,Z6895,Z2418,Z2418⟩,⟨Z3210,(R Z7475 u16 16),Z3210,Z3210⟩⟩,⟨⟨Z689,(R (R Z4380 u87 87) u96 96),Z689,Z689⟩,⟨Z1752,(R Z6325 u16 16),Z1752,Z1752⟩,⟨Z2588,(R (R Z7019 u44 44) u108 108),Z2588,Z2588⟩,⟨Z3432,Z7747,Z3432,Z3432⟩⟩,⟨⟨Z883,(R Z4584 u36 36),Z883,Z883⟩,⟨(R u37 Z1959 37),Z6618,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2837 120),(R (R Z7154 u44 44) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z4598,Z898,Z898⟩,⟨(R u37 Z1970 37),Z6627,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2888 120),Z7160,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3880,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,(R (R (R Z5532 u36 36) u87 87) u96 96),Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z6774,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7311,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z512,(R Z4212 u96 96),Z512,Z512⟩,⟨Z1505,Z6102,Z1505,Z1505⟩,⟨Z2431,Z6901,Z2431,Z2431⟩,⟨Z3245,(R Z7483 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z698,(R Z4398 u87 87),Z698,Z698⟩,⟨Z1763,(R Z6339 u16 16),Z1763,Z1763⟩,⟨Z2593,Z7026,Z2593,Z2593⟩,⟨Z3441,(R (R Z7752 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z944 27),Z4664,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6690,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2915 57),(R Z7191 u16 16),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4078 u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u27 Z1363 27),Z5958,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2320 101),Z6801,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R (R Z7380 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4264 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1525,Z6160,Z1525,Z1525⟩,⟨Z2471,Z6931,Z2471,Z2471⟩,⟨Z3276,(R (R Z7532 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z716,Z4464,Z716,Z716⟩,⟨Z1848,Z6378,Z1848,Z1848⟩,⟨Z2651,Z7058,Z2651,Z2651⟩,⟨Z3517,(R (R Z7781 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1053 21),Z4722,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z2117,Z6727,Z2117,Z2117⟩,⟨(R u121 Z2938 121),Z7242,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4126 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1393 91),Z5998,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,(R (R Z6856 u44 44) u108 108),Z2361,Z2361⟩,⟨Z3167,(R Z7434 u16 16),Z3167,Z3167⟩⟩,⟨⟨Z618,(R (R Z4316 u86 86) u87 87),Z618,Z618⟩,⟨(R u27 Z1566 27),Z6222,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z6951,Z2541,Z2541⟩,⟨Z3317,Z7565,Z3317,Z3317⟩⟩,⟨⟨Z760,(R (R Z4516 u36 36) u96 96),Z760,Z760⟩,⟨(R u37 Z1885 37),Z6518,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),(R Z7081 u16 16),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3578,Z7813,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,(R Z5150 u36 36),Z1115,Z1115⟩,⟨(R Z2166 u108 108),(R Z6749 u16 16),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7277 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z480,Z4163,Z480,Z480⟩,⟨Z1457,Z6058,Z1457,Z1457⟩,⟨Z2388,Z6875,Z2388,Z2388⟩,⟨Z3198,(R Z7462 u16 16),Z3198,Z3198⟩⟩,⟨⟨Z668,(R Z4352 u86 86),Z668,Z668⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6288,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2574,Z6999,Z2574,Z2574⟩,⟨Z3376,(R (R Z7717 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z816,(R Z4554 u36 36),Z816,Z816⟩,⟨(R u101 Z1904 101),(R (R Z6573 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2781 120),(R (R Z7138 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3633,(R (R Z7830 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,Z4616,Z908,Z908⟩,⟨(R u37 Z1974 37),(R (R Z6640 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2893 120),Z7169,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3887,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1330,(R Z5667 u36 36),Z1330,Z1330⟩,⟨(R u37 Z2290 37),(R Z6784 u16 16),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7347,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4222,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1509,Z6126,Z1509,Z1509⟩,⟨Z2435,Z6907,Z2435,Z2435⟩,⟨Z3258,(R Z7488 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z703,(R Z4414 u87 87),Z703,Z703⟩,⟨(R Z1788 u36 36),Z6360,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2600,Z7037,Z2600,Z2600⟩,⟨Z3456,Z7757,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4672,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u120 Z2054 120),Z6705,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u57 Z2924 57),(R Z7196 u16 16),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4088,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u91 Z1378 91),Z5965,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2330,Z6833,Z2330,Z2330⟩,⟨(R u57 Z3112 57),Z7386,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4280 u84 84),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6173 u16 16),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2483 u108 108),(R Z6937 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R Z3285 u56 56),Z7540,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z722,(R Z4474 u36 36),Z722,Z722⟩,⟨Z1856,Z6394,Z1856,Z1856⟩,⟨(R (R Z2670 u36 36) u56 56),Z7063,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3525,Z7789,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4730,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2135,Z6731,Z2135,Z2135⟩,⟨(R u121 Z2942 121),Z7254,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1399 27),Z6009,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z6862,Z2368,Z2368⟩,⟨Z3175,(R Z7441 u16 16),Z3175,Z3175⟩⟩,⟨⟨Z628,(R Z4324 u86 86),Z628,Z628⟩,⟨(R u91 Z1592 91),Z6237,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2552,Z6956,Z2552,Z2552⟩,⟨Z3326,Z7691,Z3326,Z3326⟩⟩,⟨⟨Z768,(R Z4524 u96 96),Z768,Z768⟩,⟨(R u101 Z1891 101),Z6526,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),Z7089,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3593,(R (R Z7818 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R (R Z5321 u84 84) u86 86),Z1167,Z1167⟩,⟨Z2170,(R (R Z6757 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z7287,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z495,Z4178,Z495,Z495⟩,⟨Z1476,(R (R Z6074 u44 44) u108 108),Z1476,Z1476⟩,⟨Z2398,Z6880,Z2398,Z2398⟩,⟨Z3202,(R (R (R Z7468 u16 16) u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z676,(R Z4364 u86 86),Z676,Z676⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6309 u16 16),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2581,Z7006,Z2581,Z2581⟩,⟨Z3384,Z7733,Z3384,Z3384⟩⟩,⟨⟨Z830,(R Z4564 u36 36),Z830,Z830⟩,⟨(R u101 Z1937 101),Z6588,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,Z7142,Z2806,Z2806⟩,⟨Z3641,Z7849,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z4640,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u101 Z1996 101),(R (R Z6644 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u88 Z2898 88) 120),(R Z7173 u16 16),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨Z300,(R Z3915 u86 86),Z300,Z300⟩,⟨Z1347,(R Z5776 u36 36),Z1347,Z1347⟩,⟨Z2299,(R Z6789 u16 16),Z2299,Z2299⟩,⟨(R Z3075 u44 44),Z7360,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z548 91),Z4242,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1513,(R (R Z6141 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2449,Z6912,Z2449,Z2449⟩,⟨Z3263,Z7516,Z3263,Z3263⟩⟩,⟨⟨Z707,(R Z4428 u96 96),Z707,Z707⟩,⟨Z1811,Z6368,Z1811,Z1811⟩,⟨Z2630,Z7043,Z2630,Z2630⟩,⟨Z3491,Z7767,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z1005,Z4684,Z1005,Z1005⟩,⟨(R u57 Z2076 57),(R Z6716 u16 16),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2930 121),(R Z7200 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z397 72),Z4110,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u91 Z1382 91),Z5973,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2339,(R (R Z6841 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u121 Z3137 121),(R Z7403 u16 16),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z602,(R Z4292 u84 84),Z602,Z602⟩,⟨(R Z1551 u86 86),Z6193,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u57 Z2497 57),(R Z6941 u16 16),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3293,(R (R Z7546 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨(R Z1866 u108 108),Z6495,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2684 120),(R Z7071 u16 16),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3566,(R (R Z7799 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1101 21),(R (R Z5091 u86 86) u96 96),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2150,Z6738,Z2150,Z2150⟩,⟨Z2946,(R (R Z7265 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4146 u96 96),Z459,Z459⟩,⟨(R u27 Z1403 27),Z6018,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,(R (R Z6866 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3181,(R Z7447 u16 16),Z3181,Z3181⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4332 u36 36) u86 86),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1629 u16 16),Z6257,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2558,(R (R Z6985 u44 44) u108 108),Z2558,Z2558⟩,⟨Z3341,Z7696,Z3341,Z3341⟩⟩,⟨⟨Z773,(R Z4532 u96 96),Z773,Z773⟩,⟨(R u101 Z1895 101),(R (R Z6543 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),(R (R Z7121 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3613,(R (R Z7822 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5379 u36 36) u84 84),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2211,Z6761,Z2211,Z2211⟩,⟨(R u121 Z2978 121),(R Z7298 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z501,Z4186,Z501,Z501⟩,⟨Z1496,Z6085,Z1496,Z1496⟩,⟨Z2406,Z6887,Z2406,Z2406⟩,⟨Z3206,(R (R (R Z7472 u16 16) u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z680,(R Z4374 u87 87),Z680,Z680⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6322 u16 16) u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2585,(R (R Z7016 u44 44) u108 108),Z2585,Z2585⟩,⟨Z3403,(R (R Z7741 u44 44) u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u65 Z859 65),(R Z4578 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1941 101),Z6614,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),Z7151,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z935 u84 84) u86 86),Z4652,(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,⟨(R u101 Z2000 101),(R (R Z6648 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 (R u88 Z2903 88) 120),(R (R Z7181 u44 44) u108 108),(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4058 u84 84),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1355,Z5887,Z1355,Z1355⟩,⟨(R u101 Z2311 101),Z6797,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),Z7373,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),Z4250,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1517,Z6152,Z1517,Z1517⟩,⟨Z2464,Z6924,Z2464,Z2464⟩,⟨Z3268,Z7522,Z3268,Z3268⟩⟩,⟨⟨Z712,Z4444,Z712,Z712⟩,⟨Z1815,(R (R Z6373 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2642,Z7048,Z2642,Z2642⟩,⟨Z3509,(R (R Z7776 u44 44) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1043 21),Z4692,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u121 Z2100 121),Z6722,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R (R Z7208 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,⟨(R u91 Z1387 91),Z5990,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z6847,Z2348,Z2348⟩,⟨(R u121 Z3150 121),(R Z7407 u16 16),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4306 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1559 27),Z6201,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),(R Z6945 u16 16),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3302,(R (R Z7550 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z753,Z4506,Z753,Z753⟩,⟨(R u37 Z1879 37),(R (R Z6507 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2697 u84 84),(R Z7077 u16 16),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3572,Z7804,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3824,Z87,Z87⟩,⟨(R u21 Z1105 21),(R Z5116 u96 96),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2162,Z6743,Z2162,Z2162⟩,⟨(R u57 Z2950 57),(R (R Z7273 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,⟨(R u91 Z1430 91),Z6030,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2381,Z6870,Z2381,Z2381⟩,⟨Z3193,(R Z7451 u16 16),Z3193,Z3193⟩⟩,⟨⟨Z645,(R Z4344 u86 86),Z645,Z645⟩,⟨Z1659,(R (R Z6268 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2568,(R (R Z6994 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3359,(R (R Z7713 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u72 Z808 72),(R Z4546 u96 96),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 Z1899 101),Z6561,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7130 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3618,(R (R Z7826 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3866,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5468 u36 36) u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2220 u108 108),Z6768,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7303 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z508,(R Z4198 u87 87),Z508,Z508⟩,⟨Z1501,Z6094,Z1501,Z1501⟩,⟨Z2421,Z6896,Z2421,Z2421⟩,⟨Z3211,(R Z7476 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z690,(R (R Z4382 u36 36) u87 87),Z690,Z690⟩,⟨Z1759,(R Z6328 u16 16),Z1759,Z1759⟩,⟨Z2589,(R (R Z7020 u44 44) u108 108),Z2589,Z2589⟩,⟨Z3433,(R (R Z7748 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z884,(R Z4586 u36 36),Z884,Z884⟩,⟨(R u37 Z1960 37),Z6619,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2843,(R (R Z7155 u44 44) u108 108),Z2843,Z2843⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28118 ok28118)
