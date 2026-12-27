import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s20530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10335182874) (lf 57349) (lf 57349)) (node (lf 11678351522) (lf 8117414150532183326740) (lf 11678351522) (lf 11678351522)) (lf 15504007331) (lf 3162439)) (node (node (lf 1155085) (lf 140749501890664) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 1153009474127904800) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 69826438324271) (lf 109961766567966)) (node (node (lf 50029859676187) (lf 1152996279988371464) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 13153910852) (lf 12819325087) (lf 12819325087)) (lf 8389615675) (lf 8412471988117571960860)) (node (node (lf 88521357615255) (lf 10334978062) (lf 88521357615255) (lf 88521357615255)) (lf 14430134419) (lf 3162371) (lf 8412670170690432434248))) (node (node (node (lf 1204359) (lf 2023460) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 720660609754202138) (lf 11879686285) (lf 11879686285)) (lf 16510673122) (lf 3293533)) (node (node (lf 10403094675) (lf 8117233999950018412552) (lf 10403094675) (lf 10403094675)) (node (lf 2023615) (lf 6979895332) (lf 2023615) (lf 2023615)) (lf 70926084153393) (lf 102266258800686)) (node (node (lf 15944730714125) (lf 87970325725196) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 120952588042310) (lf 141300197744817) (lf 141300197744817)) (lf 141304224653533) (lf 8264916051025648255006)) (node (node (lf 106113677910169) (lf 6308528142) (lf 106113677910169) (lf 106113677910169)) (lf 1098999269653250196) (lf 3326221) (lf 9371981940512506298464))) (node (node (node (lf 10000343173) (lf 13153894451) (lf 10000343173) (lf 10000343173)) (node (lf 26941189365801) (lf 129752707727386) (lf 26941189365801) (lf 26941189365801)) (lf 66527500738633) (lf 3244397)) (node (node (lf 6641530511650192507012) (lf 74771488604168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622825) (lf 103365904662576) (lf 16711622825) (lf 16711622825)) (lf 2056419) (lf 117661166649416)) (node (node (lf 88521223397525) (lf 103363488743436) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868501719538221060) (lf 140753327095916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 141304358985919) (lf 8855473075661373751336)) (node (node (lf 88253503491431971867082756) (lf 573454) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12839492374438441861148) (lf 3326235) (lf 9298276037806919712880))) (node (node (node (lf 9740205143286557491204) (lf 2023518) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1080961229026328744) (lf 103364830920736) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 13429734148749317144620) (lf 3539325)) (node (node (lf 18143619751945) (lf 9127378952) (lf 18143619751945) (lf 18143619751945)) (node (lf 139100906021045) (lf 107764756545596) (lf 139100906021045) (lf 139100906021045)) (lf 16980549813) (lf 138553766936676)) (node (node (lf 103914386137229) (lf 1062926485121990668) (lf 103914386137229) (lf 103914386137229)) (lf 40136939708425) (lf 70927023611969) (lf 9150611975841031946284)) (node (node (lf 31339370061861) (lf 84672327663636) (lf 31339370061861) (lf 31339370061861)) (lf 69825364418591) (lf 3359031) (lf 16577036300)))) (node (node (node (node (lf 155655) (lf 10737836064) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 990873288056553492) (lf 1417261) (lf 1417261)) (lf 57731139018789) (lf 3342663)) (node (node (lf 9887652997285959254020) (lf 76974940848136) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098979476296319124) (lf 990888681219162148) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 13503584177088541573166) (lf 109962437656616)) (node (node (lf 85232590957989897410068490) (lf 9395355660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325151) (lf 13154189380) (lf 17114325151) (lf 17114325151)) (lf 2072701) (lf 7896017197248293535772)) (node (node (lf 104464343359638) (lf 792721498568917006) (lf 104464343359638) (lf 104464343359638)) (lf 64327672045637) (lf 3252619) (lf 9298167929425630068808))) (node (node (node (lf 1089541) (lf 882802288551682096) (lf 1089541) (lf 1089541)) (node (lf 15906218125) (lf 1153006175592415258) (lf 15906218125) (lf 15906218125)) (lf 66527500755045) (lf 3277151)) (node (node (lf 1220629) (lf 84671522357256) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 852004) (lf 3825639449) (lf 3825639449)) (lf 17248952497) (lf 131953073193006)) (node (node (lf 51129237069837) (lf 846753699786424332) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197728417) (lf 14764802140) (lf 141300197728417) (lf 141300197728417)) (lf 139104664527037) (lf 8855473070163815612446)) (node (node (lf 864779649745649816) (lf 140746078584846) (lf 864779649745649816) (lf 864779649745649816)) (lf 6376104027) (lf 3260687) (lf 9372081019704308629600))) (node (node (node (lf 13221666949) (lf 107764152860740) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795126824) (lf 84669375430682) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 66528037642281) (lf 3162479)) (node (node (lf 7822230220957683957892) (lf 74774172958728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819341499) (lf 882802290967740464) (lf 12819341499) (lf 12819341499)) (lf 1859763) (lf 131954818023496)) (node (node (lf 86322065875085) (lf 882782497476739084) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 1153042459476688988) (lf 125908377215173) (lf 125908377215173)) (lf 140754603131070) (lf 9298275998224501112872)) (node (node (lf 88255274414894044026257412) (lf 140746078863374) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 123709890928797) (lf 3277089) (lf 74771488727048))) (node (node (node (lf 92919001325703) (lf 2023528) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466419) (lf 882793492593016864) (lf 1466419) (lf 1466419)) (lf 139104396091621) (lf 16912449603)) (node (node (lf 84122774184073) (lf 9127575560) (lf 84122774184073) (lf 84122774184073)) (node (lf 9298023808194401697948) (lf 1062952873400778812) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1040503) (lf 138553901154406)) (node (node (lf 8117414157133615939732) (lf 792714901499052046) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13490495625) (lf 70926889525313) (lf 9371981911925203976236)) (node (node (lf 57728186064937) (lf 87970862596116) (lf 57728186064937) (lf 57728186064937)) (lf 53332690051105) (lf 3178813) (lf 1153057303689166860)))) (node (node (node (node (lf 286731) (lf 135800424300576) (lf 286731) (lf 286731)) (node (lf 33538393350157) (lf 129752305074196) (lf 33538393350157) (lf 33538393350157)) (lf 1099008066820260036) (lf 3244363)) (node (node (lf 94568470126724) (lf 846751500762988552) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564857) (lf 12616957988) (lf 1564857) (lf 1564857)) (lf 70926084202605) (lf 95669054717996)) (node (node (lf 102265185861787) (lf 8117234002149041668108) (lf 102265185861787) (lf 102265185861787)) (node (lf 35738221944865) (lf 107759522349124) (lf 35738221944865) (lf 35738221944865)) (lf 68726792364093) (lf 8265105201110486532124)) (node (node (lf 53328528793625) (lf 87967909806094) (lf 53328528793625) (lf 53328528793625)) (lf 134705007206597) (lf 3211529) (lf 9150611991234194735176))) (node (node (node (lf 4630585349) (lf 11812134960) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884109) (lf 846761399320805402) (lf 130304812884109) (lf 130304812884109)) (lf 62129454243913) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 6936696422425988169736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 1062970465587003428) (lf 12953526453) (lf 12953526453)) (lf 2056437) (lf 116560312827956)) (node (node (lf 51129505521685) (lf 76972793561100) (lf 51129505521685) (lf 51129505521685)) (node (lf 9445602264933595545776) (lf 852062) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9445872513900345131196) (lf 8412616109902717845544)) (node (node (lf 1008911880453079192) (lf 882808885621522446) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6376087635) (lf 3227925) (lf 9298276031209849946212))) (node (node (node (lf 1543626759) (lf 1466438) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849709) (lf 882793492458536992) (lf 132503030849709) (lf 132503030849709)) (lf 108807751488355205487591464) (lf 3482023)) (node (node (lf 14429659287) (lf 8707655911099364409352) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 120958090969136) (lf 16845856923) (lf 16845856923)) (lf 8389566517) (lf 138552827412566)) (node (node (lf 121506572230797) (lf 9445615748240659480588) (lf 121506572230797) (lf 121506572230797)) (lf 125357748953220) (lf 70927023841393) (lf 8412580083304722071596)) (node (node (lf 11342766243) (lf 15838576654) (lf 11342766243) (lf 11342766243)) (lf 123160135106716) (lf 3260709) (lf 9127780360))) (node (node (node (lf 756688309476966532) (lf 16577822828) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 417811) (lf 120957017227296) (lf 417811) (lf 417811)) (lf 131957302001836) (lf 125354526933016)) (node (node (lf 101715094446217) (lf 140746616209416) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 129754989428796) (lf 4362592287) (lf 4362592287)) (lf 2023655) (lf 139654083887216)) (node (node (lf 18144022454287) (lf 9932275726) (lf 18144022454287) (lf 18144022454287)) (lf 1486246157188874250) (lf 70926620958785) (lf 9150593972437638709312)) (node (node (lf 828759099802173576) (lf 81368558370836) (lf 828759099802173576) (lf 828759099802173576)) (lf 17248821469) (lf 3522881) (lf 2023438)))) (node (node (node (node (lf 77978150488493595035746308) (lf 4698038308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 720660605190799386) (lf 59927477723173) (lf 59927477723173)) (lf 1099008066820260036) (lf 3178845)) (node (node (lf 9961448981879698046982) (lf 74773099036680) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466535) (lf 103361475477540) (lf 1466535) (lf 1466535)) (lf 70926084202545) (lf 126455380754476)) (node (node (lf 18143888236565) (lf 84671790792716) (lf 18143888236565) (lf 18143888236565)) (node (lf 70922862469153) (lf 852038) (lf 70922862469153) (lf 70922862469153)) (lf 139105067180253) (lf 9150620974244193681436)) (node (node (lf 10625612834976808796184) (lf 107756703219726) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1098999269653364932) (lf 3195149) (lf 9372026963314640552008))) (node (node (node (lf 2483200005) (lf 12616958003) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 1062934181703106586) (lf 11879702695) (lf 11879702695)) (lf 57731273269289) (lf 3309929)) (node (node (lf 83418980840616371656237060) (lf 720650714149552136) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953526441) (lf 7382827044) (lf 12953526441) (lf 12953526441)) (lf 2056439) (lf 131954281152576)) (node (node (lf 33537050976269) (lf 96766418878476) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 15838576744) (lf 581699) (lf 581699)) (lf 9445872510601273245884) (lf 9298167911833444024360)) (node (node (lf 6644080675) (lf 107756837699598) (lf 6644080675) (lf 6644080675)) (lf 68725718605909) (lf 3195163) (lf 9372026979807314968678))) (node (node (node (lf 11208302727) (lf 6979895347) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 87968312492064) (lf 106114751766697) (lf 106114751766697)) (lf 8255283307) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 107761266884616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95507501207548606221221916) (lf 11812061232) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16712114389) (lf 136354475212896)) (node (node (lf 121506840682645) (lf 9396092940) (lf 121506840682645) (lf 121506840682645)) (lf 12027736542807803314182) (lf 70927023808609) (lf 9371909854331165917228)) (node (node (lf 11745419427) (lf 6980091918) (lf 11745419427) (lf 11745419427)) (lf 69825498701911) (lf 3211569) (lf 135799081385996))) (node (node (node (lf 900812294652502148) (lf 2023534) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466515) (lf 10738319392) (lf 1466515) (lf 1466515)) (lf 62129856929839) (lf 126454307012636)) (node (node (lf 828746454143238280) (lf 990866692194926600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 8707854098070271393852) (lf 12953575599) (lf 12953575599)) (lf 1153058410315284664) (lf 7895918118056491204636)) (node (node (lf 52231030448159) (lf 84664811470862) (lf 52231030448159) (lf 52231030448159)) (lf 16175079625) (lf 9482770506747171700928) (lf 9371981922920320254016)) (node (node (lf 101166882300040) (lf 1153002877057531924) (lf 101166882300040) (lf 101166882300040)) (lf 140752589652128) (lf 3227973) (lf 9933086740))))) (node (node (node (node (node (lf 155653) (lf 10335739930) (lf 155653) (lf 155653)) (node (lf 12483674284) (lf 846758100785922068) (lf 12483674284) (lf 12483674284)) (lf 1876069) (lf 3211591)) (node (node (lf 1206980094170578948) (lf 630578715562180616) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916265447573) (lf 882802288551657508) (lf 103916265447573) (lf 103916265447573)) (lf 69826438291503) (lf 126454441230366)) (node (node (lf 85232590831888008332066826) (lf 76968229978124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325179) (lf 990899676335620164) (lf 17114325179) (lf 17114325179)) (lf 17114833147) (lf 8486258964412544385052)) (node (node (lf 105014166282395) (lf 84668703784974) (lf 105014166282395) (lf 105014166282395)) (lf 117661972979858) (lf 3187075) (lf 8486457146985404858440))) (node (node (node (lf 1335431) (lf 120952453488676) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 84667093254170) (lf 15906250925) (lf 15906250925)) (lf 135255434215590) (lf 3342685)) (node (node (lf 14161191059) (lf 666607517949919240) (lf 14161191059) (lf 14161191059)) (node (lf 1368215) (lf 7382548516) (lf 1368215) (lf 1368215)) (lf 17248952557) (lf 105564793733166)) (node (node (lf 33537051025429) (lf 8117288045344570212364) (lf 33537051025429) (lf 33537051025429)) (node (lf 141300197744801) (lf 1062970465587003462) (lf 141300197744801) (lf 141300197744801)) (lf 141304224653501) (lf 9297933719155262193694)) (node (node (lf 106113677893785) (lf 6979616782) (lf 106113677893785) (lf 106113677893785)) (lf 16510542034) (lf 3162383) (lf 9372026976508780085344))) (node (node (node (lf 13221568645) (lf 13154803780) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622121) (lf 10335666202) (lf 35737416622121) (lf 35737416622121)) (lf 66527500738601) (lf 3260781)) (node (node (lf 7822122132367603810436) (lf 9127100424) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622809) (lf 8707709976285125509168) (lf 16711622809) (lf 16711622809)) (lf 2056403) (lf 123158724870216)) (node (node (lf 88521223397517) (lf 8117414146134136815628) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940559313576148996) (lf 17180917870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140754603163894) (lf 9150620980841263448104)) (node (node (lf 88255274414894044227608610) (lf 120952453644302) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 12839492372788973043740) (lf 3440927) (lf 9372063014101892137072))) (node (node (node (lf 9740205152082650513412) (lf 852019) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1080969475564880044) (lf 8117414157129253093408) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 13429788193594314407980) (lf 3383707)) (node (node (lf 10330428900450345598996) (lf 990866690986786824) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 882808888440160316) (lf 139100906021021) (lf 139100906021021)) (lf 16443547861) (lf 139653278580836)) (node (node (lf 121506572181645) (lf 693635708220506126) (lf 121506572181645) (lf 121506572181645)) (lf 57729259986953) (lf 70926889590897) (lf 9371972904725949218860)) (node (node (lf 26940786647049) (lf 693635713455046676) (lf 26940786647049) (lf 26940786647049)) (lf 12913288357932669026334) (lf 3424567) (lf 135799082041356)))) (node (node (node (node (lf 286727) (lf 10738393120) (lf 286727) (lf 286727)) (node (lf 33538393350181) (lf 120956211920916) (lf 33538393350181) (lf 33538393350181)) (lf 59930162274341) (lf 3375433)) (node (node (lf 10470137988) (lf 666607512983814152) (lf 10470137988) (lf 10470137988)) (node (lf 1098981675319574676) (lf 1062946276330831908) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 13503584177088541540398) (lf 126455112319016)) (node (node (lf 102814874558611) (lf 5903624713299868942348) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 129755526299716) (lf 1581121) (lf 1581121)) (lf 70926889492573) (lf 8486313007608072929308)) (node (node (lf 104464276209814) (lf 882793492458504206) (lf 104464276209814) (lf 104464276209814)) (lf 51132995510293) (lf 3318163) (lf 9371954905720602493000))) (node (node (node (lf 872488965) (lf 96761721282608) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 96767358402586) (lf 103915728511117) (lf 103915728511117)) (lf 57731273498697) (lf 3318163)) (node (node (lf 29139004497941) (lf 8117261021547782684680) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543145) (lf 15838576676) (lf 4362543145) (lf 4362543145)) (lf 140753663525040) (lf 136351119769646)) (node (node (lf 51131384569883) (lf 882782497342259212) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115288670369) (lf 129757136912476) (lf 106115288670369) (lf 106115288670369)) (lf 139104664395965) (lf 8265006128515753967656)) (node (node (lf 1008894837821505688) (lf 96761721257998) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6241869907) (lf 3293455) (lf 8855473108646722584676))) (node (node (node (lf 1105927) (lf 1062957276212330564) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678124) (lf 84669778083866) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 62129453998121) (lf 3211631)) (node (node (lf 7822230220957885309060) (lf 1152996279987765256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107355) (lf 11811733552) (lf 12685107355) (lf 12685107355)) (lf 9224480056518695862450) (lf 136352864600136)) (node (node (lf 103914386186389) (lf 107761535320076) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571875973) (lf 1153042459476738140) (lf 125907571875973) (lf 125907571875973)) (lf 140204511772862) (lf 9372080988917983051816)) (node (node (lf 88255274414894044227608580) (lf 14764703758) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139103322218653) (lf 3178789) (lf 74774777217032))) (node (node (node (lf 110511187370119) (lf 15838576691) (lf 110511187370119) (lf 110511187370119)) (node (lf 434227) (lf 107762877497376) (lf 434227) (lf 434227)) (lf 132507057823917) (lf 85772107743256)) (node (node (lf 88520954929289) (lf 9127657480) (lf 88520954929289) (lf 88520954929289)) (node (lf 9298023808194401632412) (lf 120958896275516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 974951) (lf 139653412798566)) (node (node (lf 8117414157133615939724) (lf 846758097832804366) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13490487432) (lf 70926889394241) (lf 9298276000423524368428)) (node (node (lf 57727649128457) (lf 8117288049742616723476) (lf 57727649128457) (lf 57727649128457)) (lf 70925010329633) (lf 3309885) (lf 417806)))) (node (node (node (node (lf 286739) (lf 103366105989156) (lf 286739) (lf 286739)) (node (lf 59927477755949) (lf 9933013012) (lf 59927477755949) (lf 59927477755949)) (lf 134156258156770) (lf 3260747)) (node (node (lf 1215988393071165446) (lf 882780298318823432) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1515687) (lf 990895278289027108) (lf 1515687) (lf 1515687)) (lf 62129856946225) (lf 109962706092076)) (node (node (lf 102265051635858) (lf 5903651734897633214476) (lf 102265051635858) (lf 102265051635858)) (node (lf 70922862567473) (lf 1153029265337204804) (lf 70922862567473) (lf 70922862567473)) (lf 114852675792889672658419772) (lf 9371909845535072895004)) (node (node (lf 53330676293663) (lf 1062937480237678606) (lf 53330676293663) (lf 53330676293663)) (lf 121510330671253) (lf 3227913) (lf 8855473093253559795784))) (node (node (node (lf 1409392645) (lf 16577331248) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965025420) (lf 107762474844186) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 62129454243881) (lf 3457383)) (node (node (lf 83418980732527781374738436) (lf 7231844327605877866504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 120953661784100) (lf 12416622761) (lf 12416622761)) (lf 2007267) (lf 123158187999296)) (node (node (lf 33537319477261) (lf 1062926485121433612) (lf 33537319477261) (lf 33537319477261)) (node (lf 9445602264933595480224) (lf 15838576734) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9445872513900345000124) (lf 8486403086197690269736)) (node (node (lf 1008911880453062808) (lf 103358791122958) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 6376087579) (lf 3277077) (lf 9372063007504822370404))) (node (node (node (lf 2617368583) (lf 2023494) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783081) (lf 10737713184) (lf 106114751783081) (lf 106114751783081)) (lf 108807751488355205353373736) (lf 3359091)) (node (node (lf 10671546515) (lf 103363220307976) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 11811930160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7852433461) (lf 139652339056726)) (node (node (lf 121508719730843) (lf 9395814412) (lf 121508719730843) (lf 121508719730843)) (lf 1026937276696404100) (lf 70927023841377) (lf 9150449846254446313516)) (node (node (lf 11745435815) (lf 901134) (lf 11745435815) (lf 11745435815)) (lf 138553499295900) (lf 3309861) (lf 16577003528))) (node (node (node (lf 900803497552822404) (lf 901171) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482931) (lf 10738188320) (lf 1482931) (lf 1482931)) (lf 138554573168812) (lf 92369446043676)) (node (node (lf 101715631349897) (lf 990866691121184776) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228243487) (lf 12617367612) (lf 4228243487) (lf 4228243487)) (lf 2023639) (lf 138555109113976)) (node (node (lf 52229017165851) (lf 81370168852494) (lf 52229017165851) (lf 52229017165851)) (lf 1843401) (lf 116061638510497148122693696) (lf 9298167925027583557696)) (node (node (lf 101166882300070) (lf 9932406804) (lf 101166882300070) (lf 101166882300070)) (lf 15101304993) (lf 3547567) (lf 12013338638)))) (node (node (node (node (lf 1106053) (lf 417828) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 6936696432321592819738) (lf 59926403915789) (lf 59926403915789)) (lf 134156258156740) (lf 3195229)) (node (node (lf 1204243) (lf 74773770125320) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 13153894436) (lf 1466519) (lf 1466519)) (lf 70926084186217) (lf 136350985551916)) (node (node (lf 18143888236557) (lf 8117261023746805940236) (lf 18143888236557) (lf 18143888236557)) (node (lf 96718788228421268288241696) (lf 15838576710) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139105067180221) (lf 7084306415907579953182)) (node (node (lf 10625756950164884652056) (lf 4697915406) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 990909030104334484) (lf 3244301) (lf 9372026969911710318676))) (node (node (node (lf 4630683653) (lf 12617932860) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 120956614574106) (lf 12819243183) (lf 12819243183)) (lf 66528037642341) (lf 3342697)) (node (node (lf 117108525703317) (lf 8707583853505326350344) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 140746079141924) (lf 12953526425) (lf 12953526425)) (lf 2023651) (lf 136352327729216)) (node (node (lf 51129237020685) (lf 792710507210866700) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 901224) (lf 1613893) (lf 1613893)) (lf 2089087) (lf 8486529186987256873000)) (node (node (lf 1368227) (lf 13153894414) (lf 1368227) (lf 1368227)) (lf 68725987057749) (lf 3244315) (lf 9298276032309361573990))) (node (node (node (lf 91269532549255) (lf 129754385449030) (lf 91269532549255) (lf 91269532549255)) (node (lf 132503030833321) (lf 7231916398394055458848) (lf 132503030833321) (lf 132503030833321)) (lf 1941613) (lf 3187075)) (node (node (lf 1253401) (lf 8117450172732132589576) (lf 1253401) (lf 1253401)) (node (lf 95509714830349899919622172) (lf 140749300564016) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16712114357) (lf 139653010145376)) (node (node (lf 103914654638221) (lf 129751768203276) (lf 103914654638221) (lf 103914654638221)) (lf 12027736550504384708614) (lf 70927023808577) (lf 8486511174787770613804)) (node (node (lf 15503515811) (lf 129749620686862) (lf 15503515811) (lf 15503515811)) (lf 53332690001951) (lf 3309873) (lf 1112496869495832588))) (node (node (node (lf 106507) (lf 17181892736) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 140748226822176) (lf 1482805) (lf 1482805)) (lf 62129856897071) (lf 131951865233436)) (node (node (lf 828750302635278472) (lf 9445723832432693313544) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953575583) (lf 990895279497248828) (lf 12953575583) (lf 12953575583)) (lf 1153058410315284664) (lf 8264852999531353325596)) (node (node (lf 52228882915343) (lf 792718200033984526) (lf 52228882915343) (lf 52228882915343)) (lf 16107962568) (lf 9482770506746634698944) (lf 9150666030031676768320)) (node (node (lf 12550774947) (lf 96766955749396) (lf 12550774947) (lf 12550774947)) (lf 6913040483) (lf 3260741) (lf 720660606197432346))))) (node (node (node (node (node (lf 286725) (lf 16577151002) (lf 286725) (lf 286725)) (node (lf 12483657890) (lf 107762072190996) (lf 12483657890) (lf 12483657890)) (lf 59930430971973) (lf 3227975)) (node (node (lf 1206988890263601156) (lf 6493884492663606050824) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 846777897163571348) (lf 96761721258020) (lf 846777897163571348) (lf 846777897163571348)) (lf 13503584177088541573222) (lf 131951999451166)) (node (node (lf 85232590957989897477251082) (lf 792710503452491788) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819226783) (lf 120959433146436) (lf 12819226783) (lf 12819226783)) (lf 16980598971) (lf 9150341751067296202780)) (node (node (lf 87971601793174) (lf 84669374873614) (lf 87971601793174) (lf 87971601793174)) (lf 1744981) (lf 3219847) (lf 8486466154184659615816))) (node (node (node (lf 1335443) (lf 6979739684) (lf 1335443) (lf 1335443)) (node (lf 12684992653) (lf 10335059994) (lf 12684992653) (lf 12684992653)) (lf 16510673062) (lf 3162463)) (node (node (lf 10403111059) (lf 8707529810309797806088) (lf 10403111059) (lf 10403111059)) (node (lf 2023575) (lf 14764703780) (lf 2023575) (lf 2023575)) (lf 141303419347121) (lf 123156980039726)) (node (node (lf 51129237069845) (lf 720652913172807692) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557171377) (lf 7382745158) (lf 106115557171377) (lf 106115557171377)) (lf 141304224522429) (lf 9371720695450234617886)) (node (node (lf 123705863938201) (lf 129749620129806) (lf 123705863938201) (lf 123705863938201)) (lf 135254360342678) (lf 3211535) (lf 9298276029010826690656))) (node (node (node (lf 10000375941) (lf 13154312260) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 140747824168986) (lf 62126769446957) (lf 62126769446957)) (lf 57731139051561) (lf 3309933)) (node (node (lf 7822230220957885309074) (lf 990866690986508296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1531963) (lf 107763951239216) (lf 1531963) (lf 1531963)) (lf 2056371) (lf 125357748158536)) (node (node (lf 103914654638235) (lf 846753702739410956) (lf 103914654638235) (lf 103914654638235)) (node (lf 97926681115941660810297348) (lf 120953259147356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1153061709118619838) (lf 9150666016837537234984)) (node (node (lf 88255274378863047984037892) (lf 6979895310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12839492374438441811996) (lf 3178785) (lf 9372081028500401651824))) (node (node (node (lf 9740205152083657170950) (lf 1466472) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1080969475564880040) (lf 846764697855688736) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 13429788191944845590572) (lf 3178881)) (node (node (lf 10330428900450345598984) (lf 74773099495432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557073053) (lf 12617039932) (lf 106115557073053) (lf 106115557073053)) (lf 16443547829) (lf 131956831289446)) (node (node (lf 121508719730837) (lf 720657306387382286) (lf 121508719730837) (lf 121508719730837)) (lf 57729259970569) (lf 70926889590881) (lf 9150620983040286703660)) (node (node (lf 57727649128485) (lf 6936696429023057936404) (lf 57727649128485) (lf 57727649128485)) (lf 1843297) (lf 3473719) (lf 135799082123276)))) (node (node (node (node (lf 548871) (lf 16577200160) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 9932881940) (lf 26941055082509) (lf 26941055082509)) (lf 130307497681093) (lf 3162443)) (node (node (lf 11543879812) (lf 693629111150690312) (lf 11543879812) (lf 11543879812)) (node (lf 93696104730989123072213014) (lf 882808885621522468) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1974385) (lf 136350717116456)) (node (node (lf 837756402579759250) (lf 6936642381429482881036) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738356162593) (lf 13154238532) (lf 35738356162593) (lf 35738356162593)) (lf 70926889492541) (lf 8486403079600620503068)) (node (node (lf 1318945) (lf 10737680398) (lf 1318945) (lf 1318945)) (lf 121510330785989) (lf 3383707) (lf 8486529204579442917448))) (node (node (node (lf 1409359877) (lf 11811577904) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 103364428267546) (lf 130304812916909) (lf 130304812916909)) (lf 57731273498665) (lf 3342687)) (node (node (lf 46731190542357) (lf 8707556831907562078216) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 901156) (lf 8120705081) (lf 8120705081)) (lf 111830139851395718072385586) (lf 138550143057966)) (node (node (lf 18143888187405) (lf 76970511859724) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695649) (lf 14764851292) (lf 141300197695649) (lf 141300197695649)) (lf 139104127525053) (lf 9150449844055423057960)) (node (node (lf 8265006124671624773784) (lf 11811553294) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8255152219) (lf 3326223) (lf 9150621013826612281444))) (node (node (node (lf 1006706695) (lf 1153029268759904324) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333678120) (lf 1153006175593021466) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 66527500509225) (lf 3285391)) (node (node (lf 2080579607) (lf 96766150443016) (lf 2080579607) (lf 2080579607)) (node (lf 12819325083) (lf 990888681219342384) (lf 12819325083) (lf 12819325083)) (lf 8389599349) (lf 138551887888456)) (node (node (lf 121506572230805) (lf 882782499087351820) (lf 121506572230805) (lf 121506572230805)) (node (lf 125358554284229) (lf 129749754937438) (lf 125358554284229) (lf 125358554284229)) (lf 2105473) (lf 8412499018511429255212)) (node (node (lf 3154452519) (lf 770062) (lf 3154452519) (lf 3154452519)) (lf 139103053717661) (lf 3195173) (lf 9127223304))) (node (node (node (lf 110511187370117) (lf 15839158380) (lf 110511187370117) (lf 110511187370117)) (node (lf 483379) (lf 882793495277371424) (lf 483379) (lf 483379)) (lf 139104396091565) (lf 98966247473176)) (node (node (lf 88520954912905) (lf 129751499767816) (lf 88520954912905) (lf 88520954912905)) (node (lf 9298023808193998979228) (lf 12617236540) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2040055) (lf 136355548954736)) (node (node (lf 8117414157133615890572) (lf 882786895388639246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 876611) (lf 70926621089889) (lf 9150485886046581620800)) (node (node (lf 97318121824393) (lf 720657311219318804) (lf 97318121824393) (lf 97318121824393)) (lf 70925010313249) (lf 3326269) (lf 1466382)))) (node (node (node (node (lf 548883) (lf 135802302988324) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 140747421515796) (lf 59926672416781) (lf 59926672416781)) (lf 129757741859012) (lf 3293515)) (node (node (lf 1215997189164187654) (lf 74771488423944) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1515671) (lf 103361072824356) (lf 1515671) (lf 1515671)) (lf 70926084202601) (lf 117659287601196)) (node (node (lf 102265185853586) (lf 6936669403027247153164) (lf 102265185853586) (lf 102265185853586)) (node (lf 70922862567457) (lf 14764703814) (lf 70922862567457) (lf 70922862567457)) (lf 114852675792889672658288700) (lf 9371954881531346681884)) (node (node (lf 35736342732825) (lf 96760244764686) (lf 35736342732825) (lf 35736342732825)) (lf 134705007206549) (lf 3326217) (lf 9150620998433449492552))) (node (node (node (lf 2483134469) (lf 990888681219186736) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 10335338522) (lf 1433647) (lf 1433647)) (lf 66527500755017) (lf 3178857)) (node (node (lf 83418980840616371656237074) (lf 720650711867850760) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416622745) (lf 1153042459476590628) (lf 12416622745) (lf 12416622745)) (lf 2007251) (lf 125357211287616)) (node (node (lf 51129505521677) (lf 7231916387398939181068) (lf 51129505521677) (lf 51129505521677)) (node (lf 9445602263833815416992) (lf 901214) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9445872513899808129212) (lf 8855337967672552390696)) (node (node (lf 1335331) (lf 12616957966) (lf 1335331) (lf 1335331)) (lf 1810525) (lf 3375385) (lf 9372081021903331885156))) (node (node (node (lf 4764852231) (lf 120952453644339) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849705) (lf 87967909838880) (lf 132503030849705) (lf 132503030849705)) (lf 7449976939) (lf 3506547)) (node (node (lf 14429642899) (lf 8117414143935113560072) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 11812012080) (lf 68723839311931) (lf 68723839311931)) (lf 16980582645) (lf 125359358771296)) (node (node (lf 88521223348365) (lf 120955675049996) (lf 88521223348365) (lf 88521223348365)) (lf 125358554259588) (lf 70927023841345) (lf 9298023798844391161900)) (node (node (lf 11342766215) (lf 17180917774) (lf 11342766215) (lf 11342766215)) (lf 138553297895580) (lf 3326245) (lf 74773099339784))) (node (node (node (lf 900812293645844612) (lf 1466478) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1532083) (lf 10738270240) (lf 1532083) (lf 1532083)) (lf 138554371768492) (lf 109961632350236)) (node (node (lf 720660063086346376) (lf 990866691792273416) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8523341855) (lf 140750105870396) (lf 8523341855) (lf 8523341855)) (lf 2039929) (lf 139654620758136)) (node (node (lf 52229017165847) (lf 81370839941134) (lf 52229017165847) (lf 52229017165847)) (lf 1974473) (lf 141304224751857) (lf 9371954901322555981888)) (node (node (lf 96768366002312) (lf 81370840072212) (lf 96768366002312) (lf 96768366002312)) (lf 141302345474209) (lf 3178821) (lf 16576741390)))) (node (node (node (node (lf 1204357) (lf 1466404) (lf 1204357) (lf 1204357)) (node (lf 59927477723149) (lf 87971265249306) (lf 59927477723149) (lf 59927477723149)) (lf 61029942616135) (lf 3244381)) (node (node (lf 1812111379) (lf 1062924286097997832) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 573476) (lf 1564839) (lf 1564839)) (lf 62129722695729) (lf 138550008840236)) (node (node (lf 33537319477275) (lf 693631315408535564) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115691421873) (lf 901190) (lf 106115691421873) (lf 106115691421873)) (lf 141304224719085) (lf 8855193846986918133790)) (node (node (lf 10625756967207516225564) (lf 294926) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1098999269653364884) (lf 3260685) (lf 8486529217773582450784))) (node (node (node (lf 4630814725) (lf 16577429564) (lf 4630814725) (lf 4630814725)) (node (lf 104465417232550) (lf 10335535130) (lf 104465417232550) (lf 104465417232550)) (lf 62129454227529) (lf 3178861)) (node (node (lf 117110136316053) (lf 846751500763168776) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711688377) (lf 140746079191076) (lf 16711688377) (lf 16711688377)) (lf 2023635) (lf 138551351017536)) (node (node (lf 51131384569877) (lf 8707655913298387664908) (lf 51131384569877) (lf 51131384569877)) (node (lf 55531042054213) (lf 17180917864) (lf 55531042054213) (lf 55531042054213)) (lf 70927023726687) (lf 8855464068462118993960)) (node (node (lf 1859747) (lf 107759119400974) (lf 1859747) (lf 1859747)) (lf 12839492374438441861204) (lf 3277083) (lf 9372063008604333998182))) (node (node (node (lf 1122313) (lf 140749501890630) (lf 1122313) (lf 1122313)) (node (lf 132504104607913) (lf 792721500045443104) (lf 132504104607913) (lf 132504104607913)) (lf 68726792429613) (lf 3219847)) (node (node (lf 13745439023113) (lf 882780300735184904) (lf 13745439023113) (lf 13745439023113)) (node (lf 95509714830349899516968988) (lf 990888682024828976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16980549861) (lf 131956697071716)) (node (node (lf 121506840682637) (lf 9396142092) (lf 121506840682637) (lf 121506840682637)) (lf 1646665) (lf 70927023743073) (lf 9371954890327439704108)) (node (node (lf 15503581351) (lf 140746079141902) (lf 15503581351) (lf 15503581351)) (lf 69825498701855) (lf 3326257) (lf 135799081844748))) (node (node (node (lf 122891) (lf 120953259130931) (lf 122891) (lf 122891)) (node (lf 33538661720085) (lf 990879885931806752) (lf 33538661720085) (lf 33538661720085)) (lf 69826572574767) (lf 136349911810076)) (node (node (lf 828750302635262088) (lf 1062924286098735112) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114341567) (lf 103361073102908) (lf 17114341567) (lf 17114341567)) (lf 136905708437688) (lf 9371657643955939688476)) (node (node (lf 52231030431759) (lf 846761396367736846) (lf 52231030431759) (lf 52231030431759)) (lf 14430150867) (lf 9482770504547611443392) (lf 9298239982621621616704)) (node (node (lf 12550791331) (lf 8117360107336654782484) (lf 12550791331) (lf 12550791331)) (lf 15504023779) (lf 3293509) (lf 84665818185754))))) (node (node (node (node (node (lf 548869) (lf 846764694902824992) (lf 548869) (lf 548869)) (node (lf 12483674274) (lf 9932685332) (lf 12483674274) (lf 12483674274)) (lf 59930430971941) (lf 3293511)) (node (node (lf 1206988891270258698) (lf 630578719320277000) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1098981675520925874) (lf 11811553316) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 13503521126143666995246) (lf 136350046027806)) (node (node (lf 85232590957988797898440714) (lf 76970511679500) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17114325167) (lf 13154107460) (lf 17114325167) (lf 17114325167)) (lf 17114816699) (lf 7379508363183486566428)) (node (node (lf 104464343359642) (lf 87963346403342) (lf 104464343359642) (lf 104464343359642)) (lf 51132995625029) (lf 3227907) (lf 9150593976835685220424))) (node (node (node (lf 89070240841860) (lf 846773490995847216) (lf 89070240841860) (lf 89070240841860)) (node (lf 15906349229) (lf 1062934181702828058) (lf 15906349229) (lf 15906349229)) (lf 62129454243941) (lf 3211615)) (node (node (lf 14161240211) (lf 693629111821877256) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 770084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 16175177905) (lf 126455514972206)) (node (node (lf 33537051025421) (lf 792710503452672012) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557105825) (lf 14764720220) (lf 106115557105825) (lf 106115557105825)) (lf 139104664527069) (lf 8486313008707584557086)) (node (node (lf 123708011454617) (lf 7382269966) (lf 123708011454617) (lf 123708011454617)) (lf 135254360342678) (lf 3244303) (lf 9372063005305799114848))) (node (node (node (lf 13221601413) (lf 16577495108) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681343016) (lf 990876587396923418) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 66528037642313) (lf 3342701)) (node (node (lf 7822230218758660702340) (lf 1062924286098178056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11585104751532957909018) (lf 8117450194722365145136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1859795) (lf 126457259802696)) (node (node (lf 121506840682651) (lf 8707709956493916209164) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953940565910645915652) (lf 120953661882460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1153061709118619838) (lf 9372026945722454507560)) (node (node (lf 88255274414891845003001860) (lf 129749620408334) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 139103322218709) (lf 3211553) (lf 2023475))) (node (node (node (lf 9740205152083657170948) (lf 974952) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1080969475564863656) (lf 846764698258341920) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 13429788193594314358828) (lf 3211649)) (node (node (lf 88520954929301) (lf 120955406614536) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084401006900703232156) (lf 103361072906300) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16443416757) (lf 136354877866086)) (node (node (lf 121508719730829) (lf 81366276538382) (lf 121508719730829) (lf 121508719730829)) (lf 1477220814650114056) (lf 70926889590849) (lf 9298194935630231552044)) (node (node (lf 57727112224777) (lf 720657308937617428) (lf 57727112224777) (lf 57727112224777)) (lf 70925010329693) (lf 3440955) (lf 1062947927746248716)))) (node (node (node (node (lf 155659) (lf 98417028956192) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 9932963860) (lf 59926672416805) (lf 59926672416805)) (lf 134706081079493) (lf 3195211)) (node (node (lf 11544002701) (lf 74769206722568) (lf 11544002701) (lf 11544002701)) (node (lf 1515699) (lf 103358791122980) (lf 1515699) (lf 1515699)) (lf 62129856946281) (lf 139649252048936)) (node (node (lf 86871888846994) (lf 81373255860236) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738222010417) (lf 140750642741316) (lf 35738222010417) (lf 35738222010417)) (lf 70926889361469) (lf 9150485866255372320796)) (node (node (lf 18144022470681) (lf 87967238717454) (lf 18144022470681) (lf 18144022470681)) (lf 117112149942421) (lf 3178761) (lf 8855464086054305038408))) (node (node (node (lf 2483101701) (lf 12013928496) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8117414153830718210074) (lf 130304007577741) (lf 130304007577741)) (lf 66528037642343) (lf 3490145)) (node (node (lf 46732801155093) (lf 720650709586149384) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 17180917796) (lf 3825541145) (lf 3825541145)) (lf 2023669) (lf 139649654702126)) (node (node (lf 33537319477269) (lf 9395535884) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197630113) (lf 140752253354076) (lf 141300197630113) (lf 141300197630113)) (lf 9445872513900345131228) (lf 9371810772940340330536)) (node (node (lf 1008911880453079196) (lf 990888681219162126) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6241869851) (lf 3178773) (lf 9150666049822886068324))) (node (node (node (lf 4764803079) (lf 573491) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333661736) (lf 846764694902702112) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 108807456308923179341512744) (lf 3309935)) (node (node (lf 10671562903) (lf 8117360100739585015816) (lf 10671562903) (lf 10671562903)) (node (lf 16845889723) (lf 96764003139632) (lf 16845889723) (lf 16845889723)) (lf 8389566565) (lf 139651399532616)) (node (node (lf 103914386186381) (lf 882782499758440460) (lf 103914386186381) (lf 103914386186381)) (lf 116561655931012) (lf 70927023841401) (lf 8486313016404165951532)) (node (node (lf 6912548903) (lf 851982) (lf 6912548903) (lf 6912548903)) (lf 138553499295956) (lf 3227941) (lf 12013600776))) (node (node (node (lf 110512261243017) (lf 15838666860) (lf 110512261243017) (lf 110512261243017)) (node (lf 417827) (lf 10737991712) (lf 417827) (lf 417827)) (lf 138554573168868) (lf 116558433779736)) (node (node (lf 101715631349909) (lf 9127706632) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592315) (lf 12617318460) (lf 4362592315) (lf 4362592315)) (lf 2089207) (lf 138554572243056)) (node (node (lf 1302559) (lf 81368558239758) (lf 1302559) (lf 1302559)) (lf 876635) (lf 70926621089857) (lf 8486511185782886891584)) (node (node (lf 101716705222793) (lf 846758097832935444) (lf 101716705222793) (lf 101716705222793)) (lf 1585337444088922144) (lf 3350935) (lf 974862)))) (node (node (node (node (lf 548899) (lf 107764152565796) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 990873288862040084) (lf 33538124849165) (lf 33538124849165)) (lf 134155788370116) (lf 3342667)) (node (node (lf 1215997190170861578) (lf 9126920200) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1564851) (lf 1062952873400696868) (lf 1564851) (lf 1564851)) (lf 62129856913457) (lf 125355869110316)) (node (node (lf 1286173) (lf 7231817308207136849932) (lf 1286173) (lf 1286173)) (node (lf 35737953509409) (lf 770118) (lf 35737953509409) (lf 35737953509409)) (lf 141304224768237) (lf 9371972895929856196636)) (node (node (lf 53330676293657) (lf 103358119837710) (lf 53330676293657) (lf 53330676293657)) (lf 134704470204565) (lf 3178765) (lf 9150666034429723279432))) (node (node (node (lf 4630618117) (lf 96764002983984) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060943) (lf 990876586591436826) (lf 61026184060943) (lf 61026184060943)) (lf 66527500754985) (lf 3211625)) (node (node (lf 83418980840616371454885892) (lf 87970057289736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622837) (lf 7382745124) (lf 16711622837) (lf 16711622837)) (lf 2007219) (lf 126456722931776)) (node (node (lf 51131384602653) (lf 792710504929165324) (lf 51131384602653) (lf 51131384602653)) (node (lf 565315) (lf 17180917854) (lf 565315) (lf 565315)) (lf 9335178535360133824700) (lf 9150485872852442087464)) (node (node (lf 2617548835) (lf 103361072824334) (lf 2617548835) (lf 2617548835)) (lf 68725987057755) (lf 3162395) (lf 9150666050922397696102))) (node (node (node (lf 10134560903) (lf 6308806707) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607919) (lf 1062937480237711392) (lf 132504104607919) (lf 132504104607919)) (lf 7315742819) (lf 3252619)) (node (node (lf 10671546503) (lf 8707709954294892953608) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 129754184122416) (lf 68723570860085) (lf 68723570860085)) (lf 16712114405) (lf 131956428636256)) (node (node (lf 103914654638229) (lf 9396011020) (lf 103914654638229) (lf 103914654638229)) (lf 56630687899719) (lf 70927023808625) (lf 8265105209906579554348)) (node (node (lf 15503532199) (lf 120953259130894) (lf 15503532199) (lf 15503532199)) (lf 1135030266232471708) (lf 3178801) (lf 74774777413640))) (node (node (node (lf 900812294652502150) (lf 974958) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466531) (lf 129753110380576) (lf 1466531) (lf 1466531)) (lf 1135039063399366828) (lf 117658213859356)) (node (node (lf 828750302635278484) (lf 8707854069482969071624) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953575611) (lf 990895279094595644) (lf 12953575611) (lf 12953575611)) (lf 140754200477940) (lf 139654889193596)) (node (node (lf 52229017165839) (lf 1062930883167813646) (lf 52229017165839) (lf 52229017165839)) (lf 1974497) (lf 141304224751809) (lf 9150620994035402981440)) (node (node (lf 101166412513416) (lf 1062930883167944724) (lf 101166412513416) (lf 101166412513416)) (lf 17248821409) (lf 3195205) (lf 9932529684)))) (node (node (node (node (lf 1335429) (lf 974884) (lf 1335429) (lf 1335429)) (node (lf 12685025453) (lf 8117288053041151606810) (lf 12685025453) (lf 12685025453)) (lf 108203214755541699262988326) (lf 3277149)) (node (node (lf 10134659219) (lf 81372987424776) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 6308806692) (lf 1564823) (lf 1564823)) (lf 70926084186161) (lf 139649520484396)) (node (node (lf 51129505521691) (lf 6936696424625011425292) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691323553) (lf 17180917830) (lf 106115691323553) (lf 106115691323553)) (lf 141304224719069) (lf 7895981169550786134046)) (node (node (lf 10625756967207516225560) (lf 120952453365774) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1098995421161226388) (lf 3293453) (lf 9150612004428334268512))) (node (node (node (lf 9463472261) (lf 107764152582212) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 10335617050) (lf 1450033) (lf 1450033)) (lf 62129454227497) (lf 3195245)) (node (node (lf 117110136348821) (lf 882780298319003656) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416524441) (lf 7231970450385677025328) (lf 12416524441) (lf 12416524441)) (lf 2023603) (lf 139650862661696)) (node (node (lf 51131384569869) (lf 7231970430594467725324) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910847266882) (lf 15838593132) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 69827243663455) (lf 9150611973642008690728)) (node (node (lf 55528357437477) (lf 1062957271447273486) (lf 55528357437477) (lf 55528357437477)) (lf 12839366271999406669852) (lf 3293467) (lf 9372081023002843512934))) (node (node (node (lf 9740061028098481635332) (lf 16577691740) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 864788446912544936) (lf 96767761055776) (lf 864788446912544936) (lf 864788446912544936)) (lf 13429788193594314408036) (lf 3375485)) (node (node (lf 18143619768329) (lf 8707745983091911983112) (lf 18143619768329) (lf 18143619768329)) (node (lf 139101174472891) (lf 8707854091473201627184) (lf 139101174472891) (lf 139101174472891)) (lf 16980549845) (lf 136354743648356)) (node (node (lf 121508719763613) (lf 140746884644876) (lf 121508719763613) (lf 121508719763613)) (lf 57729259987013) (lf 70927023743041) (lf 8486529189186280128556)) (node (node (lf 1384489) (lf 693635708891643924) (lf 1384489) (lf 1384489)) (lf 69825364451359) (lf 3375413) (lf 12013633548))) (node (node (node (lf 221195) (lf 129754385449064) (lf 221195) (lf 221195)) (node (lf 64324987297813) (lf 1062937480238268448) (lf 64324987297813) (lf 64324987297813)) (lf 61030076833839) (lf 105563719991326)) (node (node (lf 1269787) (lf 9445795890026731372552) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 1062952873535307836) (lf 12819325103) (lf 12819325103)) (lf 140754200477880) (lf 7379454319987958022172)) (node (node (lf 86441664369572614550798358) (lf 882790193923571726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14295916691) (lf 9482761497348356702400) (lf 9298276011418640646208)) (node (node (lf 102266259734690) (lf 103364025614356) (lf 102266259734690) (lf 102266259734690)) (lf 15369789603) (lf 3342661) (lf 135800021090330))))))
set_option maxRecDepth 524288 in
private def p20530 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce63a487390ab21d2a489c04100e104ae0958133023a04dc48d412b943e04fc0958912943f248c0938a1e97eb143c59546b38d7e1acc2ac86ba85a709d416943a789e60e9a5f9c5c903312fc6188824a8bbb17bc2ee4bef83d613ea2f4cb610bd12eee01b84051711019e0678bba80cb019c000806497db0ae40f94beb816e16c632b85b08b6f16dc32d85f4975b13cc5d64be9862206725f3c1bd040d2f960a1808a97c70f9c1e04be184f6072a5efc0ed00e52f7600e811297b70da45df45a18bde16822e4c64d0b91186e32e861a97b3137c2984bd782ba022a5eac02b01092f4e14c84c9084518e631c834297a3057c0d94bcf8056018a5e6c2cb022116f632685bc9797101c54d460183ca18025e4c21b13392f1e10a862197860212196c3a50c410c8e191832d054d2f1613c8277004d2f0e5ac84629783078c0e045db8c56176a5d5c03717552efe0248393069d2ef603d8033025a020a5ddc07500e60afc07b4645806602245ac8460874b18ac32240d581aa0e922a3c4ef0606151a2d1c5a30cb6163a5cac2950522062a30bc61706e1164e32b85928c7f13b45ca44ff89da13fa27cc65d0c7d11ee161847a858313b416084f897730ecc0bd8102976f19840424bb58b4a17de32e85f6976714b41e94bb182062ebe5b0859697572eac0414bad86fa0e9a5d5c3410cc316842f785fe8be7181432b85a68be317c42f98660975302bc14045c389da13e225ac4ed08f5061e26e818682ff05fc14684b50b850a0613582808cc713bc28185428ca71374299428b84e60a2a0c3c4690a6106160c2829f030d19462cc865d0b8d18ce32886328b1b163432984ac8a8f141c2a345e18b1a178414640e381c60a3433185b4974f1394144428784e60a1a144c27305112e962818544971b05640d945b3816617ec29cc64d0b650a1613982848a6b14e425885348e5f13b426b8b908a6f137429b872d8982104a20dc4ed174910562768b8c83b713c40ed43358962130c1ce40fd882a12cc20d40f581fa0a5407a4333866a0a44199472b8e5e1cac2ac872c974b0b0426c84fc8f830a4414e81f68ef71dec3e085550f852e8e050810e974305745cfc04701151046271841082ab05545cec045011518e62fe844f0b17162c31c4b9b8c8217e632b85f897330a741984b97808a058c0454b95857a13fa5c9c04706a112d632c85e2874313b41d04425808e02321d0c2c109fd0e6e1cd84b5074107e60eb842483eb07d414981f897230b0427e4b8f858613fa5c6c2c309f907760ee8b7587fa108a5aec4d709ed180601a820d010a172e12485898b3219742ec44fb86c613ea2c1c49d170d07f62c488f1168607f41ae8b1f167a0ce4027841d06b218042c185cb155d16265ba8b41168611545ae81fd06ba0da459e8b1f161e123c20e8339080a2e1c31e86410b06162430085f906b200041a14b8b866e10140188342971302142cd85890bf20d0a5c3c40508c12e162ce8b818c9a187a2e5cb75168207f41ae85cb0bea2e045878b83866e102c01e834297032dd45a08b5d03fa06d41b488f1167a00bc20381e703892dd65a181fd16ea2c7c1b488f1009e0ce459e835d083a0d6430085830b1e2abc01781e700c52dd65ba8adb094e2dfe0de822308e211cc26e841696eb2d0c5878b7112be2abc01e820d16e92df6114847096f703b40604b578bfa174e31585d28b0b0154200c237012907f62c288f103fa008c00f807300ea0afc0e881f283fb10045878b690806007c55781fd036a008c5bb807512be077c2e7c03516ae02122c2cb1f08022c3c5b48403155e07f40da802f0b0a257c042859b0b12173c0e281e7167916165bd85850b22013c557802f16ee2b6c0f1806306c62cf25bdcaaf005e10045878b69080607f40da85990b9a07140f18adb010a2ddc4af4b798a221192042c07b01092dde00f8a7a89f7013c031447b89aa13ea200c47b16822abc01e81fd1686100456d8b7112be2dd658f89d516e7015403e8237012a16942c2859901092dc600f8b5b8452023204ac07d01292d4601e81e508120712200c47b168207f458f840104461a4a23dc47b00fa275223dcb5b003e11ec4af8a7b8442023223dcb4308aa2d6c557840b007a0cdc0fe8b1f13aa2d4402a8401068617d42fc85830b12168c300860d0c820d641b8846108f629ea200c35f1679076e20081db08452d6e56d8aaf007a102c0fe81b50046007c0dd8b3d03ca07142e9858b0bfa2d6c4788b6f80ea01cc15f81f296db196c3004b6b89261182331c6630bc12d6e19b8b5b06ca0d0a5b4c01f06a12d9602a809494f70dec58f8b3700aa0ea404c8b2f02ee0fcc53d4b638b2e18c632d85a283fb2d8c4af8b5d168208240da8aaf0c62085c106847308e22bd456d852d08060dec58f83f913aa0154193826304ce08d40fe81df16c92d9e07582a696cb00d403d80950b46160c2cb85cb0106071c08b827b05cd2d8e104801f01192d8632d85b696bf16e432e85a496bb082400f8b5d011a257a5a8c4a716822d445aec21b155d2d465a88aae96b7007c201840506a22c3a5a8c07b006a2d440428b598c8a18ac2cf4b57838a2d562cd8b538cae173a5a8c48d094e2d045a18b3d08aa101c2304631841a086c56d84a7168118be318862e884f109c3db843f0e85109e213842d0e892d3e213842b0f2d) (ReplayFast.packedGroup 6 0x20a68fc15d1949163e621858e9a3b0dc45c083bc9a3700642cd4d19865e099a68bc5d50c8d3456608845519e131d60158c749a2700ac688c4611a1f2d640424d0d875e183262dc09d18b5342e01980849a13092404b8d078c62175a682c177012d340e3188cf2832b1904323859316a617740e2824f0016065402f4d018b5a185a67fc4e5050d33f628282d299f7083c22a85e519ad33e603c806299ef008406345e5874a179267ac03d08160d1a679c055012533c6302860e99df08dc04b4ced807e29ea317c09d199512b631784ac99d70c040894c638076318a674c22f0119339e0bb83e903353396206840f099532c6027802d06c630446238cb099c7316466085ad0c4533862438cdf8c9e16aa66ec02d009a32c42c786311985019e033807299b705c45d84cd98c0a16ea66bc40b16d711545b54cd589ba104a649cc93011131661f48c5899a70534668c0a10225333e2c8859917f5333604d8102999705cc1d9810298eb04b463a8cb099930ebc0b88c410205331e0788bfe833733040cd8cc58b9216a25a7c14d169d330e0b88092998305dc0494cbf86be32d265ec05502e2046c65dc09316c6020a1cac527072a0f52051c0a3099532e60f384fa996f01340304cb5806e1014659cc93010532c60708060995f0d642f98092995b080410281d305fe08f2655c3e7077932a61148090994f08a40474ca5845e023a651c6611831328629c859c993f0834042464982f6192264ecc9116c908e611c8200993705ec04b45b58182139c06140e58bc216d40724c9987ea0f4a64bc037041a102464ac085192719841a14c918b4a16640424c8f8182030c2738286991b13941454c8b813a048430a4c89837a105a643c4a50a4211ca5f0c385067a2f8406240cb81960702642c4030685320e168811299030d946074c7f844611c263ecc2b0b46017a051c0a30705032e13d80c5819600740624c7b841a078c5ea8a1f179d31e61118200981f00ac0f38c51181e2f3a63bca1f010931d650f808298e704ec1c5865698e305ec0494c6f86be3192636c5cb011131ae5b18b6498d316640444c6783da01c228ec51d09953196204834298c70e2c1a04c61845e1092319c5970111141e2bf857d0a07140c2a543038606141c2a5428d8c660a322dec5bd06e1317e201847098bb07ac1b28063181e0d0262dc3b30c2e17040814107875e041a62cc3a9077d2d9e0798b6698af16840414c5598a60d02627c40906be313a629cb6d0be9314620483650685313e1a1841d0bea2db41ac4c4d85fe0b4a625c6030b32020a624c4df0a65311e5b6858e8b6f16dc6234c2f807630ba623c09d024a040a622c0d301ae009a621c631012531062de85a9012530fe04e8102987b142c24f84668b6f16dc60c4c3b804201ca61cc407089d30de1a78c3589c6104a619c361068130c65ff8070985f11845cd8c18985b08842124c2b809a1002614c32f0361309e0a08ba2984b08ec1534c238752185a610c3af0209307e09d8033011130760248354983705045a74c1987160d1a075c0eb03d9305e3278486982b2d841d78103002a178a609c3af013a041a608c41d06b130263278606980f0c7c6044bfb8056020a489c0ed12252f4e024839306a92eee1d9864897730c1411c82a6976301340494bab842a2f52073c0e701de0a9a5c4c04d01292d3e05080c28cbb05ec30a865b8012024a244c455046e12220f6c1ed03de0a9a32cc04d0b2e18c404a4639866e18e232bc07b1755191603d86448cab00dc5c4464980662ec2315c3371775189619b8c068c2b01fc5dc441f89d6107a1a0c33706810d1619b8344868f0cdc1a3433f866e0cfa1a1c33706850b1e13682c686b70ce41ad410980fe0422083c07f020d041603f810486b30ce41ac45ef88522d3a081c07f0205025e03e8096813301f404c409380fa024a041c07b0105021e03d8086811301ec04445878cb2161a2f6c5ef0bd917562f785d48b8317bc2e045ad8bde16b2306c65d0c19173632e85cc8bd718ac2f540198cae0062302c6570c09178e32d85e28b03196c2c046138cb61922308c65b0c4912b632a84ac86e3184c1b8460f8c220dc2306c60f06e1179630a83708bc718341b8428d8bca0a322c3c5e3051900662c380188b03160400c4ba5866e0d94202803117f52d9603e8b6488f7010c1a8438189da11ea06ac38101a92e462778ba496eb13c45ba4b8f89da2e3a5aec4ed16b92e2e2768b9083bb13c40ee41f989e207e2326c3651715150e27785428a9713bc2a5454589de151227ec4ed09f913de27684f68a9313bc2a4442189e21082211c4f108450e8e27983a2897f12fc5e946298c9a18a25d8c07b024202745d8808883f700940fd8112981f17dc2c84c0d84760b345f34c0b83de07b40c18181054d193e315864e97fb03b45fe4c0986562ffa603c0370436102c5c44c058a0a0812601c07d0b221694030809301b605bc0d54bff80ae2ffa600c221011d2ffe02c82a697fb030c010807097f70d0c5fccb9b08c12fde0ae8595807e022a03cc5ef0b2901de0a3810e803701dc00d807897df13742984a2f8a220f0250dc04f179d16e632e85b8922b286c48f8915023e250a50dca1b023604d45174a1b94c604a450d4a1f8b22166632e8598923700ac5f7474b86322bd230fc61f0c9a17ea3a4c51108c5)) (q (ReplayFast.packedGroup 6 0x12c6dc882c9a370e1468d484f80fa0cdc09a883700aa213a6dcc07d04e209bc704448189020f8a5f5cbeb0fed201e1658d4302191fee3fd8db9100d383619381ae84d70e2c1354e0b87ce353a704c0190b4e1002703c7cd175e2fac01b833700fa09c4137804d003220dc3fb88010b4e045c09f8093107205bc6dc4e05870a09b2083c129020d380e0208072975f04a469f8baf020d36860208bdf01da05040758c071b41346e400880904db01040768c1a820f09c41368106906f09c413780371a3634f2414c83706be20a2135c27104d600cc09d80b69b7302846dc4beb806e09c41358d4107162faa651c03719463502700c26f04d600d40e44beb82762fac2cd4dff894611ca6fec38b19e937ee02380909bf3045c5cf4df7829a2e8a6fac36908f52f06137826b1781335e1078cd69be7054c1ea40eb9be601cc07580749be7016402b8b6703da006a0ffc21f059208ec0ff4df18592080a6f7c35f19652f7e0208bde8be701542f985849bdb198460f4deb883a18e26f4c41d0dc9379e04e8de5846e357a601c2291b49197e0268c028a2b013466043b18762163432f851487470d940f583a30c9918be08c862e9bc7136427b4de180be377e00581c4923700ac48d8a1f1b19377619c85769bb70d8c68a4cf988060d3248ac229084918561d483c2815702ac03245f1808a02421d1ccf90bfd0df61be83a28aef0ea42f1451386c63042268c455099b123c23044b5841a02220cdc17703350c6e04e861485ab15242a382fd05d504ae09589148503134414042ad855a133416a8501063617c4289428789c20a1a15ec577057a12d26ecc3070a912fee6218bfa9a5f00dc697866119e92d565aa81c89baf14941e94ccf82ee28f25d3c02b009a333c03142b385662e9a6eac36515a9136e2018cb2856f136c15b84fc9ba7374c50e812914e1374e08d8135147537466e8811b024227a26e8c9e1025a28726e7c4a51b9b148c2394dcb8b26017a6e4cdc9131a05cc4e64dc982f605c45394dc78a5a11ca5d9c15f1765183e2fc860e9b8b136420a45f38be630426e1cb8f0742006a6e0c5ad0c5918560bd861516be1cc2172c2e5066536fe04b8d07049515ce189850f0ae536f609a808685570924155824a9b7700d464f4bcd82a62f326dcc2cb021934ee0f182488297052c69d4db782922e726dacc2b046e36ca0ccc12302e20c4407081989b67341c1244db1844a023a0ccc199198a2ec26d7c2b5050936b602a8c109b57013406d816f0b1f163c030476d8ac21db265cc02f19711dbe2ac855b0edd0ff61fe84209b5309f43a74da783fe00940894105875e05c40824da5807e0232623c04f06c613ec6238c109b4716942cc8d4097a30c9c5e84da1830606a26cfc1510b2936760528181021d366e15982849b33144422a8bc2883f073c1fd841e952f05dc54b4d978596080a6cac231011d364e1d7811f020528be09b83e9075228ba6c8c03f044a02326c7c0370681303e1b2804d181d0d6602783589b1b08540424d8b8bfa0e9422f4c578782315c3114383814e0e0a6c4cd590111361e6ac80869b0b05441e84d838cba165a6c0c1270cb935fe02383549afb009400f80c69af7046c69e40fb853e0a4407d4cf7808233dc0384d7980860d526bbc09d0c2935d60bd8bb09ae704e40414d71842e02224edc15d011d26fe18485488f2b1e544cc89a3080a26923cac7950812102c4ed4795937e101c4de473782ce0242399c7950e6e10bc3994a97809a163c0314929952e24a24b0c0cf031502f605e89609adf00dc0424a97842a2a5a32ecb610c6219726b6c1e504fa072a64dc27d12d92d5e1a18b57039531a664d8d5f0b4a000c6344cb3806e32ca561c4370d952a5e4a38ac3042e2a2a4a3c211041a2a5a494c929128e082c499496189ce0a22498c931081625826b5c04d013135a626c84fc8e63015404c443f8e6210fa6b3c1eb03ca231a494c215041e084c4944795889210cc3ca444b8862111c22587429acb01340314c5d8062317232ac3370ca9016e02d8bc4902f101420388169ac702740918d5e9ac3092c6838b649abf326c6aecb5f0c291cc63988d5d089610f439f4d5d8e621d1422287ae8e63111c22684410e7910fe398843f0f1e110c3cb443f887e11243c847318e6a1cdc21d87309887013462185969ab7085424984628cb7196c0814d59970a0efa6abc5f718c5355602a83588baf092c2ec85d70b3218c404280010131035e06b80cf00e5354e01b8d209aa300fc6744d4f8a7a0f8a6a6c1671a9708ac0474bc397860222609c32704c50b5e60980b705ae0f0a195c61f078503be077832b0365352630f83be9a8f03b4020831f064e0cac6478bff013e319a141c0f1050603026a2c1131a8700941024d41806604ec0414d3f825234f601b80828b5f038408c809d016616bc3188cda9a77028469cc2cb022534761d48d1c883715242a182910962170a1a9c72f08360d4a2bdc57d0af613545c54d11806a101c6884d3785ee0b4a69ac4e10a0a0b4c14882869a6734cc39b873308521cc2699cd33088610dc3c64d338f2a10b43c84be387522f8a680c07d02f60ecc68080929a6300d4697c21b0109345619c8d149a5b113c2c586069a5714242394d298bc618f42314ceb99d62e8a693c14707a1349602281630121348e0158d21826a) (q (ReplayFast.packedGroup 6 0x2ad4514845f07e6142471846df8d6a2ae424d86dd06f21b540d9856b0ae21b841c086de9573390c2488ab89197013465b8bcf01b6077c0d48d6b04bd163e026858e902701b471d88130cab195440ac40b080a2aa2409c45b067603f410d821d1c9a2a5457a8405093600dc1a185ff00f217dc409881519661b1436e811706f2232c6a3865f1179393601b8e49068617fc03c8157064e086c104845b067603f435a88cb1c9a123413383a10dbe15bc55d848f1579393622d833b01fa1b141bc86dc91971ad40d986d501b603b465b8b8f1196392e2b886de9c871b7455d83791572390c36a4e49880a391e10d8aa89c8715ac22a845e9c3f189432a821d132d380610e821b1521325624884550a1a04e45e14bb9806e1882551c4911c012a861f9815907a1269e09c808893472f5450f8cb688a7100c64a406d9c86391c197803709520fdc72089a300da082410d826704c6077c0378235036630a408b816f134e10141a185fd0bea0e942c5863108a61cc455149a7806e2a84041406d865e12a41fb8be71c8200dc4d38405068617fc2d08089022e13d40d981af01e601ac037806d178a2ee413249a79c820fdc254832f006e269c0378265046a0214550c5970b3618c42fc8b8316ca2a825f3c4ed09de15f24d3c32f006e06cc614811702de02242cb859b0c6217e45c18cf31541268e254832f08b60cec5f382090436099c4d1899b0f2a077c70f89a69a1f00dc68744f589ea06ca723c33b1c8913d606781ae88a71154247845308be13d4284857e9c8b0dac7204e4386ba39062548e3c97cf18ac4e744cb97ce132a71fc21b118538f61fb837a971b03b45c64859827e21626b5c16f046a35aa71dc625133938e620584649c6f046c0b98d729c6b00dc1e783d3070a045c3304e3389d213ac2424e3182a60f4a717c35f167538b62048cb28197002c0654e2b841a08545554e29841a2aaa713c3431c4b2ce4711c4091555388622a848f170d2eb601b84051759387e01b848f06be37aa088c147022106b6194814503590f5e0ac83d69c3b04ec2858bc29c3707ac623419f87d60c640cf4809893e20222e5c5cb1b1938660af83d6821300242dc81088b6f0ebc2db432d865a119a70bcb83118517b6109807f075e17b270ac2130a22119a709c1d303e5027e04f80268aef11542bb4e1188aa178a707c4550c1917b628885ec8a931ae437882fd85fa1522704c38b14e1380622a8462982f11542498e008c731074202849308aa0d0c13786390bfa090460b4c5b80fe316a052c0a5004d381e2058a869c0300f4205820f04dd319601e8c649be7033c1534bf184262fc26f6cb6d18210366074809f01b137a60b9811d17d1378613e82d89b33084c3a44c3f823230fa694c3af1b3117b622a84931a5116fe2f686468b77038431785bf0b76174c2c98de09b73004c05b4d99823e0efa67dc33719f535ce18c83eb033935b66ee8619145d352601e840b19ae345c0e24d35874a119268dcd1b049d2f7611280918596053c5ee80909a3713e42ec4d1182620e2c62c4c4f80fe313a664c2cb05d52fae205820f08c1298e1f6816d862a06720b5c16d17d605aa4f5c32705d927964f5813f027627924f5ca63027227aa64fc38b1a92318a330c0890cc20d02639c22d0a5a11da637cded18c5319e1168dc698a304d462c4c4f8766178a60cc04f0ff9305613c82750225006600c87ea97f308146268200821b00940864beb814204525e0c4b10982105a130c26104c60ae40fb4baf991208125d6c35f06852e8e20e8947892a14f43dc487d892a37a207bc0cf01ed216610e8d9890af00e46b64839823e33222dbc03b0b6d20d603f8c1485ab198c16a42ad8ace0ab2324c3b30c9120ae10d8d10905300f4627448989261222412c02f1781041608f81048e6700ec6b945af805a16ba225c44b0e650a0e0208282904708544a34819807a31ba2c0c02f18a113ce19b8c7289af00ec60c442d844e37c220fc42d083d09c61708d3484df2fe41a14269808e0d3a05ec2b5017903460688bac81ab13cc06a409789ae0b0200cc0970032089c2968475080620e4137882b04d22062137c0970032089c2968475080620e401b833b066e01f4138826f00aa16042fa834306be20a41348824812f20e404b883510fa208c2048269806e09a241cc019044e20e42968855894e11ca37bc6f50d7e159c37b4839812e00dc43e8855066e01f4138826f00aa16042fa8c6f1045041e19382668033006441c8859020e206241bc35d06f51ff61af8c10803320e442b8037066e01f4138826f00aa160400c88370b2e169c08b8139010a024c3fb821702de2e8c3fe4107881200dc10b81070109215e42b81271071215e69e85970cba01f419b883700aa215a427c14707a5209e0c18bcc90130c6412547fb85f208f23e3c52d1be516d6296847484d7124c2434269993e0834083c59f0ba6380204bc0970f8e17ec29c826b0fed025e3e385f516c2041c40087c70bfe168469e813f022e354c2fa8b61020e18c44398269046e025c0b78c270ff509a670387c70bfe168469e813f022e354c19b803700fa09c413785f50b02012c1da833b10120284020826901da09b42da8c270732060c0c084bd18ce044c16588268f8f381c4398037066e2ebc5f5884f1a36363c1ae82690f8e20044048bdf1b42) (ReplayFast.packedGroup 6 0x17fc00585d300f202ac0e3418f9022008403881a9031e10246598a7702361ffa0d4c1a910210a0e5558c0f042e235a0d4c27100e2008419b8157064e0a0c02080ed035205bc35a88b90ce232cc32b8409070a09b451348b9806e008435a832702ae03b40d4816f0252389c2fa863119e6052c51c46d58bee389a35ac0ed09b60fcc5954283864e055c138820900e2008401b82831966020c20485970b36231c318859311950a0e138807100421ad4094828302520084607814b144d1ad6138807100421ad447b8c0f15611ad6193815700e20cec07e82710412008445c88c708120fcc7228a290daa1ad447f82bd1c9522e601b8477864e0fcc5e88dab035d0b86062847080e301c41708a0f09e62ca2170ca1900e200dc25382e1094e11dc19d820918fe100c65988b9025a04e40908a65018a288245cc9ed0266046c50180c513c511de25382b3117211dc57748b9806e129c1598a0305c2085c4fa42ed880611d2159c15f064e08b429682ed18e60acc0834477827227ba0dfc477037e0f4a408c021102122b61658da690232bc4407c21715551fd645284f311ed1fce0108a108683114c09088ac815b17dc056834088a7057c7264395825219721c0cc0517f101c6038803708a60b2450c42bd87020af40d940cd855e01345c48093039a0332051c39507aa1464051462b844611ca294c13513dd136e0ab832703650c962878be285c302142cd85f9149d038e1118266819b033417980e281cf06ec103407181ce01c2164c4a718fd039e10b8aa880e301c407382c9136e0b8402a8ae685c3129c01b8c7f08062bf41a18bb519810b2631580e780e20cec50c84a713de129c07341bf822e136a073c11b026a08246338a4718fe031616584730a522eba060c0a1013f0504060407195de008419d80e700e2055c062407180e207bc0208209101e204453f84a718fe11cc26e8417175e06f41648bff013e07b2062c209067603b419381b307e628642538c7f08e6137420b8baf098e0b841cc80c480e308240388157037d01c6104880f102229fc2538267063a0c945ff8070837f03b4193810700360de40d940e781ce045c0ab88b9037e2642073c2091432129c07387f313be077c5d387f51171277e1048107117206fe5d38cb3037e29523f9c4a7041200dc3f981df0fea22e44ef8d64949f0d0c2018c7e8feb129c193826303a61f040fb8295057e293a3f9c4a704120cec0838c7f18ce11cc26e8a7d175e04a41658a2081cf129c1048991064e041c13181d3064e1fd43f987c103ee039c14a8a4f8352052c0c54a1980422ce24f7c4db18fd277e2c88c8518fd229e0b88d928fff052c5204671875e04a419b8d3f0cae165c1c28b61199a030a216c23b0859195608b838517f918ae0108af081d303a46184283829622b2138c02113a1063e0108aaa81e303141388205004a03c2080c3b302f6353a078c01f01850086010865480d7010403a8cc70035008670086550042391c01b8405068617fc2d0821b041201b45298cb5177a277a010c62b1c8e101422d833b01fa040401b83430bea18c410d8209179232d43628117023603c4010806f0ce2063c679814b1445008602088a70ffe0084035805900ae0a0c54c80c08fff01045e2807081e3052c3ff40718082229c03880f101d20a9c45ec1bb0471229e11d831d04bd18ae10d8d6a8c4b054c69c410193de229c08080370c4a02242cd85f91c2d1896080806d0266189445e821f0c5527be0808e2e914f040471f462b915e046c09689df0296229a080ce510c9a17fc03c85a10bea101465a862b04120874312863100da0cdc70f8101177a27bc08d86251c922a42080c987149e01346cb807b143229643188455012604042f14e1f8c4a01b401b82351ca62ef471d8e1f12cd38ee0268cb7031e026270fc6251c76387a729c2351712261a728c6251551393e1f2837a93df27bc4efc1170236277c726c2cb1a8939260a58a249c77046c0a589789c5f01b431288ae9ad701b45294c858bee32122b0c50d062a0b7229dc53b0d66156c2b086d8978709d413b82068af7141c2bd8b8b0962152a5dcc455080a123c1374abb865e12a413146df91ce0d8458a406d8dbe01b45a18abb091e2cf255dc06d0dbe2d0c6b58bc30816101455d4aa396520d7c58a4a95952a2a8c1af88e0954723ac54ac36506c22c6236fc6df0922126c59d46df8dbe0d7454a837b1ad60fcc551850b1772115471d8b879a1e119a551caa5165a102c22a849115452a566b586df091a2a545c38bb98a162ee254ac48d1ad61b7c54a8aa508162cb45e1c4551547343c2304a959546045c0af8a95170f11547178b1c952b00dc044859f074a2f0c5c384610a1a102c54a4aa3902614246878467154638ea3cdc53d0f35390e2858aa29c77102c5564d6b8dbe391c1af821b1539008e011801f00e50dc61b88ab997020f0a2dec07b076616f46454a9984e60a9a549c50b15d528a619383f3035e0bac718830107e613d40c581ae93f31154248845e90270fcc1e946e188aa123c22f46df80da204c32a821b043a392436f83270dc11b7e724821d04361b7c370ca9515ea2a6424d8037068617f41d2845508be14242858a9307e60f4c08b8cb48dbf392410d8cb3022e116c19d80fd0d8a00dc1a185fd074a1b7c4fc8abd157613cc0908455091e)))) (q (q (ReplayFast.packedGroup 6 0x1116141844b0f6e10e43a244438e1e1c1421c8718885734cc221842b088a11043a14443888610d421c873e88871cec22687ac886310f422184310f56111c3d64431886a10c43d744438f221e34217878e887b17bc363843d08821eda214c7b30f62154c3cf44278852109c3d784430f591be601589a287b30f6437c871107c21c5237cc3dd07b61c4a1ecc6fb0df20f6437e4ccd8a0a34da5d3c1d519992d460188ba709e6020c2cd85930b2e18c40158b5087430e846f18cf69a07142c5f14ceb82ee163a671cb631981324601b8c911981335627b8b5d09aa11ba667c17719dd33360e880268e4b102c39241cb9b9228746678980838700bc02f4005839600140e14a7b808a29ea5e5cbcb16111cb6258872c94932ae4321473d86d60dea221c4330e7d10ee0bb8171149110a621d84430e7a10a43a04443888610dc3d5443b889210bc21d873a98972a5458444ff895213fa118c161046107c614e829103e10e8e01883a297eb19045b54061819a01825afc1e7174d2a4e0158c4b1aa91d760248ce506a1197608d865d0b2e35ea198c2fb06611d666458b5f1ae91d5e2fb865e8e4b086c35a45f1804a0452089c37f022508c611885f08b0328640948d828a0735942c885f70b010c1e18385028e431c845498af08e4314345fa471f8e3e1d5c39083e10eb91c7e3ac871f07b21c923acc3db07ba1d62500c1e303d62aa2403c135025a28023b9c55b0ee51cd61af873485df089c40342ad85de0ab2663c0a119d5036602b80d897c300f45f04cb58b4a16646dd4ca986be02aa64cc1e3005636ec2e7859b0016372a642c6511a790bce1c28afc855f01f431885e3001a33020bfc3391c21018e01781e300c5037617982af039a03740bf4475870211d2640c4550bca2daa0d2c1550b2a36946fa84e306d2010c03981a518d60e74263841298e7083c0e24c6b86f611ac5c94c5588aa356a300c497046e1802628c23718d512ce26384b3073930ee5ae8de3183930c62fa8b6d0ff9306625380aa97e72fcc2d44c1588d23352607c1ab035e0aec07c433f880a115419b84f90bee183419f86e09813144457a4c05803a30ea5ffc1a700352ff61c5813b1ab2307a5ecc21504362a1a3e2c7c501552f2609f8810978b36b46048bbb891e107422a848692c327041af89ce8f8b2c6c1af8b388eff0c144b0477d902a389217cc2f9060a06c217fc2ff04091dee585821b1535154637b85510ef61f143be45518aae157c2a8877e8f8b15bc2ad87c48efb155c2a7877c8f8b159c3e247738a9e15643b94933958a2b441c589fa8d6b00dc35a4931926624c235ac6b5011124ce202840912652e766d9809496f709547094b558262339a5a8c0cd196d2bfe0a683d095fb314409a8ce30c4600042d08d2095f30c446df4ae98a423262573c1430b29191610e81390c891cde1188736957f01146544ab18c62100254cc037066e01ec1d785e30b2e2862546c15b1b612a0e0b08b9c94ff11542498d9894af124c6df4a5582b6352a527c02b011128e651c8211041a2a3251ccabf042e2a0a514c54f0d79289e29d86da943304a40414a0382a2300226cc4d90b8527e62dc8102813f0104139827901da027a4fbc04116f51ac61c5827d0d6127d62968e1893df002c5a849ed82b636524f1c1471829277e6838246934b082413b8275040925de6838bf0924b2d8c69e41c98072072247fc22b02d123de465882e91af340c2cb48cb84ee09d41118204856b027441c40c381860ad4064463b843e18ea39acbb91c4200046f6863c82cb0594296839307a91ad635a859a8a27013c289417382e618bc1d987348b7f04bc13e82190a1a16fa463c173177522ee1b08409083a079c6968c18915b00bc45648b9809e376a456c1e7188d22963268c531831227628589f8906b087c6cb4359883a123c1b181e7080e34b41ac4091845602422dfc5610b7e119a31dc1531159118668b84608bab113c2ea863a902300d46b847ff87b212121e5c3cb08e511b623683d28feb20d430c4411880e10423f9c039025e09f405841c984fa07221dcc13904fa2d54044433f87720cfa3cbc95306be256239ac5b90c4e0f8a36ac4091bd51ad62fc83468ba314e42e846719b5e006a08ec945023a2492067c0cf191d195e14483d1098612c41cf45ff865e0fd40d942ed806e17dc17683428a5738244f444e5882e13942718d7c88ef14b47184411843611542478644873314947184341843e0802144c3d117b20f4a141c44b0f2e1e4c21b873484e3138c1cc84c7082d071e20884c7073d02ae03880ab004200dc042859b0bf2319455541a987162caa0c7c055105102ae0c78071004202ac0d48e23196502ae0558cb300423892055c271031e01c40108037022e1fcc279813901562be41f98ae915fe0f4402a838518aa3042055c18f0fe613cc0108b2b022e082419380ab04e2063c3f98121004200dc1f98a2917a206bc29580f302de0a2417381c719e61b542d241c7859628e20d4c021142204b453b40ab831e01c401080ab03520a0c46381c71c590a0e607804d13ee31d452b41c7914a04b445d41a980420a0c0108037035232cc20489f7118e13cc558815f08ed06a601081a9041222941a087f48353082460789f709e604845588453144d02ae01b833b12ee22744d2879503ce31946408cb30bfa) (ReplayFast.packedGroup 6 0x1dae1c5804d18b91d4602a87fc8e8b1d443a28133026e04bc4884763883a2a4a3b0caf504222b6a3aac41d128e1fa212cc25900350cb61348b93070a100c19683c28b97124c10a86fd046e00042e5475399c62ef21a5c2bf06951d464f28745121604f449141c789c6071a3a2c751100e1d144a1475193ca247a052c05701490bc617885e08e9b09a43a3c4b318691c2e05d8ac08e131c2c1ab87088e8b04c409b890c845708ac6d24743806a085c0424741985608dc670473f80860d3a1a5c1d306951cae01b8d8c89970fd46eb442396ba378c1aa428f870a0a3a180c121027628ec09080330e560c0451a89811b1a314452143018e5604b40908a1d084604e408b81f7115228ac22d83f300da20145168a33064e2f446fa8369008606bc1a780eb0efe1cb41c8838d0602132a39dc63108aa178c00684008e730ff43c2472b825a048450e8139022e1cac52046d583ca1b52211c1210846260237fc53d0d1d108e37f812d0242287409c8117144a1cac51683f3009a290452184230b2e18c42008093145605bc706472b945a14b44094719844e371a38ac36101551496296852509551c4e10684c88e2336345b184008e1f083464c470d8f4e1ea42b387748dff048409d8a3a852b0a5414881888df71bec3aa854f0ea51bee2ad85550ed519f613d80048cf30d7c64b46778752142c655453983c600bc25f42d7813a0ebc1c58c630bea17ec5b0853917020b5a33ac14f045637ea189c3130416092a339c14505dd19561c583bf0c3a17e462f84d68343186c69583c0830f0ea40d040bb95e62b944da80bb15c22a4402a882915dd02ee32a88d3136a2bcc0c38af118c22a4405d8940830f1954469818719da25020c3c65511a62bcc22a845b06d237d4021834f15ca0ce44da838500fa20f441d867301d6390418f8aed15ea14f433a837b15de0ff4396841d0a86061c3d087790ad61efa33ac3e507e62bac3908d1c8ce71954469804306d20d3c1c289b514c219cc254837b07e22bb457e8aea8ce72bcc57a84910ce62bca32ac65515e519ce37d8aee8cab2a4457788ad15c9120e10d84828a6f0e1467c441988aa10620eac21516d618f432386310b4210040008d8c81772bbc01a81d506ba18045608223094e31fc239837b07fa142426e83e515ca2bb414b80bb15ea39046438a6115d6201c1d48c5683ab2bbc0ea86011581075657784a718fe0ff45728055083a20a457083690d8d02ee05d870e81a305346fb8cc7031102ee0ea80ed14c201041b48df5177e0d3c2718aeb0176034420a81350cee19d433e8357089a19e433981d783ae2dd20eac055107a20ec386865503be1bfc57083691bea2efc701802303aa015c5ba853715222bcc3888ac1041a125c37e471180d608ec63c453795da37d41b481df00aa2bc43888ac11c821cb429b8af315ea150c20e853d0e421efa388c215093a1bf4579470d8e1a2bca387c6ff15c11c3602a870d06d22b844148a908e1b298402086ff15c22efc1a78aeb070a2bf4576467981da02ec53081350cf11bfe5778055152220a4579465581da26d400d865502de1bfc572465581da006c4da8ae506d2309c5168ae10caa05ec57646ff86d22b8432ac0ed00360d740208cf30b4a16642fb8d3d0caa363a37dca9108aa20aa36ec20f03c612da30bc38108e5170e0a48abe8a9b27e42d24545841a294a279c36509e507660ec823c8993125c0f58db4898b08dc29e848a874701341d144bf809a35942d18400896f124c6da4483806a31dc65c4427884a23fc5cf442384362f5220cc48f1055104e1af8020834301f42f140f7834203da1a5c3051be50b8e1718cfc8583198c239429982ce365214bc54d092a14f433187990f7210d421c87c305821d1a0fbc1f711ee21b2147c4030d3d095e117847083ef094414c828f03ee016c26484b708b6106412b886484ef2ec45da8cf484eb115430b425184ea21d4417805b099212dc20b88cb19da219413b86fb04a109de3f38ca910b50946128848f0db909d602d882f04ea232c425427590ea016c12884c9096e116c20c86fb109212fc24787ab083a20fa02dc82f00b637d426484b71196104a02dc865097e12dc14784fd00b6094414c828f04ea07dc141427586d20a64147834b03ee095a0b9c53d02e5095e12884c9096e0a6414784fd0846109a128c9a510ea1bfc26484c5096e0a5c147870d094e12a425f85450b8609446d284131bea09d438786fb0ebe1d8c3b084830ab61d3412b875084eb21fc42d87e719522c2a128c6ff04ee09d412882068e1f220442e873510991bee40b86fa8cb319645ea470d8dfe129c43a886510da20743e7835910a1016e14c829b00b50ede1db817e8e0b1cac39c85550ace15ac3d347038056386a37dc815109110a637d84288d4b1a9435585590d5d1bfe14c8297047a2f0a37ec237173909e602a8ab084e709cc13c89f685d30ca417446d382b62e7a368c05900e917be2f786ec8d3f00dc5db8346897b1e5c4a7444b8d9a1ba41ab86d0888b153c34f4443897a0e7221bc1bb04090f761c589e083db10dc221412787b60f74369406b83da01aa08ec127023a2472093c127146204cc5104127824e046c5324283888a0a0c2258435089a1d0221bc437086a113438144378dfe10dc38646fb8ab215943da45ef886e1b922a9c4330dcd)) (q (ReplayFast.packedGroup 6 0xc1611182028377089c4bb82cb040a00940dd823d060a04520c8c09d00760ebc08f861f09ae16dc0c885b286df124c53f82370c8e17745f8432b8a22102c67a832b0bfa0dbc69a432b865633d23bac13707d21dd23c5c49312151dd60bb8775199d1b46105892e839f073c36840b7806602da3c4c27d027202c23c3c1e51a111dce6a18c828d3f085434f42e985960ba2042c215039e02123b8c21113fd1db65b18cee851b084c13e81e5080e0a3201ec40b0079073e2cf81cf0b2d1b561af86d48a37146c2394743844e32b239dcda30b091b6e6c584d68a1704ec2858c1f0f7216741b78ab8861f079400241e1861e0784123456f81da1b6a259c3390add0d561fe842109660d5225ac03509691c36290884e8cab082432a46f782de309a091c09d02463792379cc531b59021e46b80868ddf2f7456046db82ae06ca36cc48f10b11b5e0708a04839f176c3278631039d1b4610a8d0a8d930b7404946bf88aa205a074c2a501d11af608c8d5e8ca30cdc3288cce8adf19442c243df87be15ba32dc02b0cb5110e257844287bf12241ef8cee896f083c25b46bb83ca101c63946b3808609a4259847a8b77083c2dd40c999fe03222e5c3a9026a0fa46c3448796ea075c368441f85a2334217ac509109d0b0e16180f88197036c06540b7827202da146ce151a2e00120e7c2150926115411b81d50b961004244858519de0aac24381cf083e014417a828c8d3b33bc328c5ad04e9162671b86511af505b60b6813319090c4e3a1858906251a6e282865285c3089c170466198862f522b4c50f0ad1171e1818dd90405161e3a18b85124515760bd81011b82026223cc07b0c62178c23c8b888aaf155c2ae86ed0ab21bc22abc6db0db2155c36b4571875e171a269c9ed0b0d06960d2873e84a7094c3f342a989a60aa216fc2df199915be03e873a807b00f45ab44c58932131213ac07d04e910a61f284288adb20545e541a597ee06920c1c183022915a609f8c56885f1b24365842f0d8d111634d84450d39158e36785630ee61db22b1c78b0f12153c3c3455f8cc2157c2b4856f0de5157e35d85630d7914ee359853b144e15c437a455d8ada157437a455b8d7e156c2b7855f0de9156e376855b0de1198637786ed0ace1ae214ac6f7052a28a435d433183560cc40d94579806e19822aac70d0ee61e942aa87708a3b250c28e85788d7f1ae435d85570d7d265e204861e8b4701346b285a3012921b6070804d16a9215e026885082db05dc099816c864b04f4192465b809a1e9a2e3c11f02e20fa46f485c58b8e17142dc86310cb5009e02080268f5b082c57240d98082035c06c461f89ae187c43645ef827617ba3d5c7ab132e08444ca41c184fa04e40e047ab842e083456045ef87ce0ea464f45d1972a06c205bc27d0f0a0ee442b859a807300e413e87ad0ba202da0f9cba703e5179e1d781291b1107060e080b681d301040744587845224740a1808e8a0304cc6f7416d87d605b216ec1770f550b6601989a6851f11bc14783ce858f02840a08c8e84870784121858705b20b742f38501058d067618c83ed0339154e1b18888804f028401341a983522c2a224c5ef0892154a4fcc38b06be0cac631434b835e06cc1a5826293ef04fc57049e5939604fc4da41e983d20c5c12749a5828e2e524d1cd570c0525de1138d968a9b1534679494f845a304a4a3ca3f02a62bba167c223059e080a4a2c27d027202d24a1c5170af124fe0a98a909257165c6a04923827e0c9248fc5a50b3236ec55545038062140a46fcdc70c2d22fe45f840711bd0db602a836c88eb08a45b88474923b08a45b886168eff086434b474b81c2243a0a9c1530efd0c563a58adb062a2b02488cbdd132d072600981c8921b0384675490b8b0a08dc4bb474b86221d2a47fc2c51bc123de03f8d0c8c43048c50e43b78c420edc2cb48818c0617dc15d41b5836a0ee2338cd9b0ce121fe20482171009118604e836d9aba31c200bc01706da11840e2486d87160efa42ecc4118410766102830503b1216e0f28c388dab00f436a4383871a0e0a42bc5b11b7111ee61b847a90a305ec0948cba8e832b4453d895483f7058c0fd8d24844b089421241fb814201140878cc7031207ec62242958aaa156c37940b988aa124c3a040b58172000c05a40cf852a033c0c4429385261fea426c38d07a10a0e14181dd087d212e475884983ca230a3a3cdf50e8e1cfa086c2cb028a0434103483f83ce2804543483b991208023d3c1350f4d06a60d48a10905f23b453b80e1142120ae11b80371939205e67a8b9b17d520465628e0715ad201e5548aad083a2a72402c03719251f9e0e987fa83e3074c0f8823c877300e41dc427384e6351a265c15f09951f0e1168dce85530aa45d447b586d223821a1c0330f690aee01b834281ef0aec07b473f86d21cfa2ddc02d0b75031611380c48773085c1dc47b9806638723dbcc6b084913961ff84e48f6b087464a47b38672383a3d8c20f1a911ebe09b8a62813f027c6d047ad8416215a3d5c17b14390a4e1498b988f5328e449f8935041624aa3d3c17719751e7e6f184f709aa0f3a3ccc0551921070600981c08f2308545b9426f88aa2054137478f82b6022a16bc12300760b5a281c1e706ca140a3c6caa9043608644a24785827220423bfc2cb044e35123baccc517d1) (q (ReplayFast.packedGroup 6 0x2554594815507c210a44718a0913861e94566442988562b421f0c155185a134a12bc26f16520f846d2820902aa09bc2148ced04ae2824581803b177208a45914257841209bc12b842b8be6272a12bc26f158e095c39a8ade8853165408b815515ce06941e5804b083a282451b89c308c22c821f0c26f12a90f2e6fa836907fa1b1a137c26f12420f2c1f08a7514de10861b188b687c32e5c6cf8a1d0b2a059c6768a5f131a08dc4f48a731ac629821e5ca7512422e5c1f08921131a108411f8c2d08520f2c45788d08853294453488ad1165108621088b513ce1e9452e44218be6297a1f0ca75124200fc5ad8d9f07c233b42108da5041210a453785f30e6a264a214cb9711762972210ca5b14d217cc4c543e186d206141a2c1cb0d0109be1f9834502aa2fdc0ae8ba107c207d4137835d06f60f441e9846d1896071c26f84ab073e15d42638421085509be5fb83e103ea2e841378aa9085212e45d08bf708da0dac07e86890d8a280440a88fc897326f429c88dc88530f845d08155159211b445d8ace84df2fdc1f081f513b608245eb80290852125c25c826f17422fdc236836b1ace1a2225ccbf703ea2e845fb846d06d603f434486c5140222fa214c3e1174205542368ac5116223421f0cba102aa347c5104345868a25641f0842906ba2efc25c84bd92960d9444444b986ba0fcc5c680ed17be006c02c8bec88530f8421484b9097a220c48388ad120512f62f988870a7224b225cc937110a22b4493442982b20fcc5c680ed061606ac0b784291212125c11b85f319de16ac2ed824d03ca24b2214cbdb07e612e42628429126d0f861f9823f07c20d745df8797097a12e42a9894887c325641f08889047e1314276895312b622944a58375177d0f8611f83f317b612bc25c84c508521f721a2c52b068a0f84444895906c6254a1f0c9591212222448787a512710d164ac89090a5614c43cb893912a6252c1f0841d068914c648489390be6254a295c52b12b2254c51389ea8a5724244ac823f03ee0fcc295835d0f2e39046e1895f12960dec2538e411bea010c23d872d0976150c075831f0a7514ae29583b98772252a295cdf506d20ff4363841d12a5092637e82490016235c2ec44d389a62ca401ec03d1609134e25384d2807b282c01d88e716562a941b28bb9007a082457584f182b6023a262cb97098a13b4253893889db0fcc1bd8aa107260daa262c3f3172e13b426289370fba12ba276cb9712761f9425744c5972e24e41f98b8d01da05645cb84a7095e17fc17e84f10eaa1f8a25ccb97126a1f6c257c159134d10a60ac83f3172e2e34257842912761f9413944af920a1f641394429883a0fcc6d686030bee0cec5cb893101fa10a449e8b83124d10a65c680ed02b22e5c13985ff17a213c425784b909da13bc3f4879d0a6210a2245c5950e7e0da41e487b688db2e8423643e187e608dc1f0835d06f6243c4a589571bea11a429543e1883a125c1f982371b5a181c304864f0b5a122c39883e1129a05ec26289170e1a25421f0c41d0e720f844ab452b9026213c08b831b12310d161f9823f06d237d41bd83fd0956132c4878941125e08cc49488171b51095e1e58aa30676255412b89af13fa2b744998a891b5a00ec1a2425786760e6c5518d5106d6129c12b83fd178228a453e852b083a1e0a514c4a704ae08bc23984dd13da390429943cb867628a451883cb08da2972518c953145328a419d83cb14be11b65fb89db02ba0fcc1b5846d06f50f2e6a8822f06d6023c25383cb06f528a649c8a2712b124564aa8a29122a2b1a514cc6116091ce639f83691bea0df439c4a27894e255c22982c90446257c1fe82c117450d16301840906892346565833b144229ba45dc8bb15aa0cec5108a74917722bc52f88b186be0cec1f98bf717ae276c1b5802904120dec5dc848d11a222ec54548af8676353451088af14ed0d162fb8344915f1cd445282091b4a22bc10c88b094432fdc32bc36b0cad27d66768ad08d670da4359465782ba2e841f98d4d1c82195a3e0c7c10af527ae444895b06b224ba4d3c2731719242e0ac80ed171a06ac18f818a84ab088c63c82550c2d12962528d1886970cbc68c8be706950ee6497895312b2063c4ae40b582e232ea058c27d006e02d4058833d00260ee2195c219071604f419548d78b9a1aea0c8c38b03211a5e10c82210d2d228e1c589f2913305441e9484d9332326c4d8412b822e331c09543f58a420fd41e74817991a0a2c1c88d78859f08ec16747d79aa2254a30fc327043e187a0edc1db04722dd23eac7d711321f540e788a287bf18c41ef43a7909a0e9a25bca01155212dc4e74039813a00e23d2c1eb0f491f9e50980e114f11e9601684be8edb35ec0b8876c81972f74455406583c6018c065806489d7083455644e989d213ac24540bd82be08b429689eb17a202f44fa4773881616fa312c9f319ba289201ec1e7043209f401e40bf817e0e6a16cc3b31151030e10e82d88147103406180d50145114e29084a50c550f56296815f07a9034e5e686250476034a175c21f08a5062618182d50a460baa069c0d303111d361c98afe89c3256c09c8a1085cf035408740c9828a0c9c10f82cb0c3e0b9c27087730a5d030e0248c1d0186032230fc145199116de3a68b928b6708bc674808f008a05a2157c3a9055d) (ReplayFast.packedGroup 6 0x33cc58a43ef96562bc42b88a4086db04a402a885100060db21eac055195d0f0e19b8c2287030e0439143ad962e197451a42a5854a06ba06eccf316ca32dc06e8d6487570f141e183ef075a0eac256419f842a0f52056c0e102ee1454662819e80630d84018809d1aea05ec1b685a5015a163a2a6c05511d21d4c45b4119813a04640b8854c8b6f284403689e88a1704bc31043d5893e142a051c39317a605641ea80a2859b06ec180426b87e609aa0c1c2cd03050a9615281b28aff00ac5d581eb143e35922bac2171b0218ca1e9c52107e20f4a2a9cdf50e7e103c1ce41138596044a179c2f30e7d14e604888d488eb29ec23a42ef835219ba0ecc049019d053611382cb12ee076417740cf829637dc66980a1029a0b3406740d381a618ea298cb5909a114ae5b18d308a3708b428d45279bea0da402184870e7e10a43448ac3079510a6214801b0d16371421a868c89cf323414584e71afd13b608f81710fea34a2052c4bb07fe0294606806a89b723dc2d28cc289a71c2438344759aa21aca17fc9ed04522dc4212808f040208140a182ff05a62f0423a42d185a2194a263cb9506610a6e02a8c30851b29fc2888a4884d73674607424188aa09aa0e6c2410399019601780648383085c0e04239919608e2121c35f0c7104ae09587448417127414641e184160782074c29b01d107360e68242838300cc0e044c5892e1b52257c3f7065e12a42578aba897f1154247821d0e9112f60a081ae86970fdc254834a858f0cdc03e8455058d076e164822303b512e62518e3c896f38f456d4017892e079403e820f080e32040038016895f15f4183857e88ff0fdc19787c11a3111b619c807d075e04a450c8a930b2e18c42f1847f17110b1e3078cf48473088c100823918490a9606d816f08d903be1f9815901de0ee405e804101da12bc0d582c7054a0a840c5448b87e60564077804101da12bc26d82c7054a242a236c02b0b1d11860b78df705b90f7e6c6859f0b2e193c1ef87d48393085c3c2859f0b36174c2d889450a6e072221cc3f306f507260e48438816304e40388785194202c2227c22311bd10ee50084be887300d43c443b987e6129c39e4257828e0fcc25388131a4e149c12b839e86ab129c1aa862a8747010c1b4847b097603aa12bc4c7082e31fa112c03d0072070a109c3110416091a091c02f009a078c63e40b9892e11541098ba480730ee405c89cf0246273c01c85951b4a2e5c0b38209135a26ec4ce89c10812258420e81e5092e113c31b86350b9a2db40028c1113de213201cc9cf0072048e4e08897115a267201cc9cf133a26b42ca8d9f17b61cfc6fa811702ce26044b88385080600e44da40b98772048c05c8aa911d62b5402681e30dba00bc6158b390b4e164c02f80e10452349450740b9817208941d1825703ca10ec21c88e1152a17ca21dc8d9009a00bc61582290b4e34942c986d700bd0e8e4618a9b150e28040188365097d089611283a3049223b4585843986ca14e21d1cac50a062332112caab11862a6c1d18a86824700fc5ad83b9017216546d281670412048c59c8ad516321e2c57741238246089411b8249092e2bc458d83111ac1089656b8ac50e6a2b2a091ca9b15561cd454e40b9808e048c05c8737044a2aa456a88eb15de08dc0f18c2b0622082c4ef42258e6e089412b8237092e10e426488ad0f5910e646988e10622082c6b04257919a22b45654225950e230c54e83630be502e609180b915aa2ce425b88ea817302e4112824903ca23b458d802f188d089656b88cd06b22b2a05cca8711862aac40380b8824736946cf8369044a082412b837b091a048c21d8ad515de08dc57c4123808e048c1b4825706f612346fa84871b3e06340c28da504122f6c1128671039610e411b878688732b2c56089fb083a09f4393412389162aa42ca8d9f17b6059c0918a8706362aaa091ca8514462a3c54f812313e10ee61dc8a03094e353448e43b987722674676889713a2273c1ac89c0877333b453d8d4d185a03f450180bb077210e459c856d0d2d10e605d8a7b08c2088421c44619422290458588ed06ca337221cc4070efd0ee64618a9b15520d9431241c3838625521ccc3f107310c6e11b858519be2eea0e1c03d063624244448959125e255c02681e7005e145454b85a706ba12f42c98bbf0e96070a18dc03d063624244ac8939125e125c0f2824912b6254c11b80550b0a1bf42d582090416176c4a0824d0a5a0c646ff895e8493079424b820f0492000437e424983ca08dc24b820f04910c6e484831b17b60ee218dc03d121e254c4ac8a2700aa24bc4ac895b087202ec18d882912950c6e10f8369008611ec4ab81bd040a0d0416582351232046418d4439891e101c10c85bf0e6a257c4a5842b89520fc41f0c36906f50f1e253871886ab0da439f83c706f509be24986be84af09a41e48b9e834b2e840aa8656807b09bc538826f1652095c13781a512aa2a544e5803d06aa2c0c1b188da86ab08dc0aa8047084a1b4c5f282090992228447988d51ac622aa01ec1a504ae2a54137895502aa0d7448a85b70079069612b826f12aa05542ca8ae702b60f840d289d7142e291c5a2812315ed069655189cb160a125c6d2820902aa00fc39f81a506aa012c37e842986ba077c22684390036371437343e184de27d212bc26f04ae))))) (q (q (q (ReplayFast.packedGroup 6 0xda439f8b1d16760ff455684b91bc60df45a1805315b21284106809508d61a4c34c83570d29025621786ed086a1b92029c3690972010c39f8223094e03ac42a8439085a0b3c6244051810e014411184a7117a18ac47481db11d611fc13088e1018623ba028c8ef0226234c0c1818d006604e44668211046e02242cf85970bb618c42c28cef012a1ed43e587c900a6014446088e5039207840be80e4830701bc46c4127894e253a089c087118623ac08988cd03ca0834466803311de06ec24b8237060231b2089c8e111d2129c4a7822d11d618ac47781db08fe030e1838ba311e102f630a83aa810f030c05e811300de23bc58683690e7e049c59a838506fa2c7415e8ad9165a085409d83a90d82361c1ed808681872cfc05ec06f017a23b4585836903062c6c56b82bd0b0a368c59540bd88aa044c03781c70f9a1f4446c81cf119a02f43da88eb00aa123c608841d178a180c30382350b32193c2c580c3090a1c2c193821f04be098c55d81df03f20de4478876f08a102f615980bc838f1154019807d038e092c15e829b1bea100c0ea8ad315a22b2c6ee813b0b2e2f64044429b958a211442081ce84970da41498b0106362b120e3c23f038e0da45848b0100aa304420e8bc50c0608d42cc80c30e160c9c10f825f153603f42b681f904361d7a089c06f06ba0a6c08981270306071e125856d047e060c0938e4104962c3c1a1870b00662c240e38b05027614c454d41c7843e390458780a907e6057c1758b0707a20b54180853d038e1c5a125c4551bea100c39f823f03ee02a43a38439037a0e8c24681ff0c8a02ea0c1c127047e07dc720887116162d046fa873f00862ccc58d80eb0a7a0a4418f84d9090e2ce40de872d083a07fc2a187790f7a2fbc2b387be824f2c3443c823f03ee010c075873f070a37d4201823b155a06f41a080b715e5044e14d835d00de00cc05482bd02262cfc5968ad9161a04ec6c682151bea1cfc2cb859d09c62cd41c2839d066a0df458e839517020ea41bf808714860efc0c1854b024d044e037835d05360af40898b2b15ae1cec58d411386ba044c2468493092212da089c45500de00cc054824b15a22b1456988591bea1cfc17a870b09c60e740a281128497115411b8d8d042a0754388859f0b2e100c029805100aa176c32786311bea0d9c155824b1c6633bc42082f10c150af601983f306f6123415e82df15a62c5c3c88b3285bf0fcc1bd848d057a0b7c56b82f99636247c2c242df8066115416f830105ea08dc10a871118d2015451a42f5959628ac19c85bc85bf12341f98033109e14245e38ac51bea100c22f86470b42030c292870a857b0fcc0198ad9167e2cd45868d8d042a37d42cf864908060e9452182f508cd0a6e1ae829b11de0ace01980a911da0f7c46688ed08aa02a401983df1c8223c447488e106860ce438585bd05d622a214dc35d017a23bc47688cd0f9a1f440e740bd91ce390447788ed08aa23c42488e3f0f7101be03780bd00da23b405e806f094e23a414d835d06f610e41f2843d11cd0a6e03780bd11d20cec72283b911e217bc47340bd80de02f446642578ffa0d7c4d140bd817a01bc12ac8c30c0223aa037c0bd00de0954149825715ae2b2c14d8bac84af180412b8aaa85272ce456a886710c6073a12bc40503a9095612a825715a22b5415984b915b60a4c56942b386ba318c3798aca85272b5409d83a907ce265c543425784aa099409d82571632180454e426585be2ca212ac3f3016209940a3884f07a60af43318255050608dc29d82930d490a0e5658ad5031e2a1a132c30104ca2b2c58b8de714690996180805504ae2b545698a2b0ffa33646454257924a161212acadb0ec220ac58f40b187e62eca037c0bd01620cec054826506ba01bc60c80ab00e20a0c159825716fe0952141c0ab18320b7c637828304120fdc1978abb05f215ea16fcb15031e2a92141cc6f18c608242fa82c116da36b41414265816239046e18265094e0dec21c81f907ca0b7c5988b29087b0ea4218c13b0caa2ff216fc33b086210f45e0854305060d7c4408dac85070cec054839b163e2c5458b849507161e6a132c06d0f8902c603682df0f8a006c06d8e41047e129c1bd81a7171e099c132822d05061c2c0588aa885bf0cec054835d183202ac11182c90c5612940838267178213743298baf04ae0b7a05ec67915b21bf419d806d167e02a4253843907e62ab405e825716760d74579830110fd1bf60368b3f0dfa2cb41fb8b35163a2d0c59d835f0bdd1bf637e8b2d094e20dc63746fd84122cb442a813b166a2cec58e8509075227e236ac13907b119e658e8b3b0cf22ab2362c0350a63086c203853101111afe0f1802f0b262d4c6ef806280cb058c5df839306ba019234bc49314fe0c4468d46898d122a92241ca87119a2b2c2418ad48d1b2a9c4288a248d172b4c4288a2a8d132a9c529865b118514ae4738aa50a5619c6593851514e1195e22d872118122cba31dc8e111d20db4454463994be2334569865b15a118de31b8a5e8a9b227c2a688e08c6f2b4457e8ad285b70e3c1a741bd96d206f461a4193858a064c16d463591d62cc451f8857165118ce53b88ed1666196c595462599ea036c5f046219402212a307c851162917fe5828c2702de021c0a589f68bb332a459c458f80aa2ccc3d38b2a895b) (ReplayFast.packedGroup 6 0x81a00ec051009a00cc00e8181019201bc596871115a101be064818108b60484028804d006604ec6a085970c6201bc3888bfb171205bc11a810d0e161b64149406f80a235042cb86310192007403b818100de03240288d410b3e0e9456c80dd1686085443b88730b3a2e042e9813b024206340cf8403155a078c2e7870f000a06e413d827f04fa02bc05e8af30a120514174419f87ee032456c859b0b62164c2cb86310b3e174c090806f00a20134019834d155a0e140f1805f0382036c57981ad02de2ec206ec21508b6067c61e83850716100c1a680dc81930604090801d00de39040fc813b1a8216745c080c91686340c59a40c9803a04840c0806f1c8207e46a0859708b6115411980c90a6a195c59b8669030d08ce11f845b0686032438541f988b62cb4597834301922baa0c0c01d00de06045958b2d164e07e472084a7165e14f40fe8495165107f62a486f10616198c20d855e83f300740c0805102422cac5968ad1185616942cc81bb15d61e14552418180a235042cb863102420074037804d03022ccc59a840117122b4c11a8e41024e129c164830505a218aa0c0c0511a82165c318859d17020484037818103f22b5c6158b3e83f32ec40b784b903f22d0c491867315e507e65d8816f009a100456d89230ce61c2a0c0c0511a82165c3188b89046a16745c08b6d0276048400e806f047e39040c081270e160c945a18b3d03c3144c58f418196822f8c284861f0e41051e1d78a3c81bb2c2c14d8b0c81ab1a2c56840c3966601b4583407780ee2b1456884f315a901de6158b2d161a1dac59d401d80a20fcc06180dd003a05bc5d885a50b32035403b8a4081ab014400e816f176216ac2ed85a50b320fcc4f1884f028e060406a847715d214640f083a7070607e4579870b15ea2a4411b8499041a34ea0fcc1390f0a293c410821119ca0b2454341e187e6035423b8d27070a014400e816f176216942fb8599006607843998785153507865708c3315c904461658af081ab037459f801d00a205bc5d885a70c0a021e58d85131671007606e80c307e601bc028804d03c2007452080770b2e18c42008087145501de03b8bb3145901de3c28a24803b0fcc05489e3109e051c693811100ee137c1818505003a029c06a839f06a207e44308ce5166507e628283d902722f34578883d19c907865218b3f166a11dc0a3811100ee2bcc18180d50da903761f9806f00a202a4090884f1a4e137c06e81c70b2e18c45d8816f00ee029c1cf8077003a0d4420183f302220c0c0a382e717b2116c02e8081179a08cc241871f03aa2cd20e3cbd917a90376090814700a2017405480dc8243030c02880330602071c041859716da28fc072c5131469030e0198121010601443ac859716da030c07f81c681872cc42898b16810f129c21c406f80a2021c0378a3f0eb22cc2037c08706ba01bc59c8b3b10ce218c58c845501862ca4028829300ba02a40a380dd84d60bac0b780bb02722fea061c33900a206340198d4108da165c2cd8631030e164c06e408780a20dcc043835d0f4a15fc0378b3e810f014407280c300662b4456c813b010d073e5858b050db202ea061c1cf00de0d74061805116be2ab20e3c1c71669073e1ae8051022e04e40f080ba81cb01440728117060204e40e780bb06ba078619382a4839f349c4278ac1104e0e642928b9115b6378c2ab40e581ca0d7402880330106166432f8b35028e071e3ac8a4281cb01bc1ae80c380a21d8c58d84191539021e041859716da144c565406f80de0d740438b1d094e01440198b3b155a32e40f385a30b2208d42cc894f0f0a2bca043c051009a2cec043883f143616442cc8ad9155a08343c28a4f059a2bca043ca9d18f62b2a037c35d00a200cc037808708762b52043c7a5159622b4543406f894e0144026805d044622f40ed847f04c2335411a8b890b4a169c2cc8593179e077c224810715521e14577405180de021c02880c301ca0d741b48b01161236b430485ad0b0a2b140d3c4a716020154423884303b631fc111862b117a137441d823504760c1c04c8b67039e05bc1fb8c2881cb030c043805100de02a425c80e506f60fcc0be81f7038e370c0d381e11bea1cfc20783fd088607e40298ad3052e2b6a0fcc0a900a203941bd83f300de021c06184b902fa071c6e181e10e7e110c0fb805315a9078658481cf03bb0ff40fc843e834f0394043805108de11cc054806f09720dec1f980c302fa071c6e183fd039e1cfc021855306fe069c2a8822315b5069e0d3801b04b20ae40f941cf960e2c3c5808ba31611071e2a18663098612c4260846f0aa6105a0bec4b908b6063411b817d05fa376420d86630a8e1a8c35686ab055a1a820bec4b9046e0dec6e1817d161e2cf46fa849703070ff404a417d8932156c354825317fd039602880870972030c03784a71b86044c5628b07161e2c2411b853d01ca05f436786f508821b8a0bec2fd1bb2198c35186ad0ace1aaa072c4b91b8611ac23480e50d5a1abc355856705fa1a8a072c4b91b86077407241138972370c2538df50e7e0ff4235846906fa044c5698acb15b62b5429e841d08961bac373856705fa1ada089cdf507fa08dc07281fd167a32b429340e581ca201c10686911bb21112072c6a70dce1ba46ec854f0dd5030e043805100de2c3443a88791bea)) (q (ReplayFast.packedGroup 6 0x22b4434843b15aa028c06980c2820f10ec58c8acb03ce129c11185a3117a08d413040d596622a9c4568b16816b01dc0578bbf0186032405a882110d222b442940c980ee1a24064865b165222b458a40c994ea22b453740c380ee00ac0268635017a22b43078a34816b01241a7838f0eba050420f40af803a281c50788ad13e5025e015804d00ee00740578097141a282c3d3858113c202d44fd8711046e284432c81bb0ee102d600e802b0b0227841d487f70ff20cec2db84a70c560b8428489ff027e2d4462b835d1c9d025e057802b009a01dc04b80b501aa08dc32c820d017b2a94015804d0d1902d604b802b009a01dc05a8c2b0e2208dc2d286590b3234f408b820d042238a40a68a90816b01dc04b80b5015e0cdc56886390752050405e8ad704ea16840e340bd809a00ac3d3882d10620534385813f1baa2d4205ac0b515a5025e0578077017a025c0618b27047e07dc06982c914e6100c09a8cb306ca2cc2061c4a7164e0cdc0158a3d018604a450c83af0b2e11e433d81570289025e06480af024202f41648403012e28ec6ba85a50bee1b7c15d40978592088c253802b0b0205140ab8327020e1f0c0c480970ab629120a2c2c90446129c23984dd0676322430b4121819202f411f81f7015e034e05081411906088c25382c9069611cc0a58652819302f405780c301a60324538813302962baa064c02b009a1e9c06440d380322fec0bb8a7110162d441b08a6e8187072c6e98bfa817b02bc03b80bd01a6044422a806d1ba6030a088c02b1656160452040d381560d94069806d1671034e03b80af017a18cc22a80c30192196c29540c9847e29c409f814b0e15030e19b8d3d17f6165c0bb818714e102f6055833b164e2ccc061845514e62a646918135147a167c2ce8bfb0142052c1d285eb170205bc576810d043a144408a833d03260f12057c077015e02d456980bd0e2a2c5a05ec0af00ee02d4569801d141a0cec1dc84a714e6319c576813317f605bc6fb81ca816b08dc32c820d154d02be03b801d015e08dc32c820d13e601dc05782370cb20834108802b009a1c4405e80b519a624fc08840bd9856169411b8659041a08442fb802b009a1c443b68545155608240158a910a5a16d42018347070a0fcc1eb40b59c9228b2057c0b502de05ec0bb80bd08c237dc515806d015d02f619d801d13f627a41dc85b6816b0cec00e80810cc22fec05a89fb017a27fc10e813309c20ee44f440bd803a0f1c508806d01a6374205ac07717f6198405a870b0cc208245d885a5017a14b46e382ed094e375205ec661017a1c5458d8661066e013422a821b1a02392205ecbd915ad02d610e82170266294c19d8a8707722aaa057c33b14820ee45154077803a23bc03b8a13166a2c3405780b515e602f43308217155902f60b7817b1bee290a05ac8ef00ee2c340578b35016a290c0bd865d0cc229e405e84eb15b102f603683c7167d02be59a802b009a2cb40648581148602bc57980b5803a052c50940af90ee21cc09f8b5106ca2cea03bc8ef0056013400e8a1300ee290c0578b2d019229e4613816f17f604fc0a58af2815f2efc1b9874c80ef2c7459a801d142600ac07f8d7502f616042d38b2d0b262efc1c98b3b06ba0dd455084fb07aa0614219868480cf3484057859680a32d0c59e8aaf08322d02019c3eb02e5007600e805114f200740288a750066014400e8067115a294a019c051003a22dc0198df500a200745378a6b14f229d400e807714be0b24654403380a20074201806700aa00cc52f8a79016a29ac53a87fd06be220205aca7906d21cfc021848714ea10741e5842906a6294c3738419088e29dc25380948067007453c801d0a8a00cc5b940778a8a20aa033c051003a29ba028c01d015201440a28077009601543da8b1711c205dc6fa8043090e01d40338b1906a61a0434184350d0d01de03b8145024202f402880b5047e0074054870b033e0d0c3a9854d08562cda0cfc0b5028a0484028875311d20d545994077824201dc05a801d01a501de03b875314790516070804d024202d411f8051025a007463a8bfb0ea60d740e580d30e1607245534121817a00cc0908145030334842cb8b17015f184431880ae828b2c54090c0bd016a01540908753164d04860198cbd00aa08fc69087a70b2e28f43188b65046a20d438581210b1e1b645984121859231e455384030369043622a821d16f1037602a80c9965a1e9c59a40518192014402a8753160d03260288b00816b02d405ecb1d00aa1d4c59a40b5816a2b2c02a875315a5014602880bd01922b2a05ec0bd177a166c2fc80c9153a2c6458e8c6508320d7458d84a708a60b240ed862b162e2c7c26e829681932ef42cd85f90b2e2db402a875316621ff440c8aac817b02f406480ab15461df465140c980a22b4405e80510676204465140bd817a01445938ca308060e2c00e82c90c6d02f65de859d1702165c31881771a2212b2028cbbd0b2e18c405a80c9021a02f411a859f0bd600cc5928cbd19e605bc096805114960c4406e4051956e292c10680dd11fe0142086c17719e62c7206ecb4d12ee2bb2064c0c9042a1e6405a8b34819302d458e40bd816a2ef42cb863116ca2c7205acbbd0b2e18c46678585162d02be1f483a902ee0abc2408d0480ef04b401980b480df08ec6f840518be2) (q (ReplayFast.packedGroup 6 0x144253840d06f60df403383f901b23394035854105220c8427e851c80a30214020847b097637d43968035010e1cfc1cb800707fa2f6c11f825101020df406c806b052213f40c184a90a5e150c028831d04ba0bec17b812b02d607b2028c29500a1021e042873f071e0e5c0038df517b601dc11f8251091a123c1bd837d07f20364033806b05220c8427e809514ee021c599409599ca15044a1406790be2184033880c810b001c03b801d140a37d439f8369140e27cc50783fd083a1b1c20c842914221cbc25386e7088e025203bc03700ee03fc0428cbd075902160428a7514a6063c53740858676001c00e806d012e1f140778084812f001c03680970f8a03b403b80ff0676001c057c4a70592088c315827117821394078815717f1025e00e8085941e281c0c789f280ef02bc0428055017a025c6608077008200dc59888290169025e2d285a70b32181469e8d530ffa025a05ec077008202bc0c68085000e02046548b39147e052c067877d0f1a02ec1328d0f021901de0578007010a00744f080771952283a03bc01d0676001c1648077080627fc2808a0e815f021402a801d015e27cc4148a0e815f021402a80af14a620a453a40af80aa001c03685d9015e28944148a3e815f0cec136800701de09c41644085800e08fc128801d140e214c51a808514de309c0a0806d181609cc58d84a701c5021600e8a07008200dc0c680cf03022c52003c007010a0a0c56c4085815e021405e8a43166a2ab41068dbb0b2e18c458e80070f3233cc37b8a78817b021459a817b163a2ab465a8cf2816b063451280cf154a019c5534085800e021454e80550b0a169c30287fd155102be00e8a1313f627cc3008a0e814701040768c050036031c0ef867c800f001c59a800715a6001c55380859b7618042cb82791631001e00e8007158a27ec1b48df50e7e2f6c201838515a218dc1d480ed17be2b2c1be80d9003601640eb8ad9010a2b5c08984b915aa21f456d408595b200744fd883304a201f40bf863d113a043456d870b07ee0c8c2b74007800e021405180af14f2007405a8e2b1bea100c0218369155a284c58e8dbb01da0db42cf801b1486174c0ef867d018102d61b4801d0972284c59d8aad168630ec07685870a4e008c3a18af2815f001c0578a750c02294a057c0a31bea100c0ea80b505f1028e04283a9076a001c00e8081140a29ac5868b0106da12cc5198b0b028205343d485fe810b001c00e80af140a2c145358b0d02b20fcc0768237035606cc0b7830b010a028c24982150bad02160578b0d160a001c5358b010b0a16a4314801d140a05641f980ed03660c2c0d5816f046e2ba40428b0f093236fa057c007003a37d420180af03aa028c05a89e917b629c205ac369022605f2057ca1317b62cb2003c007003a2c34509873f17b60e1457e8b2c810f007458582f30145001e0438e2b199e16ac32785db0b4a13e42cc823702ee00746de80a3092607546c68c5517e21224120880909d2100c00384cf0a7e0fec6fa869d10820ec2051ca1116162f6c5954087803a333c2d2859902ee16a431480851b7a021c04984b503ca046c04bc133012d021600e8209041a084404280610125021e66785ab0bb616942cc8087092e12640518209041a084404240a3803a08dc6de82470622024c25a811b012f251c594409393e62a6c5ed8aa4810f333c2d585db046e05dc684824d041208341088319010b2abc54884a31b9901de25380c5059101861d48e0a80b701dc02d806104aa2332030c05b11c2016c03b88e900c2239c3e7801d113e18ec04288ed118600d403380d3116d021603088e7075201f40bf85971a62230a030c7d10f9a007444f806111b200dc04388ed010a233403688b70cba22a40a588d3118605b469788f1070a0fc457f408780c2236404385a50b3235bc04b84030125025e10485b511a6084416488cc810f007444f808700aa2382049c5f7152a0aea043c09318e205bc6fb88a880c31f4c3e7801d113e2f4c5df840306ba1ed447580551b5a18242d6806111da028c0ec86c880c336b430184f900aa007444f807d1a2a13441d9821d1152052c469405b80ee025c057805b00c2021c05a8bd3080602f459984551a26123c59840bd977e0d741c980490056013400e8bd50df2165c2cd80db0c62164c5a78c71198235944018801019902d60268b0717aa165c3188bb118e205bc6fb8a32810f018402d8077015e02d45ea859716da021a05ac02b009a1c445ea859f0b2e0e943188bb102de02d46388cc1017a28ec6138670817b115403e8e431bba2c7c5658a3514de0fdc19784bc816b2f542cb8b1716da144c598406180b60184599821b154d018603b809700b602bc015804d003a02d43bd8bbf06ba02f4435886f16722c6c2898c47083a018205ec02b009a1c4422a821d04361c2c7248a9d0672340205ac07700b602bc05a80bd0296208c38540bd843a203a05ac05b0222086c05e4079960e210c58287a70b0229ac0698a3280b701dc04b805b15362c244568b0080b701dc03c886500b61c4c40e407980ee0354015804d003a02d41ae80c31552206c40f8807153a144c623806187aa18240bb80790b5a0182061c077005602bc06a80b506ba10ec0408107115a030c064816503b21c2c51f811d0ae9030e03b802b015e035405a835d020e) (ReplayFast.packedGroup 6 0x15400b805b00a60bfc59c405b80a6016c59d405d985a2c3202dc01700aa2a3402d805315dd016e02d801700aa014c53f863d0c6230ac02e8061075e0ea451f8ae711d1018653f863d0c6230ac00b8155076a01f467d817f00c20e141cd8df905190186470873f1601017600b807d153a230c0bf8ae7075e289202dc0531552015402d801700a62c246168ad480b7115400b815500fa017438585110656016c1d48a0c80ab29d4029c01700fa01840458055012629e40298a6b185a0c6c52f409380aa005c03e8095013e02641b180a511b22c1c2ca811702b6024c57040a5802e025404f809906ba115403e8047084a0d445f282090806134431e817f1bba051a04fc01702aa284c58686d315e630b456c820b1559026600b805518222f14301823709f20264288805d0e15026624784550dc2118c10484250ad9025600b815500aa01f41af8053142602542ca8ae702b6290c16b8af2812b116c00b815514260e2c1da833b073610141b580fd0f01014e1af80530ff9022e0308017011629bc0aa8b1d140e2c0422a848f080a1b6c6178511041213c4572408b80c229bc00b804702aa2f943c7808b084a045c1048b1d140e28d4572848f075e14441968c2d06ba1ed43d28aca80c3018400b8095012f0bfc53c4095967e018600b809500aa018453b81551422095c5858017084a08240aa83b50e8e23b42648c2d15ad018600b82ff00c2015400b8a6b04ae0d7c4f485f3012d018600b8c6100c2297c60184210be5025604a8b1a812f055453d8a5e812b01845374093883a0ea422a848f0a2205fc3d986190c06192c1e087ff06b5018617f801680bb2a3400b40259806005a011c00d1736193200ec6190c7a227429b8676802f001c4ac800712ae0ea400e895d12b6115400b894b0046254a00bc00700ba22244ab83a9003a25744ad892f002e24e4012892107d211543ef83b506d2010c6fa873f0e8e11ec1c280a509da246202ec00712ae0ea400e895d12b601f445c8952804b001c4ab8959000e00744ae895b08aa01f4012894b066e0ea430686030ea2254a012c007003a25744ad845500fa009444483691bea255c4a9840307521ecc6ee864b0c7a22744af8e411272256411b841d04810096003801d12b625744ab83a9000e01f44a988b912b100760038957004a00740038939125e024c02e894b098a254a02ec007003a24e4497809303ca00940308227010e171c4af853d07ce017444480431bea0da44a98487083a2e8c1bb87a080bb01740fa868e80c300740038061127102161b484b880c3001c042895f1282018401280951112256436884c8812b001c25c895912a60da44a584c5125d021603083a9004a001c29e83e7010a12644a0850f0ae6199c332861b0c62184461581011112246419283bd1c0a243a042c01d000e24e2030c01d004a0254003808712be02140bb8025003a001c030862d0b5a333c49c40878946021a04ac007127224843ba8940810f089c6e6401d803a0096003895c80470ce403e8cf10ea1007600389531196088c253862b004a148c00e823f0e1604dc003895707520fa404981db02ee021c3f08517083a025444481a10b4a180c31380991b5a1d441f1823508fa0d744a58c7904c61ca4011805101ed02561b183d48127001c4ac401d803a02160038920804b001c4ab8007003a24844af83ed0446129c1da853d0b8e0fe43d1849512b10076253862b0592137411183b5000e01dc4ab8087003a08d418281270d3500761d4800712be0f9c1da8085040a00942ae8919022a254c0b7801d0e61021e003804d00aa1f5c4444085800e257c16285050a660b2c48c817b02021574084862680ef088c253862b059213742578b8b0949016e19b85e500b5003620286e080130024006807700130ebc22a84db04ea00242e088a680f328bc157861880ef005441c405b843238e202bc35f0ea2014e19f8602800f001c02d405180920b6c3ae401d9b820182003c007047e094400e8051142621e4556803500a62cfc10d807700f237d439f8369163a037453c80ed00ae0e8c04f872d037a006c0ff825b17f101e6003805100a62c3459d8ca9163901de028800700a62cfc00e8a1317b62c3459d84131639014e0038051003a284c02084a70592088c31584dd00a62f6c1e3851901de2ebc41d80cf1899014e0038051163a00745098879047e094455680350082037453c80ed00a6019e16480af04e2306a02bc8790e7e0da45ed8385013e0dec5968a4307ca179a028c085000e014402b806706d239046fa83fd047e094415084ef10c221ec43488530746129c5d140679bea1cfc1cb80ed06d2006c0f78e4109ee30140118bdf17b6010411f825101d6301c029823b03fe1cb429a8201191e150c12d81170aa22cf455786c51681015e0428051000e01dc5848b011536015c1ae8dad0c06182427c85ad034e2c2c22a821b0ada133202bc847047e094454d8035161203b40208bdf01d6008c02b829103fe08e424581ce80a301dc033805106ba0da45358b01083a0f540bb8b0680cf021403b8b0914ea1cfc5ed838516522bf45984051810a0104003807700a22a6c20c80351616129c164862b1602137402a8079082e033c1ff844e80a301dc028873f070a0074529809315fa2a9a028c0850e7e0e3c1cb80071bea2f6c11f8251006a)))) (q (q (ReplayFast.packedGroup 6 0x16c00b805d1a9a00a4029818505ba002422a8a5914ce2a0410c850d16ee08841c0400980520b7402d801700ba35340458009066e026c530405d813e2b6403c8177001200a400b805b0116014c0528333062a017403e80ad093e1654464877311a5029603c801700b6059c5ee805b0b2a002404580a5015a23ba052c053157a2404526840b03c616ea03cc02914f101760bb8029002e016c0458af5025e01f404e85951201002600f80090052005c02d80530006001c02e8225168629e456c80790632127c6d2859505ca1ae202ec05b002e000c003822500b90026014801700b6022c029845b091a12ac6a6809f185a014c5368b1316220024571409f80aa005a03cc029011623bc5a18a79015a2b62014c01700b62e8403c8b0d003e005c02d802917ee014c22d81a5095500a604f801700b62f5c014815d07e6014c1bd835d0eae2e0a03cc18d00f1027e00b805b17ee063404bc003000e00f44774017802e000c003803d1659005e02d80530006025c00b809f165a239c6d2847504122c5439a8b04813f000c5944017812e027c254805b011600b40528016813f016c04b808b0006027c026802d01c214542d3859300be02940cd83eb156a079c5a440a5822e300204fc08b00b6025c04f805300062acc5a588f904562bec5a3849b0011027e676805b012e022c029800311f6231447a80330922101c45585bf0a7102760bb80e117e6145204bc003165a014c0018ad10926333c11b85ab0bb62fc457580970dba007a034c06916de07cc5bd810b01cd025e04e805b0116000c4678237012e032a04ecd9100b501861888060813728742858c5a812f027435e4095836626940d8408b8006282c02a8a1280fb05440c2867e80c3014c11b8a5680af000c003822515b1014e02d807d012a05440308c03003e018402d807d0532000c003822515e62e5c509827d0116063407a88ef00a61f9c11784a700ae19b204ac05b194e0182049c4c70355022e03e8003000e0894030809700b501f603e806100b6000c60188e680fb01f400f8003011602540498a0b01c2026c0918ad0812701f404a85150b56176c045806100b6007c001800704621d0457582370125026e00f802f00c2016c65284a7022e005a04ac003164d022e0018b2c80fb018402d82ff000629c203cc003000e00f2030c003000e2cac1128b3e80b7000c00381c312b9015600180070449014e53c88ef15e6284c521819915b1009601c803c803f000c0038aa5044a2ab200bc04d121a03841ae8e4f0335004e07080b28013101c2df400380a6005c001800914f62b646db8a8314862bcc2b88b34801300240018053142623bc4368b348013005c601801700061654004801315e6284c55683b5167e0cac3a38b0c8027053c52140098006014c1d78a1302322c72001c053031a005c1da805501fe000c53d80090b2a08ac0b4400980aa014c0048013076a005c02a80ff00a606340018a7b084e28440d485af11d9004e1da801700aa03fc029818d000616cc6748ca5045e129c00f842d0c560b8c102400380a601540b8811f075e063400b80090b8a00940018ad7119a013466d82b5107221742d289fb01360b1430d804504621c2c3d78adb0452080c21b8dff047a142414880fb050e031c569838507d20f12001c05500a6000c2b88aa700a6000c02a817119de16ac2ed8237004a18841094003802e014c02a811f075e05c42e2819d19de16942dc8c3f00b6018408180030026041416285cd004a03fc0c688d315222bd40f184a316fa08a41018437080606140f887fb038a1c74122871a80c308c40438a1480b701541d7805302e233bc2d285b9187e00940048017142223b404a8a8315e1009602a83af00a605c400480ff002e0ed402d8cef0b4a16e461f802514222a0c1f78b3280b7005c02980550012300c56b405580c2016c5158055002e170c02d806100fa01e4466407d804a015203cc05300c2016c4fd886d15a5016e02a8053031a005c1da8a7b1aa2318407a839b00f2016c4f988c315360384451866e80f30ed41cd8053031a03d44f088a9146603841ee866e80b7015400b8a7b076a31841cd8d51094e08bc03080910e16015c02d88d90d62227a02dc01718c229ec029805b01c21b5c2818a0e80b7014c026801714f608bc253809100ae329408b818d1aa203d4673866d04fa283202bcd9b050a0ac4133405580c2014c0c68017076a022c02b8aab15ae29ec0488a1100aa1c2c13e805b105e03d4335866d09ce02fc177405b9556005c1da847516362c2c0c78b3880af005c1da807d00f22a1c02d8475153a2a6c02b8aa880b7005c53d89f300b6014a03cc07908aa014c00b807d15a62f743858d6d159501e622a8053002e02443858079002e29ec506832b013330b4583408b80c2014c0c68017076a28945158a4114f6109c51983dd058e0ea451e406180a6005c030808b144a29041b786dd145a36444544095985616ac2ed823700a60dbc555809383c6084a045c01717ba0184029808b0eea0dbc599408b80c22bc4548824915dd018600b8061011608fc02980170376300c469877511d1022e60188a880c3018411b8053047e005c615812303c616ac07085db0426022c516823113c1022e2e181bb13fd01860298017144a170c60189f300b7230c4368aa680ab04dc09889fe80a7) (q (ReplayFast.packedGroup 6 0x2eaa005c3e700b5002626584aa800b03341148da500fa001411480450119001602a82ff000a22b4080400581de0274658809680031154012800901e2003c249820f0002005401781e30d2e008c5b580130c7a190432186470c26164c5a98b810bba209400281c5049e002c0db8317061a017c070819701be004415485df00de1782011c40308162e4c0614015802a01f2009c1e3005e083c249819516d500461e282810bbe38cc2f0400f803e29ec009800f185a0352007c0130012063401283b5001e0044061400f801e004c61680c4801f002400a802501e2004c01180e1013228bc30c861d001e16c43f94023985a02fa009ca7b01e2002401280150816004c056832b032203ec048810c802703c4004802500260244011813107160cac6fe85fb1702316457640238026024453d8025022a144401180d2802703c42058a7b001200940098191019d004e53d8009004a04740988a7b0012009400a811d0716041c62c86190c3a2d8400785b119960434009811c802329ec33a8426801300e4004804717ca038a004c0e30072050c04782210072050c047820902aa009400a804b023202b400480d5023e078c3d8840b066e0ea4008404b8186009402586ef004a0e2c137813280970e2c09e832b01fe051403c403981e200e40aa80cf004a012c027803900d20cac0614039809e0094025803908aa03ac06e8a7b066e046c04e8dfd0bea313c05e4069951a1c2a027c025009600e41da8069009e1b4c6168ac080d303ac53d8426809f00942888455084a08240278463091e0152027c025075e01fc31e817f185a02d201cc10f143a00e452a810b02260cac61681108097009400a804b021a2874084804f02221b4c0898a7f0c7a2db4072404f802a043405c8a8d0225012e02580e3004a049400a845b00d2029c02780fb041603d2027c0a7047e21240274069804a04941d7807f047e005422d806900e6031c500804e80e7009453f863d02fe02ca034c025075e01fc45c8100809f056c369812b03ea03f4380404b809600941d7807f002a02b406988b90209012e0aa80e2807328740aa811c80030d740004025800e020401240158096005401c80e2809736941048455007e001c025856d0186013c06784d7185e17f424783a508ca1444063404f9b4a082411580cf08aa30bc249801e809700fc003859502c2052453d80c30196049c00f83370bd900fe04083b50049005600a83691726100c13483850b2a045c6d28209007e2dac3218b8118b2016a01fc3b508ea007a01cc03f08b605545eb86b2802b00e4003400180aa000400a83690206025c10784070d7e2fd2004c009013900560618c1701e100260aa80ee8003124c20e80011822181c2c5885b01e1000620e849308b608fc0258001009e090c00a80f701ea011c2ca8d911bea0da403a8073090e00243968793057e0a740e980e700d20b4a00ac0010016079420385d50d75003e00a800f0aed00460088c80828b0ea4146400380061eaa09bc00313c904ce0018910825f000c4b0412b80061e52093c0031301048e00189c68243000c4d7411f800625ca08ec00312c5046e00189648233000c4b44115800625aa089c00312f90446001897e821f000c4bd410d80062232085c00312f104260018984820f000c4c14105800625ba081c0031129040600189c081ff000c4ca40fb8006224207bc003133103d6001888e81e3000c4ce40ef8006259a075c0031311038e001898c81bb000c4c540db8006242206ac00312d9034e0018974819f000c4b840cd8006274a065c0031369032600189b2818f000c4db40c5800626c2061c003137502fe0018892817b000c4c740bb8006276205ac003135502ce00189c4815f000c4e440ad8006222a053c0031135029600189dc813f000c4c8409d8006261a04dc0031351025e001899a8117000c4cf407d8006225a03cc003134101be00187ee80cb000c3f8406380061fb2030c0030fd5017610f88bd00de0a9a016c38707121632009c02d0025016e00189cc80af000c22a817f0bc60cdc4dc4031800e007c246803106f5015600189ce80a7000c4e840298a4200a2026c00313a900c624c800307e22752014c47304120a3a00fc0031359005e3bb856b0f750026021836916dd001e4e580038012000c5938003000e089459a800980a6002400b804d0052016c0aa803102c634942308209176216942d385cd0bee164c02a801f03c6018c017806500be1894586405580aa00c600b802900a6000c59686dd154900a602d8009000e000c3a08a7b00ad005e0048003000e005c3a0805b02c629ec2ca88cc802f005c004800300b6055401488e7165a29c46d2859502ee08240b0806115d500a65ed805511dd005e004805b00a6000c0aa80170b2a058c0b08b15165a29c43c58aea802f016c00480530006239c46c88ef012e07ec16c86508013005c02a805d0012005c014839900b6280c6cf808b161a2b644778af3008e2f5c0188a7880bb016c00b800907e200a444c8d8509be0e146cf815100a6000c003833b073e029c0878225003e05bc13b88ee80630c44097809c8053005c0018007044a290c58e83b3002e016c045811914f22e845fb8b0d006223ba004c05b002e017450180091a9a022c0298003000e02ec112801f025e290c5a1827d043235dc2f485608013) (ReplayFast.packedGroup 6 0xbec4278b9503162fb40744003802a01ec001805300aa012c06681010826030c1b480091c82016c008804c8013038c09a86c501e1000e001800900a6002c5ec83b50002038c00f80c301e2102c0068127025212d435a88050b3e0e141ae85d30145003600080c304da0e14392814b026d002e00480c3003e014c022807c801301ec029801f042a016c1d4804b1bea0404201833919020332001c00300a6007c061821500aa00241c285cb00b5002639f800d00f9000e09a80010152007c69e859f00a60e942ed85d3042a0154030806f093a10140f485830d3e38545c3845908ae00b42ef80f105020c3a000c003000e016c0048017019e030c1d4801901b60004253800b086100660028000802f016c0048017019e000606180cd00a60e2c00080db027600da00bc05b0012033c00280db0752030c00f80f1041a002c5fe400980b6040400483850672000c00380cd019e012c1d48df50806138c00b8053000a036c07883fd027602dc065801900160efa00cc00501b603c402a83690c46168425a8087044e007c02684a7052e215200bc00101b601ec2bb892a8013000c39f80688007000c071800900fa033402a81011962033a004c10100321cfc1be8df500060ff407180cf019a006402a803f01b604b420e8df50e7e0e441c6836900c6016c032800900a63394078801701960a2c13e82170e9e134c23583c906f5005e01f80db005e007c10688c702a6049a004c41101e1000e080801d019a015400b8019019e0ed40c6803d083a007c24b870300fa37d41fe83f31bea100c21c83b5031a00f4004802508d202c42358dc3009a000c3b2875b0aca1d9a004c3b5031a00f4029800908aa1914065401d80aa033400b818d00320ed41b4803d00fa006e381801e802f033400e8053003200c41b48439091a37d4201801d1742036c22a803b002e034c32280c6802f006400e8031020200ec5d080db00860da47208423087237d41fe873f07e610740238117079a1b1400b81a304ba006a00bce41002e1cb42a140179c82005c12d8e0101361bec3b44017809a158c2aa8705089a005a023c01906d239046fa83f30e5a0a2201dc36907e6010c11f81f702be0c9c5e884f501e611ec25d805c8063007400c8ba101b60fcc0668047024600c401d805f015e057c19381af137e14ea01dc32f095200ea018c057065e00c202bc0191742036c1f9805f02be0c9c5e884f50585011e1f980470952015c6f184ff171e18fc69385d080af01f40238059095201341f980570d861b2c2ac85650d9e198c366405986c6015202bc375008f0fcc014832f006200ee283857d053e0a4418480f9036100c61f980310a3e01dc20a809480630fcc42783cf1b8a17446b44029809a1e7c2ab866305fa157a00ec01907e6129c012843900da335433185570099006600c801d094e030c014800501b610e41ae80b100e2033c065813900fd0066061801d003200c402b805280630ed401e80cc803b00740614015802a036a014c01901c5007602a8047003d006606780c300760ed400e8059000a036c096801900de033402d801f0106167c2cb859d0bb617ac5b085c90c5e049c03c80290062013418c8d7302f205d40a980f10006032c189824f04fa073203cc00501b60d746598055081203c202cc0c30066036c096805300aa32fc080401d803a036c019c03f0199007611f80c3025a0164080805506be0074066804d00b600cc0938079070a1f1c385807f90fe03c203cc05b06be129c2bc82090582076c5d140598076014c02a80cd0a6203c2014c3f1094600a2013c3f300b20a74151815901da244c0d581d1004e062a03bc4d509f9007629083f1003a321a03ac0cd00fa040402a88ad01e101ce026853d092a07f2036c3cf069211ba006c00d003d01a6003804b81e2012c06d804f019a106402a405f819204141a180ae80af01b4071404f80be01f4066804b01b6014c02d805700aa01a425182270b8e07d402780af0e062b6a027c04f003d01a602f807d019a012c06d805300b6015c02a8087044e171c23883fd02021c0c5d18ada80bf014c02d8057094e076c043822d0b8e033402a81011746013202bc0550196012c029805700fa033406d813f0056017c03b800300d2022202fc0db00fa017c034c59716da144c080405f9a462f2404e40578096036c066807d00ae2bd404d8bc90b2e2db40f0405780fa012c06d805b01960f9c1d4802b0ad1013e0f586fe80970334000800500a500de1d4845500f60cdc01b83c30aee0dc42d085f5011211741a3402387e2148401140478202003e00780cc808b2eac2cd85f90c9a015201cccd701e100be253851a804b148425184b908de0d241fa4023837e00761048e3480230ea40bf801c801b246c080400b80160044006802300ee0132011c04d02020154009c01f019a001406d870300fa0214061800f898a03c2006c00b009a00441f2800b00b6004c1d4801501b6014c007800d019a01ec080817f00fa030c31e83b500aa12fc06583290ade1d1a007c0cd003e003c080400d80f600dc02a80cd080a0cec02d83a900ae18f42fa800d07760d1a00ac05300020332009c0cd009a0ea4720835d002a036c03d80ab002601540298101117201f200ac00100a5004e1b480c2801f0854249845500f600ac007401180b60fa4071400f876e))) (q (ReplayFast.packedGroup 4 0x36c003852901c5002e00f8101001a003c02a400980aa0024008837b07e2002c006810106be0334026841d092a07743c9401186e60034004835d0052000c002802301b5002e004800d0676000c00280db00160d741b58023056e00045c783a080170024001837b07e23352004c3770012004400184a3094e0034080800501b60dd400a801f030a002c1af8344802b00040208df701a20dd406b40098002004402080030946129c0ac80ed004e2e34004852d01260cc415880c08023000c2538101000a036c03e80cd00360152006c00d018600045ed8074801b003402a80c3002a0f84080807d00960044066401587ca000c00280db08b600040318065000e013c1b4873f00a20e140788035002a007c10685e7024e016c0508c830b960504071401580060004032806306d2014439f837d01b20b3c0354011915a022a006c0550186000c2538101000a036c006836900fa012c066802b1c360482006c0010006128c61d8049094e040400280db06a20ff42068c1508d6033400f804d01e2107410687650ece153c2e3876880070034001800700a60334000805517b601f4080835901e1003602980cd0006030c00680db0022007c395859f074a00e2008c12f0041003601980068017027c05d80a50b120422004c00107e62e340ac80ed0356) (q (ReplayFast.packedGroup 1 0x129c005400180aa0024001800d0676040422d8001000a001c027804101da003c0338012801f0334039805a800b002c080800d00aa0d7c0048003000a) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20530 : (runProg 6 (evenMask 217) (s20530,get4 s20530 0) p20530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h72 h82 h85 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6265 u44 44) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z7242,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u121 Z2529 121),Z3642⟩,⟨⟨Z247,(R Z6698 u116 116),Z247,Z247⟩,⟨Z1330,(R Z7488 u119 119),Z1330,Z1330⟩,Z2821,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z622,(R Z6883 u119 119),Z622,Z622⟩,⟨(R u91 Z1591 91),(R (R (R Z7734 u44 44) u99 99) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z3112 57),Z5082⟩,⟨⟨Z751,(R (R (R Z7061 u44 44) u71 71) u108 108),Z751,Z751⟩,(R u121 Z2106 121),Z3317,Z5755⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z6376 u44 44) u82 82) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1124 85),(R Z7303 u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R (R Z2641 u99 99) u116 116) u119 119),Z3747⟩,⟨⟨(R u65 Z437 65),Z6758,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z7535 u82 82) u99 99) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2877,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z676,(R (R Z6939 u44 44) u108 108),Z676,Z676⟩,⟨Z1641,(R (R Z7782 u99 99) u111 111),Z1641,Z1641⟩,Z3198,Z5215⟩,⟨⟨Z809,(R (R (R Z7090 u71 71) u82 82) u111 111),Z809,Z809⟩,(R Z2169 u108 108),Z3380,Z5846⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6541 u44 44) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1202,(R (R Z7380 u44 44) u108 108),Z1202,Z1202⟩,Z2661,Z3813⟩,⟨⟨Z506,(R (R Z6797 u82 82) u99 99),Z506,Z506⟩,⟨(R u91 Z1429 91),(R (R Z7636 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2939 121),(R (R Z4860 u8 8) u72 72)⟩,⟨⟨Z698,(R (R Z6985 u44 44) u108 108),Z698,Z698⟩,⟨(R Z1734 u38 38),(R (R Z7831 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3241,Z5408⟩,⟨⟨Z904,(R (R (R (R Z7138 u44 44) u71 71) u99 99) u108 108),Z904,Z904⟩,(R Z2353 u38 38),Z3449,Z5869⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z6636 u44 44) u108 108) u111 111),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1250 u72 72),(R (R Z7437 u44 44) u108 108),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2776 u38 38),Z3879⟩,⟨⟨Z576,(R (R (R Z6849 u44 44) u99 99) u108 108),Z576,Z576⟩,⟨Z1533,(R (R Z7690 u44 44) u108 108),Z1533,Z1533⟩,(R u121 Z2979 121),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z714,(R Z7031 u116 116),Z714,Z714⟩,Z1822,Z3274,Z5496⟩,⟨⟨Z1000,(R (R Z7181 u44 44) u108 108),Z1000,Z1000⟩,Z2401,Z3572,(R (R Z6076 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6321 u44 44) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R Z7259 u99 99),Z1095,Z1095⟩,Z2557,Z3651⟩,⟨⟨(R Z272 u38 38),(R (R Z6724 u44 44) u108 108),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1357 u82 82),(R Z7506 u82 82),(R Z1357 u82 82),(R Z1357 u82 82)⟩,(R Z2830 u39 39),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨Z644,(R (R (R Z6894 u44 44) u71 71) u108 108),Z644,Z644⟩,⟨(R u91 Z1598 91),(R (R (R Z7750 u44 44) u108 108) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3158,Z5119⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R Z7070 u71 71),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,Z2134,Z3322,Z5772⟩⟩,⟨⟨⟨Z35,Z6453,Z35,Z35⟩,⟨(R u85 Z1131 85),(R Z7319 u82 82),(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2649,Z3754⟩,⟨⟨Z459,(R (R Z6772 u44 44) u108 108),Z459,Z459⟩,⟨(R u27 Z1397 27),(R (R (R (R Z7548 u44 44) u82 82) u108 108) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u104 Z2905 104),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z680,(R Z6948 u82 82),Z680,Z680⟩,⟨Z1648,(R (R (R Z7819 u44 44) u108 108) u116 116),Z1648,Z1648⟩,Z3202,Z5303⟩,⟨⟨(R Z824 u72 72),(R (R Z7094 u71 71) u82 82),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u37 Z2278 37),Z3386,Z5852⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6554 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1224 u8 8),(R (R Z7388 u111 111) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2665,Z3818⟩,⟨⟨Z510,(R (R Z6804 u82 82) u119 119),Z510,Z510⟩,⟨(R u85 Z1475 85),(R Z7648 u116 116),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u121 Z2943 121),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z702,(R Z6992 u99 99),Z702,Z702⟩,⟨Z1752,(R Z7839 u116 116),Z1752,Z1752⟩,(R (R Z3262 u111 111) u119 119),Z5415⟩,⟨⟨Z908,(R (R Z7144 u71 71) u99 99),Z908,Z908⟩,Z2368,Z3472,(R Z5993 u99 99)⟩⟩,⟨⟨⟨Z175,(R (R (R Z6640 u44 44) u108 108) u116 116),Z175,Z175⟩,⟨Z1254,(R Z7444 u99 99),Z1254,Z1254⟩,Z2790,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z593,(R (R (R Z6864 u44 44) u108 108) u111 111),Z593,Z593⟩,⟨Z1549,(R Z7702 u99 99),Z1549,Z1549⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z720,(R Z7041 u71 71),Z720,Z720⟩,(R u104 Z1857 104),Z3279,Z5502⟩,⟨⟨Z1007,(R (R Z7195 u44 44) u108 108),Z1007,Z1007⟩,Z2439,Z3598,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6336 u116 116),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1109,(R (R Z7275 u44 44) u108 108),Z1109,Z1109⟩,(R Z2588 u116 116),Z3665⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z6737 u71 71),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1379 91),(R (R (R Z7515 u44 44) u82 82) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2861,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6911,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1620,(R (R Z7764 u116 116) u119 119),Z1620,Z1620⟩,Z3178,Z5165⟩,⟨⟨Z784,(R (R Z7078 u71 71) u116 116),Z784,Z784⟩,Z2160,Z3352,Z5776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6467 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1141,(R Z7349 u116 116),Z1141,Z1141⟩,Z2653,Z3763⟩,⟨⟨Z480,Z6782,Z480,Z480⟩,⟨(R u91 Z1421 91),(R Z7554 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2931 121),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨Z684,(R (R Z6955 u82 82) u116 116),Z684,Z684⟩,⟨Z1654,(R (R (R (R Z7823 u44 44) u108 108) u111 111) u116 116),Z1654,Z1654⟩,Z3206,Z5376⟩,⟨⟨(R Z828 u72 72),(R Z7118 u71 71),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z2287 37),Z3415,Z5860⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z6574 u44 44) u99 99) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1231,(R Z7401 u82 82),Z1231,Z1231⟩,Z2672,Z3830⟩,⟨⟨(R u91 Z548 91),Z6826,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1493 85),(R (R Z7667 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u57 Z2953 57),(R (R Z4881 u8 8) u72 72)⟩,⟨⟨Z706,Z7000,Z706,Z706⟩,(R (R Z1761 u97 97) u102 102),Z3266,Z5458⟩,⟨⟨(R u91 Z964 91),(R (R (R Z7155 u44 44) u71 71) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z2377 u102 102) u109 109),Z3493,(R (R Z6003 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6644 u44 44) u108 108),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7468 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2802 u102 102) u117 117),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z605,(R (R Z6868 u44 44) u108 108),Z605,Z605⟩,⟨(R u27 Z1559 27),(R (R Z7715 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z726,(R (R (R Z7046 u44 44) u71 71) u108 108),Z726,Z726⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3283,Z5735⟩,⟨⟨(R Z1036 u82 82),(R (R Z7206 u82 82) u99 99),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u104 Z2475 104),Z3619,(R (R (R Z6144 u44 44) u71 71) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6365 u82 82) u99 99),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,(R Z7293 u82 82),Z1113,Z1113⟩,(R Z2592 u82 82),Z3742⟩,⟨⟨(R Z326 u39 39),(R (R Z6743 u71 71) u111 111),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u91 Z1384 91),(R (R Z7520 u82 82) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2868,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨Z672,(R (R Z6925 u44 44) u108 108),Z672,Z672⟩,⟨Z1626,(R (R (R (R Z7778 u44 44) u99 99) u108 108) u116 116),Z1626,Z1626⟩,Z3192,Z5184⟩,⟨⟨(R Z798 u8 8),(R (R Z7085 u71 71) u82 82),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z2164 u108 108),Z3373,Z5785⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6505 u44 44) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1175 85),(R Z7367 u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2657,Z3799⟩,⟨⟨Z485,(R Z6789 u116 116),Z485,Z485⟩,⟨(R u91 Z1425 91),(R (R (R Z7562 u82 82) u116 116) u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2935 121),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z688,(R (R Z6975 u44 44) u108 108),Z688,Z688⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z7827 u44 44) u108 108) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3210,Z5401⟩,⟨⟨(R u1 Z840 1),(R (R Z7128 u71 71) u99 99),(R u1 Z840 1),(R u1 Z840 1)⟩,Z2335,Z3443,Z5865⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6585 u99 99) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R (R Z7409 u82 82) u119 119),Z1238,Z1238⟩,(R u37 Z2708 37),Z3861⟩,⟨⟨Z560,(R (R Z6841 u44 44) u108 108),Z560,Z560⟩,⟨Z1521,(R (R (R Z7671 u44 44) u108 108) u119 119),Z1521,Z1521⟩,(R u121 Z2975 121),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z710,(R (R (R Z7018 u44 44) u108 108) u116 116),Z710,Z710⟩,(R Z1788 u39 39),Z3270,Z5487⟩,⟨⟨(R u91 Z973 91),(R (R (R Z7163 u71 71) u111 111) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2388,Z3546,(R Z6032 u71 71)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z6648 u44 44) u108 108) u119 119),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z7472 u44 44) u108 108) u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2810,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R Z615 u108 108),(R Z6872 u119 119),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1584 91),Z7720,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z3100 u116 116),Z5065⟩,⟨⟨Z734,(R (R Z7054 u71 71) u82 82),Z734,Z734⟩,(R u104 Z2054 104),Z3312,Z5746⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z7214 u82 82),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R (R Z2484 u108 108) u111 111),Z3635,(R (R Z6207 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6267 u44 44) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z7244 u116 116),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,Z2541,Z3644⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z6713 u71 71),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1345,(R Z7502 u82 82),Z1345,Z1345⟩,Z2824,(R (R Z4779 u8 8) u72 72)⟩,⟨⟨Z640,(R (R Z6887 u71 71) u82 82),Z640,Z640⟩,⟨(R u91 Z1592 91),(R Z7735 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z3132 121),Z5083⟩,⟨⟨Z753,(R (R Z7063 u71 71) u111 111),Z753,Z753⟩,(R (R Z2112 u97 97) u109 109),Z3318,Z5756⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6377 u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1125 85),(R (R Z7311 u82 82) u99 99),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R (R Z2642 u116 116) u119 119),Z3749⟩,⟨⟨(R u65 Z441 65),(R Z6759 u111 111),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),(R (R (R Z7537 u82 82) u99 99) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u104 Z2899 104),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z677,Z6940,Z677,Z677⟩,⟨Z1642,(R Z7784 u99 99),Z1642,Z1642⟩,Z3199,Z5220⟩,⟨⟨Z815,(R (R (R Z7091 u71 71) u82 82) u116 116),Z815,Z815⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3382,Z5849⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6542 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1206,(R (R (R Z7381 u44 44) u108 108) u119 119),Z1206,Z1206⟩,Z2662,Z3814⟩,⟨⟨Z507,(R (R (R Z6799 u44 44) u82 82) u108 108),Z507,Z507⟩,⟨(R u91 Z1430 91),Z7640,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2940 121),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z699,Z6986,Z699,Z699⟩,⟨(R Z1735 u38 38),(R (R (R Z7832 u44 44) u108 108) u119 119),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z3258 u111 111) u119 119),Z5409⟩,⟨⟨Z905,(R (R Z7139 u71 71) u99 99),Z905,Z905⟩,(R Z2354 u38 38),Z3463,Z5870⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z6637 u44 44) u108 108) u116 116),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1251 u72 72),Z7438,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2777 u38 38),Z3881⟩,⟨⟨(R Z588 u44 44),(R Z6850 u99 99),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1536,(R Z7695 u119 119),Z1536,Z1536⟩,(R u121 Z2980 121),(R (R Z4893 u8 8) u72 72)⟩,⟨⟨Z715,(R Z7037 u71 71),Z715,Z715⟩,Z1828,Z3275,Z5498⟩,⟨⟨Z1001,(R Z7184 u116 116),Z1001,Z1001⟩,(R Z2406 u39 39),Z3575,(R Z6084 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6323 u44 44) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1106,(R (R Z7272 u44 44) u108 108),Z1106,Z1106⟩,Z2560,Z3652⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z6731 u71 71),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1358 u82 82),(R Z7509 u82 82),(R Z1358 u82 82),(R Z1358 u82 82)⟩,(R Z2831 u39 39),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z650,Z6902,Z650,Z650⟩,⟨Z1606,(R (R Z7751 u44 44) u108 108),Z1606,Z1606⟩,Z3172,Z5122⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z7072 u71 71),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,Z2135,Z3326,Z5773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6457 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R (R Z7336 u44 44) u108 108),Z1135,Z1135⟩,Z2650,Z3756⟩,⟨⟨Z471,Z6773,Z471,Z471⟩,⟨(R u27 Z1399 27),(R (R (R Z7549 u44 44) u82 82) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2907 u116 116) u119 119),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z681,(R Z6949 u82 82),Z681,Z681⟩,⟨Z1649,(R (R Z7820 u44 44) u108 108),Z1649,Z1649⟩,Z3203,Z5366⟩,⟨⟨(R Z825 u72 72),(R (R Z7109 u71 71) u99 99),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z2281 37),Z3388,Z5853⟩⟩,⟨⟨⟨Z88,Z6558,Z88,Z88⟩,⟨(R Z1225 u8 8),(R (R Z7390 u111 111) u119 119),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2666,Z3820⟩,⟨⟨Z511,(R Z6805 u82 82),Z511,Z511⟩,⟨(R u85 Z1481 85),(R (R (R Z7653 u44 44) u99 99) u108 108),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u121 Z2945 121),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨Z703,(R (R Z6994 u44 44) u108 108),Z703,Z703⟩,⟨Z1754,(R Z7842 u119 119),Z1754,Z1754⟩,(R (R Z3263 u111 111) u119 119),Z5417⟩,⟨⟨Z909,(R (R (R Z7152 u44 44) u71 71) u108 108),Z909,Z909⟩,Z2371,Z3488,(R Z5995 u99 99)⟩⟩,⟨⟨⟨Z176,(R (R Z6641 u44 44) u108 108),Z176,Z176⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7446 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2792,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z596,(R (R (R Z6865 u44 44) u108 108) u116 116),Z596,Z596⟩,⟨Z1550,(R (R Z7712 u44 44) u108 108),Z1550,Z1550⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨Z721,(R Z7042 u71 71),Z721,Z721⟩,(R (R (R Z1868 u99 99) u108 108) u116 116),Z3280,Z5506⟩,⟨⟨Z1008,Z7196,Z1008,Z1008⟩,Z2445,Z3603,(R (R (R Z6141 u44 44) u71 71) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6358 u82 82),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1110,(R (R (R Z7276 u44 44) u108 108) u119 119),Z1110,Z1110⟩,(R (R Z2589 u82 82) u116 116),Z3666⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z6738 u71 71),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u91 Z1380 91),(R Z7516 u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2863,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6917,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1621,(R Z7768 u119 119),Z1621,Z1621⟩,Z3180,Z5171⟩,⟨⟨Z787,(R Z7079 u71 71),Z787,Z787⟩,Z2161,Z3353,Z5779⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6468 u44 44) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u82 82),(R (R Z7355 u44 44) u108 108),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2654,Z3789⟩,⟨⟨Z481,Z6783,Z481,Z481⟩,⟨(R u91 Z1422 91),(R (R Z7555 u82 82) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2932 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z685,(R Z6956 u82 82),Z685,Z685⟩,⟨Z1656,(R (R (R Z7824 u44 44) u108 108) u111 111),Z1656,Z1656⟩,Z3207,Z5377⟩,⟨⟨(R Z829 u72 72),(R (R Z7119 u71 71) u99 99),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u37 Z2291 37),Z3417,Z5861⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6576 u44 44) u99 99) u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1232,(R (R (R Z7404 u44 44) u82 82) u108 108),Z1232,Z1232⟩,Z2673,Z3833⟩,⟨⟨(R u91 Z550 91),(R (R Z6832 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,(R (R (R Z7668 u44 44) u108 108) u111 111),Z1496,Z1496⟩,(R u57 Z2956 57),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z707,(R (R (R Z7002 u44 44) u99 99) u108 108),Z707,Z707⟩,(R Z1762 u97 97),Z3267,Z5461⟩,⟨⟨(R u91 Z967 91),(R (R (R (R Z7156 u44 44) u71 71) u108 108) u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2379 u102 102) u109 109),Z3495,(R (R Z6004 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z6645 u44 44) u108 108) u119 119),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7469 u44 44) u108 108) u111 111),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2803 u102 102) u117 117),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z608,(R Z6869 u111 111),Z608,Z608⟩,⟨(R u27 Z1570 27),(R (R (R Z7716 u44 44) u108 108) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z728,(R (R Z7048 u71 71) u111 111),Z728,Z728⟩,(R u104 (R u103 Z2042 103) 104),Z3288,Z5736⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R (R Z7208 u44 44) u82 82) u108 108),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u104 Z2476 104),Z3620,(R (R Z6154 u71 71) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6373 u44 44) u82 82) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z7296,Z1114,Z1114⟩,(R (R Z2593 u82 82) u116 116),Z3743⟩,⟨⟨Z406,(R (R Z6744 u71 71) u116 116),Z406,Z406⟩,⟨(R u91 Z1385 91),(R (R (R Z7524 u44 44) u82 82) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2870,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z673,Z6926,Z673,Z673⟩,⟨Z1629,(R (R (R Z7779 u44 44) u99 99) u108 108),Z1629,Z1629⟩,Z3193,Z5197⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7086 u71 71) u82 82) u99 99),(R Z799 u8 8),(R Z799 u8 8)⟩,(R Z2165 u108 108),Z3375,Z5813⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6506 u44 44) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1176 85),(R (R Z7377 u44 44) u108 108),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2658,Z3800⟩,⟨⟨Z498,Z6790,Z498,Z498⟩,⟨(R u91 Z1426 91),(R (R Z7563 u82 82) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2936 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z689,(R Z6978 u116 116),Z689,Z689⟩,⟨Z1712,(R (R (R (R Z7828 u44 44) u108 108) u116 116) u119 119),Z1712,Z1712⟩,Z3211,Z5403⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z7130 u44 44) u71 71) u108 108),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2341,Z3445,Z5866⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z6590 u99 99),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨Z1240,Z7424,Z1240,Z1240⟩,Z2753,Z3866⟩,⟨⟨Z565,Z6842,Z565,Z565⟩,⟨Z1524,(R (R Z7672 u44 44) u108 108),Z1524,Z1524⟩,(R u121 Z2976 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z711,(R (R Z7019 u44 44) u108 108),Z711,Z711⟩,(R Z1791 u39 39),Z3271,Z5489⟩,⟨⟨(R u91 Z977 91),(R (R Z7167 u71 71) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2389,Z3550,Z6064⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6652 u44 44) u108 108),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,(R (R Z7473 u44 44) u108 108),Z1307,Z1307⟩,Z2813,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),Z6873,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1585 91),(R Z7721 u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z3101 u108 108),Z5066⟩,⟨⟨Z739,(R Z7056 u71 71),Z739,Z739⟩,(R u104 (R (R Z2063 u72 72) u102 102) 104),Z3314,Z5747⟩,⟨⟨(R u85 Z1073 85),(R (R Z7231 u44 44) u108 108),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u57 Z2490 57),Z3637,Z6233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6268 u44 44) u108 108),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z7250 u44 44) u108 108),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,Z2553,Z3645⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6719,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1354 u82 82),(R (R Z7503 u82 82) u99 99),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R Z2827 u39 39),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z642,(R Z6889 u71 71),Z642,Z642⟩,⟨(R u91 Z1596 91),(R (R Z7748 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z3138 121),Z5085⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R Z7064 u71 71) u116 116),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,Z2117,Z3320,Z5763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6385 u82 82) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1129 85),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R (R Z2645 u99 99) u116 116) u119 119),Z3750⟩,⟨⟨(R u65 Z443 65),Z6761,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),(R (R (R Z7546 u44 44) u82 82) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2900,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z678,(R Z6942 u116 116),Z678,Z678⟩,⟨Z1643,(R (R (R Z7789 u99 99) u111 111) u119 119),Z1643,Z1643⟩,Z3200,Z5221⟩,⟨⟨Z816,(R (R Z7092 u71 71) u82 82),Z816,Z816⟩,(R (R Z2219 u108 108) u111 111),Z3384,Z5850⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6543 u44 44) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1216,(R (R Z7382 u44 44) u108 108),Z1216,Z1216⟩,Z2663,Z3816⟩,⟨⟨Z508,(R Z6800 u82 82),Z508,Z508⟩,⟨Z1447,(R (R Z7645 u44 44) u108 108),Z1447,Z1447⟩,(R u121 Z2941 121),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z700,(R Z6988 u116 116),Z700,Z700⟩,⟨Z1736,(R (R Z7833 u111 111) u116 116),Z1736,Z1736⟩,(R Z3259 u119 119),Z5412⟩,⟨⟨Z906,(R (R (R Z7141 u71 71) u99 99) u116 116),Z906,Z906⟩,(R Z2355 u38 38),Z3469,Z5871⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z6638 u44 44) u108 108) u116 116),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1252 u72 72),(R Z7440 u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R Z2778 u38 38),Z3887⟩,⟨⟨(R Z590 u44 44),(R (R Z6851 u99 99) u111 111),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1540,(R (R (R Z7698 u44 44) u99 99) u108 108),Z1540,Z1540⟩,(R u121 Z2981 121),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z716,(R Z7038 u71 71),Z716,Z716⟩,Z1834,Z3276,Z5500⟩,⟨⟨Z1002,Z7191,Z1002,Z1002⟩,Z2435,Z3577,(R Z6088 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6324 u44 44) u108 108),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1107,(R (R (R Z7273 u44 44) u108 108) u111 111),Z1107,Z1107⟩,Z2573,Z3661⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z6732 u71 71),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1377 27),(R Z7512 u82 82),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2859,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),Z6906,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1614,(R (R (R Z7752 u44 44) u108 108) u119 119),Z1614,Z1614⟩,Z3173,Z5152⟩,⟨⟨Z777,(R (R (R Z7075 u44 44) u71 71) u108 108),Z777,Z777⟩,Z2148,Z3341,Z5774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6465 u44 44) u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,(R (R Z7346 u44 44) u108 108),Z1136,Z1136⟩,Z2651,Z3757⟩,⟨⟨Z472,Z6776,Z472,Z472⟩,⟨(R u27 Z1401 27),(R (R (R (R Z7550 u44 44) u82 82) u108 108) u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2929 57),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z682,(R (R Z6950 u82 82) u99 99),Z682,Z682⟩,⟨Z1651,(R (R (R Z7821 u44 44) u108 108) u119 119),Z1651,Z1651⟩,Z3204,Z5370⟩,⟨⟨Z826,(R (R (R Z7111 u44 44) u71 71) u108 108),Z826,Z826⟩,(R u37 Z2284 37),Z3390,Z5854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1226 u8 8),(R Z7397 u119 119),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2667,Z3823⟩,⟨⟨(R u27 Z518 27),(R (R Z6822 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1487 85),(R Z7654 u99 99),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u57 Z2947 57),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨Z704,(R Z6996 u111 111),Z704,Z704⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7846 u111 111) u119 119),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z3264,Z5425⟩,⟨⟨(R u27 Z941 27),(R (R (R (R Z7153 u44 44) u71 71) u108 108) u111 111),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2374,Z3489,(R (R Z6001 u44 44) u108 108)⟩⟩,⟨⟨⟨Z182,(R (R Z6642 u44 44) u108 108),Z182,Z182⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7451 u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2794,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z602,(R (R Z6866 u44 44) u108 108),Z602,Z602⟩,⟨Z1552,(R (R (R Z7713 u44 44) u108 108) u111 111),Z1552,Z1552⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z723,(R Z7043 u71 71),Z723,Z723⟩,(R u37 Z1883 37),Z3281,Z5714⟩,⟨⟨Z1021,(R Z7198 u116 116),Z1021,Z1021⟩,Z2451,Z3604,(R (R (R Z6142 u44 44) u71 71) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6360 u82 82),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,(R (R Z7277 u44 44) u108 108),Z1111,Z1111⟩,(R (R Z2590 u82 82) u116 116),Z3668⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z6739 u71 71) u99 99),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1381 91),(R (R Z7518 u82 82) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2864,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6921,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1622,(R (R (R Z7776 u44 44) u99 99) u108 108),Z1622,Z1622⟩,Z3181,Z5177⟩,⟨⟨Z789,(R (R Z7083 u71 71) u82 82),Z789,Z789⟩,Z2162,Z3359,Z5780⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6469,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R (R (R Z7363 u44 44) u99 99) u108 108),Z1148,Z1148⟩,Z2655,Z3793⟩,⟨⟨Z482,(R Z6784 u99 99),Z482,Z482⟩,⟨(R u91 Z1423 91),(R Z7556 u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2933 121),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z686,Z6972,Z686,Z686⟩,⟨Z1658,(R (R (R (R Z7825 u44 44) u108 108) u111 111) u119 119),Z1658,Z1658⟩,Z3208,Z5378⟩,⟨⟨Z830,(R (R (R Z7121 u44 44) u71 71) u108 108),Z830,Z830⟩,Z2329,Z3432,Z5862⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6577 u99 99),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1234,(R (R Z7407 u82 82) u116 116),Z1234,Z1234⟩,(R u37 Z2703 37),Z3840⟩,⟨⟨(R u91 Z554 91),Z6833,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,(R (R (R Z7669 u44 44) u108 108) u116 116),Z1504,Z1504⟩,(R u121 Z2973 121),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z708,(R (R Z7016 u44 44) u108 108),Z708,Z708⟩,(R (R Z1763 u97 97) u102 102),Z3268,Z5462⟩,⟨⟨(R u91 Z970 91),(R (R (R Z7157 u44 44) u71 71) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z2380 u102 102) u109 109),Z3496,(R Z6009 u111 111)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z6646 u44 44) u108 108) u119 119),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7470 u44 44) u108 108) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2804 u102 102) u117 117),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R Z613 u108 108),(R Z6870 u116 116),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1572 27),(R (R Z7717 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z3052,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z731,(R (R Z7049 u71 71) u116 116),Z731,Z731⟩,(R u104 (R u103 Z2043 103) 104),Z3301,Z5737⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z7211 u82 82) u116 116),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,Z2477,Z3632,(R (R Z6156 u71 71) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6374 u44 44) u82 82) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R (R Z7300 u44 44) u108 108),Z1115,Z1115⟩,Z2600,Z3745⟩,⟨⟨(R u1 Z411 1),(R Z6745 u71 71),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),(R (R (R (R Z7532 u44 44) u82 82) u99 99) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2872,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z674,(R Z6928 u116 116),Z674,Z674⟩,⟨Z1634,(R (R (R (R Z7780 u44 44) u99 99) u108 108) u119 119),Z1634,Z1634⟩,Z3195,Z5204⟩,⟨⟨(R Z801 u8 8),(R (R (R (R Z7088 u44 44) u71 71) u82 82) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z2166 u108 108),Z3376,Z5838⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6508 u44 44) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1199 u71 71) u119 119),(R (R (R Z7378 u44 44) u108 108) u111 111),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,Z2659,Z3810⟩,⟨⟨Z501,(R Z6795 u82 82),Z501,Z501⟩,⟨(R u91 Z1427 91),(R (R Z7566 u82 82) u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2937 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z690,Z6979,Z690,Z690⟩,⟨Z1726,(R (R (R Z7829 u44 44) u108 108) u116 116),Z1726,Z1726⟩,Z3219,Z5404⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7133 u71 71) u116 116),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z2350 u38 38),Z3446,Z5867⟩⟩,⟨⟨⟨Z141,(R Z6598 u99 99),Z141,Z141⟩,⟨Z1245,(R Z7425 u99 99),Z1245,Z1245⟩,Z2771,Z3868⟩,⟨⟨Z567,(R Z6844 u116 116),Z567,Z567⟩,⟨Z1526,(R Z7674 u116 116),Z1526,Z1526⟩,(R u121 Z2977 121),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z712,(R (R (R Z7020 u44 44) u108 108) u119 119),Z712,Z712⟩,Z1818,Z3272,Z5493⟩,⟨⟨(R u91 Z980 91),(R (R Z7169 u71 71) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2392,Z3551,(R Z6068 u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6657 u116 116),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1324,(R Z7475 u116 116),Z1324,Z1324⟩,Z2815,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z617 u108 108),(R Z6878 u116 116),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1586 91),(R (R Z7723 u111 111) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z3102 u108 108) u116 116),Z5072⟩,⟨⟨Z744,(R Z7057 u71 71),Z744,Z744⟩,(R u121 Z2093 121),Z3315,Z5748⟩,⟨⟨(R u85 Z1079 85),Z7232,(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u121 Z2516 121),Z3639,(R Z6237 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6305,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R (R Z7258 u44 44) u99 99) u108 108),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2554,Z3649⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z6722 u99 99),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1355 u82 82),(R (R (R Z7505 u44 44) u82 82) u108 108),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R Z2829 u39 39),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z643,(R (R Z6892 u71 71) u99 99),Z643,Z643⟩,⟨(R u91 Z1597 91),(R (R (R Z7749 u44 44) u108 108) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z3144 121),Z5117⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R Z7068 u71 71) u82 82),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,Z2122,Z3321,Z5771⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6449,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 Z1130 85),(R Z7317 u82 82),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2648,Z3752⟩,⟨⟨(R u65 Z450 65),(R Z6765 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),(R (R (R (R Z7547 u44 44) u82 82) u108 108) u111 111),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u104 Z2901 104),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z679,(R Z6947 u82 82),Z679,Z679⟩,⟨Z1646,(R (R (R Z7818 u44 44) u108 108) u111 111),Z1646,Z1646⟩,Z3201,Z5242⟩,⟨⟨Z822,(R (R (R Z7093 u71 71) u82 82) u119 119),Z822,Z822⟩,(R (R Z2220 u99 99) u108 108),Z3385,Z5851⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6544 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1222 u8 8),(R Z7384 u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2664,Z3817⟩,⟨⟨Z509,(R Z6803 u82 82),Z509,Z509⟩,⟨(R Z1473 u21 21),Z7646,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u121 Z2942 121),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z701,Z6989,Z701,Z701⟩,⟨(R Z1737 u38 38),(R (R Z7838 u116 116) u119 119),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3260 u111 111),Z5414⟩,⟨⟨Z907,(R (R Z7142 u71 71) u99 99),Z907,Z907⟩,Z2367,Z3470,(R (R Z5926 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z6639 u44 44) u108 108) u116 116),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1253 u72 72),(R Z7442 u119 119),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R Z2779 u38 38),Z3888⟩,⟨⟨Z592,(R (R Z6863 u44 44) u108 108),Z592,Z592⟩,⟨Z1547,(R (R Z7701 u99 99) u116 116),Z1547,Z1547⟩,(R u121 Z2982 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z717,(R (R Z7039 u71 71) u82 82),Z717,Z717⟩,(R (R Z1840 u40 40) u44 44),Z3277,Z5501⟩,⟨⟨Z1005,(R Z7193 u99 99),Z1005,Z1005⟩,Z2438,Z3593,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6334 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R (R (R Z7274 u44 44) u108 108) u116 116),Z1108,Z1108⟩,Z2584,Z3663⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6734 u71 71) u82 82),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1378 91),(R (R Z7513 u82 82) u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2860,(R (R Z4798 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6910 u44 44) u108 108),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1617,(R (R Z7753 u44 44) u108 108),Z1617,Z1617⟩,Z3174,Z5154⟩,⟨⟨Z778,(R (R Z7077 u71 71) u111 111),Z778,Z778⟩,Z2152,Z3351,Z5775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6466 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z7347,Z1137,Z1137⟩,Z2652,Z3762⟩,⟨⟨Z475,(R Z6779 u82 82),Z475,Z475⟩,⟨(R u27 Z1402 27),(R (R (R Z7551 u44 44) u82 82) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2930 121),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z683,(R (R (R Z6952 u44 44) u82 82) u108 108),Z683,Z683⟩,⟨Z1652,(R (R Z7822 u44 44) u108 108),Z1652,Z1652⟩,Z3205,Z5372⟩,⟨⟨(R Z827 u72 72),(R Z7112 u71 71),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z2285 37),Z3412,Z5857⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z6573 u44 44) u99 99) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1227 u8 8),(R Z7400 u82 82),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2670,Z3824⟩,⟨⟨(R u91 Z544 91),Z6823,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1488 85),(R (R Z7656 u99 99) u116 116),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u57 Z2951 57),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z705,(R Z6997 u116 116),Z705,Z705⟩,(R (R Z1760 u97 97) u102 102),Z3265,Z5438⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z7154 u44 44) u71 71) u108 108) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2376 u102 102) u109 109),Z3491,(R (R Z6002 u44 44) u108 108)⟩⟩,⟨⟨⟨Z187,(R (R Z6643 u44 44) u108 108),Z187,Z187⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7454 u44 44) u99 99) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R (R Z2800 u102 102) u117 117),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z603,(R (R (R Z6867 u44 44) u108 108) u119 119),Z603,Z603⟩,⟨(R u27 Z1554 27),(R (R (R Z7714 u44 44) u108 108) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z724,(R (R Z7044 u71 71) u99 99),Z724,Z724⟩,(R u37 Z1885 37),Z3282,Z5733⟩,⟨⟨Z1032,(R Z7204 u82 82),Z1032,Z1032⟩,(R (R Z2460 u40 40) u44 44),Z3613,(R (R (R Z6143 u44 44) u71 71) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6362 u82 82),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R Z7279 u116 116),Z1112,Z1112⟩,(R (R Z2591 u82 82) u116 116),Z3670⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z6741 u44 44) u71 71) u108 108),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1383 91),(R Z7519 u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2866,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z671,Z6922,Z671,Z671⟩,⟨Z1623,(R (R (R (R Z7777 u44 44) u99 99) u108 108) u111 111),Z1623,Z1623⟩,Z3186,Z5182⟩,⟨⟨Z796,(R (R Z7084 u71 71) u82 82),Z796,Z796⟩,Z2163,Z3372,Z5783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6477 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1158,(R Z7364 u99 99),Z1158,Z1158⟩,Z2656,Z3794⟩,⟨⟨Z484,(R (R Z6786 u44 44) u108 108),Z484,Z484⟩,⟨(R u91 Z1424 91),(R (R (R Z7559 u82 82) u111 111) u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2934 121),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z687,(R Z6973 u99 99),Z687,Z687⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7826 u44 44) u108 108) u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z3209,Z5379⟩,⟨⟨(R u1 Z833 1),(R (R Z7124 u71 71) u116 116),(R u1 Z833 1),(R u1 Z833 1)⟩,Z2332,Z3441,Z5863⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6581 u99 99) u111 111),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,(R Z7408 u82 82),Z1236,Z1236⟩,(R u37 Z2706 37),Z3854⟩,⟨⟨(R u91 Z555 91),Z6836,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,(R (R Z7670 u44 44) u108 108),Z1507,Z1507⟩,(R u121 Z2974 121),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z709,(R (R (R Z7017 u44 44) u108 108) u111 111),Z709,Z709⟩,Z1773,Z3269,Z5481⟩,⟨⟨(R u91 Z971 91),(R (R Z7159 u71 71) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2381 u102 102),Z3545,(R Z6011 u111 111)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z6647 u44 44) u108 108) u119 119),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7471 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2805 u102 102),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R Z614 u108 108),Z6871,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1580 91),(R Z7719 u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z733,(R Z7050 u71 71),Z733,Z733⟩,(R u104 (R u103 Z2045 103) 104),Z3303,Z5744⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R Z7212 u82 82),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u104 Z2481 104),Z3633,(R (R Z6205 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6375 u44 44) u82 82) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1123 85),Z7301,(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2618,Z3746⟩,⟨⟨(R u65 Z434 65),(R (R Z6757 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z7534 u82 82) u99 99) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2874,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z675,Z6935,Z675,Z675⟩,⟨Z1640,(R (R (R Z7781 u44 44) u99 99) u108 108),Z1640,Z1640⟩,Z3196,Z5214⟩,⟨⟨(R Z802 u8 8),(R (R Z7089 u71 71) u82 82),(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z2167 u108 108),Z3378,Z5840⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6534 u99 99),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,(R (R (R Z7379 u44 44) u108 108) u116 116),Z1201,Z1201⟩,Z2660,Z3811⟩,⟨⟨Z504,(R Z6796 u82 82),Z504,Z504⟩,⟨(R u91 Z1428 91),Z7633,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2938 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z691,Z6982,Z691,Z691⟩,⟨(R Z1733 u38 38),(R (R (R Z7830 u44 44) u108 108) u119 119),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z3225,Z5405⟩,⟨⟨Z896,(R Z7134 u71 71),Z896,Z896⟩,(R Z2351 u38 38),Z3447,Z5868⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6632 u44 44) u108 108),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1248 u72 72),(R (R Z7427 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R Z2774 u38 38),Z3873⟩,⟨⟨Z570,Z6845,Z570,Z570⟩,⟨Z1530,Z7675,Z1530,Z1530⟩,(R u121 Z2978 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z713,(R (R Z7021 u44 44) u108 108),Z713,Z713⟩,Z1821,Z3273,Z5494⟩,⟨⟨Z989,(R Z7174 u82 82),Z989,Z989⟩,Z2398,Z3563,(R (R Z6074 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6690 u116 116),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1327,(R Z7483 u116 116),Z1327,Z1327⟩,Z2819,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z618,Z6882,Z618,Z618⟩,⟨(R u91 Z1590 91),(R Z7730 u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z3103 u108 108) u116 116),Z5078⟩,⟨⟨Z747,(R Z7058 u71 71),Z747,Z747⟩,(R u121 Z2100 121),Z3316,Z5750⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7241 u44 44) u108 108),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u121 Z2523 121),Z3641,(R Z6240 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20530 ok20530)
