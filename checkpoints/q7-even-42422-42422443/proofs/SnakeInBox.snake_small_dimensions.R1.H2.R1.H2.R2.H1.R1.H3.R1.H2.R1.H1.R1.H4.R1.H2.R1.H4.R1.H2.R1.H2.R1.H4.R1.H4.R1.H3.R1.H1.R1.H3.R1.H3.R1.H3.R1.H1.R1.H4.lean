import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s13972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122058407919676) (lf 57349) (lf 57349)) (lf 33538661720085) (lf 57731273269289) (lf 9150621013826612281444)) (node (lf 14161191059) (lf 1135012671898730676) (lf 2056419) (lf 2023504)) (node (lf 88521223397525) (lf 15906611405) (lf 70927023841401) (lf 130851279847436)) (node (lf 11745419427) (lf 9298167940976811344076) (lf 3309929) (lf 738671708118220820))) (node (node (node (lf 4764917767) (lf 1044957166320730192) (lf 4764917767) (lf 4764917767)) (lf 1564851) (lf 7449960547) (lf 990890333708189708)) (node (lf 10268893331) (lf 106115557171361) (lf 991351) (lf 7305550241306580729868)) (node (lf 8117414155484147122316) (lf 14966972559) (lf 3244301) (lf 9445426598155821203470)) (node (lf 15637749925) (lf 8265145767599913156766) (lf 3187075) (lf 738675006653104154))) (node (node (lf 13423149208) (lf 16711622809) (lf 13429788191944442740780) (lf 12013649934)) (node (lf 828750302635278484) (lf 1035945575865450695) (lf 16980598971) (lf 693631313797922828)) (node (lf 122606218043535) (lf 121510330785941) (lf 3309861) (lf 7305757407988951777294)) (node (lf 59927477723173) (lf 140752589668572) (lf 1035920280117411880) (lf 10738073632))) (node (node (lf 113261375774854) (lf 35738222026805) (lf 17248919729) (lf 16577200160)) (node (lf 33537319477275) (lf 1695949) (lf 139104664395965) (lf 103363488743436)) (node (lf 1351717) (lf 6241869851) (lf 3293515) (lf 129751902421006)) (node (lf 16040583343) (lf 16443613413) (lf 1135043453861691436) (lf 891802891542118436)))) (node (node (node (node (lf 286727) (lf 999907975236288582) (lf 286727) (lf 286727)) (lf 103915996881045) (lf 13282196222757368004680) (lf 806229005090111500)) (node (lf 1220629) (lf 4228341791) (lf 1728691) (lf 130853897093200)) (node (lf 103914386186389) (lf 5436465223) (lf 70926889590881) (lf 8781650055176219508748)) (node (lf 8486285992611741450374) (lf 9298154428528259072156) (lf 3260781) (lf 9932767252))) (node (node (node (lf 1368199) (lf 140752387571806) (lf 1368199) (lf 1368199)) (lf 2023615) (lf 16846266603) (lf 806225706689396750)) (node (lf 10671546515) (lf 141300197630113) (lf 2040055) (lf 8781289767206029213708)) (node (lf 52231030431771) (lf 6510223433) (lf 3162383) (lf 87970459942926)) (node (lf 8560118009301034123428) (lf 1843297) (lf 1134992876326379548) (lf 10335420442))) (node (node (lf 1155085) (lf 11585104751533025091634) (lf 69826438324271) (lf 1062947927880466446)) (node (lf 102815008792731) (lf 1035945575865442438) (lf 70926889492541) (lf 9445426597056309575692)) (node (lf 106113677910173) (lf 134705007206549) (lf 3391803) (lf 891790796914212878)) (node (lf 11879702695) (lf 15369789603) (lf 1035923578652311596) (lf 122056528871456))) (node (node (lf 5435940877) (lf 33539064504349) (lf 140753462198448) (lf 98417297195044)) (node (lf 51129237069845) (lf 1925327) (lf 9445872513900345000124) (lf 108861046964236)) (node (lf 88255274414894044026257412) (lf 16846135515) (lf 3260753) (lf 8560289127390813863950)) (node (lf 11215908654132681343016) (lf 9003074085041039229092) (lf 7084387492795500675124) (lf 127554355527716)))) (node (node (node (node (lf 1335431) (lf 8781650087062056714310) (lf 1335431) (lf 1335431)) (lf 9002839869819446395028) (lf 128108608659625) (lf 806241099718197260)) (node (lf 83418980840616371656237060) (lf 12819325087) (lf 16712114389) (lf 16577822828)) (node (lf 103914654638229) (lf 6375989319) (lf 17249050817) (lf 7305577264003856629774)) (node (lf 97318121824421) (lf 69825364451415) (lf 3211631) (lf 1071938082557263892))) (node (node (lf 13355901063) (lf 12953526453) (lf 1958123) (lf 806234502782550030)) (node (lf 14429642887) (lf 14228750536) (lf 2039929) (lf 7305577262904345001996)) (node (lf 122606352326811) (lf 14698586323) (lf 3326229) (lf 6936714440123032567822)) (node (lf 15704998050) (lf 70925010329681) (lf 1134992876326191132) (lf 738678305187987488))) (node (node (lf 1671309) (lf 12685107355) (lf 16040911023) (lf 846775146168942612)) (node (lf 837756402579759250) (lf 15638012103) (lf 141304224768189) (lf 87970325725196)) (node (lf 1008911880453079196) (lf 122609976631495) (lf 3211591) (lf 9530114062)) (node (lf 97318524477583) (lf 59930430971941) (lf 1035926877187244076) (lf 140748226822176))) (node (node (lf 3288604685) (lf 35738221977645) (lf 2023669) (lf 11811577904)) (node (lf 18143888187405) (lf 7315529805) (lf 2089087) (lf 9395896332)) (node (lf 125355601207458) (lf 14698569883) (lf 3195229) (lf 7305604288900155785236)) (node (lf 105564995961000) (lf 131407143297191) (lf 9298023806540972556346) (lf 11811815472)))) (node (node (node (node (lf 2483134469) (lf 15838576720) (lf 2483134469) (lf 2483134469)) (lf 1564857) (lf 15638241449) (lf 98415686582284)) (node (lf 954848893111279762) (lf 1581121) (lf 16980549813) (lf 5903597691702104670220)) (node (lf 121508719763613) (lf 14966972615) (lf 3326211) (lf 7305604285601620901902)) (node (lf 101716705222821) (lf 140202833862871) (lf 3359091) (lf 87971265249306))) (node (node (lf 11275534470) (lf 12953526441) (lf 13429788191944845590604) (lf 846775145766289422)) (node (lf 10805780631) (lf 1630279) (lf 9445854497302812360888) (lf 8559955859918876213260)) (node (lf 122606352326799) (lf 1744981) (lf 3277083) (lf 7305703364793423233038)) (node (lf 33538393350157) (lf 141302345490653) (lf 9297969746852769595420) (lf 103364830920736))) (node (node (lf 3154370575) (lf 16845889723) (lf 16040960177) (lf 98416626106394)) (node (lf 981886983952621714) (lf 745551) (lf 141304224653533) (lf 90169349013516)) (node (lf 11208532131) (lf 1108003719927611542) (lf 3162443) (lf 1071934784022380558)) (node (lf 131403519221903) (lf 15369789605) (lf 1116998268757737516) (lf 8781713116566119088160))) (node (node (lf 1204243) (lf 68723570810909) (lf 2007219) (lf 16577511494)) (node (lf 33537050976269) (lf 7315496973) (lf 9445881521099733975230) (lf 120955675049996)) (node (lf 11342766243) (lf 105180088500219139439820828) (lf 3277151) (lf 7305631310497920057364)) (node (lf 1532083) (lf 9076870068535266164902) (lf 9371981940512506298464) (lf 127555160834096))))) (node (node (node (node (node (lf 155653) (lf 140750105870396) (lf 155653) (lf 155653)) (lf 103916265447589) (lf 66527500738633) (lf 806222408020246540)) (node (lf 10403111059) (lf 9298023808194401697948) (lf 2056371) (lf 120958292295760)) (node (lf 88521223397517) (lf 14832738445) (lf 70927023841345) (lf 140746884644876)) (node (lf 15503515811) (lf 8265136760400524181660) (lf 3178861) (lf 96766955749396))) (node (node (node (lf 4765048839) (lf 1071978764487606352) (lf 4765048839) (lf 4765048839)) (lf 1466535) (lf 8255299691) (lf 1044933529236733964)) (node (lf 10671562903) (lf 106115557105825) (lf 1040503) (lf 78074720927756)) (node (lf 1302559) (lf 16040714383) (lf 3260685) (lf 6051252710184853962766)) (node (lf 12416589993) (lf 9371954918371161194654) (lf 3219847) (lf 96767358402586))) (node (node (lf 106507) (lf 9150449853405299277976) (lf 16980484325) (lf 16577052686)) (node (lf 85232590831888008332066826) (lf 963883583378350214) (lf 17114816699) (lf 84671790792716)) (node (lf 8191210140627843104918) (lf 14295916693) (lf 3211569) (lf 103363622961166)) (node (lf 59926403915789) (lf 123709958095008) (lf 8486529186987256873000) (lf 1044923081460154400))) (node (node (lf 113261375897743) (lf 35738222026797) (lf 17248886961) (lf 1044933530578911264)) (node (lf 51129505521691) (lf 1794253) (lf 139104127525053) (lf 8117414146134136815628)) (node (lf 55528357437477) (lf 6376087579) (lf 3178833) (lf 130851414065166)) (node (lf 16040452239) (lf 134706081079461) (lf 1144050653250650156) (lf 11006509092)))) (node (node (node (node (lf 286739) (lf 1044943972181082182) (lf 286739) (lf 286739)) (lf 6936804533563976614036) (lf 13282128667113555558440) (lf 806232303625043980)) (node (lf 83417800140907063963435012) (lf 12953575611) (lf 9224480056518695862450) (lf 140749501890640)) (node (lf 121506572230805) (lf 6376005711) (lf 70926889590849) (lf 9445777877827245113356)) (node (lf 1384489) (lf 9298167940976408625308) (lf 3309933) (lf 990873288056635412))) (node (node (lf 1630343) (lf 1368215) (lf 1941739) (lf 1112470481350590478)) (node (lf 14429642899) (lf 9445602264933595545776) (lf 2089207) (lf 5682263784414951669772)) (node (lf 88521357615255) (lf 12396644407632502292552) (lf 3326223) (lf 8117288046444081840142)) (node (lf 12483674274) (lf 53332690051153) (lf 138546787147820) (lf 990876586591518746))) (node (node (lf 81000834017453136196747268) (lf 12819341499) (lf 13503584176538450182222) (lf 1112518859862933518)) (node (lf 102814874558611) (lf 1646665) (lf 70926889361469) (lf 6493974566855176880140)) (node (lf 123705863954585) (lf 16443416725) (lf 3350935) (lf 108861181181966)) (node (lf 12819243183) (lf 15504007331) (lf 837768490630152236) (lf 127554087092256))) (node (node (lf 3288604687) (lf 68723570860085) (lf 140753462165680) (lf 16577232932)) (node (lf 33537051025421) (lf 1925339) (lf 9445872513899808129212) (lf 8191246158425383026700)) (node (lf 88255274414894044227608580) (lf 14832853147) (lf 3293521) (lf 8707908115977032499214)) (node (lf 106114751783081) (lf 61029942616135) (lf 9297996781644673400884) (lf 103365904662576)))) (node (node (node (node (lf 1335443) (lf 14764703824) (lf 1335443) (lf 1335443)) (lf 9002857884217955877012) (lf 15638257833) (lf 1112485874379390988)) (node (lf 117108257235091) (lf 17114325179) (lf 16712114357) (lf 16577839214)) (node (lf 121506840682645) (lf 7449731143) (lf 9482770506747171569856) (lf 666610815545278478)) (node (lf 11342766245) (lf 105785658228184424664186958) (lf 3260783) (lf 120956211920916))) (node (node (lf 13356032135) (lf 12416622761) (lf 1925347) (lf 1112479277443743758)) (node (lf 7895918115861830975622) (lf 15302492360) (lf 70926621024313) (lf 666609716033650700)) (node (lf 88521357582479) (lf 14295916691) (lf 3162395) (lf 7305649321597894688782)) (node (lf 128655344124066) (lf 53332689952801) (lf 7084360458003596869660) (lf 90170691190816))) (node (node (lf 13691486349) (lf 16845873339) (lf 16040714415) (lf 98416223453204)) (node (lf 981871590655615122) (lf 1908937) (lf 139105067180253) (lf 8560009903114404757516)) (node (lf 1008911880453079192) (lf 122609976533143) (lf 3227975) (lf 990869989521752078)) (node (lf 131403519221927) (lf 15638241507) (lf 1135006070465789996) (lf 8560289137286418513952))) (node (node (lf 5436088333) (lf 68723839311925) (lf 2056437) (lf 12013928496)) (node (lf 33537319477269) (lf 5436448781) (lf 70927023726687) (lf 990868890010124300)) (node (lf 1026919682362613922) (lf 16846119067) (lf 3277149) (lf 693635711844433940)) (node (lf 483379) (lf 9076870068535266394310) (lf 9150593972437638709312) (lf 999895880608383024)))) (node (node (node (node (lf 2483200005) (lf 15972810832) (lf 2483200005) (lf 2483200005)) (lf 1515687) (lf 16712016041) (lf 135799081926668)) (node (lf 954862087250813074) (lf 70922862567473) (lf 16443547861) (lf 6051171644292049518604)) (node (lf 121506572181645) (lf 16040714439) (lf 3383707) (lf 693632413309550606)) (node (lf 11879653541) (lf 123710025162911) (lf 3539315) (lf 8560009910810986151962))) (node (node (lf 13423018118) (lf 12953526425) (lf 13429788191944845590572) (lf 1112492471583473678)) (node (lf 10805780629) (lf 98531217821735768226848834) (lf 1121531563521933496) (lf 6493947545257412608012)) (node (lf 122608365609119) (lf 51132995624981) (lf 3293467) (lf 792711605111881742)) (node (lf 59927477755949) (lf 123710025212065) (lf 7084387479601361141788) (lf 8781496943784004911136))) (node (node (lf 81605370723245044522893318) (lf 16845856923) (lf 17248936169) (lf 16577151002)) (node (lf 1286173) (lf 876623) (lf 141304224653501) (lf 7305703363693911605260)) (node (lf 1351843) (lf 1108007568553853078) (lf 3195211) (lf 120955809267726)) (node (lf 11745419407) (lf 15906709733) (lf 1135012667535654956) (lf 9445804910420125663264))) (node (node (lf 1812111379) (lf 139100906021045) (lf 2023651) (lf 655411)) (node (lf 51129237020685) (lf 1810637) (lf 9445881518900173848766) (lf 122055186694156)) (node (lf 11745435815) (lf 105181121531399715726917660) (lf 3318163) (lf 720657309608706068)) (node (lf 1466531) (lf 1908841) (lf 9298276029010826690656) (lf 129754184122416))))) (node (node (node (node (node (lf 548869) (lf 13288210502) (lf 548869) (lf 548869)) (lf 103916265447573) (lf 57731139051561) (lf 1112467182681440268)) (node (lf 14161240211) (lf 1135012671898730652) (lf 1859795) (lf 127555362160720)) (node (lf 103914654638235) (lf 15906480269) (lf 70927023808609) (lf 8707854071681992327180)) (node (lf 15503581351) (lf 9298167940976811344028) (lf 3195245) (lf 8117414150532183326740))) (node (node (node (lf 1171591) (lf 122060555403356) (lf 1171591) (lf 1171591)) (lf 1564839) (lf 16040960235) (lf 1062947927746248716)) (node (lf 10268893319) (lf 141300197728417) (lf 974951) (lf 8559928838321111941132)) (node (lf 52229017165851) (lf 1071978770998018190) (lf 3293453) (lf 6493974567954688507918)) (node (lf 15637815465) (lf 9371954918371161129118) (lf 3416479) (lf 8117414153830718210074))) (node (node (lf 122891) (lf 1531963) (lf 1135037413930598604) (lf 990890333842407438)) (node (lf 85232590957989897477251082) (lf 1035941177416278150) (lf 2072701) (lf 8117261023746805940236)) (node (lf 8191210140077751713934) (lf 16443482325) (lf 3408183) (lf 8117414147233648443406)) (node (lf 59927477723149) (lf 140752589668512) (lf 9150611973642008690728) (lf 1071944679627030560))) (node (node (lf 2214715405) (lf 68723839311931) (lf 140753462198504) (lf 1112516662047604768)) (node (lf 15944730714125) (lf 1925325) (lf 9445872513900345131228) (lf 8560136003903971360780)) (node (lf 88253503491431971867082756) (lf 14967087323) (lf 3211601) (lf 140747018862606)) (node (lf 8781505959783715618958) (lf 15906676901) (lf 1144052852273938476) (lf 999889283538616356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1062958370958999622) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9002857885867424759972) (lf 13282196222757367775272) (lf 1112477078286237708)) (node (lf 83418980840616371656237074) (lf 12953575599) (lf 8121131109) (lf 16577708126)) (node (lf 121508719730843) (lf 7449747535) (lf 17249050873) (lf 5903624714399380570126)) (node (lf 57727649128485) (lf 1826911) (lf 3342701) (lf 999880487445594132))) (node (node (lf 10134610055) (lf 2023575) (lf 16040943843) (lf 693632411363393550)) (node (lf 10671546503) (lf 581699) (lf 2023655) (lf 5903624713299868942348)) (node (lf 88521357615247) (lf 5839167571) (lf 3195157) (lf 8560009904213916385294)) (node (lf 15704899746) (lf 70925010329693) (lf 810733698323677212) (lf 999883785980477466))) (node (node (lf 1278093) (lf 105016045559963) (lf 13503516619794991923246) (lf 1153019920428040206)) (node (lf 120409073885339) (lf 57729796874311) (lf 68726792364093) (lf 6936696424625011425292)) (node (lf 123708011454617) (lf 1098999269653364884) (lf 3547567) (lf 8191246159524894654478)) (node (lf 11879702671) (lf 1053968771944571042) (lf 864790088797028396) (lf 129753110380576))) (node (node (lf 5436088335) (lf 68723570860077) (lf 140753327947952) (lf 98418102501424)) (node (lf 51129237069837) (lf 128657491869900) (lf 9335178535360133824700) (lf 8560181039900245147660)) (node (lf 125906229469349) (lf 16846151899) (lf 3342673) (lf 9445777878926756741134)) (node (lf 11879702697) (lf 131407277777095) (lf 9298023803242437673012) (lf 891809488611885104)))) (node (node (node (node (lf 10872832134) (lf 14898937936) (lf 10872832134) (lf 10872832134)) (lf 93696104730989123072213014) (lf 16712016101) (lf 846775145632071692)) (node (lf 117110136316053) (lf 12819226783) (lf 16980549861) (lf 17181892736)) (node (lf 103914654638221) (lf 7449862223) (lf 3195139) (lf 81373390077966)) (node (lf 11879653543) (lf 105785658228184424664121374) (lf 3285391) (lf 130851816718356))) (node (node (lf 13490266247) (lf 12416622745) (lf 2056427) (lf 806241099852414990)) (node (lf 1253401) (lf 15302557896) (lf 13872528070710259515448) (lf 81373255860236)) (node (lf 122606352326807) (lf 14430134419) (lf 3195163) (lf 738668409583337486)) (node (lf 33538393350181) (lf 70925010329633) (lf 8264952078723155656732) (lf 8781388857392947822624))) (node (node (lf 13691486349) (lf 138001394393243) (lf 9372022478413690945710) (lf 990890334245060628)) (node (lf 981886983952629915) (lf 647245) (lf 139105067049149) (lf 8781370831999322030092)) (node (lf 1008911880453062808) (lf 1108007568553951430) (lf 3293511) (lf 999877188910710798)) (node (lf 105015240155279) (lf 15906676963) (lf 864793387331960876) (lf 8781650066171335786528))) (node (node (lf 5436219405) (lf 68723839311917) (lf 2007267) (lf 11812134960)) (node (lf 33537319477261) (lf 7315628109) (lf 140203773386943) (lf 1044912086343876620)) (node (lf 125356406513826) (lf 9224371956933029675162) (lf 3162463) (lf 84672327663636)) (node (lf 417811) (lf 9076870068535266394278) (lf 9298167925027583557696) (lf 120958090969136)))) (node (node (node (node (lf 1105927) (lf 17180917840) (lf 1105927) (lf 1105927)) (lf 1515671) (lf 15638012073) (lf 12013633548)) (node (lf 954862087519248530) (lf 106115691421873) (lf 16443547829) (lf 6493893502061884063756)) (node (lf 121508719730837) (lf 13893165199) (lf 3178765) (lf 84671925010446)) (node (lf 128104984289445) (lf 123710025097375) (lf 3252619) (lf 8781370839695903424538))) (node (node (lf 13423149190) (lf 12416524441) (lf 13429720636300764741676) (lf 98415820800014)) (node (lf 12416393365) (lf 98531217785703672605851654) (lf 1153058410315186360) (lf 6936669403027247153164)) (node (lf 87421577519247) (lf 64327672045589) (lf 3195173) (lf 96766553096206)) (node (lf 59926672416781) (lf 141302345490593) (lf 9298023790048298139676) (lf 108862389141536))) (node (node (lf 95668115988614) (lf 9224227824150620029082) (lf 16040927409) (lf 806241101060374560)) (node (lf 18143888236565) (lf 876635) (lf 141304224522429) (lf 96766418878476)) (node (lf 1368227) (lf 1794139) (lf 3244363) (lf 122055320911886)) (node (lf 16040452263) (lf 16443580645) (lf 1144019866924613676) (lf 96768029491236))) (node (node (lf 10134659219) (lf 139100906021021) (lf 2023635) (lf 1466448)) (node (lf 51131384569877) (lf 1941709) (lf 9408965512754617893054) (lf 127552744914956)) (node (lf 11342766215) (lf 105181121517887267174711324) (lf 3211625) (lf 8560009907512451268628)) (node (lf 1466515) (lf 57731273498697) (lf 9372063005305799114848) (lf 130853695766576))))) (node (node (node (node (node (lf 155655) (lf 990900775847329862) (lf 155655) (lf 155655)) (lf 101716973625493) (lf 66527500509225) (lf 806225706555179020)) (node (lf 7748434236364146507923) (lf 1135012671898681500) (lf 1859763) (lf 129754385449040)) (node (lf 121506840682651) (lf 1695823) (lf 70927023808577) (lf 8560289126291302236172)) (node (lf 15503515783) (lf 9298167940976811278492) (lf 3244397) (lf 891794095449096212))) (node (node (node (lf 1237127) (lf 140752253354076) (lf 1237127) (lf 1237127)) (lf 1564823) (lf 15906726115) (lf 1071955127001006092)) (node (lf 14429659287) (lf 106115288670369) (lf 974935) (lf 8707502790911056789516)) (node (lf 52228882915343) (lf 6510223437) (lf 3326221) (lf 6936696425724523053070)) (node (lf 15637881001) (lf 9371954918370892693662) (lf 1134992876326060043) (lf 891797393983979546))) (node (node (lf 221195) (lf 67624059232283) (lf 1957999) (lf 1112516660839645198)) (node (lf 85232590957988797898440714) (lf 1035945575462789254) (lf 70926889492573) (lf 8559982881516640485388)) (node (lf 88521357631641) (lf 14832803989) (lf 3522871) (lf 8560136005003482988558)) (node (lf 1433647) (lf 15504023779) (lf 9150620980841263448104) (lf 120957017227296))) (node (node (lf 3288457229) (lf 33539064504365) (lf 130857723297968) (lf 846775147242684452)) (node (lf 33537051025429) (lf 1794255) (lf 9445872513900345131196) (lf 891789697402585100)) (node (lf 88255274378863047984037892) (lf 14832853203) (lf 3244369) (lf 8560280120191559106574)) (node (lf 1450033) (lf 16443547813) (lf 8486511175887282241582) (lf 1071946878650286116)))) (node (node (node (node (lf 1204359) (lf 1071965570347958342) (lf 1204359) (lf 1204359)) (lf 9002857885867424759956) (lf 128108608659657) (lf 806234502648332300)) (node (lf 83418980840616371454885892) (lf 12819325103) (lf 16712114405) (lf 16577790056)) (node (lf 88521223348365) (lf 5436465167) (lf 17249050849) (lf 6051198666989325418510)) (node (lf 57728185999397) (lf 69825498701911) (lf 3162479) (lf 1044916484390387732))) (node (node (lf 13355835527) (lf 9076653869361316282518) (lf 16846282987) (lf 806232303759261710)) (node (lf 14429708439) (lf 15369674953) (lf 2023639) (lf 6936642381429482881036)) (node (lf 105014166282395) (lf 14430150867) (lf 3227925) (lf 8781370833098833657870)) (node (lf 15704998062) (lf 53332690051105) (lf 837755296490553372) (lf 1044919782925271066))) (node (node (lf 13691486349) (lf 138001528627387) (lf 17114718439) (lf 806229005626982420)) (node (lf 102815008776339) (lf 1646791) (lf 141304224768237) (lf 7305631306099873546252)) (node (lf 864779649745649816) (lf 52232641372183) (lf 3162439) (lf 8560181040999756775438)) (node (lf 16040468655) (lf 1876069) (lf 900818886352863276) (lf 130852622024736))) (node (node (lf 5436219407) (lf 68723570860061) (lf 111830139851395718072385586) (lf 135801497845808)) (node (lf 51131384569883) (lf 6241787981) (lf 9445872510601273245884) (lf 8781541968785162420236)) (node (lf 98967322140834) (lf 14967070875) (lf 3178845) (lf 6936669407425293664276)) (node (lf 12953460911) (lf 131407143526599) (lf 8486511179185817124916) (lf 108863462883376)))) (node (node (node (node (lf 1409392645) (lf 15570108496) (lf 1409392645) (lf 1409392645)) (lf 1515699) (lf 15638241481) (lf 891811141905858572)) (node (lf 810733705035423890) (lf 17114325151) (lf 16980549845) (lf 5460875833932270125068)) (node (lf 121506840682637) (lf 7449731087) (lf 3318163) (lf 8559955861018387841038)) (node (lf 15637749927) (lf 123710025195679) (lf 3309935) (lf 7305631313796454940698))) (node (node (lf 13490266265) (lf 16711622837) (lf 1941613) (lf 1112485874513608718)) (node (lf 10268893333) (lf 15302557900) (lf 1153058410315284712) (lf 8117234002149041668108)) (node (lf 105014166282383) (lf 981902380739747986) (lf 3244315) (lf 90169483231246)) (node (lf 26941055082509) (lf 70925010313297) (lf 8486313007608072929308) (lf 96767761055776))) (node (node (lf 1171471) (lf 12819325083) (lf 16040960233) (lf 1071955127537877012)) (node (lf 981886983818403986) (lf 876621) (lf 141304224719037) (lf 738667310071709708)) (node (lf 1335331) (lf 1108007568553951382) (lf 3342663) (lf 1044913185855504398)) (node (lf 131404458762415) (lf 130307497681061) (lf 1135009369000722476) (lf 8781695102167609573408))) (node (node (lf 5436219425) (lf 68723570810925) (lf 2007251) (lf 135802974240838)) (node (lf 51129505521677) (lf 6241755149) (lf 9445881521099734106302) (lf 1062926485121794060)) (node (lf 125356406538405) (lf 1810525) (lf 3211615) (lf 8117261028144852451348)) (node (lf 1482931) (lf 9076843046387410583718) (lf 9371954901322555981888) (lf 122057602613296)))) (node (node (node (node (lf 4764852231) (lf 1062970465587003472) (lf 4764852231) (lf 4764852231)) (lf 2023609) (lf 7449976939) (lf 16577036300)) (node (lf 954862087519273109) (lf 106115691323553) (lf 16443416757) (lf 6936615359831718608908)) (node (lf 121508719730829) (lf 16040845519) (lf 3195149) (lf 8559982882616152113166)) (node (lf 12416524453) (lf 9371954918371161194702) (lf 3375481) (lf 6493992588950267789338))) (node (node (lf 109962438312070) (lf 16711622825) (lf 13429788191944845393964) (lf 135799216144398)) (node (lf 12416458905) (lf 98531217821735768159698950) (lf 17114833147) (lf 7305604284502109274124)) (node (lf 105014032031887) (lf 14832804051) (lf 3227941) (lf 8781442890692871716878)) (node (lf 33538124849165) (lf 141302345474209) (lf 8264952079822667284510) (lf 8781541979780278698016))) (node (node (lf 113260302033030) (lf 1548349) (lf 17248936113) (lf 98417028759584)) (node (lf 18143888236557) (lf 99740291233317385855844362) (lf 139104664527069) (lf 7305757406889440149516)) (node (lf 1859747) (lf 6376104027) (lf 3260747) (lf 127552879132686)) (node (lf 12819226767) (lf 15638241445) (lf 1035951066443415596) (lf 7305757420083579682852))) (node (node (lf 10403094675) (lf 864795044787683484) (lf 2023603) (lf 974928)) (node (lf 51131384569869) (lf 1679501) (lf 2105473) (lf 129751768203276)) (node (lf 15503532199) (lf 139103053717661) (lf 3228009) (lf 8781370836397368541204)) (node (lf 31339638464533) (lf 66527500755017) (lf 9372081019704308629600) (lf 12617121852))))))
set_option maxRecDepth 524288 in
private def p13972 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10a618983eb0575109e2148427091523ee04b8099093e083247cc2fd07ca066c15b817702e2127c0088039017602fc10748f783c606ca47ac2fd05d923ce1b9825b01ad23a617e88e891e3020419b48ef802605c2476c42b0359231e09688c691ab039446a487d863a0182191c32310f9051e0128147026e04cc475c59b007123a61f282b291cf0a640a944c387ca0ada149c293098613f21fac3c707e90b7e29c82de91cb0d840634839817e20e2471c2fd07ca238616782b291bf0a3c44e40cd819a0dc41b981b102be122a46ec2fd07c2111424b82b682c710340b1840889d3111424b84e886ff11141bf82b691b70b3c015803a90ff0c8c43f48d980f603a406148d7845e02a4056801491ab01ec06148d3913a1622468c2b30562233e24d83e882d7006c0b5808f079e0ce415b48cd90ae0b0a465c157048a06c2464c8a9007114c6298858c918f040442848c586c20312461c3430915230607d80170095168608085a087b30f641f3848a917f02e42cd48bd8af6113245dc02b059e00f245cc36100f6031a15ec3eb057922d615e844d115715ec2aa4873833600e2431c29f1155213617d8347056d20461b184f48f0b072411745a586360b0a2d1c2e90359168603f80988b3b10c40d743ed87da0b122cdc195034608ba2c7c31d005e017a2c5c2fb056515fe01588b48aeb0094426454d8086162a27ac0170f0912d618f84f48943128425a42bf855a0afa063c047018d031602380c485770ab415d42bd855a0af2061c0470185016e022805a8097010c025454b8a9a0c2440845198a961462298c54b0a6114ae2a5852a8ab3168c2ac400d8b46003229ec5a30a7915262d285488ac316742bf45538b3a154a28ac5a10a29157e2d0858e8abb16842ba446f8b3611ba16fc55f05bd156e2ae82de8ab3156c16f45458ac20b7a28ac55905bd08562a28214801b145400645198a320032416c33510c512fe25584be891f12a42474185895a06120bfc4ad02fd13f625584fc896f12a425b44fb895613ea043c1fd010d083e0fb820e87ef12b41fb43f3895a0fca415c4ad10590fd625683f487f312b41fc4595895e20aa1aac4af06a90d5e257835686b712bc1ad447f88fe21ca031c1cd025a018c17484ee8b2700bc18e88448af30e542c985950af11e1602180e500f61e14025423182de1274118419d833a05c245bc2fb068a0f9c15b480986d2202245ac15b002922ce0d18195025e04ac11748b1817e068c01c41eb81760b640d1819510ce07ac0a748af85c20b9c1c1459783a208ba2bdc57b0b2d22b61e983dd091509760e6815b035613bc174843504ba018a0ecc32303b107ae433829f03d608bc016805c914b02ec45248ab854e22a60138029045d22964528098914f0fac20448a5801e00e2451c1a50081139e24a84e6914310c40e781ac913f13341bd4889827a08ba404c3670915153640483110626208a0d3c1a7045d151e10a854d0a8d14d62d185348b1310cc444451f8b46147a16dc4cd087d0b66012803884bb07e4148825c85ab0b6c16c82d5099a162244ec1f904b9226e21a848a9133056c0d84359895e0d62045c0b5011516262c4843e912f0b4c4344895814608f2449c3790ae315c42b245858b0a168c2b2452d8b4614b2216c345067e10b2297c59d0a5d2246219848a911f0c0c028485f86ca217a362c025007910be25786c4885b10bc216848a90132044407831510112046186830b10212236373874980ce1d22445c36f01a922260af81b289eb13d41d2485385f6214a441c1031106013a443c02500c122161d6837a91070b8c0694881817600ea1bec33906f9149e2a5852690ff009443ec1e300c115c62d185708b1316242b9837a90f710c4277487980fe13aa43bc431036521d6012805e8b030c0c2c0439f895e12ac1cf48738446121c1fa41d983b2018229cc5950a71135e0ad81b289a3134426b848a90e300ac16782c490df056c0b8486d83fa07ec00a486b906e10fa434c2fb068e0ac211ec03d007608f40604867826604dc117458b85f2005c025883708790e9e2bd858a80ab0bfc02a43a3874e0b9c1d14865902a1d7403486fa90c702ac1ab44f989560a4c27c4861843a08640a2485f87760e1a42ec5a30b09216e2a785828f0b030c3b7c5330a391b1619783588b3315d42d08562897303f4362421383ee084a118c1f70462083a249c76f01da1e1211bc4a9092608dc25c451b8a36166423744f9898613e227bc49d042108360fb820c842307dc108424983e6092225fc4bf09ed216621584ef82b606b2275c36b01a5082e0fb820a88e713bc23984ea90af12bc053832f06ad0906254824090ab12b40c183cb07e9214e08983470705214603f80d28b03045c02745178a2e1602182c30500a1046e181811b009d12f625484bc909f0bfc02844bd847e12f225dc239047a054a0bfc17f07f1090612084ba830b06141e383f4891f123c25b484d80be018401e803b015e0a5411e88309097148c2b9c5950ae5212605d80968a8315ec2a04847849a04bc0684845839a0182421c0111083069401e483f807a00ec41ec23d0351153e2d0854e9077066c01e45298b4214a241cc0b9045d14ce2d08532906f162c2bd8524906b148429fc59d0a7d20ce1e8843c906312b40bf822e905f0bfc159482d82fe0fd2415c0a706ad) (ReplayFast.packedGroup 6 0x2a406742db86160ecc1954207833e081a017c31d005d06ee0dd82da923f009443648fd883e247a3d0c00b011d15263f387e50f421ec42a48780910f0e2c2b14549883e0b7a103c20702dd0b7e023836305be037210ac5490429212e023897e8287094414240cf8522033c0a140ad804a21d405688868b1f0dac47e41419096012a016c02d02810b261518286805f12b4257802f059107560ea813700b90b66154880283a302ec16c40bd925e12640ea81d10b1e0c74012897305b221b405e8905015e260e25682c8925f068c0d2849903aa07442c7831d03b2009443680af059212b442a892e93030c34195497f86c614523d6c36106be1eb22cbc321004a165a4bec1fd03f2035a4bdc19f007125e6012888091bf06c446f81ac851f05d4147844486b308241ac497785c60bac222449d893a0832057c4af015e08ba4bac30109c6046442f492f804a24bc2cd4973816e0b623cac0a3018111ee0e28794879311ec1e440cd85d60332093c363024d09ce072827287170bc41c54971861a248249dc3bf12750a3e13d828e91830bdc46048b981d222e2416c42b11310f3617f82b6846b10cc1e64095846a02522ccc4af105915761b58107070d0606271810c825715741ca41098b320e52068c07f108e0a8c080810904a20bac06881b104fe06bc0958011040a06024a1c8810176040445f8863128525be0e7877e83eb02ec2d041f383ea07cc472496d825e0a7c0a84411878e1044415496b86ca25a61dd838290f3042c43c496786d2243a086c36b021a0e22423c105108d22fe4b3803b117e00f24b3c029004e20e42cd804081a704c41b7810501a52596215824b035d2106169884092c7062c0b3491185ce017a25bc3010705037606e89108923124425b485186de2142261c2fd0985258616782b092bf0b3415e45d587560e2c2b785d481a301fc068487b839e21ea20dc41b0979257608c895a9257066c0b84835925600e20b4c83502d1256e26e838692b308cc24e816d0421255e1db870292ab0be402548958ea2019c3f8488381d21b0a027c12d0206220c027800f05c2017a056c295007600f40568895017a05ec1174953892209024a8c203033e05ba20ec03b083a00e21f6c4e10915042608483ec8a2314440aa420b846a082a4a7c25703550e161778384929b007c15e457185ca06c21bdc57106f5252e0df804a9293004442a82c4928f0f1c1f949458026035a433c02503460654433805c928704bc0a74941810604ac069493f8466082a49ec115009924c6104816e922f0444152828682b3064c0ac816e87c701f405b809a87af0f8c1eb848a92270a94151846a8f2b133420f886a8eff09440d745d780a20b8448945d586be0bd444f45d385a60aca2e6c15b04a206c22e5c15b0355125e24b834c8b5f01cc3bf44df8f120c343ca40318062137a27dc2ff05611106009809a86b3056c0ba430385f60ada14bc29709f5014e181805284f30d6448b83568127024c00a427380f6005c063876f009509be0fb827304f2174c13785ac84f309cc13582690b6109ce0fc81f70bae172c13c85ae84cb0464142426184ca176c2e982610bad099613285d504d61732132c26504e6172a052c0a30289025604a8930814302940508014887710ec16b84408c0b24f4302806f0c3524f603380750c7d07860898347013907760ee81e1045d24ee08c84dd023d184649c86108cdb14e42b446118cda18d40348610927324e403380750c7924e630c806f0c0524de29f8536926b02ac00a4933895a12ac22a4931893e0842497c0a9002924b614a829110ed0e2e20f830d0a290e161af830b0ab1047e1c282e3071502b605680a30075014e08f805290d70be4435804a925704ec09a859a89d7041c2754575859e15d246cc36111b124a621581b0924f147402548eb839a0172153c0bb053e0a8c15388fb115201f4475489d817a081404b487d84a2035c00981b0898300ec01e80a30b350fb603f825101ad076601281d8830300544368181045d0b46168802b07d90a2e145889c893300bc43e428f8932130444e8219051e2164106439386160cac2cc8392910b0d7c442492586ca0c7c176419d82b60f7c0ce455b855a156a12ec3ab0655018e031825c924713040d844fd852e13f2490c3b70655247e28a8583087d2476083836b0705230e1a588c2923713141c34851820204c4428455b857a107c2ad4567866e243a2a9c32b0aa6159a48cc3610ab10f261e483c7002a0b1c16283191059245e18c82c491ef10c447b48bd917a151248ac4c11139165e2cb81418282017a489c1cd00a20184172801103590db61b6843505d9156e2a9855a87b70b4c1ed4575863a00ac2ba491180f604921b9c37306e2243e1ea83e10915225644a803a921b02f404c4905804a165c2cd890492170d1c4268099013a127405e820c9213149c025490780ba04f409f859b045e241605e82d8920702bc1ad4901883e10f2422c0251089069e0cb81a6892b12541f44575858615d4162459780be018414a859691ff0cd41ac48fd821601fc06b4125824a0d8c06142bd86260af2444c13f1111137e019822e86930c0426f834907110f360af83cc91e323c424544f5835a06c40bd828f03c90fb618d83ec824f049c27a43db85fa0f6c1594239847206a20e4c1c9035904e609c832110e9)) (q (ReplayFast.packedGroup 6 0x210437e402d864200b42cb82191209001e0c4802510820c4c05181d9071a21140e680a900ba004c42a812301e21f2c1f587c105e60b343d9879906c6001c1e187c70756097409f85e70ac611240954007832a242c3dc80db060e1474299854f000e030a078c38d004a073402e884103b202a442a8013108a0b6c1f580f1078601cc3f1881304360ebc23085df03862062078c0251082076443481950596242c06d80730ffe0b7c28e87e3037e0c1c17c80f0860f00644a542df824a1ea216dc073102d06561a388ae83130094051807f002a00940e6815d120d04fe156813f13010496299854f000e049209fc84b0ac5028e0518779026715d401281d503b2073402e8867026604b401c883902ba00540c48087090a0fca051c5d70145030617882da814706543b881950182073405140dd876613cc2bc40a38da21bc437f802500ba048c030832106261ad437d83ed0766028c0ae81a311121b0c06e8363027d06560ca82df039a126414b42df8b2620120cac2df01821de418381cd004a018419082e900ba0fac15c81d900e606543e687c9035e118414987d1078a0ec427985f8860f0b7c06081cd004a0184190805d05721de40ec81950f8220541f5881908c2086a16fc7790efa205a09fc5350aee11841ca413d827e04f42cd80a2852f01cc3de4007800e0af210dc3c5103a0ed427982970bf106560bf83f90072086c3ca40f187d60c8440c874508c221541e2881d076a177a060c7790aea0304078819503b21b5c3f082f9038a0ab41898845039a1ffc17483210efe1522078c575004a070c0e080f107a21bc417881cd00c20174174832105be1bac35886cf0dbe1dfc0d786bf052203742608539059615a416d42df859a0fac36880a30316102c28b856b0f49028e01c80a303e103c620f86b90dea1bb4372830d05e20ab442281cd05d20c843bf82de818315d43bc802501821fa407881958db201cc3d940f1883e1b5c3d887810fc2010c17c801701e2012c2a685250a3a0f3c2bd854f083e0ab418983eb0a2a113422581c700c20b8419082b30fca0b2c26a40c1883e1de401283070316068c0ca892f0b2e0d041e8854505e210f42c185870b1a14cc2a7853f0ac2149c0e6805d111203043c786bf0dd61ac406e86ce8f1f0b344c840c18032012c0b380c10012257a2a2c34107a21de4183818b083e00940e686f100320be421e85870a7e059c0ab80a8868307643bc8307125e068c2cb854b032a107c012854505e20d0435c86ed055a0b7c44481ed00b90d0617881a30b2e065401281cd068201722a2c779060e068c2cb892f032a107c01286f510161e3c410801905f20ab418a87af111223aa183c41f004a00f416582cf0f2e0f440e68061060e0c843cd82f11202160c1d3854f0abe15ac2a286d10f4b0b6c37d4545808601cc3de82ad07d610a42a2844b07221f223cdc6f107a2107c00c82f9087a1634293804b0f8203c43c44797902e1bf43bec0730f9508c61e882308ef30094420416981f208040b4804a85bf1c1c36982df0d8d1dde19088448ee3164c3744745839a23b22bcc57908950e561ca84f30e051c26186830b0e111cae4ac82808ccb082c02040e18dc20384368466381ca1e922d1c2a9077e0552249c49301d603fc3bb44d5872210a21a0c07302461df43e9881106810fb642281cd0b450d06332866311121e6a118c1c3083e153206fc4d507d9030606080f101be1dc2060c79701ca1de2051c0a30476030207bc861029d03d607b872b01ea1d12117c341010202620c8c19111dd06660cd815b046221ca0c8c199032208ba3bdc1cb129d138603480650ef5035e1b5811904a2099406b84d509c2004c042889103611f0e03487c29193248c46f47c380ca1f0a269c06900ca1f021a4c30106920e2426988f0910b1d6c3a180ff0095132e1b2811312d103de07b80ff0e4d050607f81410995218e08882a302a9132e2658884854f02ec43182a6812f040404b427b84f602723c2c1cb12c902de46480b70f0926e62718301088926de03980690e4d26ce0e989b2915f047445749b583ee07ec0b7429d83960a740f849b383ae08ba4a2c2510efe06ac17589449363073c43b49af81fe03ac3d549ad81b621aa4d5c44708c926a615181f0934f0ec4195406380c60a8c0e681f09313262429249a580d21cda4d1c02b058d24ae1e7887382b624aa431c86310e5268620f843892df10c44b7473183860714398499f883e266a452c1131149267605d88a29337132407c886a9333132421d492781f2012a44dc1c703e1222e015883a8b1304c4082825111150e8617083a088f720e446443e381fe11ea18ec1b30b12226a106c31d06aa11dc197897f07c60444106431581ca0c5449348af85c20b9c19088af071213741e2411f8226047a425c3111095265e21a81ac862b0c544254995821e025a4c9c02500b90136087804c8b0b161419541a7834e20e4020499187d6102a12ec30b04b925ee05f897a82f705ec0d4498f8b0a10ea146c28d0555145620f83130a29156620f83130ab1262e023898a931b107c21f498b86c20e2a443c887065526261d3843a930f020c00a417383ee07ec0b94985843a06a24bfc0b700fa02620c9c19f032608ba498c15b126125ce2a782bc863b02dc03e80b2819f056c054c06105d20c8400a81b300ba) (q (ReplayFast.packedGroup 6 0x40e0f28655086e0bc4078848308f201d43038103022a193c2768651008e0d8426685ab11f9043e078810f03aa085c08880750c29085e07881d983ee07f442441d5809a03c2087c0f1021e07640ea410f81e2043c0ec80750c41076605d81d8821f079420f848308f210dc12f84ed05e213340dd858300ea09bc0f280f1021e040430485ab1315075603a8626831316040268188832b11e42448581069904ae0ca812a8343247c49c4195834211640ca41a1860a04aa09fc0f1090a01ac48f863c825704fc095418988f212240ea412b831204ac236418988be05ce48f81888257117409581a102e6105c0d086c5031104ae22d845708ba156c48f867302561a2c037864c825711d42418479051a18c431e80f10b02139432284c7127a088410b81f903ee0aac31c829b0bda17c41008269025618a2146c475090611e4037806b0cd212142c084e50d06131c10b81fb03f207dc43b893d051a1ffc14d85ed0be2080413486530257043c095455b88ba06560ca86108a9301b434e44e18a921ab4270870c8a93152434b806d0d65152627080730e2511f623e834c8a8b1514330807100e619ba2a2c60d0c2601dc30d453980ea1ad2293c07505b5145635a88830df112e6039807500d21c92249c2fd056d033e17080ce880f1fac07f80ef0d750e9617082e3074909ae401880107621ffa111c26b044505f61ff87c302f90ffe39687c30da503a61ff80e9092603ec33140e987fe03a2202c9b70a29100e4d182c306362152200c6f700da1a9a1ffc3ff08021aac07786b68803039c25c43ff81f2124a1fec3ff07fa101420185c687ff101c1ff84010b89101e2e184070c0105f603686f482f305f40bc44eb85e2221a1d6c3ad09d51456366806d0d3d14160e7859c82f305e400a41af885606ba1cdc39b1205104e17e896084ef06cc00980d882ff104c0bf426d84ee09b42f4426384c609d413885ea89d700ac16788db007a215c20889a289ab1fac0038742870b0bec1c244cb859e00ac01f43b38a0e0eca085c2fb02151306178890089330bc44c6425d85de097224ac91f0ae902ae05588fe890b03c432f447583ca1a1a224c2ef0ba910f6189855a886700940968911118d052e1b5834710f2214c0a585a0885b0ab428a442791c20ad417088cc87ef02041ec43ed890a0fa21efc48508ea0d321e6c44309290f2e05d8111029d0f1607f83068787253445583b587d6107c189844c814b0a5405243b38a0214142fa417b83da05ea08ec8e1059e00ac1e48310821b20241a4410b80fe042c1a3890b023a04321d7c1c501f215321a0c2b30562126c1a043ad86320e5601582c5082200f21c2c34709950d0621983e8866b04c42754321885a0182188c8e1119e258213dc18307960fda08ec11d00fe09ec2c742df868e2292074c6e30d5e03a435e426b84d6209c1d5881c85b71fc436e829780d21cf2135c3ad0762204a111c829102a0edc412406185f6249202fc061052a017a0b8c3e502e1086e0b88233032622a44c34219866a02ac043420d859e222a0f5c0690c81079648f813d0c9201a44278624812f07dc0fe80bb012d07660fb81fd13290426083810883ab0d341e6419583f607e447b412b83f207dc09585b28313088c11081fb03f206ac0d8843103c903c6078807710da03c4012806f0c5d03c6078818900d201b4427860a81e3001c078418983f607e431780730c06051e2b88050827f07ec0fc89b0827b07ec0fc89288267066c4da412b8b7a09ac2dd40f1923e03c2092c02b10d904261b5897c81e318d4036865c81c70bd42c1856f087a0de41e78339056903861ef858a81bb25cc2c140cd87c2033412d8566819f0b9c1c440bd85de0e142b2825c81530bbc4b840a386ce259a031c2f7103d017621588f4805b24242c64007800e066c031802c805f109c4dc402d800e00940e680ce800f07640038693000e175c30f8007005e19e400380a302721a34003802f004a028c09c868105e607642a580a9059a19ac0e6805d024604b432d8363005a1a4423086950762269c27981088153001c01288410d1d028e2eb80070c3e028c00380730cc1028e3408006805b0bcc02182ad03860f4428a85831201001e012886d000e0764051802d0aea175c377402d804a02a401680dc815302a4051800703b215d403987be8153028c00381d90aea203a051c007017a028c05481d9005a001c03987ce8147001c05140dd908204ca054c0a9000e02f60ec85d70e0102a601288410266001c0ec80a90fce01cc3da40a9800e02a40ec80bd0eee1f5205ec07303b21ddc41140a9800e076405485af0f2102a618880251082001c0ec80a90f8a1f5c17982cd017a070c0df87d9039a1eec215805d0efe1184091879d0fb60d8c46a866d134d02f60ec800701521f14179800703b200940e6805d0246204409e879c815301cc051c1d91035001e48f85d7014600b400380bd0dd2028c0168007017a0a5c05440c181d60c1a054c0a3005a001c05e8804805b00b405e802503aa07440f5859b0346051c1064007814600b400386fb014600b400387c900e6028c0168815000f001c36880a30312001c05486f1059a009442281cd00ba048c36180c10df20bbc071825d024a158a060c36307660b341f58313032a038409285631302030416b86ff01ba118438140a9804a) (ReplayFast.packedGroup 6 0xa641318260806302bc01885a486b301cc1e4435780ee01cc36d42c585a20b1207ac0f5060e1c9a1aac06d0791081610281a8835f071c12281ae866f1cdc0df81468017080407c800a861f215c185c357130a132a16fc8a9066d0b1616788db117600cc41e406f80de22343f6406f858a1a8403786da858b01d4162428386160c3c3a641ad835a11641aa409f817621341a3811305be05b404f421385fa084c24f83e1056d02461008283021202442904355860a08d213ac3550d4508d611a85270d4609d411a435580de1b72191c0670ea104361c2810c846b08d43a8400b8016023a13ac06f05b509a603382da846b1fc403386f0845f20e445142098032005c3c041dd81de1b020d6c425064600440d640eb81ca03ac3b9410d8176044c1178347109a0d54086418180fe040447d4175827612d20b8c10504e9056611a88c309250206040807f06e904ae1f2813d02b620b412b81748163066c4d4403591d2056c09e8171006a0cda050c301030101f6104815b0862226413484ef02b2092c0ee812b115201f405080b1016504fe0ad813f06b20fdc00a41f78946129c1c9417583ee05d2242c2cd0df9120e082825501a911fe00386a881a3190c38a80d10e3911e6003875a88eb001c3b1410d87c20f5408640d9825e03621c4c0a30711116e4ab86f888af0bc4177870488932274454431d834a0b4c14e88be84b30dac0dd41df84b20c7202fc02500be009a09bc1df026e264a1cfc18d08910c861cf83208893006c07e81b50402002c0b5c1b5040205aa221c0070e1d10d649b816483e707cc316441787561d72207c4310b99100e21589b887ff001c39b41038382040a15dc4a5094e0aea0f1c3db0df906b60f181ac808f011c48c43fd93120c1a1f4c1c3073506660cc81f087930fa41e48069000e1ca21f8c93f0cc90fa642786d08793213c36880750f6d0ee625c86cb00de1a621cdc2f110650e2e46588b8870f0d7c09940e38596038a1c1c52d0a7a05aa045c08b00710d7607f889e86831334178843f05aa161219bc07f0029024629787a0811b01bc35140038122000c046431586d612da0c3c44308cd05b6119816d0939060e0c1818700290c4e00b80e500950bae218806085cb0be448042c580d21ce2160c6050c6e184c034866e82fb05f41ff875700e61a92153c6d1053701b43514109803604220ecc1d9054d09d6215887c837704640dd418987720622136c02b0805086e13a826c83f3005c14d4033863600ca066c1f9019907de0fb821a8557005c18a416986be1122084c1bf02d1035e08480d6853707144cf4295855a156204bc0971285002e005816485231fa40e181c10dc90a3e199834c851b0b941a0428381f20c1a13ec30b134d09be18988b484d3056c4a8424f85f60cfc1c1833712c20e6a120c7f90443001c3af42178ff6001c3b041fd881e251a087c30d09d503260648291021d00ee012803a834f145407281a683430bf415841978342065a0fdc4db0412245a052c0a502a106ee1df895a81cb06ec07287a883df093c14141bb81ca06ec03480070e3907ae120851283670bec4b0833f068a238401582cf05ce0da40d981250792122a0f0c44f0a25075624784910605073617d82d30ba60ac41e983dd067e202406f83868377039403a87a2836712bc25682c08147028c4bb41ab8bfa17fc28585f6834f1e4c0768774834306842ed85010bb1068628385030bc1065e2f285dd0a16178a0cac4190079064e0ae81db11d9064621585cd027906261b2895c82e70bfc08e4147828e213c37041478ffe01a403a84d481b3095c0e581b305d6036203ec93100fa064a09fc43504a6226209ec42b05fa20b40ad83e5051d00ce01983f1058904ce17788930655038616980e08107020c0c8412b852a235a058c0b11269045e1978278821f09f448a4103899a1262013c1030052009c0d34103807600f40cb8838809f05cc09e8117026611d402781fb03f204fc081860f035607340f54103809e04cc23a810f027e03c40fc81f70546040c140850d0256117c23f8479090e0fa40fd81c30c46189c0d581c703da07341fe86030786049430b413f8cd2070c30c412b88ea04cc02781fb03f204ac33481c3028e1862095c46308ea04cc02780f10206213c087c10f03860714333410f8c1e070430a41038546043a027c04f000e040a087c48308f207e40fb828104fe046427241038206043c30c811783f607e40a3410f820618f4027810f026619a2087c10f009e04f423a841f03f607e40fb8019022e1ffc0d581ef050209fc26289ac822f0064087841f009e07dc0fe83e30d06019424281090cb2078407586530462266c34284630d15040e08181eb0c39040e02781330205045600f895e821f04ac344804f123e04cc0f586270207079421b80f1090e11e40c482ff009a0fa420b81950561013e0958673009e19f40f2843708ce03c404482d30342065427d404f8ce6013c329891f0c22013409f404f8ce604ac07881e5086e11a402781030226045c08a41038256079421b84690ce6013c10b80f100ea1604303404f821e195c26f8103009e045603a8606809f03c40fc81f7009e1944152827e809f079420f8655086e0bc4078848308f2097c26681bb09da160c08a80ef0c9e013c0378628822b07942d385a913160e2c327835d12f9)))) (q (q (ReplayFast.packedGroup 6 0x9cc2e082450e55013605d8111050a094c1ba80810662026201dc7f1006b00240ff8105054a0c8c23384db0285002e17d82588013086c012803505f6002416981950ba5002601a82fb043612540ff83bf009a091c23384d90aba017c00487eb0fde160436e81390fee04f41798783002e03e4012803b05961fe43fe86750ce21f743d181bf04020c1c005807b0a42062c297808a8013017c01a85810196017c01a81ff077e0bec123846709b2157410d813d0b02125414c81390b0201d437d8581077e013403a85390dfa1c0417d84d90aba039c02780750c3e1b6436181b5031a006c100807b06c60e0c2a185510136257c0918009086a030a02fc7f1006a07fc1df82fb048e119c26c855d027a1ffc01a81ff077e0bec123846709b2157410d8139009a084c01d88150b021bc41df82fb09b215740268495009e06e4075805f0f4e19dc40587e10f0e01ec1b1818d04020e0c2a1809b0246235429d80870a6d026e09b8993038e076c0f4883911cd021e2a0852f02d5017e02683bf05f613642ae80eb05961e240dc84950272152c40d867f102e19ec3d487e303de0fac03d820100160e0c16b85510afa1644226844b085210340e384f1071e12c44c98513029216d201dc025007600f40d0883f01720cfc043404d877e02ec0898263023d00d610d8025009e00d41698039843200f420c85d3056a0b84126805e806b086c09c8495048e119c2a580390fe200d402a82cb060a1fd43f587830fee03f4177825d00f2159419c851f09861b7418387dc806b1fd44bc82cb0866074402680bb027200d203cc3ab070d00d601a87f70856101c17787eb075609741af85650266147c29a8339092605b4220809b036201e412288e50d760c1c3cf4039848e119c182821b092a04e412384670a9600e406380550596032c03a87010df202bc03a86fb00ea03bc07e86b481df09742b5851706be0eac099833909260f3c0f186e90f1e063436c40c78072086c24a8139048e152c23380c7019701d437040c780ea1be42198075018e03bc36140c7886625e416580750272074405d86fb08560eac12e835f0aca04cc29a8339092605b404d844100f206c412288e50d85015617e8025007600f415982b111d220f41f0828f02f100e63ff80c700aa091c10d849508ce0bf416380af04261bc401c8121061e205c40d83eb076616da01cc24708ce031c0578039102502be261824d025500e617b87ff0372031c02a824708ce0bf410d81390426082402585250a421504297803910421e341cf87e4807306e417b80550412012c2918573025a264c0ed813708ce07fc09c8025092a013c1af8681107200e40bd8239043a12ec0a7835b0752143c1bc83390926032c05740c78ffe086c123843303ba1bc44098467085600d424a81d102fe04e42198979017607fc3d682f7032606a411c821f0466031c02784cf030e0562063c2fd088a02bc1578245013601e43d487e3018e1dbc183424790fe086a115c3ad08cd059617e88e107aa02ec26581650455086e4278234822f0b3c01588711346045c0c1418585a206120b2c319105621c208fc347023d015606d80550435024600b809080c70be40314129835a030618084d9077e013c4ba891303760994149836906ce25dc28984a907ad002e1b182ad0032030440882730556149428e85210252091c21085410a2e153c297816508520cb400542638a1e144210cc025017610720ffc46d035a11aa0b2c3eb081a102c21482bd091a0d3c004802308de05940ff8546827f10ac27a4125859e00ac0c2857f024a162418c8263058604fc10c4341890a1ba216ac2f106820b5416e837b0655093e18482cd049d07be3f1818d102d053608c82fb05620cfc2c583d3039a22b401380df029a07ba127c3d1098e263c12742678586252413343a1854a0ef41a6c131020a054219ac0bb11b502ae1b28131066a157405583a0868702ec1dc422b817608aa187c805002b0bf41ed82cf12c223841f0801506990b1e4a383f307be0ada13cc019036e012a115c2fd07b60b3c4b088e10996238c015834307aa20ac163827904560c3a1f3c51d12a90ee6088815486670b8417381ba865f067c470430b895a0b1a136c017124d0936238847c802b00ac199832f04da00520c1c2e112c1021e0438178825f0b3c015811d05c20b0c438859903060934197812f056909362ca830a825f11dc1f640d5825e093406a40ad8a8a02b2048c0f901210c8e43f832285d3019c3a94185859e00ac2bf81250b3216944d182c3095a0b8417482b305620f1c1f38411030a0fd4199848b0996135c115825b0176021a0a0c2f702810ece3f182010f110eb617e88e1033e104a1c9c3e509390d76034870085eb213c17a807300d2001c39742f58daa01b423f42a18f5a0d8c3d5429980ea1ba2141c0670ea9050600c81bf0281035608280d4849f0bbc490424385ea0d720bbc48f02ed08de1848282819b0bcc22b40cb81960332101c367049d067e15783ac81cf1b0c07386b482ef08dc25e8176807f0c6c0158263006620e401f40bf833e080c15080bf048500c6019803084cf086400a41ab83560ecc2fd85030be5098e257898284c30ee425c80770a9107760ee87fe8437086c37980fd0d65086e07f80f90f1507764d781dd0de502be0578261043617b413385f0815f) (ReplayFast.packedGroup 6 0x22e43b28423051209242598214817b0414128827e815f0f6c3af409d80de213c351406f8072001404980c1006201bc034884f07b6118404e870b068202a204ec069061a0bbc4ab806280df01a42b1854f022a213c0f1404386860f2c230804280cf05c41b983710139017623083c080870f041cb839d00b900e61e48073000a0f2403683050d45001600280af079200c423a802780d2213c3804005800a1d84034884f0dfd00164278067012602bc1e48031004e001401c86a30ebe1d0c16684cd07c6071400080dd093100e60ce82d3133a1a8c0a383e3003201ba002c6a10e82010c26683e3038a03fc0028017093205a438885830e9a21444c58718804f019c20f830d012602bc1e4803105de1d2c1568027007202c40e384650d46010c3af83eb059a22f405e836110ca0e8438e4039812602bc1e4803100ce1d2c01386a30e6e0ab420f82ef00721d7c01680fb01a1009e156804f10820674169800f0d460ffc3218039004e211c38e40a1809e0c72033c84f018201a405783c90062028403380c70336121443983cf01960edc38186fd0552226c1e140cb883e0c34177806306561b942b284cd10ba10e2063c01f0db21bf4370895f10b6040a061c0630df9019e0348067076e118c3814067833a1b64420800f05a6267442182ad008a013c37086b50c3e070407e802700ce036436140a18182024c05783c9003e01a402282ef0186031c19480a10d860d8421e86fc81430ea401882a3069a0282063c2ad008a107c18682ef00c60d0408780bd06c21c1c2c486c6818700c4027861f06390306427806901261ba2057c84f014701cc14d409381260b3c015807d0062210402788bf110222ec1138225022e0fd441583df0569024e167809311b6028c1ca819f0305028e01582cf084d024e24a80f100560b3c18c80a305860d4c13088db10820e5411e894901260ad2051c2cf00560c64161835110e201f417f882f09f60f1c24d836d0915028637c83ab0df5027621582fd088a125c249409b932e172c14581f0811b04644b5408b838a09b202fc3d500be20242cc83488007070410084c10a62000a043c1c10735021615180d681070bec2718119071102060e181c50fbd01f6257830a805f052c0508255068a0cfc108821f121e00ba03cc8c9070101d6215846109d100e600c80ed007101be00b844280cf107c1b0898b01c6043a031c115059a154a016c019038600b41f4405f892624341c9809c80ab1204469403f87ca21640f6886e8077120c04283d906de035404180d2802b07041274009802a0f6c027800900620bec169858b07ba0f4c20a803b08d221fc20c82b101c224f41608041012a053201dc2a509ba06ec1df85130956202201cc1c313160f9a01ac43b087e0f3c16e837d056900c6004893d00621b740188015001224f401c8035011900c601c8015006a00c201cc009127a1bc400a8895006b0b4c0278025007100c6004893d0a4d0056004804f03fe0a9401d801505f6046426e81bb00aa04a40314015801224f40188035002a04e413a4015807600fc00a812f030a119a01fc03b006a00c400481ff054a24f402a81ad09b61b7438080670df224f438486fb068203bc06d8143034d00ee0048035127a1b74004805503fe00fc01d4055801200d449e86dd08ce21fc01dc031001224f40468035801207fc152804f0076119c17e84db006a046406081bb077e047c03140358012015409c8035127a0b6a02ac03b00ce01bc01d8467002a01bc01a81ff001200ec2338031127a152c16d87ef00aa0b2c17e84db054a13fc3fa842b00be11141e7878301ca1fdc15682f300861fe41d5825d00f20d7c05e87fd0ad60cec19e81f70842108c1f585170ce21f7428d840b0812167c0c784a080df00ec233800903fe00d449e82db007f07ec26d803e80c7100c0518287043e13da02fc105028500fe0c9805e807721fc01a8297006100d603a8031801224f401a803b0dce08ac01d8009127a00d437381ff0c3606b4092831b10e20fbc22782cf00561694152804f025e0c441de835105c60e9426881750062078411f803e807700d401d8495100900ee3f881ff001200ec23382fd006a24f403181bb036601ba031c03b08ce00d43a48165002900ee01a81ff001200ec17d81bb03661d2201dc035001200ec0d68063009e10c4277840f1132114c228824510e219dc40688070f4e01f40de836104e61e1a01dc035001224f4162806e806b002449e86f10fe200ec09c800903fe0a94191846705fa136c01a8119066624ec0dd83bf10ea0d141b4815509fa07aa01ac323006a019e2338191001100d6409803505ee07fc004832308ce136c17e803b004a10ac2228193079e20fc16587a901da206c40b83eb0fc6063413c840b0ac2148202fc1d1040a245a01dc03b0fe1013617d8188807700ec004832308ce01344ba8282809b07fc004832308ce136c17e804d00ce1d4c38d82f701da06443ab875907d60ae439a818d003206dc13c842b0a4a11142a083cf128e059c2e08157027d013601d81ff00120e8401a87f2807700ec39d8009127a09a201dc1ff0012013c191846705fa136c01d81bb00ce18fc051403b83fe0024191846709b600ec152819105d20e3415082fd05720c9417b842b11ea11144a3804d00ce1d5c38d87350e261d641f5818d036e)) (q (ReplayFast.packedGroup 6 0x9e1258504803b0c7c1518431039e228428281f10026004413d815d0496166c22a8839026a02cc1cc8152800b213c04b8001035a0014106845d02e61bfc02780051176083400081ad08ba0b3c146802b00fa236c0198839116202e44d9831b10e20fbc18882e30036000c005829f02e6220410586f9002b051c2668014803722cc12b8276802b048407485bd0b7209c42d8400b88be11ca002c84f0dd2213c000887b0002117c22e8003000a1be40a386fd0db200543814005800206b437f4003800621ec0004003800206b400182d10041000e001800500a61ba2002c00300a6001c15380030002013c00382a3023200140058347021602ec1e5897f01320514009892c801700040278003000a014c22e8341055a001c35186b50db21bec022801f003606b437f82f112de2284361845f02ae01ec38185190ada09f2002c2fb063e0d9404683bb0641000e000845d00060f2417d800700a20a6a001c07f0b020d0400081ad06121bfc0a386fd0db20bc40e083d105d61bec001832b08be1594381885d1331000e2c080010762117c3814001803a000400182f480030004001858106ba11d2001c003060a0014001803f0002000c21b81e50052001c01382b9005a0f24036800a805b138c0038975054604641328287005e00b4116821f045211c40a283cb042100b627182a304ca0464143802f000e0bec0868083068a00f2014c00700520f24036800300170c1400540298052000404f81e700060f6c013842b005a0fac120402d8002001c00183050d46009c1ed809304260ae417d814707fe1c5410081bf01f2173c2e885ad03fa0dfa014c029004e0ae400183db00020c140348341003e027c109830d08c2051c0f186b50db21c0c1f5811500c608042aa82d70af609bc22581c700b213cc01886fa8053009c0348003060a0f6c0148551022a1bf2014c0030002118421583a9004e007c0348045013e0c1415682b9028e1ad436c87030402006c1d886fb06ca00a437d8365013e1ad40a3852d05f61b0c073807b011e003419c815700f100a60838941015604c418a896d085e12fc1d1400380060076000888f0009002e03986a28007000400183470236225c005809f12761192005c3c900e6025a001c00105f6014401380010016000c45b80e1000e00a40348761083e001c0348093003a1d1c38b81c501f224ac2a6401d883e01cc1e483eb003900a601680070d4500760cd815b005205bc0e3820f04de00744bd402d8dfe0ae407083410dfa0f0c0e3802983360662001c00b000600a4003806900721d8403481e70482107c03482f3000e00b40a380f90e2900e600389a48053000c0058007004e00a435186d9012e1bfc19382b90682107c37e811507a20f0c2a88555038e217428b80871342229c3c7850903160b640f84029804e0ae41a0830d00521a7c352869b0d4e0704178841f0b0a0e6a014c02700521bfa018c3bb0bde16fc1f9813102760152014c30d05e2030a001c00b009e001c00082fb05a606942e9884110860ac402083cf00520ce419f80b5006201cc03483c9007218ec325862b01f2000c3194031800e0bec2e983cf05a60ac419c81a5008202d4018833f108200a4421804f0c3e00e61ee82d3115a00e4117403187921384202806d080203cc001869a8017001c000803101c2002c05183c88063001c0008031008601a4110873700e60f2403480070ec2190c38a808501ca08c2021c09500620ea4003800105360f24151811902a2048c37e86a3000204641518027061a007c08a85550aae145c295805b038e25140f8804300dd00c602780070062000204ac007004e0c340008095013a0bcc03480930656159428f885d0e6e000403983c900d20bcc00380a50ec2107c1f440a58e2e1dac32381c3010a0c4a04ec0070d46009c186809d00c60bc437f409d8002025437e4097800e0a9a04ac04f000e00c617d82d3034a174c42082b100820a7419f8095012e22a4018861e812f0f4c10f823b115a037c129828081270b343af403180d2190a013c84f0062009c0048357079100c601380310792024c000400b800e000408c82a3016211941df85a3009a002c0524093800e01fc034874a80ff1604374406f8002001c17d8303068a00f426e8464807b0a8c08c82c910be025407b82108073072c0ef40318002009c00382fb00da01cc02886a0804f000417d8025865e2582010c2fb0239001600483c900e601dc36e40018002001c00483c900ee01cc00283050db900164278001000e119c0038009123e0094169803d015a0b8420c85d2800300043ad80690002213c37c40018002001401884750002009a002c3c906aa01dc17a873e800300140498039006201bc3a580af059a000405484610ec900060028039004201bc04980310e96027447c83db066e0bbc2b285630a3e153c03a895f0002221203ac747078a1fa2021c3cf03161e3a011c0bb11f2060410f82fd03ea025c03f8101055e23cc03a40218042001401c806f00620a8c02187148043024c002803900de1d2c018802108c202bc16680a90ec9008604e80fb0112024c002803900de1d2c15680310546097c18685650ad6158c28f85350a2e153c460842b007e118446e80af07d60b344af82bb003a008c01088b1042202f40f980c102c60ffa060c535061a0bbc38e88d9008e) (q (ReplayFast.packedGroup 6 0xc42698335003a00fc01083eb003e02ec01b8317009e011401c801b001a000401a82f9083e003c1e880db05ca07640a785830a9e157c21682bd057e112c1658391117e04ec01940018016111c002803109a6003401b804f0072006c19a801d007e00841f5801f062e014c028842b0022051c0118055008603fc00083f90a3a0d842a78041057a016416585c9039622fa006c037009e00e400d800d037e00d40a3805300a100360e181c50036051c0cd89308017012402b82348013004c017400589a600140d6802f000a002c004819100350026004800b035a0eb400e801f055a0f6c0108037009e005c044804502c200b4008842b00ce1e1400088bf00f60b2c4a685510a6a0e2c006400b87b6008400481ad075a00741f58089028e23e400d8213040206fc21585d100aa0fe2002c005001200d400a80290016051c01e851d0a9e107c223801707c60ebc00883cf05f6162c01285d3059600744a68020801700dc20f82f9009e0c5c22380170112011400c801101f6012c010802b004e002c00e859100360ab414a804706be000401d8032809700dc0504027806e0be40278447002e0224010802b0016007400d83b5038e02c200cc2a9009e0bec08c83bf0b4624ec02681bb09ba05440e6895306d213f4289401583f2051c01b804f063a13fc4d54005806a0014017400f8032002e0e183d100b6012a003c015000e000c007800900e2002a009c06b000b009c004800300be10c40098061004e117c0148011098e006c0e1804f00d200140368020804f134c00140138066000c02f801b03860064027806300160024034802107a2004c00880050a4a150401381470282117c0144027839e2284151815712c607c2009c05f003600cc031800b00d200841e88009039e000c0e1804f006e0be4218843705f6004c0a3809f0062049c08480910002055c19c805d020e21dc48e82b7019e096c1df84e68027228428280270546117c08c801302ba057c01484f903aa20e40cb814f0406037a031c0650007213c00140058036004401b88c1008600c40a380bb000a018c431406d87a22622035c1ad0069017e43d8009001e01ac005405380a60e141a3884d0226020c02f406988ba002201dc131009e00ea031c45f078101761b582ec80b720dc17240398336056c49880390ef6081c16f405582ba072201dc36f0076034a029c3e10696124a028c2a3000a01741a1404385ee0f12020c5290a66016c0d780c4807f0b4c4ce402b8056009416782e105c622fc06a8266807b0be4045403982b6081c01c81cb016d00e60ad809a800300043d4403780021a0201ac001103100ce0008814806300043c4402f8002206a014c001103900860008816803b0004402401b80021f8a00ac0010ea100460008812801f00043f8400b80021f02001c6f10003000c00483c900ee000443f800b00061cf2005c06d000600241e4400585460f2c08880bb0276003c41a40038006079c00081ad000a085a001c00b000601240278007000222840138011002a006c16782d100fa22fc0be401b80060d6400280150002002c28282451142057c4b781cf10f6000c179804f000e1174151801d0fd21c7c0f887690386117c20d836300361db427c82730ece065c38b83cd10990056000800b11420044013804f002a0b3c18d85a510e2236c45d80a7034620c200dc001114209ec1bb8505048a057c4b781cf086221ec00182f3009e001c0d682a3003a07c411b841708be106c27c83c108aa0b8446882cb006e0cac0a981550aca048c06480db0a6a06ac4628720802b000c1ac8001001622841fd827b000a057c0ab8505039e10c443d800305e6013c00381ad054600740f882370316117c27c845505c20b9c46882cb07fe00641e881c302ce150429f85250ad6161c4aa832b0876036c1d4891b0445002e005802f000200a416882cf00060bcc024800710f60a44002874700ea03fc26685250a460e9c2b980348017001401780290042000c1798007000221ec00580730e4e1334398872307a2262407a400b800206b4014831b10e20fbc168887b06220b8c0e78431005e0084167802b00fa000c024804f117e220445d83f1053e002c00d801480430004168802b059e06b441d8020805f00140148001035a0b4443d802108f100a60178007000200a4002845d0e9d00a6001802f000221ec040802905e6001c00287410e6603fc26683d107f900be014800108ba000c03482f3000e21ec398802f0e8e1fa403a80ff099a0064291857308be1db41db886b05ba090a017c2cd0006001c034800110f61cc40a3800701fe133416a83b708be1d92014c00306b2079c000845d000a09040008005000e117c3a582cd08f2001c000887b0862027c03087150612000c17980290656159428f808b028d00a6003873105e609ac0458525074e0ffc1e8843b09921d92002c0690007000422e884f012e0014427804f0002000c0cd80b108be05dc0eb81d3017e187c23d4003800a013c0008003059e00ac01988db00fa009c41c4003800600a2007c00f0891000e002884f06820a8c00081ad0006033402780070862073c4b788a10a0a07c413d815f08be106c122845b003a08dc27c83c1065611542b282e10a6a234401b815302aa048c06480db03562314364401d839e10c418f8933003900a642780030df1) (ReplayFast.packedGroup 0 0xe000c004800b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13972 : (runProg 6 (evenMask 217) (s13972,get4 s13972 0) p13972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h8 h44 h66 h68 h85 h86 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s13972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7713 u44 44) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1324,Z2657,Z5854⟩,⟨(R u65 Z441 65),(R Z1548 u86 86),(R u121 Z2939 121),(R (R (R Z6604 u44 44) u104 104) u108 108)⟩,⟨Z698,(R u101 Z1939 101),Z3265,(R (R Z7020 u44 44) u108 108)⟩,⟨(R u91 Z973 91),Z2376,Z3799,(R Z7207 u104 104)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7808 u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1383 91),(R u37 Z2712 37),Z6078⟩,⟨(R u91 Z541 91),Z1644,(R u57 (R u27 Z3003 27) 57),Z6892⟩,⟨Z722,(R u101 Z1999 101),Z3375,Z7067⟩,⟨(R u68 Z1031 68),Z2430,Z3866,(R Z7312 u104 104)⟩⟩,⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R u91 Z1430 91),(R Z2779 u56 56),(R (R Z6142 u44 44) u108 108)⟩,⟨(R Z614 u108 108),(R Z1812 u97 97),(R u121 Z3138 121),(R Z6924 u104 104)⟩,⟨Z768,Z2150,Z3495,Z7119⟩,⟨Z1113,(R (R Z2482 u104 104) u108 108),(R Z5322 u86 86),(R (R (R Z7461 u44 44) u104 104) u108 108)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z1501,(R u120 Z2900 120),(R (R Z6324 u44 44) u108 108)⟩,⟨Z674,(R u101 Z1889 101),Z3203,(R (R Z6985 u44 44) u108 108)⟩,⟨Z883,(R u37 Z2285 37),Z3668,(R (R Z7155 u44 44) u108 108)⟩,⟨(R u85 Z1189 85),(R u98 Z2584 98),(R Z5506 u86 86),(R Z7531 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7771 u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1350,(R Z2668 u56 56),Z6038⟩,⟨Z459,(R u27 Z1565 27),(R u121 Z2944 121),(R Z6622 u104 104)⟩,⟨Z703,(R u37 Z1959 37),Z3276,Z7029⟩,⟨Z985,Z2380,Z3814,(R (R (R Z7265 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7826 u44 44) u108 108),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u91 Z1389 91),(R u101 Z2734 101),Z6102⟩,⟨(R u91 Z550 91),Z1652,(R u121 (R u91 Z3029 91) 121),Z6899⟩,⟨Z740,(R u8 Z2029 8),Z3382,(R (R Z7075 u44 44) u108 108)⟩,⟨Z1037,Z2435,Z4183,(R (R (R Z7370 u44 44) u104 104) u108 108)⟩⟩,⟨⟨Z247,(R Z1469 u21 21),Z2821,Z6158⟩,⟨Z647,(R Z1817 u97 97),Z3173,Z6931⟩,⟨Z806,Z2162,Z3591,(R Z7137 u104 104)⟩,⟨(R u85 Z1175 85),(R u121 Z2523 121),(R Z5426 u86 86),(R (R Z7469 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z357 8),Z1506,(R u120 (R Z2909 u104 104) 120),(R Z6370 u104 104)⟩,⟨Z678,(R u101 Z1896 101),Z3207,(R (R Z7002 u44 44) u108 108)⟩,⟨Z908,(R u101 Z2310 101),Z3692,Z7163⟩,⟨(R Z1223 u56 56),Z2589,Z5587,(R (R Z7548 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7789,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1357,Z2677,Z6054⟩,⟨Z485,(R u91 Z1591 91),(R u121 Z2975 121),(R (R Z6644 u44 44) u108 108)⟩,⟨Z709,(R u37 Z1969 37),(R u120 Z3305 120),Z7044⟩,⟨Z1016,Z2394,Z3820,(R Z7270 u104 104)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1421 91),(R u101 (R u85 Z2742 85) 101),Z6114⟩,⟨(R u91 Z558 91),(R u98 (R (R Z1760 u66 66) u97 97) 98),Z3052,Z6908⟩,⟨Z754,(R u121 Z2096 121),Z3420,Z7084⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z2443,(R Z5100 u86 86),(R Z7403 u104 104)⟩⟩,⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),(R u85 Z1481 85),(R u120 Z2839 120),Z6190⟩,⟨(R Z665 u69 69),(R u68 Z1854 68),Z3188,(R (R Z6939 u44 44) u108 108)⟩,⟨(R Z827 u72 72),Z2207,Z3644,(R (R (R Z7145 u44 44) u104 104) u108 108)⟩,⟨Z1180,Z2554,(R Z5438 u86 86),(R (R Z7473 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z367 8),Z1511,(R u121 Z2930 121),(R (R Z6465 u44 44) u108 108)⟩,⟨Z682,(R u37 Z1908 37),Z3211,(R (R (R Z7009 u44 44) u104 104) u108 108)⟩,⟨(R (R Z932 u66 66) u86 86),(R u101 Z2320 101),Z3743,Z7179⟩,⟨(R (R Z1248 u72 72) u86 86),Z2639,Z5661,(R (R (R Z7660 u44 44) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1379 91),(R u120 Z2686 120),(R Z6070 u104 104)⟩,⟨(R Z507 u66 66),Z1606,(R u121 Z2979 121),Z6886⟩,⟨Z713,(R u101 Z1995 101),Z3327,Z7059⟩,⟨Z1026,Z2414,Z3833,(R (R Z7300 u44 44) u108 108)⟩⟩,⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),(R u91 Z1425 91),(R Z2774 u56 56),Z6126⟩,⟨(R u68 Z596 68),Z1765,Z3100,Z6913⟩,⟨Z759,Z2117,Z3446,Z7109⟩,⟨Z1109,Z2464,Z5125,(R (R Z7437 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z308 8),(R u85 Z1488 85),(R u120 Z2889 120),(R Z6262 u104 104)⟩,⟨(R Z670 u69 69),(R u37 Z1879 37),Z3198,(R (R Z6952 u44 44) u108 108)⟩,⟨(R u65 Z859 65),(R Z2220 u108 108),Z3661,(R Z7150 u104 104)⟩,⟨Z1184,(R u98 Z2577 98),(R Z5461 u86 86),Z7486⟩⟩,⟨⟨Z406,Z1519,(R u121 Z2934 121),(R (R Z6576 u44 44) u108 108)⟩,⟨Z688,(R u37 Z1915 37),Z3260,(R (R Z7016 u44 44) u108 108)⟩,⟨(R u91 Z964 91),Z2351,Z3754,Z7193⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2645,Z5846,(R (R Z7669 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7717 u44 44) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1344,Z2661,Z6030⟩,⟨(R u65 Z443 65),Z1549,(R u121 Z2941 121),(R Z6606 u104 104)⟩,⟨Z699,(R u101 Z1940 101),Z3268,(R (R Z7021 u44 44) u108 108)⟩,⟨(R u91 Z977 91),Z2377,Z3810,(R (R Z7231 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7810 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1384 91),(R u37 Z2714 37),Z6086⟩,⟨(R u91 Z544 91),Z1646,(R u57 (R u27 Z3012 27) 57),(R (R Z6894 u44 44) u108 108)⟩,⟨Z724,(R u101 Z2000 101),Z3376,Z7068⟩,⟨(R u68 Z1032 68),Z2431,Z3868,(R (R Z7336 u44 44) u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z1446,(R u120 Z2790 120),(R (R Z6144 u44 44) u108 108)⟩,⟨Z640,(R Z1813 u97 97),(R u121 Z3144 121),(R (R Z6925 u44 44) u108 108)⟩,⟨Z773,(R u98 Z2152 98),Z3546,(R (R Z7121 u44 44) u108 108)⟩,⟨Z1114,(R (R Z2483 u104 104) u108 108),Z5403,(R Z7464 u104 104)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z1502,(R u120 Z2903 120),Z6334⟩,⟨Z675,(R u101 Z1891 101),Z3204,Z6986⟩,⟨Z896,(R u37 Z2291 37),Z3689,(R (R Z7156 u44 44) u108 108)⟩,⟨(R u85 Z1190 85),Z2585,(R Z5507 u86 86),(R (R (R Z7539 u44 44) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7772 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1354,(R Z2670 u56 56),Z6042⟩,⟨Z480,(R u91 Z1580 91),(R u121 Z2945 121),(R Z6626 u104 104)⟩,⟨Z704,(R u37 Z1960 37),Z3277,Z7033⟩,⟨Z989,Z2381,Z3816,(R Z7266 u104 104)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u91 Z1390 91),(R u101 (R u85 Z2736 85) 101),Z6104⟩,⟨(R u91 Z554 91),Z1654,(R u121 (R u91 Z3038 91) 121),Z6901⟩,⟨Z751,(R Z2032 u56 56),Z3390,Z7076⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z2437,(R Z4363 u86 86),(R Z7371 u104 104)⟩⟩,⟨⟨Z272,(R u85 Z1475 85),(R Z2827 u56 56),Z6160⟩,⟨Z650,Z1818,Z3174,Z6934⟩,⟨Z810,(R u98 Z2163 98),Z3613,(R (R Z7138 u44 44) u108 108)⟩,⟨(R u85 Z1176 85),(R u121 Z2529 121),(R Z5431 u86 86),(R (R Z7470 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z361 8),Z1507,(R u120 (R Z2910 u104 104) 120),(R (R Z6376 u44 44) u108 108)⟩,⟨Z679,(R u101 Z1901 101),Z3208,Z7004⟩,⟨Z909,(R u101 Z2311 101),Z3694,Z7167⟩,⟨Z1232,Z2600,Z5596,(R (R Z7636 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1358,(R u120 Z2680 120),Z6056⟩,⟨Z489,(R u91 Z1592 91),(R u121 Z2976 121),(R (R Z6648 u44 44) u108 108)⟩,⟨Z710,(R u37 Z1970 37),Z3313,(R Z7045 u104 104)⟩,⟨(R u68 Z1018 68),Z2403,Z3822,(R (R Z7272 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1422 91),(R u101 (R u85 Z2745 85) 101),Z6116⟩,⟨Z560,(R u98 (R (R Z1761 u66 66) u97 97) 98),Z3070,(R Z6909 u104 104)⟩,⟨Z755,(R u121 Z2100 121),Z3441,Z7086⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2444,Z5116,(R (R Z7404 u44 44) u108 108)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R u85 Z1482 85),(R u120 Z2842 120),(R Z6202 u104 104)⟩,⟨(R Z666 u69 69),(R u98 (R u68 Z1860 68) 98),Z3192,Z6942⟩,⟨(R Z828 u72 72),Z2214,Z3645,(R Z7146 u104 104)⟩,⟨Z1181,(R u98 Z2570 98),(R Z5441 u86 86),Z7479⟩⟩,⟨⟨(R u8 Z368 8),Z1513,(R u121 Z2931 121),(R (R Z6466 u44 44) u108 108)⟩,⟨Z683,(R u37 Z1909 37),Z3219,(R Z7010 u104 104)⟩,⟨(R Z933 u66 66),(R u101 Z2322 101),Z3746,(R Z7180 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2641,Z5735,(R Z7662 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1380 91),(R u120 Z2691 120),(R Z6072 u104 104)⟩,⟨(R Z509 u66 66),Z1621,(R u121 Z2980 121),Z6887⟩,⟨Z715,(R u101 Z1996 101),Z3341,(R Z7060 u104 104)⟩,⟨(R u68 Z1027 68),Z2415,Z3841,Z7303⟩⟩,⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),(R u91 Z1426 91),(R Z2775 u56 56),Z6128⟩,⟨(R u68 Z602 68),Z1786,(R Z3102 u108 108),Z6920⟩,⟨Z760,Z2124,Z3447,(R Z7110 u104 104)⟩,⟨Z1110,Z2465,Z5127,Z7442⟩⟩,⟨⟨Z326,(R u85 Z1493 85),(R u120 Z2890 120),(R (R Z6268 u44 44) u108 108)⟩,⟨Z671,(R u37 Z1880 37),Z3199,Z6973⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2221 u108 108),Z3663,(R (R Z7152 u44 44) u108 108)⟩,⟨(R u85 Z1186 85),(R u98 Z2579 98),(R Z5462 u86 86),Z7488⟩⟩,⟨⟨(R u1 Z411 1),Z1533,(R u121 Z2936 121),(R (R (R Z6601 u44 44) u104 104) u108 108)⟩,⟨Z689,(R u101 (R u98 Z1936 98) 101),Z3262,(R (R Z7017 u44 44) u108 108)⟩,⟨(R u91 Z967 91),Z2353,Z3756,(R Z7194 u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2647,Z5850,(R (R Z7670 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1345,Z2663,Z6032⟩,⟨(R u65 Z450 65),(R Z1550 u86 86),(R u121 Z2942 121),(R Z6614 u104 104)⟩,⟨Z700,(R u101 Z1941 101),Z3270,Z7024⟩,⟨(R u91 Z980 91),Z2378,Z3811,Z7242⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7818 u44 44) u108 108),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1387 91),(R u101 Z2729 101),Z6090⟩,⟨(R u91 Z546 91),Z1648,(R u57 (R u27 Z3014 27) 57),Z6897⟩,⟨Z728,(R Z2009 u104 104),Z3378,Z7070⟩,⟨(R u68 Z1034 68),Z2432,Z3875,Z7347⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1447,(R Z2804 u86 86),Z6146⟩,⟨Z642,(R Z1814 u97 97),Z3158,Z6926⟩,⟨Z776,(R u98 Z2160 98),Z3574,Z7122⟩,⟨Z1115,(R (R Z2486 u104 104) u108 108),Z5405,(R Z7466 u104 104)⟩⟩,⟨⟨(R u8 Z355 8),Z1504,(R u120 (R Z2906 u104 104) 120),Z6336⟩,⟨Z676,(R u101 Z1892 101),Z3205,Z6988⟩,⟨Z904,(R u101 Z2304 101),Z3690,(R (R Z7157 u44 44) u108 108)⟩,⟨Z1199,(R u98 Z2586 98),(R Z5508 u86 86),(R Z7541 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7773 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1355,(R Z2672 u56 56),Z6044⟩,⟨Z482,(R u91 Z1584 91),(R u57 Z2948 57),(R (R Z6636 u44 44) u108 108)⟩,⟨Z707,(R u37 Z1961 37),(R u120 Z3301 120),Z7038⟩,⟨Z1002,Z2382,Z3817,(R Z7267 u104 104)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1392 91),(R u101 Z2738 101),Z6105⟩,⟨(R u91 Z555 91),(R u37 (R u1 Z1672 1) 37),(R u121 (R u91 Z3040 91) 121),Z6902⟩,⟨Z752,(R u57 Z2067 57),Z3413,Z7078⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z2438,(R Z5089 u86 86),(R Z7372 u104 104)⟩⟩,⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z1476,(R Z2829 u56 56),Z6166⟩,⟨Z654,Z1824,Z3178,Z6935⟩,⟨Z822,(R Z2166 u108 108),Z3620,Z7140⟩,⟨(R u85 Z1177 85),(R Z2537 u97 97),(R Z5432 u86 86),(R (R Z7471 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z362 8),Z1509,(R u120 (R Z2911 u104 104) 120),(R Z6462 u104 104)⟩,⟨Z680,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3209,Z7005⟩,⟨Z924,(R u101 Z2316 101),Z3696,Z7169⟩,⟨(R u120 Z1234 120),Z2626,Z5606,(R Z7652 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,(R u27 Z1377 27),(R u120 Z2684 120),Z6058⟩,⟨Z501,(R u91 Z1596 91),(R u121 Z2977 121),(R (R Z6652 u44 44) u108 108)⟩,⟨Z711,(R u37 Z1972 37),Z3319,(R (R Z7046 u44 44) u108 108)⟩,⟨(R u68 Z1021 68),Z2406,Z3823,(R (R Z7276 u44 44) u108 108)⟩⟩,⟨⟨(R u68 Z177 68),(R u91 Z1423 91),(R u101 (R u85 Z2746 85) 101),Z6122⟩,⟨Z565,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z3075 u44 44),(R (R Z6910 u44 44) u108 108)⟩,⟨Z757,(R u121 Z2106 121),Z3443,(R Z7087 u104 104)⟩,⟨Z1106,Z2445,Z5120,Z7409⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1483,Z2858,Z6210⟩,⟨(R Z668 u69 69),(R u37 Z1873 37),Z3194,Z6944⟩,⟨(R Z829 u72 72),(R Z2217 u108 108),Z3649,(R Z7147 u104 104)⟩,⟨Z1182,(R u98 Z2573 98),(R Z5443 u86 86),Z7481⟩⟩,⟨⟨(R u8 Z369 8),Z1515,(R u121 Z2932 121),(R (R Z6467 u44 44) u108 108)⟩,⟨Z685,(R u37 Z1913 37),Z3257,(R Z7012 u104 104)⟩,⟨(R (R Z934 u66 66) u86 86),Z2325,Z3750,(R (R Z7181 u44 44) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2642,Z5736,(R (R Z7667 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z7802 u44 44) u104 104) u108 108),Z88,Z88⟩,(R u91 Z1381 91),(R u120 Z2692 120),(R (R Z6074 u44 44) u108 108)⟩,⟨(R Z510 u66 66),Z1634,(R u121 Z2981 121),Z6889⟩,⟨Z716,(R u101 Z1997 101),Z3372,(R (R Z7061 u44 44) u108 108)⟩,⟨Z1028,Z2417,Z3854,Z7305⟩⟩,⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R u91 Z1428 91),(R Z2776 u56 56),(R Z6138 u104 104)⟩,⟨(R u68 Z605 68),Z1788,(R Z3103 u108 108),Z6921⟩,⟨Z761,Z2136,Z3489,(R (R Z7111 u44 44) u108 108)⟩,⟨Z1111,Z2471,Z5146,(R (R Z7454 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z1496,(R u120 Z2892 120),Z6302⟩,⟨Z672,(R u37 Z1885 37),Z3200,(R (R Z6975 u44 44) u108 108)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2276,Z3665,(R (R Z7153 u44 44) u108 108)⟩,⟨(R u85 Z1187 85),(R u98 Z2581 98),(R Z5463 u86 86),(R (R Z7505 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z1536,(R u121 Z2937 121),(R (R (R Z6602 u44 44) u104 104) u108 108)⟩,⟨Z690,(R u101 (R u98 Z1937 98) 101),Z3263,(R (R Z7018 u44 44) u108 108)⟩,⟨(R u91 Z970 91),Z2354,Z3794,Z7198⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2650,Z5851,(R (R Z7671 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7770 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1347,Z2667,Z6034⟩,⟨Z455,(R Z1552 u86 86),(R u121 Z2943 121),(R Z6618 u104 104)⟩,⟨Z701,Z1958,Z3271,Z7027⟩,⟨(R u91 Z982 91),Z2379,Z3813,(R Z7257 u104 104)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7822 u44 44) u108 108),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1388 91),(R u101 Z2732 101),Z6094⟩,⟨(R u91 Z548 91),Z1649,(R u57 (R u27 Z3015 27) 57),Z6898⟩,⟨Z739,(R u8 Z2026 8),Z3380,Z7071⟩,⟨(R u68 Z1035 68),Z2433,Z4181,(R Z7362 u104 104)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z1457,Z2806,Z6156⟩,⟨Z643,(R Z1815 u97 97),Z3172,Z6928⟩,⟨Z804,(R u98 Z2161 98),Z3579,Z7124⟩,⟨Z1148,(R u121 Z2516 121),Z5409,(R (R Z7468 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z356 8),Z1505,(R u120 (R Z2908 u104 104) 120),Z6358⟩,⟨Z677,(R u101 Z1895 101),Z3206,(R Z7001 u104 104)⟩,⟨Z906,(R u101 Z2307 101),Z3691,Z7159⟩,⟨Z1201,(R u98 Z2587 98),Z5567,(R Z7544 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7774 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1356,Z2676,Z6046⟩,⟨Z484,(R u91 Z1590 91),(R u121 Z2974 121),(R (R Z6640 u44 44) u108 108)⟩,⟨Z708,(R u37 Z1962 37),(R u120 Z3304 120),Z7039⟩,⟨Z1004,Z2388,Z3818,(R Z7268 u104 104)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1393 91),(R u101 Z2740 101),Z6110⟩,⟨(R u91 Z557 91),(R u98 Z1752 98),(R u121 (R u91 Z3041 91) 121),Z6906⟩,⟨Z753,(R u121 Z2093 121),Z3415,Z7080⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z2439,(R Z5090 u86 86),(R Z7373 u104 104)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z1477,(R u120 Z2837 120),Z6170⟩,⟨Z656,(R u98 (R u68 Z1848 68) 98),Z3186,Z6937⟩,⟨(R Z824 u72 72),Z2188,Z3642,Z7141⟩,⟨(R u85 Z1178 85),Z2541,(R Z5433 u86 86),(R (R Z7472 u44 44) u108 108)⟩⟩,⟨⟨(R u8 Z363 8),Z1510,(R u57 Z2929 57),(R Z6464 u104 104)⟩,⟨Z681,(R u37 Z1907 37),Z3210,Z7007⟩,⟨(R (R Z930 u66 66) u86 86),(R u101 Z2317 101),Z3742,Z7177⟩,⟨(R u120 Z1236 120),Z2632,Z5633,(R (R Z7653 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1378 91),(R u120 Z2685 120),Z6066⟩,⟨(R Z506 u66 66),(R u91 Z1598 91),(R u121 Z2978 121),Z6884⟩,⟨Z712,(R u37 Z1974 37),Z3326,Z7049⟩,⟨(R u68 Z1025 68),Z2412,Z3824,Z7298⟩⟩,⟨⟨(R u68 Z187 68),(R u91 Z1424 91),Z2753,Z6124⟩,⟨(R u68 Z593 68),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z3099 u108 108),Z6911⟩,⟨Z758,(R Z2112 u97 97),Z3445,(R (R Z7088 u44 44) u108 108)⟩,⟨Z1107,Z2449,Z5122,(R (R Z7427 u44 44) u108 108)⟩⟩,⟨⟨Z300,(R u85 Z1487 85),(R u120 Z2886 120),Z6226⟩,⟨(R Z669 u69 69),(R u37 Z1876 37),Z3197,(R Z6951 u104 104)⟩,⟨Z830,(R Z2219 u108 108),Z3651,(R Z7148 u104 104)⟩,⟨Z1183,Z2574,(R Z5452 u86 86),Z7484⟩⟩,⟨⟨(R u8 Z373 8),Z1518,(R u121 Z2933 121),(R Z6572 u104 104)⟩,⟨Z686,(R u37 Z1914 37),Z3259,(R Z7013 u104 104)⟩,⟨(R (R Z935 u66 66) u86 86),Z2329,Z3752,Z7182⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2644,Z5737,(R (R Z7668 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z7805 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1382 91),(R u37 Z2703 37),(R (R Z6076 u44 44) u108 108)⟩,⟨(R Z511 u66 66),Z1640,(R u121 Z2982 121),Z6890⟩,⟨Z717,(R u101 Z1998 101),Z3373,Z7064⟩,⟨(R u68 Z1029 68),Z2429,Z3858,Z7308⟩⟩,⟨⟨(R u68 (R Z191 u66 66) 68),(R u91 Z1429 91),(R Z2777 u56 56),(R Z6140 u104 104)⟩,⟨(R u68 Z608 68),Z1791,(R u121 Z3132 121),Z6923⟩,⟨Z764,(R u98 Z2148 98),Z3491,Z7116⟩,⟨Z1112,Z2477,Z5240,Z7459⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z1500,(R u120 Z2894 120),(R Z6318 u104 104)⟩,⟨Z673,(R u37 Z1888 37),Z3201,Z6983⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z2278 37),Z3666,(R (R Z7154 u44 44) u108 108)⟩,⟨(R u85 Z1188 85),(R u98 Z2583 98),(R Z5489 u86 86),Z7513⟩⟩,⟨⟨(R u65 Z437 65),(R Z1547 u86 86),(R u121 Z2938 121),(R (R (R Z6603 u44 44) u104 104) u108 108)⟩,⟨Z691,(R u101 (R u98 Z1938 98) 101),Z3264,(R (R Z7019 u44 44) u108 108)⟩,⟨(R u91 Z971 91),Z2374,Z3795,Z7200⟩,⟨Z1321,Z2655,Z5852,(R (R (R Z7705 u44 44) u104 104) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13972 ok13972)
