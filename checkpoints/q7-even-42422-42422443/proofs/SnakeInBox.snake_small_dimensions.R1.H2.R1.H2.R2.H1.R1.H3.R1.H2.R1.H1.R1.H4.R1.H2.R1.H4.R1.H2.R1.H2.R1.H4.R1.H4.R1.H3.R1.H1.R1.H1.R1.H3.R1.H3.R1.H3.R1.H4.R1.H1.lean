import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s39608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980353213) (lf 8560181050895361425440) (lf 57349)) (node (lf 53328528793629) (lf 1008913530458210348) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416622745) (lf 9371972895929856196636) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 15570722920) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 92919001325701) (lf 3227913) (lf 140750105870396) (lf 92919001325701)) (node (lf 6641602578041397330052) (lf 1135043458626453624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 9371810775139363586092) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1603338648727339044) (lf 9127460872) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 14161240211) (lf 3440961) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 1008908580776837178) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1035953272043389028) (lf 1630279) (lf 1630279)) (node (lf 16913301676) (lf 130851279847436) (lf 16913301676) (lf 16913301676))) (node (node (lf 33537051025421) (lf 3539327) (lf 33537051025421) (lf 33537051025421)) (node (lf 106114751783057) (lf 8264898035527627112476) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443482325) (lf 135799216144398) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 8560280120191559106574) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 8117360116132747804708) (lf 1204359)) (node (lf 88521223381137) (lf 1116999922052169780) (lf 88521223381137) (lf 88521223381137)) (node (lf 138001528627387) (lf 9298113863140357341214) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699579551) (lf 140749501890640) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1206980094170578948) (lf 3162395) (lf 130856648556636) (lf 1206980094170578948)) (node (lf 11745419399) (lf 1008892088102420508) (lf 11745419399) (lf 11745419399)) (node (lf 12953575611) (lf 9298276000423524368428) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 5903597691702104670220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 954862087519273106) (lf 3178845) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 97318390243469) (lf 138551888052348) (lf 97318390243469) (lf 97318390243469)) (node (lf 15570903238) (lf 9298276029010826690656) (lf 15570903238) (lf 15570903238)) (node (lf 140203773452463) (lf 8560289126291302236172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230797) (lf 126456924602470) (lf 121506572230797) (lf 121506572230797)) (node (lf 1532083) (lf 9371720694350722990108) (lf 1532083) (lf 1532083)) (node (lf 8120885333) (lf 16577200160) (lf 8120885333) (lf 8120885333)) (node (lf 2040055) (lf 792718202181648410) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1351813) (lf 8658067577) (lf 8191345250811324891172) (lf 1351813)) (node (lf 1335331) (lf 1116999922857476160) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 1008916278968844328) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329681) (lf 8117197971152999383048) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 81605370723245044522893318) (lf 3375401) (lf 9445777909713082318918) (lf 81605370723245044522893318)) (node (lf 89464347826477860678565896) (lf 774711504548495400) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 70922862469153) (lf 8265006138411358617658) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500755045) (lf 8191048000041778364428) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7895918115861830975622) (lf 3408231) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702671) (lf 1135043455203901560) (lf 11879702671) (lf 11879702671)) (node (lf 119860593524930) (lf 999897532694511624) (lf 119860593524930) (lf 119860593524930)) (node (lf 7047094321) (lf 87970459942926) (lf 7047094321) (lf 7047094321))) (node (node (lf 18144022421519) (lf 109964250284060) (lf 18144022421519) (lf 18144022421519)) (node (lf 466983) (lf 7822257242551085383708) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 135800692539428) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 8117459189826991996954) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355901063) (lf 141304224751841) (lf 990888681219424304) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 1008923970718318603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187757) (lf 9372062974519473537064) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474209) (lf 87970057289736) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 88520417976457) (lf 3359031) (lf 88520417976457) (lf 88520417976457)) (node (lf 128105521160329) (lf 963864887921655852) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197728433) (lf 9150593972437638709312) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835899561) (lf 96766418878476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85232590831888008332066826) (lf 3424633) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 26941189365801) (lf 9150593950447406153752) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165199) (lf 1112497969007476748) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 8560136005003482988558) (lf 2056419) (lf 2056419))) (node (node (lf 87421577519247) (lf 878297596123529256) (lf 87421577519247) (lf 87421577519247)) (node (lf 2023575) (lf 1035937875927810076) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 891816092325429308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025498824769596) (lf 792721500716531744) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 90119) (lf 115457138711704186634747966) (lf 1153009474127659040) (lf 90119)) (node (lf 53330676293661) (lf 1144021519279570988) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711688377) (lf 9372062967922403770396) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 15972884590) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 110512261177481) (lf 3195149) (lf 120959567364166) (lf 110512261177481)) (node (lf 8412526040113556504708) (lf 1008889889079164952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298010295745849426076) (lf 1117002670294368300) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369789605) (lf 130851011411976) (lf 15369789605) (lf 15369789605))) (node (node (lf 12147990675) (lf 3211591) (lf 12147990675) (lf 12147990675)) (node (lf 33538124849165) (lf 1144016569598197818) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821735768159698950) (lf 8265105231896812109908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8191246158425383026700) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521677) (lf 107213659177000) (lf 51129505521677) (lf 51129505521677)) (node (lf 106114751733905) (lf 9297915703657241051164) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376054855) (lf 1112485875318915098) (lf 6376054855) (lf 6376054855)) (node (lf 16712114389) (lf 6936696432321592819738) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 7305757420083579682852) (lf 1597587)) (node (lf 123705863938193) (lf 109964250529850) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325083) (lf 7822194198753371848744) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 1153057309057876060) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 86321394720901) (lf 3522845) (lf 140752387571806) (lf 86321394720901)) (node (lf 1384489) (lf 1134992877669023772) (lf 1384489) (lf 1384489)) (node (lf 12819325103) (lf 8265006131814288850990) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 639588118269378572) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2080579607) (lf 3162463) (lf 2080579607) (lf 2080579607)) (node (lf 103915460010125) (lf 1135023663994601556) (lf 103915460010125) (lf 103915460010125)) (node (lf 127556839325832) (lf 9298276032309361573990) (lf 127556839325832) (lf 127556839325832)) (node (lf 131407076245678) (lf 9445777877827245113356) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14832378013) (lf 878307490654584856) (lf 14832378013) (lf 14832378013)) (node (lf 93091568025198314593337380) (lf 7895990175650529263644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885273) (lf 1112511164489383968) (lf 8120885273) (lf 8120885273)) (node (lf 8658034793) (lf 8781442897289941483546) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 2617319431) (lf 8658067521) (lf 9445804912619148918820) (lf 2617319431)) (node (lf 15235063971) (lf 117661167542358) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311925) (lf 1135017068535447592) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 9445363544462503018504) (lf 8657838173) (lf 8657838173))) (node (node (lf 113811198713999) (lf 3359023) (lf 1044957166320730192) (lf 113811198713999)) (node (lf 97318121824393) (lf 109962438246440) (lf 97318121824393) (lf 97318121824393)) (node (lf 96718788228421268019740704) (lf 1144024268998164538) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500754985) (lf 6493974566855176880140) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805780631) (lf 3285391) (lf 10805780631) (lf 10805780631)) (node (lf 105015240155279) (lf 7084252369413516525592) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 806229005090111500) (lf 5436465223) (lf 5436465223)) (node (lf 1007733) (lf 738668409583337486) (lf 1007733) (lf 1007733))) (node (node (lf 34636696870927) (lf 1035935127148740636) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 9150422815860589019164) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 1071946879254511652) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 1153006175592775706) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 9740061028098481635332) (lf 1157564759124410592) (lf 8191345257408394657840) (lf 9740061028098481635332)) (node (lf 125905424130211) (lf 1144031966183538774) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021045) (lf 6862999537914772619308) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668512) (lf 90169080578056) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 720655664502898824) (lf 3522871) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8560118005452542083208) (lf 1135001673762045996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197695649) (lf 9372062987713613070400) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129425576) (lf 8191147079233580695564) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288719401) (lf 900806797361922076) (lf 3288719401) (lf 3288719401)) (node (lf 1071978770998018190) (lf 1112510063635562508) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1859763) (lf 122055320911886) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592731) (lf 109964250382376) (lf 122608365592731) (lf 122608365592731)) (node (lf 3825639465) (lf 8265096193911231774748) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 1044938479656304700) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 8781442900588476366880) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 286739) (lf 141304358985951) (lf 8560289137286418513952) (lf 286739)) (node (lf 10625756967207516209176) (lf 1116999921649516590) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9150449853405299277976) (lf 9150341752166807830558) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 108863664291910) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7379454313395251101828) (lf 3326221) (lf 140750776959046) (lf 7379454313395251101828)) (node (lf 6912548903) (lf 774704907478728732) (lf 6912548903) (lf 6912548903)) (node (lf 4362592303) (lf 9150539918246993887276) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 999873890375827464) (lf 16443547813) (lf 16443547813))) (node (node (lf 14295474329) (lf 3162443) (lf 14295474329) (lf 14295474329)) (node (lf 1450157) (lf 1116998270368809024) (lf 1450157) (lf 1450157)) (node (lf 127007083520135) (lf 9298194957620464107604) (lf 127007083520135) (lf 127007083520135)) (node (lf 8523735143) (lf 999876089399083020) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805813403) (lf 107214867136570) (lf 10805813403) (lf 10805813403)) (node (lf 864788446912544912) (lf 6862963500321660567580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 135800021450778) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 8560009910810986151962) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 872488965) (lf 70927023841377) (lf 122056797306916) (lf 872488965)) (node (lf 123708011454617) (lf 1135014320964337722) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026805) (lf 900822191330246696) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1112519965414375528) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401540) (lf 3211553) (lf 990900775847329862) (lf 918828891648401540)) (node (lf 57727649128485) (lf 864777999537930270) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325167) (lf 9298276001523035996206) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 8781289767206029213708) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (node (lf 1433647) (lf 1117015862554853472) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 806229004821676040) (lf 876635) (lf 876635)) (node (lf 8657952873) (lf 6936669404126758780942) (lf 8657952873) (lf 8657952873))) (node (node (lf 12684861581) (lf 1008913529116033048) (lf 12684861581) (lf 12684861581)) (node (lf 12685090997) (lf 9150368772665060474908) (lf 12685090997) (lf 12685090997)) (node (lf 8120967193) (lf 11006271524) (lf 8120967193) (lf 8120967193)) (node (lf 9445854497302812360888) (lf 108861986488346) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764852231) (lf 70926620958785) (lf 120958090969136) (lf 4764852231)) (node (lf 1351717) (lf 136352865214584) (lf 1351717) (lf 1351717)) (node (lf 33538661785629) (lf 9298113868637915480104) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313249) (lf 6493947543058389352456) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 927837191354318991) (lf 3178801) (lf 1153049056546455632) (lf 927837191354318991)) (node (lf 97318121808009) (lf 1116985076229275688) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197744829) (lf 9298167921729048674362) (lf 141300197744829) (lf 141300197744829)) (node (lf 8121032745) (lf 8117288045344570212364) (lf 8121032745) (lf 8121032745))) (node (node (lf 12416458905) (lf 3482023) (lf 12416458905) (lf 12416458905)) (node (lf 16040452263) (lf 1008916277895102488) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1112485874379390988) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 9445471634152094990350) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615247) (lf 878307491057238046) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 11812134960) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 8560289133987883630618) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188972293469052932) (lf 1157564758855778496) (lf 8781650074967428808752) (lf 1188972293469052932)) (node (lf 99517413531813) (lf 1144037463741677664) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472885) (lf 9297969755648862617644) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181492323) (lf 8781388844198808289288) (lf 7181492323) (lf 7181492323))) (node (node (lf 792721505079361672) (lf 3506491) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550791341) (lf 1135002773273673774) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595545760) (lf 1008923977697722454) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960547) (lf 7305757406889440149516) (lf 7449960547) (lf 7449960547))) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362477613) (lf 9150296715071022415900) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 1112519959240359948) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 891790796914212878) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191075032088930599054) (lf 1035935127954047016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362543129) (lf 8265105201110486532124) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 16577511494) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719069) (lf 108862389141536) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1106053) (lf 141304358756543) (lf 9445777888822361391136) (lf 1106053)) (node (lf 106113677910169) (lf 878307492533633076) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 9371720695450234617886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862815) (lf 1112519963132674118) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 106507) (lf 3260687) (lf 15972810832) (lf 106507)) (node (lf 11342766215) (lf 864776900026302492) (lf 11342766215) (lf 11342766215)) (node (lf 4228341791) (lf 9371909854331165917228) (lf 4228341791) (lf 4228341791)) (node (lf 61029942616135) (lf 8560280116893024223240) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14295670941) (lf 3211601) (lf 14295670941) (lf 14295670941)) (node (lf 12684992653) (lf 123158725263456) (lf 12684992653) (lf 12684992653)) (node (lf 8486430125394151096454) (lf 8486511197877514797142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833839) (lf 8191345237617185357836) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537361549) (lf 117660831580246) (lf 10537361549) (lf 10537361549)) (node (lf 483379) (lf 7895981168451274506268) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 1112492472791433248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991351) (lf 8191093043734633545754) (lf 991351) (lf 991351)))) (node (node (node (lf 1122437) (lf 70927023808577) (lf 891802891542118436) (lf 1122437)) (node (lf 8265006124671624773784) (lf 963877535526600768) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 33539064504365) (lf 9150449844055423057960) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051105) (lf 6493884492663606050824) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 9961448981879698046982) (lf 3326241) (lf 1153030364848586822) (lf 9961448981879698046982)) (node (lf 89464347826477860678582308) (lf 1008893187614048286) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738222010417) (lf 8265006135112823734324) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 84671790792716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429642899) (lf 3391845) (lf 14429642899) (lf 14429642899)) (node (lf 11142328850567662002214) (lf 1117018061578109028) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794253) (lf 16577003528) (lf 1794253) (lf 1794253)) (node (lf 8657952817) (lf 8191048001141289992206) (lf 8657952817) (lf 8657952817))) (node (node (lf 8117414157133615939724) (lf 774704902311346204) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16443220149) (lf 7084360458003596869660) (lf 16443220149) (lf 16443220149)) (node (lf 6241869851) (lf 891811143516471332) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 127553684439066) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 141304359002305) (lf 140749300564016) (lf 13355786375)) (node (lf 55528894308389) (lf 1008922877850550356) (lf 55528894308389) (lf 55528894308389)) (node (lf 95507501207548606221221916) (lf 9150611973642008690728) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010214945) (lf 8117261021547782684680) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 97316511015053) (lf 3391797) (lf 8781695135152958406748) (lf 97316511015053)) (node (lf 128104447385737) (lf 837764098355052588) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557171377) (lf 1008916280579457088) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835915977) (lf 6493992581253686394892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (node (lf 131403384938639) (lf 8265096191712208519192) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 12013633548) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 8117360104038119899150) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326807) (lf 1116999920575774750) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564823) (lf 9298023790048298139676) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 1112510066051481648) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 8191093047033168429088) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 120958896275516) (lf 92919001325703)) (node (lf 125906229469349) (lf 1144039662764933220) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996946589) (lf 900825490133614636) (lf 103915996946589) (lf 103915996946589)) (node (lf 1035953273856082082) (lf 8560081958509419560968) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1269907) (lf 3309885) (lf 1269907) (lf 1269907)) (node (lf 11678351522) (lf 1035926880006225972) (lf 11678351522) (lf 11678351522)) (node (lf 581699) (lf 1035951073020133472) (lf 581699) (lf 581699)) (node (lf 16980418733) (lf 9395896332) (lf 16980418733) (lf 16980418733))) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 106114751783085) (lf 6862945485923151052828) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1112492471583473678) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 999877188910710798) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191210140077751713934) (lf 878297596391964716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120639513) (lf 9298167905236374257692) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344076) (lf 2023504) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 127554087092256) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345000124) (lf 990879885126402080) (lf 155653)) (node (lf 35736342749209) (lf 1026927928967725100) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976408625308) (lf 16577790056) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 110511187370117) (lf 3293449) (lf 8560181066288524214332) (lf 110511187370117)) (node (lf 8412526040113757855906) (lf 1144050657881211000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697964) (lf 1008916279237279788) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1603345245998456868) (lf 120955406614536) (lf 1603345245998456868) (lf 1603345245998456868))) (node (node (lf 10537345171) (lf 3522881) (lf 10537345171) (lf 10537345171)) (node (lf 33538393350181) (lf 1035930178541109306) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027736550504854511682) (lf 1117018065336205412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15302492332) (lf 140746884644876) (lf 15302492332) (lf 15302492332))) (node (node (lf 51129237069837) (lf 107212585435160) (lf 51129237069837) (lf 51129237069837)) (node (lf 106114751766697) (lf 8412471988117571960860) (lf 106114751766697) (lf 106114751766697)) (node (lf 134155184283858) (lf 1112510063769780238) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852433461) (lf 9445723835731228196878) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335431) (lf 9445881521099734106302) (lf 8191147092427720228900) (lf 1335431)) (node (lf 106113677893785) (lf 1135014320561684532) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685107355) (lf 9298194927933650157598) (lf 12685107355) (lf 12685107355)) (node (lf 140202699514015) (lf 140754065293392) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1206988890263601156) (lf 3195163) (lf 140752253354076) (lf 1206988890263601156)) (node (lf 15503581351) (lf 1026906486611935260) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 9372062976718496792620) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118569510) (lf 6493893502061884063756) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 954862087250788484) (lf 3195229) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11879686309) (lf 139651399680126) (lf 11879686309) (lf 11879686309)) (node (lf 13490503816) (lf 9372063005305799114848) (lf 13490503816) (lf 13490503816)) (node (lf 140203773255855) (lf 8781650055176219508748) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121508719730843) (lf 136352529252472) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 5839167513) (lf 98417028759584) (lf 5839167513) (lf 5839167513)) (node (lf 2089207) (lf 8117360110635189665818) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1105927) (lf 70926889590881) (lf 8781641061171104284708) (lf 1105927)) (node (lf 2617548835) (lf 1135014321366990912) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 1026930677478359080) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332689952801) (lf 8190984947447971807240) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 96216999387271) (lf 3408169) (lf 9445804931310846591046) (lf 96216999387271)) (node (lf 97318121824421) (lf 783718703803252776) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 9298023806540972556346) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273498665) (lf 8559982881516640485388) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 1144050654458658936) (lf 16040468655) (lf 16040468655)) (node (lf 1810637) (lf 1071955126732570632) (lf 1810637) (lf 1810637)) (node (lf 8657707057) (lf 720654011073822734) (lf 8657707057) (lf 8657707057))) (node (node (lf 34636831121423) (lf 954870333855924252) (lf 34636831121423) (lf 34636831121423)) (node (lf 516135) (lf 7896044218846057807900) (lf 516135) (lf 516135)) (node (lf 14832853147) (lf 1112510065246175268) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8560181047596826542106) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 141304224751809) (lf 999895880608383024) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 1008923977362178134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187741) (lf 9372080988917983051816) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668572) (lf 720650712538939400) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 97316510998665) (lf 3408183) (lf 97316510998665) (lf 97316510998665)) (node (lf 6789194545579406164104) (lf 1008900884195442732) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197728417) (lf 9298167925027583557696) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108474212521) (lf 7305703363693911605260) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 85232590957989897477251082) (lf 3449251) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35737416622125) (lf 6346391615862070296604) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 98415686582284) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 108861181181966) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076311) (lf 878300894658461736) (lf 122606218076311) (lf 122606218076311)) (node (lf 9076653869361316282518) (lf 1117002669220626460) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 1112497972228702268) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050875) (lf 8117360113933724549152) (lf 17249050875) (lf 17249050875))))) (node (node (node (node (lf 155655) (lf 115457138711704186634616894) (lf 8191345248612301635616) (lf 155655)) (node (lf 53330676293657) (lf 878307492130979886) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 16577839214) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 110512261243017) (lf 3244301) (lf 122059079008326) (lf 110512261243017)) (node (lf 8412526040113757855876) (lf 1143997877900525592) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808193998979228) (lf 1135017068803883052) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443580645) (lf 140746616209416) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295670931) (lf 3227975) (lf 14295670931) (lf 14295670931)) (node (lf 11879686309) (lf 109964048859200) (lf 11879686309) (lf 11879686309)) (node (lf 118211393167559) (lf 9150548947436481200212) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960551) (lf 8560181039900245147660) (lf 7449960551) (lf 7449960551))) (node (node (lf 51131384602653) (lf 107213927612460) (lf 51131384602653) (lf 51131384602653)) (node (lf 7084346957107568115856) (lf 9371702679952213475356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839052823) (lf 1112492472388780058) (lf 5839052823) (lf 5839052823)) (node (lf 16712114357) (lf 87971265249306) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597603) (lf 2105473) (lf 108862657576996) (lf 1597603)) (node (lf 123708011454621) (lf 954870335869190202) (lf 123708011454621) (lf 123708011454621)) (node (lf 16845856923) (lf 7822203205952626606120) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 1112519964743286878) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 95118293082253) (lf 3440927) (lf 130857453863016) (lf 95118293082253)) (node (lf 22542605918217) (lf 1144000076923781148) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325087) (lf 1144024268192858158) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 8117206980551277395980) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5838675991) (lf 3211615) (lf 5838675991) (lf 5838675991)) (node (lf 12684992677) (lf 1144030863249358932) (lf 12684992677) (lf 12684992677)) (node (lf 15570903176) (lf 9372081032898448162936) (lf 15570903176) (lf 15570903176)) (node (lf 139654017433774) (lf 9445804899425009385484) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 103914654638221) (lf 109964250251288) (lf 103914654638221) (lf 103914654638221)) (node (lf 11363716799950966136882) (lf 8264925057125391384604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967253) (lf 1044923081459916832) (lf 8120967253) (lf 8120967253)) (node (lf 113643749955258445950943288) (lf 103364428267546) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4764803079) (lf 70926889394241) (lf 103365904662576) (lf 4764803079)) (node (lf 1368227) (lf 123158724870211) (lf 1368227) (lf 1368227)) (node (lf 35738221912093) (lf 1144024267790204968) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321697) (lf 78074452492296) (lf 6510321697) (lf 6510321697))) (node (node (lf 783713206245908614) (lf 3440943) (lf 1071978764487606352) (lf 783713206245908614)) (node (lf 128104984289447) (lf 1008898685172187176) (lf 128104984289447) (lf 128104984289447)) (node (lf 96718788228420168508112928) (lf 8486457139288823463994) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8121032805) (lf 6936696424625011425292) (lf 8121032805) (lf 8121032805))) (node (node (lf 10268893321) (lf 3375473) (lf 10268893321) (lf 10268893321)) (node (lf 131404458762415) (lf 6346436649659320827928) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 1112473779751305228) (lf 6376005711) (lf 6376005711)) (node (lf 958563) (lf 8117306060842591354894) (lf 958563) (lf 958563))) (node (node (lf 52228882915343) (lf 1116999920441557020) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515687) (lf 9297996768450533867548) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1112519960850972708) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 8191345245313766752282) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1188963496369373188) (lf 1157564759124410560) (lf 8560280138883256778800) (lf 1188963496369373188)) (node (lf 99517413499043) (lf 1035951072684589152) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021021) (lf 7084360466799689891884) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589652128) (lf 738665111048454152) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 792713258540826760) (lf 3309881) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8560118009301034123400) (lf 1144008873016803372) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197630113) (lf 9372081002112122585152) (lf 141300197630113) (lf 141300197630113)) (node (lf 1049465172316979368) (lf 8560081960708442816524) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362477615) (lf 7895918118056491204636) (lf 4362477615) (lf 4362477615)) (node (lf 184724396580942) (lf 1112511163147206668) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 127552879132686) (lf 1728691) (lf 1728691))) (node (node (lf 122606218043535) (lf 963877533915988008) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639449) (lf 8412670146501176623132) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766869) (lf 1112516663926652988) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598973) (lf 103364830920736) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 548883) (lf 141304358985919) (lf 8781650066171335786528) (lf 548883)) (node (lf 88521357631633) (lf 1135014320159031342) (lf 88521357631633) (lf 88521357631633)) (node (lf 1531963) (lf 7084324430306089467934) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 135802974240838) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 7379454317793297612932) (lf 3162383) (lf 14764703824) (lf 7379454317793297612932)) (node (lf 6912598055) (lf 783712106733486108) (lf 6912598055) (lf 6912598055)) (node (lf 4362592287) (lf 9298113870836938735660) (lf 4362592287) (lf 4362592287)) (node (lf 1099005867797004452) (lf 1044909887320621064) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 12147957893) (lf 3195211) (lf 12147957893) (lf 12147957893)) (node (lf 12684992677) (lf 1135012668878323776) (lf 12684992677) (lf 12684992677)) (node (lf 127008023044231) (lf 9298276022413756923988) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927727) (lf 1044912086343876620) (lf 7449927727) (lf 7449927727))) (node (node (lf 88521223397517) (lf 107215269789760) (lf 88521223397517) (lf 88521223397517)) (node (lf 864788446912512144) (lf 7084324429206577840156) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 122609976533143) (lf 1112510064575086618) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547861) (lf 6493992588950267789338) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 70927023841345) (lf 127554355527716) (lf 2483101701)) (node (lf 123708011454609) (lf 1144021520219095098) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738222026797) (lf 7822257249148155150376) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 1153057309863182440) (lf 6510338141) (lf 6510338141))) (node (node (lf 918828892453732493) (lf 3244321) (lf 999907975236288582) (lf 918828892453732493)) (node (lf 31338833158153) (lf 109961767157790) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325151) (lf 7084387492795500675124) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 9445372553860781031436) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268893319) (lf 3342687) (lf 10268893319) (lf 10268893319)) (node (lf 61026184060943) (lf 1135030261064368224) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328519692063621130) (lf 846775145363636232) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449944145) (lf 84671925010446) (lf 7449944145) (lf 7449944145))) (node (node (lf 14832345229) (lf 1035935126880305176) (lf 14832345229) (lf 14832345229)) (node (lf 12416622757) (lf 9297942725255005323292) (lf 12416622757) (lf 12416622757)) (node (lf 1794139) (lf 12013830180) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 10335420442) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 9597689991) (lf 8657838145) (lf 122057602613296) (lf 9597689991)) (node (lf 29140078338083) (lf 138551888470140) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570810925) (lf 9371900844932887904296) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838161) (lf 6936669400828223897608) (lf 8657838161) (lf 8657838161))) (node (node (lf 927837191354310790) (lf 3211569) (lf 1153052355081388112) (lf 927837191354310790)) (node (lf 128104984289445) (lf 1134999474738790440) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691323553) (lf 9298194943326812946490) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835916005) (lf 8191075021639542636556) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416393353) (lf 3359091) (lf 12416393353) (lf 12416393353)) (node (lf 12819226767) (lf 1117002668952191000) (lf 12819226767) (lf 12819226767)) (node (lf 7449731143) (lf 846775145632071692) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 96766553096206) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282395) (lf 963877533244899358) (lf 105014166282395) (lf 105014166282395)) (node (lf 1466535) (lf 7896071240443822080028) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 16577331248) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727731888189) (lf 9445777885523826507802) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 84122371432583) (lf 1157563659344150720) (lf 8781695110963702595632) (lf 84122371432583)) (node (lf 95119098552453) (lf 1035953271707844708) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557073053) (lf 7084387488397454164012) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 96766150443016) (lf 15504023779) (lf 15504023779))) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (node (lf 12550774947) (lf 837768496401563700) (lf 12550774947) (lf 12550774947)) (node (lf 9445602264933595480224) (lf 1117010368754810966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255299691) (lf 8117414146134136815628) (lf 8255299691) (lf 8255299691))) (node (node (lf 981886983952629915) (lf 3473789) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362477609) (lf 9371657643955939688476) (lf 4362477609) (lf 4362477609)) (node (lf 14430134419) (lf 1153057303689166860) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 8117459183229922230286) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140627843104918) (lf 1116999921246863400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120705081) (lf 9371909845535072895004) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218701) (lf 655411) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719037) (lf 10738073632) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204357) (lf 140204578824415) (lf 96768029491236) (lf 1204357)) (node (lf 106113677910161) (lf 109964250480692) (lf 106113677910161) (lf 106113677910161)) (node (lf 11585104751532957909018) (lf 9297942726354516951070) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612375) (lf 1153057307581481030) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 122891) (lf 3293455) (lf 17180917840) (lf 122891)) (node (lf 15503532199) (lf 109961632940060) (lf 15503532199) (lf 15503532199)) (node (lf 8523341883) (lf 9150593961442522431532) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 8560289124092278980616) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14295670917) (lf 3244369) (lf 14295670917) (lf 14295670917)) (node (lf 1548461) (lf 125357748519012) (lf 1548461) (lf 1548461)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324271) (lf 8560280119092047478796) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12684861595) (lf 123154966773827) (lf 12684861595) (lf 12684861595)) (node (lf 417827) (lf 8264916049926136627228) (lf 417827) (lf 417827)) (node (lf 1108007568553853078) (lf 10737836064) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040503) (lf 8781388854094412939290) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074084997) (lf 8658083937) (lf 990882084149657636) (lf 11074084997)) (node (lf 8265006124671624773776) (lf 1008913531800387648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064504349) (lf 9371810772940340330536) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 76974940848136) (lf 6510338129) (lf 6510338129))) (node (node (lf 9961593097067773902854) (lf 3195173) (lf 8560280150977884684358) (lf 9961593097067773902854)) (node (lf 89464347790445215167578120) (lf 1116979578671136798) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738221944865) (lf 9298023803242437673012) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546503) (lf 3457381) (lf 10671546503) (lf 10671546503)) (node (lf 91277957943850287122137102) (lf 1144039659342381156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695939) (lf 98415418146824) (lf 1695939) (lf 1695939)) (node (lf 7449747505) (lf 8559982882616152113166) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302559) (lf 878296495806578716) (lf 1302559) (lf 1302559)) (node (lf 16443154597) (lf 900818891990007836) (lf 16443154597) (lf 16443154597)) (node (lf 6376087579) (lf 90165322604580) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 130852219371546) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 141304358969569) (lf 891809488611885104) (lf 10134610055)) (node (lf 55528894341157) (lf 1035944475614822484) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899919622172) (lf 9150620980841263448104) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 8559982879317617229832) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 88520417992841) (lf 3424565) (lf 9445777921807710224476) (lf 88520417992841)) (node (lf 101716705222793) (lf 864785696119324716) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171361) (lf 1117002671636545600) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835915945) (lf 90169349013516) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 17044376608787) (lf 3252619) (lf 17044376608787) (lf 17044376608787)) (node (lf 131404458745999) (lf 9150539907251877609496) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 9396215820) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 8560081961807954444302) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282383) (lf 1135014319085289502) (lf 105014166282383) (lf 105014166282383)) (node (lf 2023615) (lf 963880281889751068) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 1112519961656279088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020102025499227619388) (lf 9445471644047699640352) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 122058407919676) (lf 110511187370119)) (node (lf 125905424130181) (lf 1117019164512288870) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100905971885) (lf 8265006130714777223212) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 103363220307976) (lf 1876069) (lf 1876069))) (node (node (lf 1728659) (lf 3350935) (lf 1728659) (lf 1728659)) (node (lf 12483674284) (lf 1135006071808557108) (lf 12483674284) (lf 12483674284)) (node (lf 1630403) (lf 1117015866312949856) (lf 1630403) (lf 1630403)) (node (lf 15369609389) (lf 120955675049996) (lf 15369609389) (lf 15369609389))) (node (node (lf 18143888236557) (lf 3408255) (lf 18143888236557) (lf 18143888236557)) (node (lf 97318524526737) (lf 7084306414808068325404) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241820755) (lf 12013649934) (lf 6241820755) (lf 6241820755)) (node (lf 8389566549) (lf 1071934784022380558) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 878300894926897196) (lf 1318945) (lf 1318945)) (node (lf 94300641436780481642561560) (lf 9371954881531346681884) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8265136760400524181660) (lf 16577691740) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549853) (lf 130852622024736) (lf 16980549853) (lf 16980549853)))))) (node (node (node (node (node (lf 286725) (lf 2089087) (lf 999887084515360800) (lf 286725)) (node (lf 53328528793625) (lf 1116999921515298860) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526441) (lf 9298194926834138529820) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 15972810803) (lf 1826911) (lf 1826911))) (node (node (lf 92919001391241) (lf 3326217) (lf 8560280145480326545468) (lf 92919001391241)) (node (lf 8412490009117514285188) (lf 702645114417414168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 1026930677746794540) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15638241507) (lf 122054918258696) (lf 15638241507) (lf 15638241507))) (node (node (lf 12147957907) (lf 3547567) (lf 12147957907) (lf 12147957907)) (node (lf 26941055082509) (lf 1116994971833925690) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664488512300269574) (lf 1117019164847833190) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16913105068) (lf 891789697402585100) (lf 16913105068) (lf 16913105068))) (node (node (lf 51131384569883) (lf 107212853870620) (lf 51131384569883) (lf 51131384569883)) (node (lf 97318390276241) (lf 8486258964412544385052) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 792718200235491354) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 8560289127390813863950) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 8781442902787499622436) (lf 1597575)) (node (lf 123705863938201) (lf 1144021519816441908) (lf 123705863938201) (lf 123705863938201)) (node (lf 16845873339) (lf 9372080983420424912926) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161194702) (lf 1112511168515915868) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1206988891270258698) (lf 3277083) (lf 127558247841886) (lf 1206988891270258698)) (node (lf 15503515783) (lf 1035913685866692636) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 9372080991117006307372) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 78074720927756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 954862087519223940) (lf 3277149) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12685025453) (lf 1008922874427998292) (lf 12685025453) (lf 12685025453)) (node (lf 127556839325832) (lf 9372081019704308629600) (lf 127556839325832) (lf 127556839325832)) (node (lf 139654017630414) (lf 9445732841830971326476) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10805813389) (lf 138551552508028) (lf 10805813389) (lf 10805813389)) (node (lf 1466515) (lf 900815593455075356) (lf 1466515) (lf 1466515)) (node (lf 8120967255) (lf 87968916832288) (lf 8120967255) (lf 8120967255)) (node (lf 2023655) (lf 8191147086930162090010) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1006706695) (lf 70926889590849) (lf 9445723847825856102436) (lf 1006706695)) (node (lf 11208532131) (lf 1144021520621748288) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 1035937876733116456) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 8559919828922833928200) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 96217938927759) (lf 3424553) (lf 999920069864292432) (lf 96217938927759)) (node (lf 92919941079177) (lf 837761899331797032) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241696) (lf 954873084648259642) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032807) (lf 8781343810401557757964) (lf 8121032807) (lf 8121032807))) (node (node (lf 31338296188937) (lf 3539303) (lf 31338296188937) (lf 31338296188937)) (node (lf 97318524477583) (lf 1144052853481914492) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 806222408020246540) (lf 14832738445) (lf 14832738445)) (node (lf 1657395038999347280) (lf 8117288046444081840142) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 52229017165839) (lf 963877533110681628) (lf 52229017165839) (lf 52229017165839)) (node (lf 93696104730989123072213014) (lf 8264979100320919928860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070931) (lf 999897534573559844) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 990876586591518746) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7305658333200028598407) (lf 141304224555201) (lf 1044931877553176624) (lf 7305658333200028598407)) (node (lf 88255274414894044227608580) (lf 1035945575126450262) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472891) (lf 900815594528817196) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095008) (lf 8560009900915381501960) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 97317584773261) (lf 3424567) (lf 97317584773261) (lf 97317584773261)) (node (lf 8560118009301034123428) (lf 1035922481959714860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835670185) (lf 792710505600253964) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 85232590957988797898440714) (lf 3473785) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3288719405) (lf 6420178592157042720796) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 135799081926668) (lf 14966972559) (lf 14966972559)) (node (lf 2056371) (lf 9530114062) (lf 2056371) (lf 2056371))) (node (node (lf 105014032031887) (lf 878304193193394216) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515577) (lf 1135017067730141212) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 990895284127760444) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224768221) (lf 8191147090228696973344) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 286727) (lf 115457138711701987074490430) (lf 8560280130087163756576) (lf 286727)) (node (lf 10625756950164884652056) (lf 109964250431534) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16711622825) (lf 900812295054360606) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 17181335680) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 6198790635083801870468) (lf 3260685) (lf 127556637229126) (lf 6198790635083801870468)) (node (lf 1368103) (lf 711654512695427100) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 1144024268058640428) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 891787498379329544) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537345157) (lf 3260743) (lf 10537345157) (lf 10537345157)) (node (lf 12685025453) (lf 1008911879311720512) (lf 12685025453) (lf 12685025453)) (node (lf 127007486189767) (lf 9150593983432754987092) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735147) (lf 9445624755439914237964) (lf 8523735147) (lf 8523735147))) (node (node (lf 51131384569869) (lf 107214061830190) (lf 51131384569869) (lf 51131384569869)) (node (lf 864788446912544936) (lf 6420241642551826022428) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 12013748250) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 720660608143589402) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 873787397950718084) (lf 70927023841401) (lf 11006509092) (lf 873787397950718084)) (node (lf 106113677861009) (lf 1035935129162006586) (lf 106113677861009) (lf 106113677861009)) (node (lf 9224227824150620029082) (lf 8264925063722461151272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918370892693662) (lf 1153057309192093790) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 774704907479523460) (lf 3490079) (lf 140753058660456) (lf 774704907479523460)) (node (lf 31339370061861) (lf 756691608480841758) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325179) (lf 9150539919346505515054) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 8190993956846249820172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5838725143) (lf 3244383) (lf 5838725143) (lf 5838725143)) (node (lf 11611185293) (lf 1008923973939626070) (lf 11611185293) (lf 11611185293)) (node (lf 745551) (lf 1112466082901360648) (lf 745551) (lf 745551)) (node (lf 1144045712428351662) (lf 6051225688587089690638) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121506840682637) (lf 954870333587488792) (lf 121506840682637) (lf 121506840682637)) (node (lf 11363716797751741530148) (lf 8412499009715336232988) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510256153) (lf 1044923082466983968) (lf 6510256153) (lf 6510256153)) (node (lf 141303956185273) (lf 8117414153830718210074) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1543626759) (lf 8658034785) (lf 108863462883376) (lf 1543626759)) (node (lf 15235080355) (lf 123158725681248) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311917) (lf 8486457129393218813992) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313297) (lf 639585919246123016) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 927828394321764486) (lf 3457327) (lf 1153043558988234832) (lf 927828394321764486)) (node (lf 128104447402121) (lf 1026913083681701928) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421873) (lf 9150539925943575281722) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258153) (lf 87970325725196) (lf 7047258153) (lf 7047258153))) (node (node (lf 88520954929289) (lf 3441009) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403519221903) (lf 900812294651707416) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 1112477078286237708) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 8191093037137563779086) (lf 1007715) (lf 1007715))) (node (node (lf 86441664369572614550798358) (lf 1135014318951071772) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515671) (lf 9371783744745506291740) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 11811577904) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 8560280126788628873242) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1188972292462395396) (lf 9482770506747171569856) (lf 8781641067768174051376) (lf 1188972292462395396)) (node (lf 125905692565667) (lf 1117015865977405536) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557138605) (lf 900818893063749676) (lf 106115557138605) (lf 106115557138605)) (node (lf 1859683) (lf 8117306057544056471560) (lf 1859683) (lf 1859683))) (node (node (lf 792721505079378060) (lf 3359035) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8560118009301034107016) (lf 837765197866680366) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7121298999747529801888) (lf 1117009269243183188) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1117020816129196200) (lf 8781442889593360089100) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 120409073901723) (lf 3391869) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737416605737) (lf 8264852999531353325596) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 1112516660705427468) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 130851414065166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365592719) (lf 1008913530189774888) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120639541) (lf 9150539909450900865052) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 1071960077420576828) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 8117414157129253093408) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 548899) (lf 141304358887647) (lf 9445732852826087604256) (lf 548899)) (node (lf 123705863954589) (lf 1144021519413788718) (lf 123705863954589) (lf 123705863954589)) (node (lf 67624059232283) (lf 7895981169550786134046) (lf 67624059232283) (lf 67624059232283)) (node (lf 140202833862871) (lf 1112516664597741638) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7379454317793767399558) (lf 3211535) (lf 14898937936) (lf 7379454317793767399558)) (node (lf 11342766243) (lf 810733704497758236) (lf 11342766243) (lf 11342766243)) (node (lf 8523358271) (lf 9371900847131911159852) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1071931485487497224) (lf 1892455) (lf 1892455))) (node (node (lf 14295441541) (lf 3244363) (lf 14295441541) (lf 14295441541)) (node (lf 11611185293) (lf 1144019868133081152) (lf 11611185293) (lf 11611185293)) (node (lf 8486466157489772093634) (lf 9372062998708729348180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523735087) (lf 1071933684510752780) (lf 8523735087) (lf 8523735087))) (node (node (lf 103914654638235) (lf 13423370384) (lf 103914654638235) (lf 103914654638235)) (node (lf 864788446778294416) (lf 900814493943431196) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1108007568553951430) (lf 1112511164086730778) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547829) (lf 90170288537626) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 8658083961) (lf 130852890460196) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 109964250579008) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222026781) (lf 9297996775047603634216) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 1153057310265835630) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 918828892453707908) (lf 3277089) (lf 1044943972181082182) (lf 918828892453707908)) (node (lf 57727112224777) (lf 954849992085504030) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 8264979113515059462196) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 5903651734897633214476) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14429659287) (lf 3514795) (lf 14429659287) (lf 14429659287)) (node (lf 61026049777679) (lf 1144037460319125600) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695949) (lf 1112492471180820488) (lf 1695949) (lf 1695949)) (node (lf 7449944113) (lf 693632413309550606) (lf 7449944113) (lf 7449944113))) (node (node (lf 14832607389) (lf 1116999920173121560) (lf 14832607389) (lf 14832607389)) (node (lf 12685058213) (lf 9371729701549977747484) (lf 12685058213) (lf 12685058213)) (node (lf 6376104027) (lf 11006828580) (lf 6376104027) (lf 6376104027)) (node (lf 1121531563521933496) (lf 120956614574106) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10134560903) (lf 141304359002361) (lf 127555160834096) (lf 10134560903)) (node (lf 29140078370853) (lf 139651400097918) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 9298167911833444024360) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510223393) (lf 84671522357256) (lf 6510223393) (lf 6510223393))) (node (node (lf 79724190736521) (lf 3309873) (lf 8560289170271767347292) (lf 79724190736521)) (node (lf 101716168319113) (lf 783720902826508332) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744817) (lf 9298276008120105762874) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659657) (lf 8560009903114404757516) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 101715631349897) (lf 3391859) (lf 101715631349897) (lf 101715631349897)) (node (lf 16040583343) (lf 1144024266716463128) (lf 16040583343) (lf 16040583343)) (node (lf 5302181903) (lf 1112492471449255948) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 7305703364793423233038) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326811) (lf 1008893184392585246) (lf 122606352326811) (lf 122606352326811)) (node (lf 1466519) (lf 8265006121918684200988) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 1112497971423395888) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889361469) (lf 90170691190816) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 92918464454791) (lf 3162371) (lf 108864268189756) (lf 92918464454791)) (node (lf 125905692598437) (lf 1117018065000661092) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472877) (lf 7822257251347178405932) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789603) (lf 792708306576998408) (lf 15369789603) (lf 15369789603))) (node (node (lf 10109185075051814371347) (lf 3195197) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12550791331) (lf 864790094165835828) (lf 12550791331) (lf 12550791331)) (node (lf 9445602264933327044768) (lf 1144031966519083094) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1630370142700265570) (lf 8560136003903971360780) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 981886983818403986) (lf 3539325) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11215908654132681343016) (lf 6346436651858344083484) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569875) (lf 806234502782550030) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8560181040999756775438) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140627843104910) (lf 1135014319756378152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825541145) (lf 8412724189696705167388) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 1466448) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 120957017227296) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 1335429) (lf 140204578824383) (lf 7305703376888051138596) (lf 1335429)) (node (lf 123705863954577) (lf 1026927929504596020) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819341499) (lf 8265006123018195828766) (lf 12819341499) (lf 12819341499)) (node (lf 122610245099679) (lf 122057803939920) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 221195) (lf 3326223) (lf 122060555403356) (lf 221195)) (node (lf 11745419427) (lf 954848892573876252) (lf 11745419427) (lf 11745419427)) (node (lf 4228243487) (lf 9298167914032467279916) (lf 4228243487) (lf 4228243487)) (node (lf 61029808365639) (lf 9445777875628221857800) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 810733705035399300) (lf 3260753) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1417357) (lf 126457260146790) (lf 1417357) (lf 1417357)) (node (lf 8486466157489704943750) (lf 9371954913417183887446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 8781641047976964751372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14832345243) (lf 123158389719136) (lf 14832345243) (lf 14832345243)) (node (lf 417811) (lf 9150359765465805717532) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 12013797408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 96767358402586) (lf 974951) (lf 974951)))) (node (node (node (lf 1155205) (lf 8658083905) (lf 999889283538616356) (lf 1155205)) (node (lf 8265006124671624741008) (lf 1026927930309902400) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570860085) (lf 954873083440300072) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838175) (lf 7305541231908302716936) (lf 8657838175) (lf 8657838175))) (node (node (lf 9961593105863866925062) (lf 3227941) (lf 8560289158177139441734) (lf 9961593105863866925062)) (node (lf 89464347826474012186542088) (lf 1134993977180651550) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 70922862567473) (lf 1144024268595511348) (lf 70922862567473) (lf 70922862567473)) (node (lf 1908841) (lf 693631313797922828) (lf 1908841) (lf 1908841))) (node (node (lf 14429708439) (lf 3539301) (lf 14429708439) (lf 14429708439)) (node (lf 11879702695) (lf 1117019161089736806) (lf 11879702695) (lf 11879702695)) (node (lf 1794255) (lf 135798813491208) (lf 1794255) (lf 1794255)) (node (lf 8657903697) (lf 6493974567954688507918) (lf 8657903697) (lf 8657903697))) (node (node (lf 18144022454287) (lf 878304192388087836) (lf 18144022454287) (lf 18144022454287)) (node (lf 9002857885867424759972) (lf 7084387479601361141788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087323) (lf 98417297195044) (lf 14967087323) (lf 14967087323)) (node (lf 8389615723) (lf 140747824168986) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208351879) (lf 141304358969537) (lf 8117459201921619902512) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 1117009268907638868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95509714830349899516968988) (lf 9298194933431208296488) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 6493974564656153624584) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 97316511015049) (lf 3473717) (lf 9445777922907221852254) (lf 97316511015049)) (node (lf 128105521225897) (lf 109962706681900) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728441) (lf 1135017070146060352) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608430249) (lf 738667310071709708) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 32437673631771) (lf 3375481) (lf 32437673631771) (lf 32437673631771)) (node (lf 8781505959783715618958) (lf 8265105198911463276568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972615) (lf 16577036300) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 103363622961166) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326799) (lf 1144021518340046878) (lf 122606352326799) (lf 122606352326799)) (node (lf 1368215) (lf 1008916278163537948) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 12617932860) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658288700) (lf 96767761055776) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92918464454789) (lf 3178761) (lf 127555966140476) (lf 92918464454789)) (node (lf 125906229502117) (lf 1135033563021803622) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 9150449846254446313516) (lf 139100905971869) (lf 139100905971869)) (node (lf 1603345245998456930) (lf 8117414143935113560072) (lf 1603345245998456930) (lf 1603345245998456930))) (node (node (lf 10403111059) (lf 3375425) (lf 10403111059) (lf 10403111059)) (node (lf 12483657890) (lf 864793392700719162) (lf 12483657890) (lf 12483657890)) (node (lf 1728707) (lf 1135030264822464608) (lf 1728707) (lf 1728707)) (node (lf 16980222125) (lf 122055186694156) (lf 16980222125) (lf 16980222125))) (node (node (lf 33537319477275) (lf 3441023) (lf 33537319477275) (lf 33537319477275)) (node (lf 106114751783081) (lf 900812294920142876) (lf 106114751783081) (lf 106114751783081)) (node (lf 7852499029) (lf 16577052686) (lf 7852499029) (lf 7852499029)) (node (lf 8389566517) (lf 1152999578523009038) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022470681) (lf 878304193461829676) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526453) (lf 9150611967044938924060) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344028) (lf 14899634270) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549821) (lf 140748226822176) (lf 16980549821) (lf 16980549821)))))) (node (node (node (node (node (lf 548869) (lf 70927023726687) (lf 1044923081460154400) (lf 548869)) (node (lf 53328528777241) (lf 1135014320024813612) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526425) (lf 9298275991627431346204) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 15973376110) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 110511187435657) (lf 3178765) (lf 13288210502) (lf 110511187435657)) (node (lf 8412526037914533249156) (lf 109961364504600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401632412) (lf 1035937877001551916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108474425509) (lf 127552476479496) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14295441555) (lf 3162439) (lf 14295441555) (lf 14295441555)) (node (lf 33538393350157) (lf 1135009370343440442) (lf 33538393350157) (lf 33538393350157)) (node (lf 12027736546106338197510) (lf 1144050658216755320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138553767592108) (lf 8117459182130410602508) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 33537319477261) (lf 107212988088350) (lf 33537319477261) (lf 33537319477261)) (node (lf 106114751766673) (lf 9150341751067296202780) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151175) (lf 792718204798894106) (lf 5839151175) (lf 5839151175)) (node (lf 16712114405) (lf 9445777878926756741134) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335443) (lf 9445881518900173848766) (lf 103365099356196) (lf 1335443)) (node (lf 106113677893777) (lf 878307492936286266) (lf 106113677893777) (lf 106113677893777)) (node (lf 138001394393243) (lf 7084324435803647606824) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 1112516666074136668) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9887652997285959254020) (lf 3490077) (lf 130856782774366) (lf 9887652997285959254020)) (node (lf 8486285992611741450374) (lf 1116978479159509020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 9297996778346138517550) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 7305550241306580729868) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 954862087519273092) (lf 3342685) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11879686285) (lf 1035944472192270420) (lf 11879686285) (lf 11879686285)) (node (lf 127556839325832) (lf 9150621013826612281444) (lf 127556839325832) (lf 127556839325832)) (node (lf 139654017630382) (lf 8781695091172493295628) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12684894365) (lf 139651064135806) (lf 12684894365) (lf 12684894365)) (node (lf 1482805) (lf 7822203199355556839452) (lf 1482805) (lf 1482805)) (node (lf 6510272537) (lf 1112510064977739808) (lf 6510272537) (lf 6510272537)) (node (lf 2023639) (lf 8560081968405024210970) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1543577607) (lf 8658067553) (lf 8781650068370359042084) (lf 1543577607)) (node (lf 1351843) (lf 116561655914580) (lf 1351843) (lf 1351843)) (node (lf 35738221977629) (lf 1117002670025932840) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 8781280757807751200776) (lf 6510321745) (lf 6510321745))) (node (node (lf 113810124972175) (lf 3457321) (lf 1153042459476590672) (lf 113810124972175)) (node (lf 128104447402149) (lf 864783497096069160) (lf 128104447402149) (lf 128104447402149)) (node (lf 96718788228421268288176160) (lf 1135017069743407162) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274537) (lf 9445426597056309575692) (lf 7047274537) (lf 7047274537))) (node (node (lf 2214797321) (lf 3441003) (lf 2214797321) (lf 2214797321)) (node (lf 131403519221927) (lf 6346382606463792283672) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679501) (lf 1112467182681440268) (lf 1679501) (lf 1679501)) (node (lf 1657395038999347248) (lf 90169483231246) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 52228882915351) (lf 1008913529384468508) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515699) (lf 8412553052910864777244) (lf 1515699) (lf 1515699)) (node (lf 16846151899) (lf 1071955128611618852) (lf 16846151899) (lf 16846151899)) (node (lf 16980598971) (lf 999883785980477466) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122313) (lf 141303956119745) (lf 1071953475720052784) (lf 1122313)) (node (lf 99517145063587) (lf 1117010368419266646) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 8264925065921484406828) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564941984) (lf 8781370829800298774536) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 97317584773257) (lf 3473719) (lf 97317584773257) (lf 97317584773257)) (node (lf 8560081976655523119240) (lf 1116987275252531244) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197695665) (lf 9298276011418640646208) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425608) (lf 8117360102938608271372) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 85232590957989897410068490) (lf 3187075) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737416622121) (lf 6862900449926877265948) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 990890333708189708) (lf 16040714383) (lf 16040714383)) (node (lf 1859795) (lf 120955809267726) (lf 1859795) (lf 1859795))) (node (node (lf 122606218076303) (lf 878307491728326696) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362543157) (lf 1144024266984898588) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 1112510066856788028) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768189) (lf 8560081971703559094304) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 548871) (lf 141304358985967) (lf 9445723845626832846880) (lf 548871)) (node (lf 10625756967207516225564) (lf 1035935128356700206) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16711622809) (lf 7822176178857304195102) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 17181892736) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 7379382255801213173892) (lf 3293453) (lf 130855172161606) (lf 7379382255801213173892)) (node (lf 3154452519) (lf 756690508969213980) (lf 3154452519) (lf 3154452519)) (node (lf 4362592315) (lf 8486457131592242069548) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644005) (lf 8117459179931387346952) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12147990681) (lf 3342663) (lf 12147990681) (lf 12147990681)) (node (lf 11879686285) (lf 1026926277821235264) (lf 11879686285) (lf 11879686285)) (node (lf 127008023060679) (lf 9150621005030519259220) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960495) (lf 990868890010124300) (lf 7449960495) (lf 7449960495))) (node (node (lf 10478164998020239958042) (lf 107214464483380) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 797232803100295312) (lf 6641602571436743295004) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631447) (lf 98416626106394) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549845) (lf 8117288053041151606810) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1089541) (lf 8658083965) (lf 120957285662756) (lf 1089541)) (node (lf 123705863905425) (lf 1116999922454822970) (lf 123705863905425) (lf 123705863905425)) (node (lf 1548349) (lf 9297942731852075089960) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 1071984266676387944) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 918820095555379332) (lf 3178785) (lf 140753461313646) (lf 918820095555379332)) (node (lf 26940786647049) (lf 783713206245113886) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819226783) (lf 9298194936729743179822) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 8559928838321111941132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (node (lf 12684992653) (lf 1144031962760986710) (lf 12684992653) (lf 12684992653)) (node (lf 876623) (lf 806222407751811080) (lf 876623) (lf 876623)) (node (lf 1144045712428351662) (lf 6493947546356924235790) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 121508719763613) (lf 963877532842246168) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916265447589) (lf 8486285986010308657180) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120868889) (lf 846775147242684452) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315284712) (lf 8560136011600552755226) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2617368583) (lf 8658034753) (lf 11811815472) (lf 2617368583)) (node (lf 1859747) (lf 126457260564582) (lf 1859747) (lf 1859747)) (node (lf 68723839311901) (lf 9150539916047970631720) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555735073) (lf 8559928836122088685576) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 927837190414786694) (lf 3506479) (lf 1071984262045827152) (lf 927837190414786694)) (node (lf 101716705222821) (lf 1035920282936459304) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421857) (lf 9298113878533520130106) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500738601) (lf 720652911562194956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805780617) (lf 3457393) (lf 10805780617) (lf 10805780617)) (node (lf 11745419407) (lf 963880281621315608) (lf 11745419407) (lf 11745419407)) (node (lf 5436465167) (lf 806234502648332300) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 8781388847497343172622) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 878294296917508126) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023609) (lf 900825489059872796) (lf 2023609) (lf 2023609)) (node (lf 9224371956933029675162) (lf 12013928496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1144052860663316666) (lf 9445723842328297963546) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1188972293469052934) (lf 1157564759124213952) (lf 8560289146082511536176) (lf 1188972293469052934)) (node (lf 125906229436579) (lf 1135030264486920288) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557138589) (lf 8264952087519248678956) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483))) (node (node (lf 792721505079378056) (lf 3391803) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11745468579) (lf 109962840899630) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595545776) (lf 1144030867007455316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1117020815994978472) (lf 103363488743436) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3288703017) (lf 8412426952121298173980) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 1071955127001006092) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 140747018862606) (lf 2007157) (lf 2007157))) (node (node (lf 7010483411371519295630) (lf 1026927928699289640) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362543145) (lf 9298113862040845713436) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 13289021510) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050869) (lf 8560136014899087638560) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358887615) (lf 8781695102167609573408) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 878304193998700596) (lf 88521357598865) (lf 88521357598865)) (node (lf 11585104751533025091634) (lf 8264916051025648255006) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025162911) (lf 1071965574978715718) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 7379454317793767399556) (lf 3244303) (lf 15570108496) (lf 7379454317793767399556)) (node (lf 11745435815) (lf 837755302262030364) (lf 11745435815) (lf 11745435815)) (node (lf 4228341807) (lf 8265105209906579554348) (lf 4228341807) (lf 4228341807)) (node (lf 57731273482311) (lf 1152996279988125704) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14295670937) (lf 3178833) (lf 14295670937) (lf 14295670937)) (node (lf 1417381) (lf 117661167124566) (lf 1417381) (lf 1417381)) (node (lf 7896134315035445444742) (lf 9372081013107238862932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324327) (lf 1152998479011381260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 121506840682651) (lf 116561319952468) (lf 121506840682651) (lf 121506840682651)) (node (lf 434227) (lf 7822194192156302082076) (lf 434227) (lf 434227)) (node (lf 1108007568553951382) (lf 1112516661644951578) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 738675006653104154) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9463472261) (lf 70927023808609) (lf 140748495257636) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 954870336271843392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311931) (lf 8265006128515753967656) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 5239505895649074839560) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1171471) (lf 3293473) (lf 1071965570347958342) (lf 1171471)) (node (lf 57727649128457) (lf 963857191340261406) (lf 57727649128457) (lf 57727649128457)) (node (lf 70922862583857) (lf 9297996781644673400884) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076843046387410583718) (lf 6936669403027247153164) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10671546515) (lf 3375461) (lf 10671546515) (lf 10671546515)) (node (lf 61027123585039) (lf 1035953268285292644) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679555) (lf 12013600776) (lf 1679555) (lf 1679555)) (node (lf 8657952849) (lf 8117261024846317568014) (lf 8657952849) (lf 8657952849))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 121508719730829) (lf 121508719730829)) (node (lf 134702859460773) (lf 6862999529118679597084) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255152219) (lf 16577232932) (lf 8255152219) (lf 8255152219)) (node (lf 1153058410315186360) (lf 122056126218266) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 11208302727) (lf 141304359002337) (lf 130853695766576) (lf 11208302727)) (node (lf 55528357437477) (lf 963886881576763476) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570745373) (lf 8486529186987256873000) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838113) (lf 693629114774667272) (lf 8657838113) (lf 8657838113))) (node (node (lf 88520417992845) (lf 3375413) (lf 9445732885811436437596) (lf 88520417992845)) (node (lf 128105521160357) (lf 810742500590780460) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744801) (lf 9372080998813587701818) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659625) (lf 9445453618654073847820) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 828750302635278472) (lf 3424627) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16040452239) (lf 7896161310237346398232) (lf 16040452239) (lf 16040452239)) (node (lf 7449862223) (lf 9395658764) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 792711605111881742) (lf 2007251) (lf 2007251))) (node (node (lf 88521357582479) (lf 1008913529518686238) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564839) (lf 9150449837458353291292) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 98418102501424) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 738678305187987488) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 110510650499207) (lf 3195139) (lf 12617121852) (lf 110510650499207)) (node (lf 99517145063557) (lf 1135032463510175844) (lf 99517145063557) (lf 99517145063557)) (node (lf 139101174472861) (lf 9297996777246626889772) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007331) (lf 8191147077034557440008) (lf 15504007331) (lf 15504007331))) (node (node (lf 1237139) (lf 3277117) (lf 1237139) (lf 1237139)) (node (lf 102266259734690) (lf 109963243552820) (lf 102266259734690) (lf 102266259734690)) (node (lf 9445602263833815416992) (lf 1026943873765376096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16980418765) (lf 108861046964236) (lf 16980418765) (lf 16980418765))) (node (node (lf 981886983952621714) (lf 3359103) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97318524526761) (lf 6420223628153316507676) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 846775145766289422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 990869989521752078) (lf 8121131061) (lf 8121131061))) (node (node (lf 8191210140627843072142) (lf 1144021519011135528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8120639529) (lf 9150593952646429409308) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 974928) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050813) (lf 122056528871456) (lf 17249050813) (lf 17249050813))))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 792723699739787300) (lf 1597573)) (node (lf 123708011454623) (lf 1035935128759353396) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559963) (lf 9150539910550412492830) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 127555362160720) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 3424531) (lf 127558113624156) (lf 1155085)) (node (lf 15503515811) (lf 963856091828633628) (lf 15503515811) (lf 15503515811)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798918) (lf 5682236762817187397644) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 954848893111255172) (lf 3342673) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 103915728511141) (lf 136352864796792) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 9372081014206750490710) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773452495) (lf 9445723834631716569100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 103914386186381) (lf 125357412974692) (lf 103914386186381) (lf 103914386186381)) (node (lf 1482931) (lf 9297933718055750565916) (lf 1482931) (lf 1482931)) (node (lf 6510272597) (lf 10738393120) (lf 6510272597) (lf 6510272597)) (node (lf 974935) (lf 7305703371390492999706) (lf 974935) (lf 974935)))) (node (node (node (lf 11074117765) (lf 70927023611969) (lf 1153011673150914596) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 1035935129564659776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 33539064438813) (lf 963880282695057448) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338081) (lf 630578719991365640) (lf 6510338081) (lf 6510338081))) (node (node (lf 9961593105864873598986) (lf 3309861) (lf 8781650087062056714310) (lf 9961593105864873598986)) (node (lf 89464347826477860678582280) (lf 1144001176435408926) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 70922862567457) (lf 9298167918430513791028) (lf 70922862567457) (lf 70922862567457)) (node (lf 7047274597) (lf 8117261023746805940236) (lf 7047274597) (lf 7047274597))) (node (node (lf 14429642887) (lf 3359079) (lf 14429642887) (lf 14429642887)) (node (lf 12819243183) (lf 1135033559599251558) (lf 12819243183) (lf 12819243183)) (node (lf 1794243) (lf 1112510063367127048) (lf 1794243) (lf 1794243)) (node (lf 8657903665) (lf 6936696425724523053070) (lf 8657903665) (lf 8657903665))) (node (node (lf 52229017165851) (lf 878307490923020316) (lf 52229017165851) (lf 52229017165851)) (node (lf 516153) (lf 900822190524940316) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 90167940087844) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 891797393983979546) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355835527) (lf 141304358772929) (lf 8560181059691454447664) (lf 13355835527)) (node (lf 88255274414894044227608610) (lf 1135023667417153620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557187765) (lf 9298275998224501112872) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490593) (lf 6936696422425988169736) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 97317584773263) (lf 3522869) (lf 9445804950002544263272) (lf 97317584773263)) (node (lf 128104984289417) (lf 954857688666898476) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115557105825) (lf 1144024269400817728) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835899593) (lf 8117306059743079727116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 85231410240267290920763402) (lf 3408249) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1450033) (lf 9150548914451132366872) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 891811141905858572) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 8117414147233648443406) (lf 2023635) (lf 2023635))) (node (node (lf 122608365609119) (lf 878296496611885096) (lf 122608365609119) (lf 122608365609119)) (node (lf 2023591) (lf 1026930676673052700) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 16577429564) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227422780) (lf 7305703374689027883040) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 110510650499205) (lf 3211529) (lf 130854501072956) (lf 110510650499205)) (node (lf 125906229436549) (lf 1144040762276560998) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905906333) (lf 9298023798844391161900) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604255219359170596) (lf 108860778528776) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14161207443) (lf 3408193) (lf 14161207443) (lf 14161207443)) (node (lf 12483674274) (lf 954865385248292922) (lf 12483674274) (lf 12483674274)) (node (lf 1859779) (lf 1144037464077221984) (lf 1859779) (lf 1859779)) (node (lf 16913301708) (lf 127552744914956) (lf 16913301708) (lf 16913301708))) (node (node (lf 51129505521691) (lf 3473791) (lf 51129505521691) (lf 51129505521691)) (node (lf 97318524493969) (lf 7822176177757792567324) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832804051) (lf 98415820800014) (lf 14832804051) (lf 14832804051)) (node (lf 7852564565) (lf 8191345238716696985614) (lf 7852564565) (lf 7852564565))) (node (node (lf 35736342749213) (lf 878307491996762156) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416622761) (lf 9298185919634883772444) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 16577708126) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664395965) (lf 891800692518862880) (lf 139104664395965) (lf 139104664395965)))))))
set_option maxRecDepth 524288 in
private def p39608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19442ef5273874210b2938c3cd09d916663d38598a4df22244b4887f24db051c035526b862a49a612382fc9287258c4a1526787660a02932c56d0ed9498e15b911c92ab25543a75261807a066407c8124a4bf008c142525d80460a0291fc357247d22b649a88aca4b705f475e5249a4921db232bc657041d49660a3806ea4af06fc92ac63f24a7051c10652518bba480649189189103079c900407192b62204037c071000201ba927c3d909d9493631f8c7aa2a704c48a9524b911a22d4108519d8f4e4672924c4ff0a81491e127802ca48b014c06a80cea4870d5c39551b98b7a46e245cc8fb1171466e3d3919aa48312ec107523f85fe008c069523d87fa13b291dc28707660f8a85bd0bf216e155c85950bf8a9a152c85f52398366484291bc5c70a8148d60148540a46717240b95231849e0bfa3f9c65f0fe548be40a872aa42300fc908522d89fe1db2915c027023948a618a9166a44f091c17b5225848e0a0290ec193243a02ba47ac96911e9488e20384eca44318dc2ef521f82a60f8a90ec53902e1486e0a7808ea433008c17f5217803605d247bc94911ed224647d8890a42b050c03552138046033a908c315016922d64a488b4924725a4491520f88260bfc0158540a41b014c078520b8b7a205432d862aa4130d5c8b3520780a60354066520581f2458a901c05301b60332900c0f923ff17240b851fd8062028a8fdc7a70f4618ba8fcc5390a6a47de3d387a30c4947d6123802ca3e71aa439451f185aa024a450c0a1110e22244b38969114221fc0b0800b00d947be06f91ed869a033a8f5c03100d947a608f846f024522964a488a4a3cf091c17f51e58c8e19547fa47f3902a18aa3f3c7e70fe61db28f1c2470509478626b84e907c5477e29b91dd874a0e8c01651db855e09728ecc6470caa402a8ebc35701a547561ab80cea3a7194c85148d5926223528e8d1d123a618ec32390d6a3a7474486386332199474631e86530c9243128e7c01b239b151c05a51cb85c2054c04951c98a8615028e3c1d703b60f8a8e2c29121c118b620581568c5318b429e8628a38704e42cb51738f4612b48b948258f4620928e0c40d05d546fe3dd879b105e1c5440451bd80d6224e449896710f946ee1e683c903f146e632e85fea36f028c2b591b5912223ec48f51b3880604728d8c4a709dd45163d09144a313256c4404977a31225da88dc7a1223545d68ba83aaa35f103c88d44198732057420c51ad873210628d5c97912ed46a63d0840d0f61469e2dd81cb02c146961ec84f4a34708ac27951a1844e13ca8cfd103110d45163729144a33b04f48cdc56d0b314666485895b112d465e4948967122d240e481890512e9236e4b188da91db25e4476519585361ada8c9c6850ed946460fa83aaa2e31e842069170a31f1e8437087b0a31b1e848b8510f89621ca246fc2b9078a443c460487990f2237a1d5c3970755462e3d187c3104146264bc895ca30f460415f48c792a2231a8c2c90112c3258c4b051838f1a200a8c0c8c712a225920fac8d912bd07c60f883d903e945fe3c88802a2fb1e443e18802a2f73f3478d817b201945e63d0878722ee0f2c3d849538f421e2c20187b090f721ec4a9874ea2ef19cc35b517591fe23664b788d8a2e71f2c41248e190f623841e248c592c6231249fc979127d45c63c287b0929f25444a7516f8eca0f8a8b6c3a10f461f2c3b643bd873e0ef28b5c7bf082f0e6420b51698f86208a8b3c24705f1459612282a6a2c7170c0b851618f4e04d42b6859698771e843c38b5a96bb1e845ae44f78f4a0a7c33b86b489e713dc1e484f2987330ec61b88371871457e0ea915d81f205c28adc85f094e20928acc40b05d5455e0d29155807a02ba8a9c4070432055a8a8c4e709aa0f8a8a7c32d0a8e00fc058514d880a0bac8a5c3d709dd45262a2803d036602ba3dbc4090f6d0cee19d83c51196258c472451989f614628a3c7a1228b10343db4b5f96be0f6441351438ea61d8c2c15141864202c289fc79b093e203419d897f119b25444664b61881604d40ab4b5f8f46165c3b1882085db0a6c35c42e785ce0f2c1764b5b881a1ed25accb5916b62d7c2cf8b6096bb103c3da4b5996ae2d742d08b5896af16942d58b56a27b0a8c33986b4a2771e1c3d75139827a188425985970ec62092469c88912d2234a89bc0cd019e0244047813d095e102c87f513586861ca2899c3fd09e144c6446892592922492897c29f053a1ca2896c033056a01b2895c24f0ed944a60a7811c917f24c445f51278b8a1db220fc41f03a605ba892c05122470ccc88c51218b92150245ec035117a028e04c80a2a23f0abc88ec04b00d9446e3c287b2a233026c05e511786222b7288ac341019d444e16f8090a223101c27a490792ce241a887c97911c144361688090a217014405e410d89661f0c0865109910e441e4b38892a20b05341f1510392ce2282880c8a312d2225245ec2611116256c45e410d8f46186442b88248207040c086802c8e5b158c39650ff8f4a0a6c1f150fd895a1f2c21650fb8ace034a87cc26904f600b287bc407045a055a87ac7a30e4243ce15186baa1e31c4c149833898b71afc3668c5aa1df0a6c35a50ed85361b7428786b6a1d71afc337867ea1d304d42cb50e785ba0b2c1f150e580c21472871c3e70862130a870c66f0d41) (ReplayFast.packedGroup 6 0xf8a995c56d0b2d4b9e2ad92e6a65319ec381532781e60592963c5b902c94aae01d80e705a20e3c9558395068e441496353258b6a1772882c15522094c8e2c98140a5f716d497d425384a621d2990c89101414c7e3468702a63b0cc4962531b895249ca98cc611125e24320a6c4eb0cbe0e441ca833f05b605340ec92e2a62f242494580a0a62b1e3c4015313920e21f2988c03f064202b2987c2d901194c3640a8624a6171f34216530987c64c1e09b813b00594c1688380ba914b229444c80baa6070b5c14253018042023a97fc0e122ad4bf63548514a243158c89052fb8c66177297cc05900594bde33d8260a5eb00cc157806ca5e7162443e89070a094bc629a80aea5db00fc97652efa54e0232976c31501594bae18780aca5d300f405652e7808a448a972c18301491a1e1248686a5c713ac073823ca5c306448ae52df8ec6166296ec0e705be0e4a96dc24500594b6619892be930316e40b148f391e62602871c19121c54b5e00e82f88fe717243f952d5902a21ba93bc04124ed4b4e88185b902ca004c47152d18d32141a967c03b05a20232957c4d3255d4b3601880a0a4f7053c93d51f38abe47ca965c33d07c54b2602280baa58f4abc0465279829205441f152758abe145a921c6ab0dd11a1e34386a50cf1482e06f834d0ace03428fac04500d5472e0229118a38b158402f91d4a34f240c3ee51378ac2017c06950e381f2047a870c051217f162428250b78666442a765c1cb12ae318e00580ba96bf1aa428c42db85920b6c1f14b5780a214124bcc56100be03324b7c045110e441c88c496d80b213ec8fa49698ace48fa46fc03111bd259e029913692c7159c93c495b831649d24acc03923951fce2b187f292af02748d349558f3a47124a8c7a316bd251e2d88b568f571e7487046a38f3a1a8a34fc79d0d3d1a863ce86a088370e6420d47998f321eaa405c79b101520363cd880c90131e6c404450989f214220b3c09d02cd057e04e815e82cb02740b24163813a058a281c4f90a05141e27c850682c302740b040bf813602fa1d4c39707510eb61cb83ac8173026c05c40c18136030205dc09b0175141627c85049277123c87140a181320282052c0990149029e04c80a6927306446314905920a42da49ac567248524c62b28eca920b152485f48fb8ac6482a479c90511e522a648288a891cf258c473489f92c6227a07ac96301e9227647d889c91cb25a4472401792d2005a45dc9691175229e49a88a69253254449d491592de2552489c96f12d924464b7893891df25bc47748c992f223221fdc93107f523e649888f89217256c48548e392ce238a43ac96710e923ae4b389288e9f25643a748e792ae1d3a37ac9470de914ce48a853291cb244c29948e3922214ca1fdc8eb07f50f1647383c4913f23941e2487791c60f1207ac89f01e9005e43b801690eb21d400b510b8aaa026c88551af8f4246ba8dfc49f237d46563d29194a38715cc8e151698f4645a28c7c40d231d45e63699178a2ef1e948bb515b8f46456a89cc7a3227144ee3d0913a8f6f1e843db4b5b8f422d6a89ec7a522790bb63d282ec8a3b13ec28e451589f61452872c4fb21c920863d1882090531e8c41448238f46208a2bbc4fd0aed1ed63d087b48f631e843d847af8f421eba413c7a3104d1ece3d087b28d6f1e9435b50f38f4a43ca35dc7a50d751ace3d286b2a1df1e9487746b58f4a1ad235cc7a50d71146e27d851a8a2f13ec28b467989fe19e2876c7a721d943a63d390e88b2b1e9c2ca459d8f4e16722cbc7a70b2d166e3d3859aa523159c94852c5862e459a61dc6e11875445606f894980be158488a492f929224ba961c6b1054d4b0601382f302e94afe1859166a4ef0f8c0a883b302392226051888912d249da95ec55f0a814a062e09280a3eb00ec8fa52bb8a6a14f42fd52b9868a0f8a95bc30b0682459a95ac56725670d3439451ed8ace47b2958c1a9029e08fa957c4e5254d04ae0208284817b014404d84f910fe2254484806b00da02ec05e85050256127414788dea55b1f1c17e52a780aa4a9a955c4d306960e4a954c30f01654a8e07092a2a54f015c1f148dfa3d601ac1fa88dea54b0f14472896311960ce2951c545035a4a8601b80aea53f168c035529d83522a6a442c8fb11094a6e0cb9162812f0b7c04ac0950032025a94cc34305f14a5e02591eaa52b051c3258210a527012c936428b85ae0f8a141c28b003a0a0a948c05d06b2033a947c3ff023907860f083e2a50316fc3b650cb8c7e490285bd0b70aa2154c865525b85c20f8a7c6cf8d030e496a7c6cecf03023e32474c3c5120a23a2451c9691145482618a92089fdb009c0914f898dde1bb433986ba9de715fc3b64ecb8b92079c9404eb79f123b2c75b817f1de53e267c4817b03123eb27c4cfed03063e22946c87f251725a44444de59bca379c1f1528984ea0b9a943c4fd0a814a160189262a1fb0e8487e52838b5a1782940c171004203327e5cfcb1e3206147604fcb830206347e54c6383a2481262fc7c91049228601888a098ab317c62a883718c549fe1a983e2a4fb014c93dc039011949e640b835b0e5549de43f806aa4e3129493881f6885b0e84255842c9d7f012c018926e9d6b3ad40c3817d03163afa7c7c35721f53ad67c7818d030a3ad27c7ced103023e3a93ac52d0faa)) (q (ReplayFast.packedGroup 6 0x10ac41154cfa516441ca6780a0a84f00dca1354df900e184aa6ec40b05d1536e8829348a9b30c7417e54d78ace480aa6ac14f0072134c26f84e527524a9c07b9348a9a700c402291cb017647ac035849d02520d8414788dea9a3054c1d8811ca693039c9a4489b911e226c05194cf800202eaa66c539084605d401382fca997012c28252f1811e024409882daa48b00dc9789244a99303e42118174a84f151ca1354c78ace4912a62c7530f65530e3728b5aa9830a8c35a515b8f8618548ad429d805a477414e83e28f8b1f142a054bf893e2022a5ec01900460a22a5dc35b03b603425afc51f00b22d7aa5cc87110de1e145ad54b78f8246b2a5ac4a124e552ce02f8561019d52c63dd8808a95f1e443e39273079212a496283bca95b465c30754ab8f862092910c5b5244152a62de85630a81529ea3a910a8e5b205439654a58616091c2e185c122ce0bf419f9272a9470c8405a54a18312519ca37549f8fa21c128a0c03f2281526e46388dca86750cc8ae467f8572526c33f549da1d6526e48888c2a9331e648c284c2a92f196c9865495807a06cc05a5493a8ea15aaa48c5c9291f06648ae548da91646d4a37548b806252260c480a0a90f51b42b5530d8ac64c32a42d30510f9520e0c185b90bb9457e0c8915ea9031e84374547f83ba08eaa3ed28b28fa24642b5547d8096221c4458907231214142d3806aa8f713ac1ca54798c9e06f4a3bc54f28e215aaa3ac89d123d51ce0729156a8e3245c88392c8a8df193c2b5546d910a247aa32c54928c9518e3fa85f8a75b152401893ad28c551ae485891aa8d30d342b3929127321c0aa33d1b50141518e025887f1212518aa32c04b0142221c44589072312518e28386c7252d51862dc88e4a417077490548d1a20e23428f8c15323e1517e35683e2a8bb157428c545b8042024aa2cc5c903ed515e0719310a8771e54a1d54558a8e4552a29c0f707c5514601e93c2a89f0364988544d8f8e49caa25c143024551260199404a88f035401e934d8a8e4d32909c0d924255116154838ea4270c3c90941eb83d60332a21c6730ed951060288555017514ce4858532a87f13ec2ae8540a87b22749ed543b84fa0ef29f4c14727d150e619980bea86f0b6414349678ac2016428c89670a2d448e2ad9122a86b0fb43cc44ad8f9612b44115433895605d2a18c9130fb550be0dd820ca7cf071431c93e6a85b4c949ed889d124d50ae0de92c8a7d301149f45429861e02d2a13c0e3284b0c3c05854238b121842a10c67b1179507e0dd915ca83b0e9c12e525b859a496aa0dc0dd0682239aa0cc4fb282f16f48e454158aae238aa09c17b0b7606fc308892b125a228c48581610016141295cc0cd2572033aa08c35906b60f8aa07c31727554df6123937ca4ff0d3c93f540d8b460832a05c1eb03da0f8a95cc4af2571443601d805301ba4432a04c5730b314c9631c9324a80f067407c8174a80b4a4c02592f38aa24bcaa01c87f25164b32a00c0fb27ff16342bb53fd84de00b29fdc1bf27f316ec0b053f7896a0e32968c05b00ba0f8a0f2c55325a107860f281e0a7eb011493753f38b7206f44528160a7e3054c95353ef84960f8a9f6c023050d4fae47088c1057d23364668338a57b13ec95e53e9838a18fc9f3d3db27cb08349f1c8b511314f8601d808f01260b4407653df82960f8a9eec06307c54f6e2ac81c501754f660288555037a05ec884c0bb221202829ebc5430ff6160430053d5856a44729e9c40102ad4f460a391f4a79f12a41ae4b5f8abe2d7a9e1c54727854f3606b9156a79700f405a53c985f2007405a53c7806e038405753c58a8e48429e1c31d0169224e449806ca553151c07292a8a7830c1405153bf849e19e29c7c78b271d025e0738096a61f00ec98753bd867a0be29ddc559039602fa9dcc11d0f2e047a216c7c708594ede0ee856524054ed606d85672522471c90153b381b64ec602991d58ace47529d7c6610bfd47be2b391eea75b4a2c05153ab8a861c0a9d4c11d023e1e5c1de53a7829e4b3a9d2c24f0d254e8e3fa8704a743141c198939f8d2a1ca29cec14f01194dfe2b3868d26fd4e6e1ab82fea73345dc39453978b9a10ac0ba53958ab2472a9c9c3110e054e46973889300d14d4e2ac9352a71f100c3d9538d81f615da9c5c0eb05ce2b229c4c02705094e1e98e9118a6ab0c141579355252d4e162a19372a707441c98e910aa703141c093d19922150486093801b02414dfe343935ea6fb0c5c142537b8b82170c9395379860a0abc9bbd1fd251a47aa9bac31105f14dce3469356a6e3003445e536f8602028a9b6c1d101a54dae94091c8a6d3172c3b653678646478a9b2c0df24160d3494881db03ae471c87384e507254d8e1ab92c4a6c32504488867ea6bf150c37f935d8ff64a1e3f49281250e1db29adc1d125c1484e1a0921305f14d669aa9284a6af0c8c3815355a51a47f29a9c1cb01754d4618b8702a69f151c97f534d863a02c2903c567240d239e18882df071d1bd647386f4962f162458b534ba516029a9a4c2db01194d1e3f7876ca68b150c9a1c7f50dfd4aae19192aaa683225494580a4a67f0114036533d855e4a5a99dc7d10dfd4ce643988710f8620a299bc0cf0426034a99ac4ad0f9620a28c9c68b23254cce33986b4a6632154401532f8a6a1c0a996c0cd00b6) (q (ReplayFast.packedGroup 6 0x15545ab555f8caa051ca8f555d8d221a24940555b862e49a2aacc5432952555e62f8540aaab1a349d0c547065a1c0a96bc051220e241c9d09118a42703641a0921325ae02c2909c5352425554e2a3832f016550f68708051287a243aaa8c5b902fe0582aa7c187014d53ce329856a96af241c883805116ae02ec2c294f2aa9b091caa5c42305f955260258506aa8f15b4aa2c13d0b2d550e3468700aa83177c990d321124d53aea7580a6aa7f07744bc553da33e0282a9dc4d9071954e63fb8700a8c716f432d9462aa6f53ac05255358062547a9eec06127b954ce6868886aa63012447045058aa61412a97c027003a048a7f6c0411fda0a22a96c247051154ae48e856aa6df4a2c9b7552980be158428b5527880e13c2a92c1350b31548e1ec83c902ad117612b825908b948d691a8174aa432a9c54e85a1153d547e022854f2a37521c03553ed80324fb208dc0450235543e55385ab1541543632a856aa9f710cc57a545d8aaa2d5a9a5c54f0ad501c6038888aa5fb072c96452478612029a6c6c1b5024134c630c84b3104d34be2a281b70169342e2cc945d0b2d251e2cb8946971f112c228843f196522264448cf1171e10c45c94cf1911210d421d8c6a988f543c62386c5188931ce191870498d30114a42806c972332143658c888c07152c3014889972231a42238c7290db53ec77147f18fe231fc638843118ed1fc63f88c73087a31aa3f8c437089231a208dc031111101f63fa87f100fa138c439407d9a5e1fc408d807d0b82170c436887309ae33c4a8587931a62342a6a0cf7503963f0a097c133025e00b2698c35124f134be3f8807d0bfa088c439411b8eb20e8c1d082fd02360d5c1a185c30b7a34bc6fa806707aa0f440fc8d7b1b1a37f40e5863b15720c740754d2f8eb20e8408d8357066201f42e185bd029e35046978d3b1a62152c0e5863b292602fa8dec54f2231346e02291bd22312b363688acc8fe301f42df85c30b7a14fc29e87a1081e1fc45a981a9029e05243da90e91a3617f408a8107005a491c9a5806525fa1b7ca8b534b86ae258c68583a107c5491e29e86ab06a21ca268dc7a10a7a218c42a89350e561c941a8834306aa48fc35481f91a36546c11d523f86a20d541f151bb862e1a4a872c6a5277d1fc63f887891d9706a42fe407d835201f2686d103220e1564765486da1fa52d44364d098d0a4a024abd3bb12ae2254001934a96b304e40164b538746093c94042f3848e00ec143411b85e6342a03ec5c10b8614f403e835705e6046c91f87f52a2e4c2c6798d0a823701f418d811a8bd71abc28e42f38a7a1e943d1872e82370d5c2df85c30a7a0be417d80230746093c06790fb04364c2c3fc848b0bfa1e5c940916d0f4221b203ec5c316b201f4179930b09c61fe4245811b248d0bce03e85bd0b862d648dd82fd004e00741239247275101f62f585bd0b862d6403e82f32a1a1fc487285fc85e716f42e18b590bd601f48dd801d04e62d4c17f81f906a20d0c1ea83e105ca1fd4a8b868519e64a0203ed1bb0a7e4c2c255846105e60c4c18681f9047e0f7409d813705c601f401645eb96b2170c2de853f1a1a34242f584ab05e64c1c0fc45eb9a1234345ac950d0fe217ac2fe550d8b8616f429f951f03f20f8409d81371a160bbc01645eb96b2343468485eb21cb43943c48872a1cb170c2de853f09ae07e41f0813b026e00b41778d0b19e6545a684cd0d16b2170c2de853d248e4c2c17e82fb00460e8c127835503f20f8409e92810fe217f43c48d0921ca21cc10d808d0a462d3a923c5c30b7a14fc27187f90916121c2fe839f0f2e12ac0fc83e1027604dc92392809a1b33c45ac85bd0b8600745a981f907c20f5467992810d0a343208dc11b0bf934362de8b590b8600745a981f907c20f5467992810ce614f409e950d0e520d0ca8d823f1a1a2d3c01c852499e71fc43c985fc99e314e49a14b53895e12ac17f4b518f7652c43ee891312f52d3e5a78cf116a216945a94cf18b52169c67d4b4f99e22d3c2d88cf2aa3f0f6c2578d0aaa3b153c05f551b807200f4075550d8d5e43925accb590bfa1604a865519a12a072c7b255178a721bfaa86cb590472170c2e084e3296a13ac26b84e9046e14e4382831d062e542c68583512a1950d63bb9434aa2b21e44ba551392c22532a88c8ed12d5543e36886c71a095436075950b0a721bfca86868525020e9401c93a8aa1b03ac1de853d05ca543402c86930ed219cc1f185190a3a01fc09c811caa1b1a4c29080390ed253faa85c53d2a131e943d18724aa0f00cc99f55058a7202d400e82fcaa07018428c54f980820472918c0f70239440601093a89a3714fc1ea806523b9343629e885d0e49255e9dd910112ad342e17f923107464a02684c72110d12d6611c853d0bd61fc443188590e4a53e44a3cb59128e34242d385a31a19342668585ad1a35251e2d789470b523422a80c0410242047c1cf9452a9ff4a9c04954fda9fa1b343688d02a9fb311c3658c42a9f7162477454f98f4a16fc2de859707aa4a043578594a9ef221c051523f847252d491f5305808a4c1444354f5832a5332a79c1bb0c4d53c60d384e3047153be6318160a9db060c2dc8160a9d744c42ee54e98b72177aa73c5b50a962392a72c0510a0d180e31d856a8bfb17f429c8602a9c7191c2b554e18852) (ReplayFast.packedGroup 6 0x238ab54c5b90b6a3f1ab53c34105f5444e02980dd0072444ab52c3412ac15a8e1cf83a109115a861d283a102e904de09b813129f1435e321865921ad23de0dd88050c25116605388f708b15a7e123931aad3b0b54046569b8b865692a0fc19b283d5a6607c819b00820ed409256978b9a4da2b4ac05301b6449298dc2fd26360be2b49c1e723b55a460d381d12b4d596e2a1965aad1f01041da952cad1b0104144568b83a64b6c93b557d83365334abe56898aca077406856878aca034ab42c3af05055a0e3ca83bcad031d4c3b08692a65b471c996413b869a159c95a91ed0e560e3c1c880d1027612cc20290feacff1e9c09e83e2acfb1fdca5554818f4a5202b3dc6a9256959e61c78391080a0ba2b3bd151071959d617e955b274959ce2a18801035e46e2b00c78d0d2555f607c819b2af9336e09c8cdaab230644ac853f382fe4fcaa09c55128254b4e04e92d2aaeb462cb00549986e65262ab2c1832ae950f62aa943c99e31564ab24b8f971e33c2b38c54928dd51960189464872f00cc1cb41f587da07d2af9c8412be543862aa90e0aa9f00c4aa754d18072534203ec66100f94c8e030932281eb0e7407a5635862e58d2b1cc31b2c7158de2a39636ac131294b0447ab8d7e1eaaabbc0392aed57ae1f695eaaaf300ecabc54e58aaa5392ae9c49b2ba517ae2af85eaa48b035492254af88d252baa5bc49b296d52ee2b394ba8fe707543f949558d862552a4ac54529290ca62a28328abd311c4af4566f826a466a8e1c7a72385463e3c3918eacdb01648924b4596862c544228b44acd7039c26f8394acd3170c95e5667826207daa0cc55d283159962e181970bfd598e251835cacc32464b2fc65526955976400963cacb7200438356598a865712b2bc5b50c21595644388eb0c25594e38a8612aca3465c309564f81f2107c26f819108460c34b0282fd09020bec0e78023003a0ec414e564d8af2591a66dc1350b22336ab25c301253159261a19560ac8f00e40a790e2a21f443c39255e38076578ab22c6730dae43baad3c0f92b4d590e2de96418cba17eaabed5a508461c1438193970b960bf43c6912aa40b0104abe51db833a48121cbc39b072e476ab1fc5492a9158f62e181a30c01107e0ca841eac770c3420e833f05ed58e620e82faac6f0cbc058521b8c7e16242a88610a24b00e490d41e580a215540f29124ac6b00ec16c82472c671a341425631881e1ecab17c54f29c558b6082802c8bcf179c2a0562b8a9618d42b556158a965852b14c04527b5589e2da85dea45b13f49165599ab32222ab12c32d0e0d588e0cc8880ac432a242d48b2cac3f1e243d7559dab3a442ab0ed5cb10f9586e2a4803128fa028aa22c3312889457e2e4915eac331524b0bd1891236538aa9fc04b217d54ae2ee854b124a54aaa38c0df2a7d4c2e2a7947128dd05b60b6930aac2b190c2b5561381f205dab08c54f28dd583e2ac80baa82b16d4a0a560d80a603748f6560b860a029ab04c2192a4d581e24d87c1082e23cc40441f5abd607d4a1a560581f205ba96dc4fb00c64b6a85fc551217d580e072914eac03209c8b984a7090d57fe3918540abfb0d0c95f47dd8f7e1f72afdc7790f7e1f6a75bc78107553ad675a8eb68f570a4c38987aaabf31dcc36795f787ee1e62ae8c49b2ba157d609e81f8a2d723b48b5549987de1b443bb884f293157ce3b886d10f3157c614782b8abdf1df41d555ed92061f6aaf5c777075157a61fe95e78f220ef2af2c8630812446aaf1c2d1050957868d594b0abbf12c441355dd8f76202aaedc1d903be4d22982c54f260a4b32aecc17f2b09575e489895eabab06d433555758b7255d48cf80a48ff31fe42ff55d38f82202aa01c031008a500c03655d18f82182c40555cf8f16100c3da55cd88061e2c1de55cb8aaa4b5a47bc8f71119572628e8520ab8f1fdc38255c590021c12ae1c4fb09fa5492ae0c99d005956fe42a911aa363102442e91b0ab7b0a8c1ae41e5a3320792499c89d126556ee20583e2ab7311cc27955b796ae245aa11c5b5284556d60c480a4a98f0d5ca63415f837a05ec05f88952516228c050800302bd34be18c8d2e865306dc19455b3860e063405253c1806a4f023ffc7ff0ed956c60e58c689127224c97355af82f60282ad6c3b5050556ae87e8628ab53171431255a7884605baad2c19b299154c60239530ab47010491255a180be00b2acfc19922a956761989228a5fb156497e4329807e0ca2993c413264d566e25d929486530ca405a5599a31249628f8c03b23e1565e02c8090ab2b01440f25201a402177a909c30f2425070602681c101755216a42806aab2706ec0a18238ab2303e497085cb22c6336e9dc8583023d20fe41f8cdaa4bf006492f558f804613dc28c53d580664f52ac6c03b26cd562e02c8518ab1319cc359433b89220cea88ec04b223a4c4c0f25587834e08faac2c1bd041e22c445788a3220e02fc05c852d2b07002c0b0558181fa073c0b8557f83164902abec3b5050155ee0d384e3091555e61628245050155de07b814b024555d60c18160aae70b440738394aa9b0cacaa655718d221a243b6556f8aca033210ac229042a25e2ab6c0d3043a033aab5c54d0a96429aab4c5390e05559e1cc849911d155960e28c68aac7159c02f86af0a31558621182faa46b1734213923496af)))) (q (q (ReplayFast.packedGroup 6 0x13acc00c311072953561929538a59f053c96794d4afff092c17f57fd89d60e32bfdc7d50bc55f9e16997e6aff3108c38287fd2ce95fde07c819102395fd628f8516afe74a2c48c950cacc34a2cb3057f181ce5df60a78039012a5df404657ef867e58e2bf6c5c92b495fae9578394840f08041039484afd3569407c93972ad2172c8c957e78d1a4d9abf2c7372101511699f944523951d7e3af8582afc35f8499f57e38b1e189abf0c33105520e32a6fc55b0b76072ca6f57df90de45b424357cba20e5f2a9f8c03901224fc404a53ef807213ec02c808d005a052c0a993eeafbb5f3c1c7839509464544a93572b8d2a5caabedc3e32f920e4cbecc4a70e555f5e6ba910b1b714b5e2aa856325ad5f261a397c889cf139c1c657d583364572be9c7a50f421bb2be8c4e107295f3e1cf83a305015f3627097a4af97476c0dd9440af930d2c1f157c785a25beabe2d10b0e265392be1d0e7071d48ee02097150046016c91d57c182f22202bacc39f2eb149be93780a0af7f2054bdd57bd81464a2c48c8887220e153c94692c9040a4d2abddc3430e555ee694c802321f55ede22f846302395ed64838886af670d0489b516580ba4592bd8c2d32ee95ebe270838caf5b153c48c891712364a2c8839189259a4b240fe91f4af5713841c857a985a200ecb5c57a78a42025296ec4eb25b94ce60c681811f892d6e99c94b916b61d4c41457a585a60e52bc7c1912f1d5a2606f83412d115e8e18f838caf431abc9df579f86860c341c6579d861a4a62a29c2cf0586514abcdc46905f95e6635393beab1b0b44ac65797a7ba164c28e53a781ce4e9a967d2af259d52160229484af2b1e8c393564fab4a14fcb275793804e0074092579185a65beabc7c0f924ed5e3618582fcaf17053c04b5789a9561caabc3c3b327b95e169579572af0719ec9b357818ac644d2946d1fd251a47d21c5c33107155a2e2e19581035201042e192e101f25a2abb9c4df2ee55dfe3d087a310e15df602c8520a46707540ca84232465237e2ad8045110e222c88391890176446446f806aad9f0c7cb67577b88922b5ab36c0e70a3e59b2bbcd69702ed5dde44b890b21c15dd6123830b0255565e28f9596aee70c7c1ca57718306500a796d15f1e591a3e34787910505237e094849d066a237abb7c55f0d5244d2bb6c2a105395d7e02f8516a73f0d5c9cf544baebe06fca2556e5876a5b92a33c17b28cd5dae371852a92d343f44b451c78a3e0b8416691c7019649fcb7e85950eae15b4b879577034e0ef2038c2af00e24f02bb4c04324d94a7eb58804b253d5c1631f9704a81b167ca06576781162a6ab13c6392c4d055602980db02aa4ed28e2c0f123895d961b48ad4ad571544b555763856e4472a9ec17b2a7a5d7abb0c4ff049200b2bafc17b27f55d76386860eaeb725dc404575987fa0f8ababc3a107460bfabaad50b23f55d4e2ab96aaaea303ec2c1574f8aca077406951d783a2475aba6c7210dd15d2e8a19272ae9306ec4bc574787660482ba2d46b217d5d0e3d387a30c5110461d88410ae83158428c89790d5a076c0eb925b220a0252b9fc1952b4d5cf642c9168ae77470c28e415580760554b4e5739894613bab9bc4bd20115cd60dd91daae671e4c2c15731804e53e2b97c4a7104d5cb61ab8728881f055c2078b1eae570cc439357298a2e1474354852aae4f521c94957258d621472b91c52b0a3123de2b38357126a23dc069572180125052b8fc17d0421399e39d8e66ae3b190c30951e3807e0c548f1571b90361f3ab8cc02705111b0e36193618cde4d84350544b841a03cca2557178ace1e8c3d283570e5d486e2da921aae03054cb8040fd81fa00b2b8ac39f07460a1ab89c3a5073e048ab88c64f20d15c3e01c814b01ee047ab86c0531f1d5c2e16a82c507c55c262c0876cae0f066c0ba57058b125412b81c36d06c630b2b80c3b329f15bee12396faadff00b407b927eadfb052c07b8140adf70c4c90256f9837e5bcab7bc64323b1517e28f895928be1462933c03b05aa499ab7ac02705015a3e189968eade705f4920435b86b644dab63c5612d8d5bc68e1802caddb104c4c053c98b725bb218cc815126906de2a281b706324f22b77c3b5090548e62a29238addb05fc2ee56eb89821914107428b858e0a2ab74c5c30c0145963559164aa0b06fc2dd8610a42f0c64211819f299a541490b80b4adcf03e40cc811eadcb03e40cd94f8ad570274b5556138b92584ab71c423090d5b868e1896cadbf0664b0256698a8a59a2b6ec187041d501e2e19406adb71944b6cc4bf041d5b5e029803b23b90d261a480d1094a0e429fec27f27f94e2600d938896730e7c1d18288966f2cdc3628b38adab061c0c6900283d7016c0f556d38b72060c2ef56cf876a069cb6756d189f614944ca56cf89be122ab66c5390e095b2e02e92b8ad93037c02f897903ae4ae2b63c7a50f4e017c28e417383a205cab5fc3230d1a0b4ca408283073e5afab62c56d0b055b0e26f84eb21015afe06f932f2d7e0d141a4932d2d83139416e8394ad7f037c06780d1071e016c0ed90e68ecb053c93e413b81be0d34b4494bb0ace1cac09d83910eca13ac41256bd8c6a193480a56bb8f4a1472b5cc52101215ade1929658ad6b062499256b38a6a1c12b58c55329955abe2b2834d245d5ab62a596ab8b76) (q (ReplayFast.packedGroup 6 0x357c21d986f1b3a12ec1d183a105fe0cc4c30955b06be0f441e384ed31161da41e987d10df223441ab86bb15ea029444788d511f20dd439d87410552350c6e38e2f08ba1bac51e8077161d2bd6c40986f0e7635ba468d88130de0d7c1cf80ed15ea2c3c6ba80a51a9e351412c910b11a20dd26bac88f110e235447c910706ea1174beb4d5f887661bc6ce84bb07460e8417f833130c2556c1af83d1078e13b4c459881073e357c6dc8187014a223c46a83750e760aa470b835701da6214c3f86f9161d10eec378d9d097661841af83d1078e13b4c408d750876615c078443b8ac213ec1d0839f310a2bd457e89790dfa10ec2a0985f0bda05ac0dc4d7589f661841d183a105fe556c1e883c709da0f4c1cf80ed06ba621457a8afd0abe1be437e843b0a822c3cc2f85ed0372615c890816b05c62ac4c3f8d75038a3712c45c30130c162262de8600b10f0c6cc30588587420e7cc41caf515fa10f45894d439a860abc6e3588187460e84a6c587f958e096457a54cf9232533c48b5445813e153c033803101d25eb4a22856b040e4b32c3ec0312f7961ee0c380a4b0f361d448b9610b0ef00dc97c5875a20e440c631545987a20f541d083a502de5164b5058739092083ac38c30f292961be6e7986d87460e84c35c31105f94436185910ca88b00c42a788871116441c8c49444b0d30e84aad510d85a24432c1ac5493069619e2a192bca4df00c4a9e817b001649bac32c66516314be61d183a509f64be2c2bc4fb00b2615ac31c0d522a945d61f3843122ea24ea5ecc7590ed6160a0d1cbd9087a2ef203fc1a330b101de03b807f23b961861d183a105f9617e1d0839f152e2a542188a98b0bb0cbc8e6585b80e6055ac2cc5c32d41615e01c91dcb0ab047c2008124b0a70c94169868d2a8611f414158518d164daab78c05f0ac213ecb78575f856a01bab78d75f2b1e5bc2b83c17b1f55109e07c84272e0d60de0a3948b031260dac27c1e72f656136439886f0f5a20641f1584ba4aa4252c1bc64b111a22d4c1b820cb0931e543b6583783765eca863d0c70c724332c0bc1bb24a91c2e90997b701ba1c2c73057e58e663fe2385d7e52f6e154c27c9837302e61241808ecd01320d04ab08ff51f1616e40c192cd110e241c471870b2c7d6126b0d8eccb06f5adcc0bd7e52f6e3b34b0d92b71fd60c247ea57e5a56e5edcc0b8fd6af6f484cbf297b70aa60374c1b92b71c7639a47419839806a5282bf2d7b701ba60e4bf297f38e663a1abf2c0dd2f6e60e49c297f3308e6124b5b83010a861c143fa97e4b0930c2473457f381ba5edcc1c98492fe65adc73d57f38aa6061cbf980a4b0935edcc23c0dd1c7534263458d08b0735edcc1bd2b7306d0bb6176958909ee0a12bdbd2133072154cbdb983530815edec1c8553306a012c2a99847064a5e44b5b8edb1df600cca37891b231201ac036814305520d04b53941b071a009c00e97b6b08f35646ae804b0aa63bbcc228efb0c9e062ca3789171236247c483918911725ac42c28341256e5a9ca0d83111db6009c011824b006601ac036814305520e3425a820f0376034c0a0932f2d66454434587c7100561162a183110e0a1fd4c21c7371e0561063998efeb07f05ec7da5839a56e60e2c1ec53d0c0160ee01883b50082012c94b806b0552050c915d22b240960e6c0b902cb06f0374c0b8e6ab06b00c4b9357cd863e5f32c19d47d014560c63fa8700b05f1594a0b56ad8c865ab2c16c41302ed60aeb5b8feaae4f1954b9358298a8e5092c0bd2131fe6605c77c582783ce584ac0bc0dd1d0200cc949940510fe4254945948b21265a4c7d9817b302e029a88ec03322395a9619296a4b04b03e4b83511d856a4472299c4f90b6a14cca9f542f8c6250ba15cc3f705715f4694589190c055a9e18896a6af57060492356ad8b7606fc0bd80990aae54f40508013110e23acb56870d0c25491e01a9246ac1b0c4417d56018e16140aa82d7f3014542fe29a93a2940727ec12c8a02925b04d42cd41618b1206fca8285bb02fa24ac49688a3121642fc0b041eb8aca07aa6a4cd4b1a920f8aa0dc34126e9444e27f85370e0a5804381510d80765f3a824c64f0c6a3b4a644cef502fa3b52643c5ed0e0d32162758661047d319619297d0929304f428e47ff864a5eaa360c6930f2a1e4ca9740dd81ba2524360941b0a411d7639e90488d830d0488986c10602037402980cf221a5d5c3ff87510eba1a4c99746c181ba52cc889960d304a0bb406e8053019e1594886960d06225a9cbab87ff18ca321c99a87510eba1e84646869319121c7464286c11c61609602980dd012200749ba52f18c2e165a3ffc05301ba032c18896a705f212ac00e92f08fdb1fb43ff50d78c9e435a862c651218945be3ad916e9e8b069c1da84809e7f3cfc7a281871ebd608e2bf80fb023d60863c985830ece1a4a32bc4bf0cad5a2e0d4968ab03f51640ba581d8e7a4202c0dc2cf05860f8a631c1bd18c65542bf8c2d12fe1606658f86cb16355fe6a7a97f90e05605e18496b720ed60562a4856aa17f002c85f5813853a0a841f15811a67e0cc41549808b01f245ca79580d83063432c05d2ad26352eee2248bbab0130e34119838eb00f1e14401580586221c12b35c2df064a59aab20c5bd0352590279fc189031a3cfa910c7d5244151f62a4947cb007) (ReplayFast.packedGroup 6 0xe4a62cc6c718b1640e0e281bd1fa1315e36886c50d96315ac80c7c1101163fe36d9194b0f31c248794c71929e25fa0d8c1b118e157ee1eb83c905c53f6eaaa8fdaaa37153cc3c5511a88251d4c0a53cb83b2077cb85531780624c5ca72525782fe495a8d6c5c330cd464601e81b327854616025951a98e3151c9e54c6ba45e060ca99444f889e31ac22b8451197531ae2278c7f08aa31aa227c44b089e111c6384903909210dc26189032bf532ce3df87db0fc354448d647df87fe579a265c7df0e921f82263c39f07fe0f8a1dfc4cb077e131a64cc453088232ca64bc777232250d260cc4c3230a50d260acc15192e305c3068c9e982b326460a860718313266304860b193132de219844d088a32dac7ec05131f75854a3a93dab1b3151cc6c58f980be52ccba780f0a23f00cc88f58f7855e0adc8194ced8b3e33b2c5ac83931694ebe2a193aeaf6f07ecbdb5165858e4592bdcc3572f715aae27c96aaadef07ecb7b56bd8c9e5af294bd6c7252d259e6ba8966b1bb1a24c6e543381f250caa1bc49b286d354e01d8d52b11b151cc4654018b8a5002bc6c2472f195d562b19754adfb0154b7e476581b61d92af9c3232a8550261fb95f2827304e4a044da380ee368a05ec5550179228604e88a0a7eb4fd4a4553e982f24fa2c7ad28b1232538ac79c1cb0b7618ec98c58f1806251f496657278a925c9aa47c1bb291d63be07281a5007a4baac76c60920f563ae02888150ac64e06395872506621a549c058ab8a9e62aac74c55100965d1631d9744b1cf156404d910711c6003c9ed58e5812a4c049d48271023952ee94894bb2659517e02c945ea7a3554400193d0a36b46d4b1741e983d210a4b0958e386ae079cb4358e1a2be3eaac6fc3112799626e48c989b122d61463429850b1bb09243578678b1b71fd4b6693aeaa0f0abca8357c3a3da016c1a683492f8551a68f6805f28d163462b398d0b1b30c740588541003a05b417e551b8a92546ac6bc725221e317ac6ac4c12101634e209955ab1a347541ab8023004a1504068816d05fd50e62ad9438b19f5cd4a4255038b2e145a995c5152a064caab24c30d2c914c0600d9300a4d30c4c93458cd829e069c11a58cb831a491ac64d19928b9631e2da8589318b201430758c38b7218ccc60c1cb263162fe0dd92e0b17b3e7482981cb1ea533b62d28cecb177008c00e8090b16f213cc5b58b9906a20f44178ce6b16f2124695483190623382c5ac82d106e338ac59c37d080a5ce2c58cef700a23a92c57c547278d62b601c9590a85b5ad40c4942d124e00044489488884f17342135745ae8a15aac55c63b0ad651ac87053af8fea4eba9e3c193278d62a6b6685fea90f1954a43926cb14f1724bea58a5a516625aa1fc5c9287d4f2e19793cab14700f4c50c1a52785627e00d93c2b13b5bcc45888af3137228c8838c62b133016428c96450121625e44a89092f89237e443910725ce237ac4ac031251648babdfc5632f7d624e058801d26354b5632f92d4a88717142e38563102a1c1438187250fde510ac48c4fb311f14844ca588d865e571a30fc61f0e5562160c192ccb0ff1534a71585f8cf60c6c3805859911a22d4bebc63f2df15ef601880a6a8c7150ca31568780a65a1a33bc29f0cee1adab94c1bd28815bfe12396fea63315642c4931928b95c4e14f802cad9310243c38bbd90ce1eca5dcc2312a4e13cc2519523010e0e3a15ec3a929360af25dbcbb7060e0c148134bb7a0960c2480d4b8fad661caa3afc7510ebd22264448b8f177a2edc2198bb8977b111421c8bbcac1f583cb648ce1107a348ab64c83b10a633a2b07c84f109a20d4672413380820ed414440cd826204cc06655a1a3a22cb459885a11649554e4168b12a9470d5c8f9519d8b7a4c348ce88faa88b033c25780cca86f1f0420b53cd8a864e8a9cdc1a501dd4a5e2b096c8a45f060c050520d83020c1c05351298062511418097bc9c5f1524a464e17807e528a6f7c0452c1d37b63c487b2958f2b1c1b58ac29bc314e46bdc4a709421f3a6acc05f0ac214623b5c76b31023562054c3d3078e3674054868d05d523460d593c48ed7622c1d0955b11a11d663ac876b073e0e942c1812491a336cc468986e9abf153c8e548d1806a028c44591890e76381c6f08d5f1a6e0abc99f88d11af5357e03b87590ed600e42c18d5e9bc301dc1cf83a5035237846f4c039225137862a180350ed60f5469b82af267e01b494b8d7b008637bc2b384fb2952165cb944dc78ac648ba6e2c32305a61a3414140a987460e7c8a7832d278a02a41444db987460e7c02082869b5f151c9e64d9d87460e7c01f832d05012c3e1958b0e9aef06acaa94d7587460e9427d95a09adf065cc2c4d678a8652a26afc14f2e25354e1d1839f0d1a50da6a7d1191a8b441c6a1c91729c534ce36286d1159d2c3e1d0839f100206bc2444af5963a1c4459148d187460e849cd4077b10e01da3b4c08100f200b222ec56721f64834068443b828e2a2203bd88130de0e8c1d0955b05fe0cc403b8d531b5e4f0444391070e8237a421d873b1bda0d5c6bb910b239637845af8d328877153c2a68d7706ae37b203bcd9d31020f4c1e883c707aa0e8403b818702fa062c6a494071acd01dec378d9d09760e8c1d082ff06be0f441e384ed310201dcc4280ed06ae61bc39d8e0680ef))) (q (ReplayFast.packedGroup 6 0x5d84b1684fb0d6d2b462888b37167a34ca288cb370a222cf45688bf2967b128c3d282a32eb12b462888b370d7a10041cf8c5715a21b1c59e4c578f4a5f2489e41ef98ae07ba68ec4a509a6581475a451181a22e4428892268d7308c40ab4511966e340c5c886bd08020e7c135827d14ea53f45f987a514c258b403d85110d7201942b397da966f2e4416893d3172209e41c48d0308020e7c26990ff166d340e5c880d11a060df41c1826705ed341635f86cb1a09346604390f69a072e4402097831721316e5be86cf17c5310e0a7852a972310041de87550ea25734b4186bd01a2310cbac84a717220c0462d8bf3322e1ad2676c82d2101316e20083bd0eaa5734b4186bd07120ba462d808b19da340668186c51a0133b635f8b1c97231004ae696830d7a33b41c182e901162e4262dd0ef18b61ada676c4a708020ef43aa95cd2d061af45f986b70d6a316e2af97ba98b305ec5484c438802041408995cd2d060344621897714c22fca62bd81f02dd298614f8a60988700ac6218c4586fa0bfa621cbf30546305601582fe97e7315c62d8c591a4d034625080d108020ef43a994b5021e57a4b418bf309da0864a8b915c97e7128420080d1077a1d44bac824b067a4dd25b6c5d90bae2962530c2a52c5920362ec85d716491c763bc871d26c11c5e38b880d0d8e3402406cc430e2f1afc3668c448a670fdc40640d18802128406884ed048e0c2c29993bd22dd14ce20084a101a213b42998a6109420344a938b6d0e2e100408b84ed021e196c0ab945708b24afc1c087a116e71e9ca904b6d8802128412383bb0a660e7c916962d254e454a38bc4a101a21004276810f0a661c5c70b944f23f207da38bc1170942034420084ed021e14cc0b68b6d0f461e841ef87a7048e1c5ca5a952708b2506c43481f70dee47dca1f853b2c5a019403d8bdd19da2f6a5b6d2bb23ee298695f834103ed1c5e276830b0256563431645338a66100425080d109da091c18593bc8a67100425080d109da549cbac916f296a043c8ed915d061614e42e498e51c2e11643d187a716d637fa22cc4591a9a35a40c58d5488b311646f381871b4d11660c4818d1b3103462508247046208b410c8223022604141dd80d10e2e2db45b9853316d61164bac92ed1ad5116608b823104323b2c111822d08b252d43e392ed1e322984c99993094c3271cc9c962c8e2f1284ba18d8325b65d62299c0d1022e08c410c8ecb0776053c0828113044608b420084a1048e2db45b98bf32eb245bca5a915d243a14f429f85391ad235acb1686330a6625e49628d5509420bc460a84570e2e54241ae471789d60d0c6b988031ae2201c69245338c6634b43d280651ac263442c485511ae2347468c8a610e2e14ca5f9c14f022608b4123831705f20a5c15082852c5a1a34b68445987be0eec1cf915d0a7e1f342e58d792c5a1db413e82a5277d034608b823104323b2c0a781050226088c11682470286027c69a80d11a7e4b6c6c18459031a06047e5915d0a7e35e45f9962c9b07457c6c192df2969360e8af95aa88b3053c69a80d1082612d41d38d8308b200c47424d83822e08c4116821904463b2c69a80d11a7e091c18082f905422614b164d798a7e58b415091669a7f1284bac87a70f425d0c712818d2a41034669a81170462086476583bb029e088c11684a1048e050c3028b6d16e62dac0c681811af25d6469f8d930062457429e8de3182a0bc4068928d1b05378e3d0818d060e376427595a09af32dac0c0818d020a044c96d99391af12fce1dd839f04fa2fca6bcd62d0a7e45747e0858913312fce18083df00ba0a945f987cd22ba396408d8f3697e752d48ae93bf26d12dce250839f0f4643f43e599292eb248b4178992f2c592db6111821909421e9cc95975896d72dac5b68bf10c1a2fea5b6c60b0c122fca5b5cb6d16d6181c5b94d35a0ee045c11882191d96053c0828113045a128420081431bc625e496d97591bca34d46bc86472a69378e08b823104323b2c0a784010942091c0a1993b2eb2379469a8de30c8e00c48c2593f806246dac9ec27d0dd10d1602e8345019564ee118822d326a64e615092c49d97476c76599378f8e52d2c9ac1050226045cb1695c1132e570c2cf8998b267174c54e593195522ca42ea8b32b25f008415281710a7a17243949334b25b143c2cc592b8226041496d859d0ec615c48ae94b4b25312841fe839f0f464cd4bac824b247e0be2c93d3fd2d056496200839f07c60a6414a962d822658b24bbc29912ed639643296ccb15b053cc56528f812a4c0494798e4af5b00c4bd653f580624fd2c91c035236d594e0e285b50a9e193c44a892b2ca602fac90c59303d2517a941c5b925065b4ac8fc1a12785647618b955b048e1c0c38286910d12602c3e3922d0eda172c2a0538180a215549c0591b8f5e44ec3c286fea497522c0c4924aab7700dc06a80b0819b159c0299291011e0244a2280cd2b7564668b98726b22f0d0c17d591584e21f7a4bbc2950059203638a8835093e1e644bb880cb2270a5c1ae59118ace1502c87c6610fea17f238dc71b2c0d50c63bb943504cb50c44af425f8fde1a2c3804069806601a2002c265000a097ac86c7cd263505862a88160b21713ec2935909997e10c46714c258ece1d842e74c1b98361c5461259078ece1d542c15905a972) (q (ReplayFast.packedGroup 6 0x41da622c179022e10045fcc5fd23ce579a5dec6090c162cba5dcc9c501a21004bac875116e7479c1de49c581a2100425197590ea2556c1de4527843212940f9445989460a84bac408381a2020c0118c451a7e020c200807b02ae13ac9c784d301a25e341cf9683077a1d44bac93dd054a149a041c0d108022ee43a8840101a2020c5b981568107034408781050802271429a8d3f1a320e7c3a892b90a22020c3c8878b0eae14e422c808b177a43a46bc8acd22a22fe46b64bbd8c4e18ac2cc84a727dd2ee6bc683bc96e7134c6bc97588a23086468140838a2213544e28537080234fc59b8105324e1ae4041808b1a3214d45b9838f1ca62cf43d394812b912dce28889c50a6e100469f8b372c5a03441cf826b077a1d446c14511938a14dc2008d3f0462043c35c808b1a3214d422c8511271e549c33584a70be62ee474e90ad177a2a9a4e2c401138a0ef43a880d1073e2dcc6c1d1511af30cf4bff4d3380c6157cb924b73ac1210044e283bd0eae045caf495cd0226043c22c8d3f0a2234645b98d33177a35e42699523011642b4acb95251ada19a4c44866a9af3116408789c52b9a57a45b98d3f1a662ef4b048401077a1d5c3a89683020a044ca9397590462053c6b695c3325a14ac4bb86e89adb2dac31490a89a6710044e283bd0ea61d44b4195cd1a7e0e7c2538acd1046549c62190e724852ef64208d8296e734fc68c89c52b9a043c22c8aa6938b11640878bbd271e2dcc4e28d3296e734fc68c810f08b2045c54e49c588b2043c4e28d3f0b562dcc4e28459021e43dc5504b73810e2a824e2cbbd271e100408b8459021e0eec4e28d3f04621ae459b8087011658b4089811704d609145b997dc977b100408b8459021e0eec4e28d3f09d6055c03d8d6c938b270cae189c50b42167c4e58bbd138d35b6123962c9a6734fc6998d35845a2a9a293c6e90a4d34ce2008157010e2a9a3efc0dd1ed511666998d350fbe05e469f80d108020e7c0829605280e05d410c8d030a7a14fc2e485cb08b203740f090e914c2017428e85249a6734d4699817901a2362c11680d9020a340cb024d358fbe34cc0bc85111ada362c1168d791a6935b63ef8d331a7e144464484d3045a044c082814f3216394c6f58d97030235b2729c4012eb26494bb6838e9bcb3b0c77a81851e35364e0c381811f15362e08980ac9a93091414247df8fbe10046a4868d2d0517ee29b853f0bf534760bf8f308fbf34cc0bc80d1022e10041cf838905a61f7c16f83bd0d72044c3a885fd015a34748734d499a660e7ca408d490dd25734095938f048a45426a4cd331a7e2cf468c838e9a6705e469f811708020e1c1c18d330462134ca1d8d8b1a9217f4621814f2bca52046f24d8b89a634fc2009311077a57340a787511bca310a6a4c401287603442888d3f1a66134c10c84eb1d960e0c0a7938f1b16394c6a481851ad2379478d4d4988023b0c6c98d489ca734fc2888d551dea3796bac8d938dd21ab42914d8b9a6603441c384d304323b2c0a783010286364c0c681831b16394cbac8031068a4a347984d939a6603441c384d304323b2c0a783010802050c6f281811b263964bac8031068a4a3479b4de59bca39f41a28031251a3d7a765c1792c0934ce0bc80d11a6614e4765810502e93b2e765830f1d693b2e69985370a6a05e469f8511022e10042a28c891d3a17f4af3826b2c5a01ec0ab4e9d87060e1c69f8401073e1ae459b80392b2e58b4082826b324e0ef4ae694810eaa1ba412597db0d7534ce1c38179022e3b2c69991551d6a180429f83871d9634cc1c181791a7e144408b8401073e17f42de86b9166e4a84b168105191209acc9394812b9a19a474e86e89a6705e408b96e902f20344200839f020a455468e84591a665d62765c4010646579a74eca6122a1379e0c0818d1f9934ceb028175043234cc6814d3f8a22034408b84011bce1e443c58795021e34fca038d791d3a3b2a220ca91152e11045544ecb8e020e1c54d4e9d8bfa08c464486ef05be055a712ce25160e10fc5744e2588ae110c56c4e179f1a41da6bcd149070e525269fc0d11a7e0e1c1c082fa9a7f379c3ca810f0f161d4428880d1073e35e426982192c0a385c69f8a9a9c2f439c3774d799d3a043c08281131bce1e543c587910ea214440688401073e35e426a8e1702ad35e6a938ecb07061bbc1879527094e12d40a18d1d17f238946bc4e9d9bce1e54089810f0f161d44068839f1d3a1bbc1c190e71d9702b468e8a9a9d3b043c08992eb0a2208c4087810501a210040ab8e2581ba340cb028c891535385e16d93f09bcf10041de80d12ab52cb659a8b2d0c1a2ae26f1d5e510ce17f2644cde319123b0a6f1cde31f5e061c7c84de3830205ec7f74da79f7241f40c08efe9b331e843d188689b07301c41a8c0a97f32fe4423882f17f52fe6603884d17f134d669a8fef1f5e05fc8424d359a6a3e440c2900c9af3406486d8e9d1e52492c32790d09a7f3ee484f818520f934d60c5817d1f99144635e95cf0a2134ce29e96ca97c32df44e086c714c22f825c8cbe5177e11045ca451181a22e442888381070e489a696c6b10abe2b343954d279a4e1b443628b849a4f2e1c3638c029a0712940f74b3780f61ae2568c5770f9e1db2566c7a3094e5d62288cad117222cdc1c78d0304fa2b342884c57820a) (ReplayFast.packedGroup 6 0x2b4433b84f70a1a1caa20dc869188613ca135c07b021e18a44e280830802579c336839908362fd44e28629021e01ec20095e701060e64135841b82261af4133915900f2022c62b8c4484d727145dc8629021e01ec20095e7010619b41cc94fd04d612945668d190a662a9a1ccc6bd04f2349c8bb86731a5a1ad2135c4012bce01ec08786291772129424689c5159a045c1cc874904d61dd45f586d104f22dfa135cb7118122ec45fe860b287609e441d871510162e745c3897f06ca0a3c466407b880201ec3c8826b10c61eca135c08300f619b420d810f0c522ee4252848d07b6271456680d1073e143c3b9882b23c21d9c3cd826b226e03b23cdc40102ae045c0438073010a1e6c076968708ba44dc0698f89257647648644767822e1d9a470c715297d1e6e5e28b2d17f51dce041807b0cda143c0878629022e13cc1168767954216ac54e466d84622194279450f8c52043c0418bf70a1e20ac69a84f28a1f18a45dc84a5021e2b3406889c500f6020c5e484012bce489c5b88c090c161004af38251022e64540e3822d16d10e663b9877f17d9071e4708a9c80f701ec56681c701060e640a7886909e50e6608781170c522ee4200815721ee135c5b3426b8c0a24b45b5407b88022eac087862917720f6c56680d1022e0e7c3c595cd04d61ecc8f0815715a201cc03d8a9a838f10045d5943b0836043c3148bb9094a12344e28acd0106034408b823109e620ac4338be9038e2e9c5b28bb517622eb43bf839916ee57dc4ae91ab2bba52c4302860d0e121c445d48baf21d224b43b3850f0dde1ad21ccc2712bf6021454941c78802045c246943b17d219b45e38b6f18022fac5fe8545038e2e0c13895fb01162f7a0e3c7bf0732071a336c401022e1234a1d8be90f362f343dd866c8f371de408b84010f7e19b4604879b17160a3c1fb95f706d2259446382bf00ce055a3cdc2712bf60214555466d8ef21c548df897b12fa25fc48889131286253c3ec87ab0e8e0da454f866d16fe1e6c54e4a9f954e2f6c5c3466d8ba216840ab86650cfa5a1c33680ed153e2a3c55290ed15352fa65e58c0b17662fbc5ff8c070f821dfc38a880912fa2584afb8b8902ae022c5f24be398e21d1a5edc08501e12eae06889c505f51e6e04281568bf71b7cae745458eea1dec603441b821e106c2a2822d2291151620d8083022e13cc6f18401083627143148d010a8a020c279882b292a50ec8a485fb022e2ee4252848d159a03445d5865b10ca055c68c8b730c02021403994fd0dde1cac2df92450a7e58b45f190e92b1e1e6c6a0858917b52f8e3cd901132063e125d5c5fd178a2fecc8a8b2d8f822eaa2fdc41b022e100431885fd0bf64524a4a95e7045a09acc2d962c8837100420d810f16592eae5fd8bab17d22fdc5c087750e2a5d6c5e1c6d12bed2da65b88c0917622e1cae88715051e0da44be913f118a02dc15d806701dd14ce5498aab1b062a3c55186cb0a65106e3148083022e106c2798231045a088c5b3ca9d271e543a470c5ab154d106e3148bb9094a043c6f5841b0f372da40438a8c8837043c6f589c50c52106c54980871749106e56686291772043c62d8deb01a21234252882b16ce044c5e180ad2ece0e64087882b08020c541de95cd0ede2aa45478aab154e1efc0e3c28f0f360fdcafb895d11da46ac470841b038e57725e1cacd0c520e7c5dc83db23c2043c62d8deb01a2271424684a5020a20ac5b38401010a021c0398c15324e478c0878401077a57343ab876f17ce2f0c302860d0c1619948748bf09787574c4be896116fa57dc5f14b6796ce2f2c5e681130802394ca1d8bc7062a0ef4ae6875717922f0caee897d12c257e45bc808b177d2f0e302860d21d22f0a729c0ad010e2efa6f5c39f17720f6c8f093d298b710041cf8bb907b647840ab86bd0802043c31480832b9e37acb4182e518b6021c5518aa70d9e2a3a6f5c6bd2b9e2ee41ed810f0802045c3148acd01a237aca1d827104d62b4403d8c5a9bd7043c35e95cf022604143148401016a02b429b8085010e01ccc938c5a9b2f009c17f4d01821e34026c5c6390c6a3f826c1caa1151a182c5554d059fea190c8494c5b98b62f7a5facbf717ea1b3c5c04d0181a22ee425296048c532ee425280d102f258143144c459a0a3402314c40101a2020c4e28629046213cc4328c4505f650ec676c5470dfd311675a934528762fe62a1870496e714d4c1e462982f22ee425289c501a2045c20086292c0a2dcc5fc8eb496e72dcc06880830c5213cc4e28acd05f60c546224ad187760414089839f2c5a5d8429f95c315a13116ae68868956b311455a8ff502fa3ed2622d0791f5605fc7f54b7382f21004596d3c52bcd2ad60c581851f1520360bc880d326118a60688acd138a2ee4252822d09ae31149c781792c0a045c59686292b862ef45b98ab519da360c8bf87630f8a15742cc4d83965235e62d58b4099db33b42218aff0b562c12676c5d721023eb4421815d16092dce314938f16022cc459a8b730c56171c8bf8b33088633b25b9c4010aba54943ab8b72977b14d429c862a965b05e4b028b2d28aa35b2596cab721d21d5c3b18803165a2c045928ab9166605742ec84431f592cb655a860b168616ac5954ab5956a2afe2d58aba956f2cb45de8abf0c0e2ada6b6cfcb20f534fe840907b0c82))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc236880b022e20ac42f82f712e225ac4b9896111da253c24b82a9099617ec3df9409082e2ec459e8d270a4d17ee03d882b022e202c2378471180e27145f7452786de50246018c090e221d1a265cb9d28122e7a24bc96b11da100403d842f08e2117c237880b022e20ac42f82f70a4e100403d846f046225fc0ab808515350bde5e58bcd17822f243dd85450fb625c44b0940916f225fc5df40739056202c03d846f08be11c4217862900e60bdc5e58bc909962de217bc07b09a211b422f82f7092d149ea1b8b8a892f01cc314885f1056045c405807b08de11c42178497170e2e145bf8b8b17121dd43f0449780e6217c4158117101601ec2378471085e125c2a28bed0ee62fba24bc497178625744af91ab12261f746028c0b0e22126cc8044979806301c3f08c08882f125c20b44cb8996502224fc36f0da20fdc4e2895d12ca2324463849f194e2cf46698291057e019c35c449f86de1c54147849f0671093603d8471085e126c3e08419296e574c40481590c0a149c60d8b3d0e22308a039c5fb00e60dbc03d846d09a2138422f824d1bb21e6a4e2c7751785185e3e088ed23561064a5b95d30c2e30823b9c07b105610bc3b887dd12e225845e145fb8c52217c4158117101601ec22f8471085e17ec6278c531866314424d877116a21c4438a8c4d167a30aa314c07300f61344270829908da11bc22f840104f209343b980850c5125fe04586b88bf701cc03d84d109c208c4236846f08be10040ab83b5049a17ec68c8629815a1ad4bac8dc31bb20c146b445fb80f610bc238845f101609346248c3110be20ac3bd87bf0fba25ac47691ab083217ec6308c11296e574c30bc1590c0a149a2fdc2310b42303461f86170cc9132eaeb84ca80e701cc126c07b08da5962039c07b076a0414089885f09a208c408b880b05321e54236845f08e210bc20081570bf6021c04280730c521bb46238e27049a1a4a2fdc5fb13162b9c56f892d0b421e9c570480b80f61e84236845f10164e3a221c4431df525d62538824925b128c22c829c922314dc38248a9894e217427a449980761262056c03701590bde3d28b3d2eb20a7c17b480d860a40ca405c4d10f351f8624d871116a11e6e35a97588ee71ad417140d1959a0344bac47678ece1ad4566476788e221a238ed825084e4da235ac24b05f919b60de94ce8c5301ec1dc81050226117c238839f0f4a5d6414f86290f9e48b453046298a7e00b22fdc5fb15aa125c56c45fb95aa2ba45738aeb0e2a1dc44178b508baf13d4299c4a305f5093627f839f2eb24a9c126802c8a1f08c49e94499858a3522068d74301a10a8601b91cc838f45ec0e38ec303123e420e3c2a122f503463d087a7156e365471681c701a1110ec1f8ff4854305fc0c18ed4853301ec238846d0e010a5671c8eeb056a3b620e3c1c7052a0574550884315510a5658388431601071e55c8843157903465538b0502ba2aea041cbbd0e0d01ee041840100f60f5c2768231045a034414a829932690346200808300f6034408b81c72bce044c08283d709da09142778863045a08c415082fe883726341b4898885430f5c1ef82a12b820a744cb826b8b56268a0e3c1c70802020c03d83d709da088c10c822d0462034408b85fd04d657348d8960508361264287880d0885143e12283df05422b42221c50f08863eb40ae8aaf06d22ab2287cac506d22bb224cc401010601ec1eb84ed048a088c11881170bfa08b41ef80d12096110c5688459054a1c9c4068b0915da1c54836441b8802020c03d83d709da034410c82230462045c2fe81c7045a2c1c20d99310931106e200808300f60f5c276826b2b9a0914116841b15a51266287815d1579106e08281130802020c03d83d709da08b41ef89a5005a0da422c8af084d709ac20d8401010601ec1eb84ed045a03445828401010601ec1eb84ed045a08c406885ab1601106e1358401010601ec1eb84ed0462071c277882b043208b429985d90ef6110c20d89751152175a20cc4990831175e0fd818f02ba2afc55c45338802020c03d83d709da08b41188b3304d6020c200807b07ae13b41168d788a1f58147d1426b8802020c03d83d709da08b408b8b290802020c03d83d709da088c11881170bfa08b459281c70802020c03d83d709da088c10c80d1022e175c1358c1f199a057422196051f5909ae0e385d70802020c03d83d709de20ac276821901a2045c3b8826b0a1e1b24299844320960adc0a78e7c8a67045c5158a611995143e116882b0bae1dc4afb895f12262bfc20dc4430fb909ae6078c330932057422187bf0fc21f720e3c26b010601ec20083d709da08b41118231022e071c550426b84d61004041807b07ae13bc2768223045a0a341ef80d1022e57348d8886304a20914ae7841b15a2116428785fb15522a4c5558aa30e3a2a92287c6eb2876143220dc24507be0a94568426b8802020c03d83d709da088c0a786bd2b9e2f84693990b14c101ee03d86bd2b9e01ec08781050c52020c20d826a8a1b2df45c88ba5172a0d84825441b8d7a10041729159010201e4045826707332704016426b80f6043c31489c5080209ac1cc968284d718a4087807b1a4e1af44e2840104d60ef43aa86b51a5a1ada135c629021e01eca7e8d2704d601ec35e8bb907b62714566808301a2045c200841b166e) (q (ReplayFast.packedGroup 6 0x5fea341c57f0b024922340c6810e961a0a5d5cbad17552fb62a185672a1248b4940991097d72ea4c884aa7954e4b125f4c7f7076a0cacabd4be18656596a5efc68d27552f6e20e9278979b153cc914bc98c8e153c8db4bc7957255c23fcc6610ff12f165e093ae9787138c96a4bc19a124d125dfc31b2cb12ee63d387a50a292ed618d91c91752596a5d9d593017521166918d25108a33925d8c3cd079207da5d7c6f70a812eb65d68c7f105a31f25d6c839106632825d5cca5190221146514ba98a7a61425d3c7f706361c125d2c5bd0cb646742fc4b9f803e00a42038122973b0ff42028286972300ac5c5c4a109460bfa5c4cb6f065e24425c3c5370e052e16195813297072dbc3824b7f8f1e160a5bcc7e30fde48b25b8c84114812dbe3f587fd24592dae125834f05f12da618e856706ae0be417d80230056034c0b68ac496cf0c742a38707278a4b14aad835316cb06643b34b59855e00cc4494b5181ae35da59fc547007a0664acf8b2701dd2cf61eb83c905d52cde8b3837f2df5187630e954485730a3c1b482b8965b153c05d94752c212ca6491949f0bbd2c9e19391cc961300ccb934b07809601b4363963e960b18d42da952a9603158c83d4aff867e4dd2578c61306622bb6402872a95c3016428f809295bf0c4485f91c895ab06949084ad386ae63e230dc5710c36173a568d80b0e092b360cc9450958b151c2a0482390ba208a55fc405052e0b8a553c297154e0baa55ec13f2df92ae6212926895570c1455c8aaa955f03ec5574abb8b1a147255ccff31faa1a3455bc7411ff12abe02081b5076a15fc0924aab860a2aac7ea471d88460bf4127871c95570c1cb478fea954f0f241ae4aa580c61ac428c4aa186622a7e18e82f8953b572ca7b4a938cf64d12449c0451125298632391b69457159cbe149c5808a44b24bfc04b2c3a01b24bdc52b2a5125de3a0903292e719946e3866a92df2a3c1b98a988be70104b7f45e78be6179a4b5c4b10f8652ac8b48d67100524b642a94aa925310243d849138812219c6f648f3894e317a477c0412b992306257930890171df422483a8825704acae647e18f1258c223ec47d22fd1f761cf807908da0f741f09279244504fe09f8b588f3704bc03c4773925223723b3c46b28991ae68c587048d6b2004c544531823e048c1da81b88a5f1624298852f0c761ad4497975c8d6b1624297890d2c0118a627592d48c2f06ec32b45fb8be2160a2ecc5ef0b05175e3be91748a8b1dac6fa4533aeee4f6a293c5b50c6a5502288d8b9316e33aa287c05f0ac25c8a268c76b1c2113364b791fc899730e462a8833108a212c691449f80625d8a24dc6392cad125e483959488df0e7c1d28de8882f23fc1df42f787da325a14cc76b1bad0a3688391bc82af0cc48de40d195f610c4583407b8c9a19447f9407980f243dc039c0790802055c03d84e3099e0864039846d08de117c23896050d6a034203cc14f00f109367f28d8b1fc501e6039807b00f2202c236845f0ecd01e603d83b500f1044e3e7922c80f31004082811300f2202c03d846d08be11c41cf85d7099a093414686ed2fa65d6448892a72e250a3603d845f080211c4237846d101601cc03c8117022604142eb80dd0a22021c1c782fd0bfa00ac49687a72e865682126c07b05321e549d2846d0103117c17e407985321e5403d846d08be11c42008279020a1c1403c80810a6e00b4299867509ea0b7c349407380f608c4039846d2cb219aa056c4a3070213d2039c231022e202c03d846d08be20ac270885f00e60bdc12685d9015a0a343d28417185232546488c75191e502424d87112bc2257220bc5d908da117c238842f093e132cb6698251b110a36056807305ee09342ec885f00f61344270882b0462045c405846d08be10bcbac828d0a1e019c20b849f0996125c6198ccd28120fdc3689186892f149c3b88d15092e52dc68788ef167a25ec8df8cac8a4f1efc3ed8cb312e2126c4b08d152812314a265c17f030606c4764449f86de0d946298c3318562cf4b0387111899105e6148c95192250243dd877104c902b6118840102ae100403d84d1073e43fc03982f7049a176408b8085164e01ec237846d010a0414089840112fe134403982f7049a217c4158231022e117c238842f015a5d644888976815b02b42ec84171656331424bc49b0e2252dc47994b0882f05fc0c18d4c849b217c03d84d11056045c22f8471085e10041cf824d199e345c20b8c5121fe34443889606882f01ec21784710462045c41582f7049a117c667885f1a2e185c460880b1a2611b464984d108020dbc1fb86d102ae019c15f828d05225d643d28d10849b217c03d882b101611b422f84710802093463b8cd519ae105c24f8c34882f01ec238845f049a10044bf8cc6849b217c03d84d1101611c41268d2b082e5d643d385a11a3d105e03d846d08be1ad2126c2f710be01ec26884e1105610bc126895d2c0e202c03d84710e2a1c4420b89c519622cf46944417853201ec2388401082e32bc62e8279052e0b8c0428b3e882f0e7c59e90ff185d093647691ab04990bde24b840100f610bc238845f08de202c08b882b10be0bdc2658c0b082e25742fd8b8912fe2f9220bc7c1093623b48d5841710122ecc3888b3d1809132e3df87db0a8a1dc45f64497880201ec217847108be) (ReplayFast.packedGroup 6 0x30d661a909a98ab0714884439989f6424466789bb0a7e14ec7fe909b0a9219542b58919122e4a2c883839901ba3dbca1e94412e5242a40dd8fbd18aa476c335439993763ff4102802b003e009401484fb20b24f0481b8d07240a1a0c16c8521149a57541cc4d07a10230bcc3d4d01a32a2682428c40510a133d627e84fb134616c42d289832a4a26623f6d1992e511a0e4ff8f031c1e26ec7fe8e0d0a7e14dc29d818902f633d48518fbd0d061fb4b1e4cf593fe3c0c4dd8ffd0a6e14ec0bc817b246a3ef2102c31b040933be88389072f89335e0188d1a99a71b1436389f2998b0a6c35d4ad593421c444d34205840a2b54662831120b12b564dd8ffc840b26ec7fe909b199e26ec4ff9081060213ec0c380a525162464669905909e612ec4c980f10e762b5406289d1040a60541ab90c2840b081451a808713512b5625d8ad51325334e18080a5110e241c29d84fb01ba424474597b72c7e42bc34a92b2999f27fc7814cc5a10227fc4dd835f097613cc076899295ab28d404489e706d2282a4ffcad513fe0c9c0d88e211c4614dc27f802b0a761c0c382878d250e4ab440149ff863a416456a8e211c4626ec80485370a7606c484084f3097627fc1818cc495ab26ec00f8ad520b260a45939427064e03647fe8e8b1ede52540cc90a328f23ef24fdc9fb13fe10e450c49fb886610c44fd4cb1948226a42d48a3895ab32c439d8ad50e820d7c4dd807709f62e2484084f3199e12ec4c98a3519a614948198089065a279c66ac36f13fd334e4dd835f00ee1cec56a8b8909e642043a08ccf097628d418e85370e0627fc371836f13cd333e7ed901899630c746584ccd931e10c44c84cb18e762b544dd807719613326ae589169963094429b802b09fa444c655c7030e0a4ab48c94ad58a7632c2550c53b323926ee84d8cc920b22a844dd8f6f0e764d8c85749bb999a2b546648cab016e03ac7818aa11c1e383400f8029029e4ee4a7c922d076a4e5c8408c2f1f7a060418b89ba999b2b546648f03154213ec848853f0a6e14ec0bc8ccd000606440d381a91f7a30bc85180a5110e441c881910b258e0cc49074ccd9e0613ec84880a119974e0c4434ad5954214dc56a4aa19992416427d9091195600ac81b8ccb1e06035c0708f6f1d16014497a887d220e2a848854ccba06e332482c84fb212232ac9aa93c11d16221c06d91071ede42dc857853b2b95332665580e501be3c0c7b78cc9206e383c27d90911c1a14ec5c1908117de221c94595cb312e42ba664d09b0a6e4dcc8568733196757f48574cab99925b4429b8cab20b232cc9b99036996732cc7818e0f195661bc82c8b8321020c24188898a9993007c0128cab20b2332466590ac999332ac82c909b30de1af439990af0a76542427f801f004a13ecb5c92ab232a33225c1c537064a2e0a665c2df2739332639483772225331e35e988e998b647481f4cb39956416429b801f284932ae655853722ae3c0a656c4fb00ce32b2658d5091c6932ae6558caf89f632b629189949957426cc488995003e009427d90910a92053c0468983261e1b9481b89a3006a0c142d891b6994f13ec2904ca58e821cec86f4ca3a1a21cd48694ca1856e224a64dca4d0b3e16b4524ca492b8626aa3f6c4ff09fa383470787ec94bb296452e8c9789fa13ec2d885a5135a549452b426b84d6570264ac14b2645324e16d967699230f348d24bcb80b25fd20d1c1a3086211245e54c8f8cba4ac2640c64d2ff531fe2a88051038a02ec63ed3e3248131de31f816098eb17e408c85fe98e30484ba8811c98c301041da832b034e48aa62ec68d1dfd316e3a18f2898af1a24348868d23761c1262ad5b72695314e5948918874b0e94080957098a313ac0744c4f8e7a4162626c2a322ee1c92625c7a50f42311a624c8631251310e2e39570986330c45644c3fb0c24a0261cc8df259930ae6158c9f106a326a61acf031d1651948484c33963a1b1c5644c318da22c7a617d081060e4162615c83b109a328a614d7651581308e1eb86b7221d30866cb8174981f0fbc8d3848c980f17dc98a4b55845a488a55fc3c907960f1c1e783cd29b5025616a803b012a62ec200828081fb015407e48ff8ade160a428c4a306fa13d21d4c77d04aa0ea4a4d8c068eef0df455f477387521dcc87544c591b20eb2246c84906e6130a223c13d25e1105e10e8b22841345ac4ae41079a0e041c65e8cff181e33fc2d5811719dd041e6838cff020e16ac67741079a0e33fc66f88510b622d54223877707e6041c08883ab17ce23641048416820f341c66f8cff0b622d54223877707e60eac46c88ff020e08240888be6820f337c2d88b55088e21441f984c5091a12442478cab19920e84083840b18960bc41b68c8c888f111c5f385b10b562d540888cee983f11ecc8a4c1b80724a3a608c405070613ba607c5b116a93036111922298171b2c12d81f4820f29542d585b10b4a33bc5aa8cf52cde1e9c09a856d022a041c9ee83e32e26342a604c3fd08da13b2603c3612be130162de85fe98074f7428e4c01a5a2034a5ffc3eb2bdd2ff620487b297ef08b48884bf587fa11b42774073829201ca151c72505461caa5f8d7bb09ed2fbe01a830901451c3633b86b709fe00b205fc5b50a9e026c327965329ce1c3c38680bf1266184a5d6c491051e0fbc9f5474b8ca2))) (q (ReplayFast.packedGroup 6 0x348c10284ff09f61be451e83690e720b0450582510d0224dc49f8955147e43d468343c187ce04346918a1907d20f0437c8a3d075b09643c08681127a21e41d643c18a6e1bfc1f3820509fe27fc3c38b9123750b0610284ff0a760e7cae689ff16e21be468787a326bd08965cf8537044a1bfa15dc2c107820aea112cb9f07c2374c6e783e7021a0aa4102853709fe00ac00f853b26ba2dbc1128a3d143a406c143917f0f86341e9c78b70943b094412c8d0f1431280e501825504ae2872112c3e11b9e374c5b784f30a7614dc27f935d040a35ec20483fd04492e7e1f08dd31b9e348c82a802b09fa464c5cf86f925592e7e10283e71a460f8482a8b911a0e373c6e984fd232614dc3828a4d2d922e7a683c3e11b9e348c82a8dd309fa464c10285370dbe1c146678b9f87c2081429b853b173e13ccadc8fdd065e48d47708f9d02f6341a5cfc23313752e4651a86df13fd0f9e69183e1040a12d41f38b9120aa2e7c1f38cab8a6e1bfa5cfc9ff0dbe21245294b9186e60432258c01f0052048a1f3c3e1040a0f9c258839f0f222e445cf922d0f8632aa5cfcdd3097a377a5c8c02b142311ecbcd44b187ce081425884b50a8a2dbc3d18b7093db27b45b78dd31a720abc6db44b1821a0f8410284b114220dcc8254a1187ce0f84102853709fe14ec5c884bd1ba64d74112d05109fa19245bf801f09fa00a427d8123024a54941128a6d14ba27ce2d08a6293db373c69b82af1b6512c66e784bd1bb904364f9810d07cf1e143d0853709fe007c27e853b0052446c9c791af078e4d742c18122821b12c44f9810d173e348c102853709fe13ec50889ed21ea1c0c37482f1183e213c53a8a7b145e288433783e708621e0468b49ed840a27b45b84a1193da08145b889f30df22e7c34584ff005613f48b682fc896327b44f389f3040a12c468f8b70896327b44f989e7021a081425894ab1422290468fc40d2235284627e884d1476185451c85a1146e17663c785d893e727b45cf820513e6364c4ff49f393da362c102410d93da04344f3820500565d5c17f8d4d1a3e284442789f29a3f34b41024a118f4214dc27f853b0f8e4d74c03410d973e13fc015853b2eae0bfc6a6810d0f421b846c9935f0f8e601a086cd4d00560bfc4f68b9f040a13fc27e810d14822dc487e917322da538468f878f109a28dc51d86151b1104365cf89ed142208145b88d4d00560bfc1f0820521fa538468f853f109e214c1b58a6d209604349708b909423353401582ff040a14ec505883d142a43f4a708729109e1b6c5084d938a6e1b8437f4b91897a12fc7ee49ed87c200ac4f684051a922e446b4c31b1221347e29b853b0e521b5c37f4b9193da10141f0802b1722344e2778c2388ca11d417e49ed93da27dc6118205106a57944f949ed93da308c1f087a3094e13bc5b7847530c127b66118b9f07c2081400f802509f60f3c1e38409080e2dbc4f984f3106a21344fb89ed1a2608cc377808d0a45308e1f0820513ea2104417884713e627dc4f684091ad222a25cfc20518462e7c68f8409080a35066a089f49a3f08144ff8d1f1b17279c696c84913e92e7e6118d2d1a460f8482a8e011c06081429b84ff003e14ec014935d16de41f425e873921561c943e1917f262a2e7c4f3840b0245345e33e893d10f20eaa611cc231a2d360e3e3917e9847081469183e120aa38047018b6f20fa12f429d853709fe4d748c68d8314821ce45b8884d21561f0c51d8c23104a4c5430a8a371b13168451c4d8387c235ee0158d49ae7235242774d17840a14dc68b870513fe2e441f08d79863613ba6bbd8b3258935a611989889a9b00ac18d82f89a93128417f4d2d89fe13ec8ca86b7079634b44fa82051a2e350642089f29a5b1a5469183e120aa3804701820516de350483e84bd1a59350627f84fb0f4a1adc5b78d358796452a696c4ff09f628fc8ca89e69a5718542ca4a7394f61b2c5394c2389fe14ec27d8c229a5308c408e4d23840a0f8439f873d209d347e2068d169a371e8c3e1922c90170f9c40549c78ba6271a68acbb71dde3b841818eda8d3313ec6f886991c1530d627d90750d3241fa550c7870d250f861af986f0a6e081461a8d150622444c68d83e11541346e70187311c15346650888411425345661a8d150a6e646a68bc537231a1ec43c386fe9a2b13ec61a83e106be61bc29d95091a2a345c6898c4c9a2f14dc9c94d15840a14dc38289ff070e26ea689c53709fe14ec9ae87c323050f8661a82050a762e0c70183e11a23542470543e189f637c43d187a107c21e9429f853b00521a6453d8a7f105a20e44038a7d147e37fc26f846508ee47ec3858d0297070d7cc378b82986b081429d8c351bf2542439b8e0a9a1f08148bf95cd0f862dc2504c53709fa1c0c50487c3232501ee03d90930cb23fd2685c53f081235ec2784ccf999e29b44208a6e986b14dc61a98049a0f273442089ca999f211c4268a80949b29344238a52986b0d7cc378c349413282441a8a04986b30d4015986a96e32dc4655c83d109e2a0a61ac53709fa1f1c8c9939296e3291441a8a4093ff27fc5b88a4293ff213c4248a809377268c42089a48d0714fc014817902ea364a1ccc1831f55081629b802b09fa08147068e0f195627fc781839913763ff427d90ad0d0642040c38c348d070e644ff84fb0d06) (q (ReplayFast.packedGroup 6 0x52c215dc35f021a32bc35e8989003e009403380910dbe1b644cf89a10ef20aec12b82591316263c1f782512b990fbe2368467132626441f7848f12050aeea4e82ba92ab13fc27d828f0522263487a89a0928310f417b43f78c1229a215fc3f7057d24f63898a7e918b1c44507448d87de2314480893d091a28bc15fc2bf2302502249ec3ef127912361f783c30522123421b8a2c918b25844629409057e0a4453d493d891e10dc24648f1891e10dc26144c589fe2a82242c1fb098911be237848488330f5420c4113894e044a476c5ab192d237e07b8c948ff306bc3fc42b98da20ae246bc3252b8d230e2a396249153113464c48a7907a62da43cc5512e0901ce1168072904700f4b73435986b245923f0c785189118762b8861c8f67157c552478b894e5cf2040c7d101011e060bd944a817b00c405e4773837a4f42360c03111bd19febbf984c8cb71554c7545f18a72510a262c0b72251121607392ce80bb017491d4419879a5e5a1f4c54331b50f0632d919c875319d436043799ade5a2a15ec18b2db5089688692aa844713fc27d98fe810308144208223040a13141bc83c1094e020415e8d1907d213cc27a842f07960f9420283fd1a82288420c84850752019c11289bb065e03c220cc4ff09f61af466986b714f50fa61bc89a3057a088c01583e8857b0de411182bd0702268a15ec3790446081426283c1094e1e8c04084f309ea0f1c15e806713762e2407842bd86f2088c10284c50782129c04084f507fa28843be84fb09fe43d453d84051a820a4420389b519a60f94279842f192200a415e8255044a56e423089cb145e1efc5ff88d711da10644ec89bb018a340a242c3790446081426283c1094e020427a83fd1442101c4da84051a820f94279842f06d20a3c15f88c311b22ffa1f4c38705f10f064208a8286f3088c20487a10102131427f84fb06f2342c27883d107ae129c25083e1245a4e3c5128a330d761dbc3c3843d14aa45141e043798446102404084c5005610bc1bc8ca7228a1b6436f938f0f661dbc3a983c1094e22a4bce882284b7280c4f789e304b6277a1e0c9f714fe29e451283e904b21dca1bcc4c514aa0204111840911521e845c142238782063c1118a190efa081451a8ca7228a1b7c35e86d913ce28f451f83e904b20a44337867f0e724d82160c1cb1f15088e9c783c08103063c04082050446211c51d42238102063c2f88485098a29144f68a39140a28dc2d189a8810317c4040822b090a00a400f8231023d02062f884c50a7e13f429d84fb01020f641e884a7094a128408984cf14e228cc4ee862b0f1616745128a69087a63b2040c2230be21024277802b05820bf4231802b01021e02160c2230be21024277847317ea1e02111c205098a1f8426985f10812088ca62882284470b041bc8c15040a13143f084df0be214fc015801f004a14ec01484fb21fa45cc25681d5226a4a640b883870706088c0468a4d0db214923f0c84714e117c62f8884104091e0e149898c8eff12841fe845f09dd17c6102818f14821dfc66744c5840a13142f8477f8466268a300c3fd0942117c27841138a7e0f6c25081128be320d44178a80898b08142f88601090a1dfc9c787e114461e0c3db96c9098a294a3f0c82f040913168a286d909891dfe4178a5e898b08144178a77144627d453e83e904b21c444aa84c512811806417883b14dd17c60c78205105e290a0c7c4b5040a27fc49e818f14a61b7c653418f927a081453b818f090a297c3bf8a53194e451435e86d913ea4e3c53e83ef06e60a44511866f04b219fa242c01f00521f846f691b309fa17c443c41fd915a233a0c7c84910a629ba0aeca2702f214fc29b815d08323eac7da88f1090a1804453818f03fa045c4d44a05845e264a500c78f13f313f42c149ed89fa13ec695493d9092081243cc7890b051e06102801f0052047409282310fc2333a340c02b18450f9e238913287c314ec1d6c4a32fb10b06015929882c313ec8478ffb214e41fc0b08fba844b281c4208a04815b348c0568225040a1d0c84b410d803e009427d96b92da102d61ae82f8815b0b0429b80ad0dfe1a2c5fe8537015a1bfc345868d0e0a0b041f084fd021a151405a919307b635e205ac205199e0eb427983bd046202d21d6c5370e0a1184239846d040a333c29f801f00521f3c2538d2909e9043629b870505820f8400f8029080e0ff405a8473023902d61028ccf003e00a48d1811c815b0b0408682a907c2081429b801f075a1a041f380ad079e0f1c5b78a0909e6345405a8227016102b61608225021a08141b78369140a27e44c5884d015a08cc50043e78a6e0eb4381810d05521a04160822507c2007c012853b09f610248bc86df06de0da41f389f91316443cb9c8bf7012627b21f3c2c108121e84112810d07c208141b783690e7227e47038b6f2e710eb616083e1005611d41d684091a910eb61f082c108ea34d408682a90df2348c10284ff0a7613ec37483e70d761cac251973917ea0f943c083ad14f220d453a4781944220d451243e7821a0aa437c9481058211d41f0853709fe007c29d8029094e1f0c5fa84ef078e101c9ae931502450b06160831b044a0f9c66a810c8d0300ac00f963285830f9c0868225058233521e0c9ff04090b0610282c107820c5cae689fe85830f0411283e7021a) (ReplayFast.packedGroup 6 0x20413585ab040a5dfc35f86dd16f11b864c882f106d6263236ec3a113211afe13585ab040a5dfc040843116f20e7c4c7468184d616ac102977f01020aecc378b788bef12542478a328b570fbc4ce42bb86e2262a148c62b14ba570c2d589f28417020415d820b0f1e1e14315420b8d0209ac15d820b047e368c040853f0a76346c4ce8985134e17dc14891f71b5117de27f84fd0fce17dc3b64681933a0fbc10244a584d6264a1f7c26b10a6264a15dc0810056007c01280292b82570c50089990b3e265a135c4a5010209ac4cb878f0576007c0158025005227e42f795c107de1a041e48d7a87df00ac014801f004a0fbc0404681894a020413589970f1e0aec10284ef078e102468d89a3106e269a252c681010111d61e783db09d90aee29b801f08ea02bc13580810a7e13fc01584fd004a14ec014835f094a216443284eb09c261bc4cb95c1134e26143c782910bee1db43d2950923ee0aea2fbc53f00521f1c3f281751d6912961af808130de17dc3c78d1b0949176627e85d88bef09ac4cb4475810209ac27e89970f1e17dc2c143e189fe13ec0fa86b284d70f8404084ff0056007c27e8025005209ac10286bf0f461f0c25386dd2b8211d4426876d0f0a268a36ec0810d7e456c4cc84a704d61f0c3d183e109fe13f423a876d0f0a16844d1447581020f1cc37835f06de13bc23a898a8d7f09ac252c2050102269c41a95e5134509ae040802b003e0094014886510c609aa15dcad51c550a4614882ba87c30204015801f004a00a44c483e10f16269c25283ef90ca218c1f744a58102081441a89a322e21b944ca43e1931214ec1f081f5094a1c921f0c3e10d7e1014040802b10b2344a35fc4ff0a7613ec1be8729232a129636e899488371c5449e41ef894a04c40f742e587be0f4c5bc42918c0a181c4dd899881030b940408290821b13f43cb8582811f14dc37f943b0e09020604789890102023c08983fd0a6e0dbc4c5846d28761bfa040c9a5010220ac172810d0d7a268c4c782f70d7e023c4c4836f1316106c4c789a5087a0bc44c846bf85ca0a46047898905222692230c53f0a6e13fc27e853b005205d491a846108ce1db22e9c47312210436047810c8993334c4f886d114f50b960478cab05ca1e1c00f80250122023436f8b5c85cb32acb6886df132909664c4898f04b2267a15dc60b130d07d600f80250a7600a427d82a30e1a1c92089c98906e6264a047c5370dfe1c146b4808f07fe50ea047c1130a6e1c1417889a50a6e1bfc11189a9011e044c040886b09f613fc87a81f4841313fc27e839f309107d64d189a10d8a020441582091325023e0898297057607d420282e50d7a1ddc25189a5010220ac29b801f004a1bfc3828d930dc6268c04787dd131e1324217846128621efc4c844c98946009489284ec83eb2694040882b09fe13ec1288cab044609d413c89a31316263c22981f50d7a1b1468044678f421e8c43543c394e60afe35f86c514e908c63e0818faeb650d2089c53b031e1cac24882bb134a269c4c689a1010220bc8df897d128625843d5899f044621ac43489a30ee21b143cc943507f2263c4c1839f0f2a08c448881131811088e37082be831f088c253818f1032119c42d89a50786264a233c7a304460f4427f84fd094e063c409876d102e26942e9898c84472694040822310be2174233449189fe13ec6624223934a020415d802b003e009429d8029132626341b584c90f120f0c111885b0e522684ae0871320ce190c83843c3931a0dac2488081105613fc29d84fb13461dc41f987f90e520a6c35b86bd0dba1b5c3cc951307851fe61f98771010220ac99a8991086e240c261899f120259144b089a10d8a1e623c4c99306d661bc04087a309fe007c27e8025102a20443b685d310b6186430a89a3130e26644768caf03fe023c4c281110b42265a264c98d13260dacc3789a50102132447689948ba7264c1b58081057614fc29b802b003e009401488732b82088c3c489a10bf2265c38985d320d913264c6899306d61244040853b004a033c15d853f0a6e00ac00f802912aa132443995c104461ca44d093350e2626448339071086e18d482587f920d91326040882b09f6216c4d1877107e613244808961198e1e624aacf4105763f947f084fb31563f7a476c7a3004a00a427d85210a4623b492d808b0c3218540a048ed89f621cc37285208ef30f341ee82ea8c57297431585af0b5a29b2315c9b111da26d22d8c5b1135e1de44d645b18b621de42d38a588b63298c2d68a568b4b16944aa8a630b62299a2d2c9b1136a16944d745998a7e13f429d84fb0b2a166409e862a937713f427d813d0b3926a63be8771144125562d485a714d91de62d1859f13611aee254955a898b0a5cb31420b8056007c01280290415119e015801f004a00a41f7420b9326570410589828413268c4c883f30f32123c21b820887df33d4ae0418f831e020452142bf8a6e131413a870485770aec15f82df195d0f0e35e8081105613fc27d86e70d761c243a342bfada213ec27f82bb232a268416882bf0d8a1afc4d184c5133d0afe15d84fb09fe465429b82bf06ee1c1215fc9a10a762634394871321550aee1af8989134a0aec148c9a328121b444ae91ab052232b415f4291810220ac27f84fb07860a3c1488955131a26844d390f30e12)))) (q (q (ReplayFast.packedGroup 6 0x9944e64467815a0f3c23384738c16023a1fcc2bf073e1a5405681f50fee2de41e78e032bce1a345c38c1f0dd10afe15f83f9092a1a54056802b0a761fd43f787f704d62de468d95091c165dfc239811687f3020400f80290bb20fe2239c227070211d215fc4951222020400f802907f214dc37f8111015e00ac05684fb10e618ac11384730b4907d615f86bd010200ac0fa8cd3070a12960449288892b1294040445f89f61484040441b8b1227ac1b98a3887f312440914291806225fa102c0ad09fa1e3c102858284d72f6414842598a76344212ac69504aa16ac0404255860214dc382826b05520c04056801f09fa1f8c12a8cd32f9e1a34701957084ab02b43fb87e3060213f429d91133116464c12c83cf2a12382c6db95e704aa1c4451243e1815a13fc27e916d08be21aa135c26b0602020405685370e0a0f843718e011c062de21f0c53706021c14c458695015a14ec12c8b790e4a0fe44fb42e5815a1fdc6ee8ddf16f109ae18081f58d7a02b429b84ff09fa14ec669870522261e343fb827904d654240fa8b7910b245b423f8ddc84d702b43fb82e50d7a02040158699186a2de41d083c70bee11fa111c3170e0d063e0c48c54822f106c4628a148103045c5238081022e291c64d80ad1056219c42d8861146a29545298495044630ec4f48373031e1b4c1f04223815a2184655408181022942102c7e5245902fe0e280be822f1c542eb822304d61744056882b0a7e14dc00f80250e9208142a2922d18761ee43f2809313d2294c08b8111143617fc4e0877d1226216c22a8a3514aa125460742238446175e3c98714844709ac056934504d613fc27e874d22da28a405687490a8a48b43f28a53105614fc29b820510ba088c42d8a3513d231d41b985d714351d363a683e10e2a1b4c102474d84d62954056853b149e1c943888e89268a1c44056826b0e92151491687e514a620ac0158537040a088c4f486c721561c143469035055e1d1c82b894b06f646ac8df8a0c840b1d241358545040a48b23a4c53b0f4a1e8ca848a4f14aa0fe63888e0a840b29442e880ad10561ee43f28a530ee21f644b88961281227a41028799286a0fe450d811713551c561359345015909ae29b8a0104d61bfa372ca7d0e26284a370c6352a211b762a4981528d6141a246c3730919182e23689108b4b182c8cd85a48d7f20448c94681852e1ca22eac68114be27342ea8a6e8d032db44e389c28c5700ac29b83870e09167e00f80290246167c91e460b879a493a2fdc6df0dfd167e00f802923d10a4627e84fb052229743158a6d0b3e549453345f781120e2417544c387421f1c26145ab805613ec290852301121ba2261c7a10f0a48b223fc9fb144e11fc50b44a5803e00a408e8491805613ec247c0870a450fde3b58dbc87e7290c1b989f487df1df440595150fb50f0e0cf985c86ef0aec53883f713b90aee15d89d70c0e274a15dc60b0c1a298a15cc53f0a761664312411389fe13f4089426b89fa5cca132c77107e609943cc41318262024a12cc78d1a3508c61bf92be840b13fc27d86bd0d8a4654527418f949e1c443638be3296102be27e87930bf502062d085af149100ae015820504d602044c980af109e268c3c28d1b078e56fa057c02b040a09ac4c9883d134d00ae015826b010214ec415886110ae129405786950e4a08c41f9818f073e1e4412c82bb134e2b5424a82b9098610bc5bc83cf1bb638c4af382d3327a5e9215dc69509fe1af466983c304f21a4a15cc8fd235624044b084a5092a08c41f980af10561e643a48711101109660c784a5010209ac2fb418f8056020442b89a7046202bc34a84a50056020442b882b092a096415d86e10f82263c56a86c5031d096611880af105609644c782b912fa258436294348573129424a823107e602bc34a802b0102215c4158ad513221b14404943518321d344ae8445127e262c35082f10f0509662528495046202bc34a802b01022184415898f07e613fc218893b1832240435e83c311b61e3434982512bd508c6015808110c2268a057c02b0102218405789a282270e7c3c8876c815f0fbc05789a10f4a16ac08984a50056020442b882b09fe13f44d3898f13121254a1a949912ca111466688c713160e843e382f10eda26343c682590571044e2d581130f4a1294015808110ae20ac27f84fd0a76124436b872b30de1f9c118898f133e262c2228c0a846312941788377199a412a089c4a50056020442b882b04d6044c15d84910dc2269c4c78709091e08c22fbc113183e0aea2d5c02b0102215c25287a50f2213fc27e839f0eda1f1c2fb87b9105613ec2d5895d2356269c470880930f226322d5c0810f4a1e4427f84fd073e1db43f284a507e620ac3cc87752286265a057c02b0102215c05743ef8056020442b86bd015f0f844d0402b815e0204015801f004a00a4ae083ef0fea081223fc44513f9082e3e18785266102be10585ab005600a400f80252b8209ac4c98537016202bc0408853040a5dfc23f898f021e307c0468cae88ff09ac4c98853040a020400f8537016202bc23f86bf19ea1e1434046bf8102007c29b80b1015e11fc37084310db91a061358993010213fc27e986f20961db421887c7132116ae00f9829041709ac4c9826b0b560814bbf820b01021a0423f86bf0dbb41dc3b58b788d7f) (q (ReplayFast.packedGroup 6 0x23a445589450d4219c447294e70b720732246ccef1a850aee7f883ed05361234019854900ee0c9c2a387051fea0aec23fc47f0ad658ac32684919fee123e32d8ffc88ff007c02589171236572c23691890a7a158caff87c300da0aa423f42bb9b420aec7a0448d9fea0fb47f885492426538c48b9107120e3fecbe28f4088ff0e3442c897488f3245c48d890723122c1a239c859295511b60259107120e46f4b95963e85370fb423684731faa0fb47f884791d9a3f546cd8d9f0d7a019c7fa829b1ff61c2c39b80e91e823ff436097cd259a06347f5429b803e0c8c346932f05a657cc347829b01d23d041c793812f2225ac42a974c88f7502c6004479803e1a341f683232ad24cbc8e4429b853657ca236cfd508da3fe2239c3ed064e52542394475a79a3ff2239c54707da0c9c7f88fd522824f1423080d902f23fe4399873d1fea3d047fd8ffd0cb63fdc2da962b0c6a314a236c73308cf57f47fd44618a8e4dca20dc5bd292d0fb67ee841b1fe24d5476683ed0e863ff422fc31d2799106e20d8fdc88ab4f3482c441b87da1d047fc8fd50d1a1d0c9a28ffc87db3f741f68ff51fe21524a71841b0096246448d928b231201b41b791fd1d99106e0188ecc87e71cec7fd43ed9fe23f741f98ff50a920fb21f9c3f307f32adc7ee43f3aaaa3f521f6d617223d0eae3a0901687433fec1cec73b1fb90e6e3468b6686f751b4b154377803e159c2a18beb26bd0b965c2825924090afe3f193468577036451542b98e163fc203cc14b00f10a7e2b197ba8537159c6e2834d06460b4c395838d0f865e4442c917e84d70644b02426587360e7443a425b88f6579a12cc29b0dae45da12ac01f15bd08263938bf10abe19da102c1cb0ab2060c88441ff8f2649920fbc1b3292a170c0fac01f01f200f40b8943303ee4b0498341c3906620e45a041c180a215549f9800327b105d622a845115d1058600f84ad1ace45ca0aec3ff04f25a0a08bd08120961d0c83b4113803e0a7c152802c821b1b4c8bb40af988e44f4a7e40ad803e555a055d4fd22ee311a047c81510d900ae010802a810315540e094412216070c952402ba9a24a9a014d8f720de0adc15a9022804b11241f7401f803e009404085370bf6117a00fc025010202b4015801f0a76215443188610f0a00a415c85992986023c36c872501560e7c1e883d31c0e5c546fe81171b660ddc12d80c506f60d72055c025010202b443088550b321e8401584fb040a123c2d8408f815a009443088550b321e143d0808f0f6a16c41e38204811f020401580870a5500a601284c30f4202b43f182e50df2044c23f4025810214dc27d8029004a1bfc36a8520804b00a401280ad10e6023c0408491136629ec0128029015a21ac4f685a914c900a6012808f05ca00a451f80ab073e0e8450f8431145902ae0478029015629ac05687ef0a7e14ec5bc8d1b0f4e47dc53f8a650c0e37fa055c08f005229ec05685d90a8a296c5bc87a70b422992014c0ad0f4a15145bc4025815a009443287f500521e940554029815a009442c87f510ca00ac0148381022e09ac12c8b78805302b40128859011e29fc3fb87f510ca00a4055c26b16f100a6015853f0a761e9c8fb84751bfe086c15d4025810200ac29b862b01561c1437f80af021a057401284a5099100960558537015a1bfc057810d094e1e8c31584ff003e009401484fb0d661c3440783d3245a175c24a8161005505760558537015a1bfc057810d094e217c3d1862b005614fc27f84fb1c020574359880f245a175c2fc909f0baa058611385d3181a167a0aec0ab015e129c315808f005613fc27e8a7d143e05742178455087a2d544e48a2d044e45b42eb859e82bb023c53d80ad105602bc50f943512be23641f68a7d0ee20eaa086c08f010202b441584ff09fa1af434586d522da29ec53e8a1f128228b2055c081092202ac057c3fd08e502ae0568537003e00a425886ff10d202bc08e408f87f214dc382802b07f202b415f81ff011e0ff443985370dfe09f4233820910d6203c27d8811120a18c43dc81f504aa04340ae9077204e099405599231ddd057608682bf0a6e0fe437f8467041202b40ff808f07fa21ac40884ff0f2a13f48b6802b10e605741148161280e19920b0c02b07f202b415f81ff011e0ff443984ff0a6e1bfc3ca84fd10d645b4086815d045202ac13e84670412204440780810c6210041e483cd0d261b8c0fa84fb03e605d41bd852302c2019c2d2417587f202b4439886b13da00ac07880670b0632c41fc848d086e26dc1f982031fb905764df89bd086e2732086c2bf0a6e0fe437f827d08ce082405681ff011e0ff44358811101e13fc3ca84fd22da020401588730c6210041e483cb0f721a4c37181f50a7e007c01484fb02f205d408f810d0a4617449d7806702c216941bd835d2786057470b868307c31cec77041ff857e14dc1fc86ff04fa119c10487b901021e5427f86930dc60e7c056853f003e00a421788d707c211b423c985d08c21f3c43989ed101e2044248811f03ea0994040802b057e02b429f84fb021a148c2e893af00ce03b40ae9057211e106c853415d80560fe42d280c50b0605740ff8fdd0e763fca246c3f90d2a28c424689e48b4b1c4c1fc869513c21b942468a0a8b070fe434a89db13a212344e7426587f202b441589cb137e) (ReplayFast.packedGroup 6 0x219e80d87dd80f615243ee946e90c7151c372854101de158cc32486180a263ecae585631e31217e25d98d490b70d5c17c48538ac65424893854090731d0c7b7483798fe42743158fb52e5206f463e4823aa363e723e0c03d0f81204e2a496711232245c451910709f63d1c59f8c631f29202e7419051205e447c441887d11aa241cb1f8695101641e4c4687432145202e01982af09760c0c1ba87430662428c3948dc70ace42746788f6690131cec83547e79eda318c3f347f98e7640d23f3cacd1f751f9639d8e388fbb246c8c4807b0fba447c3ed47dd9232248c32785470362409c0c5831d159a1c147ca87d129d11f6e39d8e888fb3414439d90a08f9f1f3c2ef85b30b7215042b196271e711f3e0c58d1c8f8b2c04ae540cd806e035406647c189f61ee6077934c8803208c93084012bcd1eae3e89626813b0274a30479b863a55a499787488f33158c338407b80f63fc23cbd6491f151e562de82548f270c943f587048f1f152453047898c7646da3c1d62f0ac6332207ec5631539007e00f80fc8efb007c5da4777803e2eba2f3c01f0bcd1dd600f93068ee3007c4604769803e604a3a6c01f0f3504fe00f813e8e93007c5624723803e1da2097c01f025d1c5600f962c8e27007cc9346e5803e6442371c01f31b11b8600f982e8be7007c2f946d9803e614236bc01f27f91ace00f96d68d43007c9b54699803e505a347c01f2ab11a0e00f91dc8cf3007c3e24673803e52a214ec01f053919c600f92368c57007c8904607803e47222d8c01f21f1150600f85408207007c081402d803e00b2248c1831f15119e40a866487e710741a982fa85ff007c029856732220d5c7c7816d05fe095e33b872880f7095c73085b107e6119c06e8f410c0e3fecb5b80510a9201ec2b58917220e572ca20853d0ac606ecbea8ff726a63e2a03dcff500f618d4248460781ba3d0419280770e663fe416f8607112a442c19897af0e6e3ff2303c6072f223f52303d28b1b420c9401a96b71fea48bcabe8f8a8bf35af480745d98b92507a2d8c46707e62efc2a48fdd156e2aac3a18ffd0fee130c2ec8fd489870cacaa1446789863b321f9c4c304ae0fcc7308feb0b6217e423345b1803e3b347ee85f91ff6181c7a0862b031a3fd46b385b08c572aac305cccb0149181e6d080770c0e3fd49bf8ab68c0f2aac0c685fb814a4a2c48c854929c517e639996351ff111d600f8053048e0c5c96292670be50dde00f854332220ddc5d487550d4a2d4c33c43f3803e130c12b83f308ea3b347308fd51fd6037401a83091e8201440518887220e51040dd91db1f164d4c7fb85f91ace3fea2fcc4c31d9a00d412b8e6101ba3d042fbd8a50145175e00f8d6688eb0fcc26182571d9a39847ea8feb1fea037401a8309031a3d04923928b12323fd42a491b7312e58ac03d84911ff50fce26185d708ea007c18085491d9a3f747ea803507e646dc6b3863b1fed11d623a85d789863f547f585d70a923b342ecc03523ca46da2ebc30906063b2223acfdd0e8611d22ead70b25dd130e2ea8037269a038e26180e30bab095c73044c3a322130a2e9c5bb318116c6c558ff68b574e0c48b44c38362130a2d4c917220e56722d2d4752c55130e56684c28b33441c48b962e8a7f191c928962e89870e847c584c30b323f7c79e8fe3209616e40c2853f1fca168432d90588b431f543269201269516661d084c31fe203bc7fa8f41006e4f0c0bc8ab7003e0c7402885471f1601dc3818da10b323fdc2b18ac5246e167e2e291928b3316e431a93530b072ca444a453f83961b8229dc01f258a091c9338351247e230455e4537803e4b14aad824724ce12a4939835d0eb60f74abc8109302513fec8682fc89fb22944c044c3a426130a0b5c01f240e151cc88816b2541130e26184fb83622da2264c5b50c6a177a261d44704ae399c72e44b1803e00fc962955b048e2d9c06480c3158a00b43e684ad8aea55c224ad0fd322d123e00f829f224243f223cc7a52f2911b62b380d92a1228aa1f6d2b5057719dca0d429b8ace4ad4a8486a506ed095e12b82bb053600cc1f68ff11d9a60cc76683093055095e15d8257053600cc1f68ff10a92019c24a848f01d212b47a084b127aa0ad49d6887d052231a423c873d0602241c23685632d6615aca6587230c120e4442c901489631c242a48dad1b564034149856b2c561934808865b203112b60198ed51da23a849ea84790e7a58ac43e8ed71da62054236448f892a0fb47f892b5095a19dcb25425787da0a6c7f8848f04ad12b62a492b50d2a58fc484890b2516246c8fe856b1da2412432696af1dad123e38486bd0a9212b47a08d9f1b363fd4149962b0ad63fdc03d848e895b152495a86952c7e242c48d91e50ad5095e15d829b07da3fc403384ad01d23d047fd831100ee095c3458da11fea3b34c4b928b310a3e2cb0d83090e3a3faa12bc03300961c04677887d00da0aa41c7839506621e2c8de8897121658fc3888aeb04ae2cea256c3ed05730ae47fd42bb857661c41f641b3807a06cca1444a58c12532a23fc47929c50aee15d829b006609441f68ff10a920c9c2a384950e0a1c0c3c686930ce64ad47fa847f1e81125614d8ff11ff644747fc4293813600cc025854909f2246448b891b220e241c8c4910b288258fca65806d0526127409682b3113e))) (q (ReplayFast.packedGroup 6 0x1d047ac41a5834a118449f41a581c624fc14c81a481930c54123922909fe03242a042998e823d4c6e9829910f1069649f80e30a92140440581a500f651bc48d91890f8a1d04433480b8a8e202cc31839a901751542a485010736035c03d946f123646243e2c74120364f54739439b8e823d4a071c93f073600f428085470f8a2c9cc14942728e60664071880b1f6a5ca444b890b2b2a25feafe90a090171524405497d8686645c87e872690173a0c7da902f006606f415a8c688f8b151c49f839b0a0225f497f807b0e661d0439e906d20b250f432d906888c31d04828439b80a21524280893f0e66118440593c5229e06940cc80e328de63eca8d89170736572c2b18fb688c3014449f87330a8e1524280942725fe01eca3798fb165a546c48b81bb0e821f14230480b8a8e02dc01e850112fa2c9cc1494730332038ca8d880b1ca925f605b87b9807a4f0c0d287b8927f00f404f8501127d25c60f483e292d75d1ca804965807a2c9c07794548ecb14e429a881f03be18ba170d3b505c21d924b0d8ab1d09257eac0978e92bb4edc84e493fb1420a123f3c0cd050a48e43f348c186c232a2452c32b2b592186259872a850b0334142807b10c214de2d59670850b03341428537114a3a92430c0cd050a14dc03d88a51d561954c0a8861122d2296066936305092026198845c8b53008c02a8459050114de03d8537101215242d4946e901355542a3805131f64354315865b1f9a436c0de86592a2114de90495551ed511867d4949120e10e6e0288e891f764c2cc7d81bb2922429a142c0cd050a0e6c77f80cd050a0e6c62e8f010e765ec4770439b88c220241cd8077114a509c9e2832d007e06c40cc8536914b01ec4528e4e901311841cd90d91d32509c404439bac6a0e6a230c07b00ce11841cd88c088c3427c033839ba29e11840774285819a24fc1cd8eff019a24fc1cd807718ba357402082472ab64b1418b828909520a141ff828b00b617ca481c32b2a7121a64348e5487370e6c03b914f1206380c258490380f659c448c89230c9e0cb49e2868d02f2240c4ae96270fa2550a4aec1991f6d0e6e1cd909e92ab062cacd493f819a24fc4aa8eff2c6a38ea4aac0671e0201043858eff0d1a357403b80f103d6091c9628317260649fa49fc0770736380c43c490392464f140bc85b90bbe1f4446148798962453a3e7c879287a5ca476040cd80f60334481893f1dfe01dc1bb87cf1dfa50f475247cf9d4a150c32d862b0f9e3c0c75c88af037a1d0c77096b71dde05f432b48799d5a21e474f43778ace54241bb493f9206033403d893f1e021ceca1e8ee11dfa25162de873704aa3c0a4a0d1db1d8924fe4818f010e763b843858ea4927b170c303493b8636596a489c8e11cd1244639d8e7292074644066490181de452242fc85f20b212fc82548ed8b7a15942a048e9887a0972396c5630b92441c4838b572216539433583310d2a1cb2472d441221606ec1988d9702ed23867a388db81ba406a429c5630ce2214a463c8c502e11e7e3ce879f0a0521a690b8e7a8fbb158ca8591f68a0b12ecb8f40cd819a1f7443494271dfe0374a13807b1d4a1414b1787cf122d231600d945a8a0b0374a138ea53162357416f807b0c9e01dc780943d2c5e546c5968efd1232245c48f8eb9037617244919107120e22e488585050662161418897d526ea0e34777824b096a062c10885a32dfa32048a88f0290d303343ee886900f638ec5848eda90d301ec909886910172c2440548c19ed651e459f8fb8914b546c59f8e5a90d3392ca8d8b3f1ca9202e7a3951b167e3e523eec0cd0fba509c77d47dd819a01ec3ee8edf1c8200cca0292931e3221f4483963f0d2a202c78e8563256a572c755480b8e1633bc75547dd80f61f7484f8547064e1c14381878d00ee1a14409902f1d06512484e47dd80f6202c7b38e83205e00cc85087dd25251b7636e8eab10c263ec48b8f19302a196c32c8f1e8dbb4ad434a86dd0cb2190c78f96af1e31204e2b1867910a511b62a3832701b211b4a34480b8e1642823eeccef10f9033603d87dd101603342a4946f122e23ac483864f0f9e3a942b3886310263bf2431c5b50b12183c28188050d2a1c92409c54928de245c3e78ea51dc21d0c18c8f028f9f50f40cfd5cb0ac63bf2066c07b00ee204c0cf85471c0614840668f6b287a546c852862b1f71067e2a4946f122e067c3e794c71ea51f3ea1e87c5ab96158c829419f8a9251bc48f88b9122e2464491864f00ee067ca6387c52afe06ec3e78acd10d250f443148699e6631dc7b447cf8a8e158c31597550a82572c2e385c50f9e464c99d419f8a9251bc48c8923006e151cc46832f30ba56ec381870502f2067c34586850fa21fac41c88532c4e218ea8d8fb68f8b531c7ae943d0f8920deb9481bd113222d4abf481380f61524a3789170c9e148c431853d2b96204c434901a90271524a37891b2312204c88f84fb1c95202e3ee8efb00f6202c32a854720a206c483c94c71ece20dca1e8ab50c564272405c80b00f521d6793873b1dd51f763ec87dd0fcf0f8478047dd80f61f742a4946f0fce21d45668f9c90eb626c433d4471ea51f9e0d8854928de247c45c8917220e2464451864f0e76151c83f87e72afe035402981bb254255bc0cc90a718ee3eea3eec07b10ce1f74434cb091ce5) (q (ReplayFast.packedGroup 6 0x1404242807b09be37ec1af986f00a233bc39b887d214647ac035865f0fee0aa40a182392af621cc1c684af03b2100c965480bb156427401a85011d06202c18490792cd601ec9ec97ed1f69202e28085f7134e01ea165c56505960b7423d4609ae2e4d92067c0fd006a067c06c8549019e07ec32a85f70ad60c2448c928b014252242218f672d4a41e2067c0350a0201ec067842d0a0201ec06f83410a02019c2919116885b3d9cc74947d1ed248bc8af8f32819f00d42a480cf01ba218c1a0c3010195033e01a8f671c96191cb3591b706123d72065c0df2d4e506c1a080230722033c06584df2d660744216411b8c6a429a07ec50101fa01ec08d8609006a4f647dc965f2f96245a304c11b01fa067c280807b1ed603743858e872156150c37285d70b8642949378fb8823703f4280807b006a067c08d83090c124f6418098ab2cbe246448b928b220e0284885944102f20cc40dd82f92d6e009c7d591ff20f518260cf80fd02360c2403b880b033e03f408d83090c111b6636c93aa90170ddc14d460985361c2cb5b907e85375adc7ae411b81fa1404405807a81fb150c08d8035033e03f418083092b8a41f207ec0a3110e441c483829b01fa33bc855429b8a023dac3ef80df0a4a445a07ec549236e510407e945d0c12429208dc19f05360d7c4da811b06020c24b2c83010a8662ac83d93a30ce6420439b907e936b00d42a489a706020c2437680e705be59ac4e3838f21020cc4a5394f2934f152405191b7110e33bc883890722165104a2e83310c12269c96e8653215e03f485449a78a9246dc0518887220e5104483945d0c1233bc4d38e888ddb596473d411b80a200d404c84f90146046c9bb888719de0acc1559107120e0994885944129ca1274094879d25490a6e0cf835f30de26d414d80df01ba152428089bf0096148c4e18301138e1b844e0856b1632245c48d8907231255248f5869505521bac37696c9072927064e098e92151271e27587f50cc260c4a3d8c3b10e5270e28080dd0a46037c88b49c18e6e190485349bf86be61bc14d80dd1d1234e439b89b11d1526f62248af6936b26d4725961b31d20c247b496731eb926d601a85492cd63d7418491b7136a194c7b487951edd26ee07b805b028126de82c89b183522f124b4c9691269202e01a85f68ff34d1482c45f78a9254120cfc7f901b21404770901b006a067c739983531d2586ca3e807b20a6345405092332ce63e740c19050833f1fe40cf905701b23b8480d80350a9214042fb90510782191c829880b0ad517de06c8ee1203600d42a485011362414c2fb807b0caa46dc2b58d1512325a6c94595af1f3917de06c8ee1203600d49db96731ea634542fb49b181b23b8480d80350a9218ec29789b50ad6345448b969b2d563e723fcc73b13621fe49e0928b12320c1401a819f0a9214044db89b529e646dc85390af0caa16f44d6807a936f26c43fc8305006a067c2a48a61214126ce3f1886a8ff3067c3fc49b1833e03644c1c73b1e010f0629785490c8e15ac48b84f92e4206920cfc0d90a9226cc1e0819f20aa260c4d890509307406c01a8647236e15ac1808d1512324a2c1ab922f2ac23e724aed28b2911141e280983531d2621403d902322be3e4a0cfc3c1033e3d4a1e0c9b30a9214041e08507006a4d54182895d130626d48db865500f64edc4d890a4930726c4743495d9366141c1829355006a0f042a48863136a46dc323895d23c9218e2a48a611d05141e4d983c1206626c42b385490a0240bc323856b1232245c945890711d6260c4319031276e01eca448001273e141a4c1d02f0c8e03642a485011cd226dcc1a9031130601ea4dbc54931d218ec736856b122e241c4758862878326cc0cf85490a023d1c01a8305236e26d43a186471ed23dbc7b383c128c526d62a487889367067c06c8501019a3a9477f8edb1dc2159c4d989b11df526ce06c85490c8e15ac48b891b11d6462488f8e3b276e480c77e81bb284526c63b58376935f1d0c75947dd8fba37fa4d5c67d04c523de44388eb11ed26862c298c4930700c48db856b1a2a2464919928b310a3e520cfc19f01b226ac4c1901b315600d482989a101f9260e28098ab130601ec4d7965f1232245c945910727825ca47ca85430c5526be2a49031006a0c14a824983935e16f42b1865d16ae1d0c44393c1130526bec5590312782221cae587430a7a42a44d6c1a9275d26ae0cf80d90a02033477089a901b263cc3a18eb91e06170c0cb93ae9353175c77e49a781fa3a124d2c5d72061268618096591a29067e4d0819f20a240bc01a8305315603f484e49a19342067c28098ab2036414c01a962f10172464945922f2912202c7ce49a3831a48824d0d8ab033e26644cfc783206126761988599221526668da93c0932317344c8419f81b23bec06c98ab2c5e067c48b499780a258bc48c891b251646248fe836f23d52656979911e932700b402b835c932310ac472498f990e1b924c6d65915a1262e06b914e931360a400e832715a1261e2099916930b104c17d49838cb640da49fc1ab30b90386070914e90f3091c56848678a4a2b22405d15f00f506962a4974481b3464406c40e38fea36645e240d981c6069406c92131ecd036601e85490a02151c5939829064e51cc0bc819901b201ec799864f28de1f162dc8c528533) (ReplayFast.packedGroup 6 0x1cf47738ea31dda41642a1856726861b943398c4d0b663ba443688050c76183c8cb981482b71ccc3a08eec825b391c06e8eb081fb23ec20d81bb0b0a6324a204081802e020407e80310a9211fa07ec0fd0102005c3a0986f0a021af4096854931d2056c0e683450ac6196cae5891729e617dc82243458bee41020e6c1cd2041056e0408017025a1ccc3a098e9077e409207ec017010251940bc93ad060200c43a08733025a140407e8e2f030601ec1a298e928fa056c38b8506868b3d3c7cd98e91102411a07ec081002e1d04a32986f02f21404399812d01fa60d403d83450ac60e2c90586991e950e2e2eb9020868b14040408017025a4eb43a0946530de1ccc0bc80fd306a01ecc74830102b7408c09d8f4c81fb140482190251e9e372cc1a98e900f6411c32e80df03ba159407e834509a61394996408182b602043ae87830715056e3ae812d315640c2040c0170eba1ccc1c5812d0a9213e47028dc90c8e58bc48c89171246241ca72945d0d2e161c0408f9b030616e404e96d30a7e1ef42be86f48103005c3ae8733025a39c41c5962f122e241ca2e8585220e51040dd96fd29ca1a6c885833112324a2cc5590471b963724702815b0ed60d7c280915f00f656d418082f9010207a412583e507c51d760ad835f025a244a38bd20b1e590a46073829087170e2c0ad80170ed604b435e8501077e0d0c18885f705f2410433b97808bef150c1a1831127260be438293cd0f1a19dc1278944877f04b400b87332086411c2de82550eb90e2ec55815b025a0e2c0ad812d0bee202c3ca85d7077d17de0ad812d002e1524301863b034a162439989170002241c8db850306021a541df92b5279a0fee39e8f50877f39c406e8f4e8673609c17a968684a70744a6b41cd8bae408a0adc12d20361d0400b412d802e152409693d52312246ca718017025a0ad42a493d510fa241caa486c50d361e748c4891b0ad6532c39e804b013200d427c8265220e220ca3293ad06121d04c1a98e90b16169c19c8c692216127487888cb119e232444f88ad11fa07341df815b04a60fea19cc501025a005c2a493ad056a4f5443e873d2312246c2b580670d7a14a448394cb2a921a5419c85f7256a1f747b345f78e664eb49ea873d10fe4a2ca32817906120c0445543398d7a0b9c62387170f0e2d742d38b4c825b152400b8741006a17dca50812d067214042a48017006a17dca50807b0ba21af4323878f0ad60c04184891925160284917819f02f2037406f85291caa2c6449881d10cc60d14275947b29ba08d219cc549002e00d42fb94a10e82235c096c7332c5e62ac48c89172516441c483922f22165104a72945d025a127434d81fd867207f40e648d7802e17dc2808549006a528403d87410d7a148473996951ea51e5639980168bef005c39e89bf0f2a17dc74190a301ba3d9c314d8ab0cb642722fbc0350a0218a403d85f70fbb0c0418488d68c535adc35e85010a4218a446b8e7b0352053c0738c1a8c531af42808521006a15241848bef236e4a2c31889190c061f7431480e713824ac40bc846e8c533a2c74287f50c512706073929c8f2b1cf439990af21423a2406e8f6d31561e5485349bf802e1cf43998741006a140482c89bf20a224649b793cc937f414482c90570a86180c3fa8ba520a526d60c68b04934f039c3e5499f8b720594001922e928b0d0cc8b88133231235e9e696b7210122ae83f90af11ae5adca6690a1310a3eea3e5c34306224a64c8b83910cee134c27591350e4e158c3e5882484af0d5c12b885a891b5a6c7ce429389ee506a0cfcf5d1afa3d9c91780cdac9e3cca00bc0d9019a005c76d40fd81be51fa066c8ab01fa140400b80cd03f6267c0cf848d01b215246ad8d571df63c04149865b0ad61934781448d81b2175c780419f933e22ac0cf8017128a03642a4848d1df5251606c8944933f22ac2808017019a067c06c96891d4926760d480e2894b441c48384a5288122ae07e801701b263a477e43c181b20f0477d4863a256602a065c31101950d061a188e681fb067c00b80d9308e005c06c8eff002e036471d819f002e140406680fd01ce03647528efb133a239a07ec19f0a02005c06680d901fa16f42eb825530863c0207ec0e706be61bc06c85011aba239c18886d9068615a200bc19f002e0d0407e480b9e9a0374737438b9e960374736434186be152432a98350ad6244c48b98ab220e5104b9481bb1f2a476c817899f19de40d207ec50100f6005c0cf835f1b6236d407e8341205e62ac818838b1cd202f4945988522be3e521c5c50100f6067c00b903301fa0d04817880b060236dc1af986f05be039cb17891724f6441c957838b2215202e00b962f31562464818915f25164b947ca4341833e005c1a090310b7a09542eb9037090b1cdc81a4341802e067cc5580fc852306a42378c8e81fb0d7c280807b1e8e244c1a0961a802f067c07e8017006a1524280909f1c06191c3c7856b0612246483e928b291248bc03d80cfac9e3ee200bc19f01fa033c1488035002e03d6b309488802f067c07e80cf0522014401a809909f262acb178919122e4a2c8838907245e442ca20945d066212742c58587039a22ac07a801704824dd2148c0350a0262ac84e880b090a586ca3e807b06020c24050907902f2137c43190a10ac65e7c154829090c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60cc70907a850b005cb1a8284884f62ac82943938e82313a1c5d1072b96510429e98be850b1dac00b82852156380c20d42858ed6005c3a090571ba6106a0adc741215504b60fd957f097606ec404837480ef056c0968017270a0e2c03b40818e663174ac64077850a01dc096808101b21954a8881bb037a2502142c0d900ee0a147588393025a503c00b440f80760f9612383c181f200b2142c07701b20204142815b80ee02040fd815b0d7a14043f3415b80ee03640ad88748727005c06c873318b90d662a1965c850b07ec3858f0083d72abcb4c84272e1101de09685d10102005c06c854300ee07ac62e9357268a175ca1e8ee90e860e4a0f5c07700a204b42e88081002e036439e81eb06464f34c7d839283d71d0403b808101b207acc7e8ee883d7175c0964077825a150c040801701b207ac62e9357268a1bfc03b89af1d4501de2a18c5d26ae07ec9a28be109e6217c03b85670dca175c2f385c30bda0a141ac864317a90d661ac8c5d17c207ec0be8c891aaa4dfa1acc5430dca170c7618d4b26fd0a166b5937f1e4107ae0968543010207ec03b801701b207ac191935718e64f3434886890fd22fb439e8eb283d704b42a1808103f601dc00b80d90e821cf47518d5120b21b94aae9344825b04b4280808103f60a1406c81eb06b104b6280808103f60a1406c81eb0e1a07ac09680510102036436e41eb825a020429b8016825b036475280d91df6140404081fb050a036409687331e02005cafe80810a0207ec142854928de245c48395490d7a019c294891b2312193c06c80f1078219940f5814700de2a1c364840e825b020428081fb050a036429d815b0e1604b21e0c52901e22c621acc7331e390696afe801681fb0c8c11280e705a21d443ad950928f65dcc40196b2810303f400b95fd010103f606c83c1034a0d64040850100f61524c558ee90ac616f432e80fd16ae603c82c43c18ed606941ac80810a0201ec00b80d90a92150cc5586f5122e1d04a7983c118ba1a1c9a286ff1ae63c943f487fb1de659021e0c01701b21d0462e83e4834b0d6404080d90782012c34d85650bae06943a08f208d3703642a1876b002e354475186e526fe17042df8eeb2ae21cf43fc45658a861dac00b80d90d0e1a349a286ff0fd21fec5f689ae87cb4d1462d43c181b2005c040876b0f050d6606c8efb06b258bc48b91070d360d6606c80170ed6159434683e50096069477d850100ce148c040807b002e03642a494e3122e0f046ae8efd120e0d642b381dd2a92532c34a8585221e1bac93c89bb05150f9600b963507c9159606c8081002e4d8c2b24783a6c6351c20d8e368ebb14d4ae5470d8e823b9a37ad1070d37442c19892c5002d159675787411d4514ee9b18016894b17349ad441b8076082618b853a8103020410443bf802e140401d80e705a25e14b5c408187160efc20d808108ff005c16995f31b8a1a342a492c52ab64d9c198846911de442c37488970d2a242caa4408181020f0220dc0d907c10f0606c8ea4877f005c34683bf05a65dd400b43bf802e58d406c87e487170364c2043498f8e556a040c0d901020e2c2a1834931d223b479143498716005c280807b06925afc3b580d90e761cdc6a889b687170364780850100f60d2404083c1002e1a3406c85491dfa3beca71856503ba245c48394cb0b0a457cb478247062e556c27f90fd0c5d0d26040850100f60d2406c8efe86931dac00b80d931d21ccc6b88f230aca1a6c39e80df06460d2479581eb303651ea040c50100f6005c040838b2c6a0e2c06e80d910e90e2e06c8e4701b2005c72296bf0fc9020606c83bf01ba056a00bc0d90102005c76d41cd8afa15ec48a408f82261c3200bc4a508fe023c00b81cd27aa21f4883841b22160cc42a489072a921a543b580810d7a0364280838b0e52158c2fb8f18894b005c0e6961927a911fe00b81cd27aa21f420d85492312246c252856a8837073400b854927aa21f448394cb0b0a552434a91891236020406c838b2a7e538c39e808f256a3ab4755841b1d65023e00b81cd27aa462448d873d00ce140435e854929c621f4483953f0716532caa48695056a020406c82e707261af42948ac901d6159c3928741011d0e4e79285d71e3d0e2e00b81cd223a0204104c0d91e01073604080170d7a03642a485010ed60734323856b122e441c48388eb08fe0e2c06e8393041262aca20910b28ba572c0dd83310b0a158c6b5873d1e4a269c03d87170f9d08261c5839308fe037400b81cd0a92191c2b5891711d6020435e80d90e7a3acc1a197bf26ea0824c638eac87270e2c23f8017039a1524323856b122e241c883876b0102036428086f531565104885959528ba06ec1988d710b0a0e4c03d989b1d8a1cf4795871786224dd417d824b08525bf4649439383763c8c32380e70e7a3cac275865f25c60e4c0458b188deb11fc1c580dd002e020406c87331d611a6e06c815a8d2f1d0471c453f8046216a1a2c0dd0689141e18d9560839b073423fc08107cb036471d43bf81b21ccc72341cd839a0efc040801701b21e5478e873d1e3e196cc558f18877f1dac00b86bd0a020e2c2fb8081002e03643998f008717020400b80d9068b1d0477041cd8ed6020400b86bd01b214040e680dd1d561ccc2fb812c839b020400b86bd01b2152428087330e82) (ReplayFast.packedGroup 6 0x269c0e0469baa323eca0e0c0171fe607047d980512c9241dc34d8887220e572c9ed856321291a6e5f7865babfa40b2305c257002e182cc778ef88c17182c12b82d300a2155405b80171df23fcc1938965167e05e47d981bd130e13f2314c051002e4f6cb948fc68c17095c00b94271df106ae0d592a88bf71924b694257802e095c82742d384ae005c2fd82d31ec90b9633b82e48bf7005c82745ab802e3f5c7cb864b106d0d8649f80ef2c6d0a5617c87030482508212bc0172126005c84b825706be005c14a83610b5640b49e08887120e438496b90948b57005c2d58017258a556caa6833108263ecc8858183112a4a2c451899e852b095c02880170a8e0a54816873f2136196c84a98c3287a43847d98ff3121e4f1c442912d1d0116ae83b8307031a182a29ec19310f10a5619685470e0a4f14914926b06aa2d9212bc017212e005c7b282950a0216ac12b80170a7916ae2808521052a005c9b182572126027c1af8017205a0ac49e0888f111a235445a96951fe6192c096835720ee25cc18d8c8284af159c18082568a930cac1da8fec8a7b4d64740453b8e7e426a27dc953244911feb40842c88ab2eac1b68ce7106233a2216cc250b9e1d5c3494427a2e6556a20fc7c310ae200a1f6c3c103710f1642b94aa86c3005c7878f131dca155439f8f170cb63c44a1e85b521c21624c61863326323b3c4868ebd037624bc970860f0a7a20149c04295852a02f2176c07718bd0a5627d81508493092483b4207840e0a54749424990be5cdc7f0405d8492010402e9761050e1c54084810b12d50b4e28083ec852b081c73a82b11cd5081ec7b9065056a407a0d2d8f70529054600b8ef881b30f1c1e982eb2f9d02f600b8f6480ef0f5c8bb910e802f069406c815100ee00c40258099002e09442a484f9110e222c9459107120e09948c4910b0f3e55248f583690d8e02f20a8c15101b201dc0d28031002e152428092cd23fa05e418082d30ad6081c03d83e9078a0bb41b095fd08fe42b41fac73721550d8600b87330e7a32ca176c1510a86005c1768360878b0c043a183072cb242021b0d31f20a90bb60a887410e7a1152169c07723fa00c40258099002e09442a484f9122e246c883890704ca462488594410f3e47ac0358361051e04a424e94d307ea0f1439988cc81b301dc0d2803128fa0362142c56731ae1b9206cc1a500ee4b348fe82d3050a0c040bc815100ee005c2a48501084e15ac20f807b07d203647ae8f6f0302190434d40d9802e0104280813b2d7e0bb406c4427834a054403b80170a92140448b89072a921a5420f807b01b23d740c08f330b86457cafe85aa81b3054403b801701b24ad4b5f89391b4e1ccc29d907e883f061c95b8f5c85a7069403b92cd02a2140414282d31ea6412c0c3818100f624e47ce42d3834a01dc8fe830102a2005c3a0830717be41f2142c1a500ee47f418092cd02f205442a482852312246c2b586310a861ad2142c1a500ee47f418092cd02f260ec00b41a5850a05440d280170a8657f4744873326e63a1a142c1a51ce6107c73d82d3050a069469c8d3702a201dc00b8501263a442c44a928b014a05e40c3874100f61d0c7438bc51d15107e0a88017063f150c19595c485a705440d2807706020c1c3764285834a392c0a88017050a4adc0d289111d110a162a18e4b1a7234dc9bf86e51d0e17042df957126ae1d04739415185a60544142831f083e4284399847f213d107e00b95fd063f054416990510e861f6431490a285a70a1403b80170a921c4c0bc82d3084e0c7c20f442782a20a1438985010a9201dca46807b132e060c7ce915f084d0b4e03b8151050a1c4c2808549291a1b7403d4285834a3a0c0a881a5050a39cc00b8077085a17ec7448733312e3a1c94582d30d1a028401793668bf7069400b82852bfa39ca142c077034a0a14216c5010306062472a807b22be2582142c1a500ee005c96283170662442c44a928b014a1d043a183071d0e3a2c1428e7a82a317ec2168f6702a2005c19196bf0276427c39990a08bf710b47b38151002e1c2c4bf442d80ee1bd401885490a02523403d842d0bf6054237ac151034a392c2fdd2b7002d054600b815120a23d9c39d93632141054603b81510bf606942808189031a01ec73d98e90a6d17ee3898151034a01dc7398e831cf60c1c2fd4151802e1bd40a890510e821c3484f415182f21dac0d28077002e14040c4818300f6054403b80170a920cac20fd617307505460208e4b1a7239540e8935b01f25b9429e841f029205443b48c008deb069400b85010a461c4c74186470dea0cac02083b5034e2f7454d8233045e122c3fe8c708e2763c403b46f5834a01dc00b850100f638bc73986f50e1b1a34b4746f5834a1d0474346eb81fe1b5a36ed8ab0a6d1b261da81a729f11a6e799915f1ed10efe8da80a0834b005cb1a83bf0d36005c1df832305a206943b5803b0e66380c12392c52b1a0cfc19e922524ce4a9c1f180f70e251a6ebe380168bdb1ccc82a43bf802e58d41df45ab8ad2181a1dfc1a50e661cec82a42858d1a54e20d2c76b050a005c19181a5077e4e142a190ab0e7a4e8c85743bf802e58d40d28017064617b485085ab077d17b606e8f6c877f382c28083bf2c2201ea2f3c0e7029e5e9a2b2c1a7170a0ed40a797308a7706047dd4537831a)) (q (ReplayFast.packedGroup 6 0x645c011824b126a3e3c8b981e105ba139a14ac0bd002e41dc2dd82952daa40b418492470a661cb44434533802e154444391070f790a5600b9077052a06348494295802e40b40b58311322e10ac305801720ee0c2492388870eba0c441a193930e0a0a5434582a92ffa200a05ec16b06be61bc28085f7002e150c2dd85c30dca02f475480510ce63c4430885331d9d18fe32296d8817b05ac1af986f0a0217dc2dd863f0a86170c37280bc8c7f18fc00b90770d4a061c7f946a5802e41dc352830920591a962dd801720ee05ac1af986f0aa2223c44388f9220e442c19885c30a86140418893ab04aa2394382868b0d0a104c3e8894508b609649fb463f82d60d7cc3785010bee16ec308c16b06be61bc28085c3032e4ebcac0854306860c449d5937518421c143458685049610a44a287a504b20f8c272838c8b7705ac28081c08b57221c2a84097a20a025a0e0c343062225f4c8b90fd2f762e3c0e0932e8aa3029c01a902c838364dc12c838c82d705ac0e095552472182a29fc03f229e367405480750d051006372955d131d0b8634682d3848e0c5cc05870083ef061475e416b8382628c0b587c1038107d68ea831b0a7d05ae00b904f03ee182c0e0854703624bfc169816b033218aca2c82a103ea17342e5950b232633b45bf840085a707dc0e085470c160b4c2b185410b8a0b82169c01703ee07042a392ff036241dc1698017288e0c740f885511e6a3d0c63b8f788aa3199400b85ab0606425431982c1182d0b862b195090a8e620418e8248838307040a842498f32464c38141f78382005c2a182e10492170c31586e51eae3d242a885430b861b94754862b0dba07da124c2e10382005c1248ee5036e3d5a2a8c0171c9a3de40258994849307041708249232215420dbc357036e2da22a8c543002e3aa476e8e3f1ac600cc1bb86731e263c44931855110fa241caa486950ace5cb2124c2e10382005c2dd80371a5e41dc2a186732546511c18e8f431e923cd40f88f79279a06fc18182488b77005c2808ea91ac60ddc17fc5670a860bfc1ab831b174e24ecb1c8b6b0d1e45dc39742e1802e0b840e091911dc90b862aa85430382005c170862b0b761844748903d1e2200cc15781a118d206ecc4f91628c23005c30881a1063a473c8b181bb2eee5102308cedd1c7e00cc157953f26264cfa2ddc5430c56005c35a85bb0c7e005ca1e8ece8b77150c9e38017032e170c9d78f170b761cfc78945bb802e150c9e38d65032e170c9d78d6f21c2243c44e94412216264447281bb0662058494d872702021a943b691930ff61bfa170c0b70a86070417085bb1202150c0e082e10b7619cc00b81ad0c223a4481e8033055e4cfc43e91070ea118460e085430b7606b402885552786007454f83312eee44622ddc0171d7a18443398f1085c302dc2a181c1002e1e0c951867303e20b841609441113222d42dd42e1802e07043c180371a5e41dc2a18673016e4a8c0f8903d1f8e401418181bd05c116ee01b8d2f20ee4a8c18e82e1279a16ea3c1c0171d7a18442eb8f108d6b3c4431fc037323d16ee1818f971fae40fc0be96ea85c300dc17093c28b370cbcb2c4249849213cc5588c13063a03b2170c31d006e4d349e691a10492304a160c1c5058107063e780171eca0704170863f0f9e1e0c2dd85010d6a170c0cb9581275e166c01c814f21c6564429087952c3e08745a746b5802e3ecc84a861180a21ad22ddc017212a3d942a8858900a2151484a8df90072053c0d49823178a426c31e85bb1f66170ca0393d708561db48c990e48b773d9484a95190b764d4c49986108f9f07049d9863e8f2b005c2808521162e425231fc0171fe61e0c31f80bd002e50f484a463f802e3fcc0e082e10f2a150c37285c3002e162431f94131f651e562a18673002e42523c1c1c10bae0b820e0c0170382413a1fbc1832505070600b8e8100964de400b878307ee005c3c181c105a639ac2a18e4d0ce63a4496290e10662049a3c1c1c105a6150c00b8783212e4a1443e89072a7e1e523c1d02d0a861e0c9a847958ce642520e0c7cf03821f743ca47cf802e4f044459189267a3a021c5c30720ed070600b87dd1d0200c402580170ba207047b287cf071648523eec01726c640b23cac0171d0240b47b28ff3009615543ca948a8f9f005c7408783205a3d9402580310d36155483b818d01421e564439107270d1a6e19586c9004e04ca1fbd3631cd50b8600b904f0c160b841fb80171bf21e521fbcd5307ed0b8617080392782221c88380bd288206ec3e7814f2b224b5c00b869a8f9f441c05e92d70f7b014400b8ff327b642523cec0f903224ea2170c039002e159c02995090d060b843cac41b20591e3e47580c485c3182c01c80530d06159ca8482e105a6005c9e08887111a23ac45a8ff303120d5cb8681bb2436194484a8dc721351e0e346902c8eaf638c84a4751a2160cc454f801d278519462608651041d1c4e18d86f50e06172c2e691928deb0654a6446eda3261e6a062c5670376031457686128dbb094cc578ea882d703540b546b5aeee4d4a32dc03527b1182e0e082d3802e424a12bd22f29123e2a0e0c2d3002e095c30581c1212e005c35a8e8100620e2c9ea865a8717005c43f887d25160e2c9178fb28d6b005c7408ff303124c5c36394028383182c12b82d30a02) (q (ReplayFast.packedGroup 6 0x38447b890b10c961cfc85c85bb21661994409449b817a3ffc85a8f711e0a00d435a905b01da0ac418286dd20ee0c6c24d46dd817a12ec0c380a7111e223446a88b50e7e0dd485c83311b8e42cc0e290ca8d6b02f470885f706860c4485893750312522433b888d226a24942b196b30f5642ca299c0bd0a6640cc3c186b48a671e0c05e85330dba3d52299c783032a01ec05e853320be1fcc7858547063a216cc4687432181216e03d80bd0caa417c70a876b21060c0c25d87430e0a43043fa85bb0cca42f4409cc7b038a49c460b47f38caa153c01a8673860a46da305c4bb2db914ce0ca807b0f0602f43058741063a525456685328c17065403d8783017a03b43f9831b0936182c18286728c17153c03d80bd1dc6182c01a94a12d3641723f9c7f30f9e3b8c1818ef08fe71d042a78ee30fcb1954c91478386860c44c8b93750cee093c89a87270ac65acc99791730fde1a4a37ec4bb0c9e57647e1862b217a0714abf93e32a39182e03d80bd1f3e14cc0de85d703e206c40768521156517c601b83c28a674174a8d8f9e8937148456e43bfa81a595a1a0d40d093506569a78194853f090418d954a832b0d040ca829f16be157c1df807d0fc90efe1a083bf032b0a7c7b285f1053e0d045af9097032a1e0c37e4195853e3be481680351bea424c2f883410a6642543c1904f060a028c4438195301a3eca2f8c29f1eca0a7c1a08b5f0c1617c43f2d0970dfb14ec82745f186be61bc2af950901ce0d0c18899172f7644d43f39375071e17c487e86b103aa009c16d91052645182e1a08b5f053e41dc3f28ef90abe54248169097209e424c6fa8d1527820ac40c6888f110e223446a89250c163ecc68690950cbe371c40a83310e4a0a8c1ba86af096a0d5496a94b9220a1f443f7881325061bf45a5460b8fe64254b2692fa8bd70cc46e3429f8bd60d0414f8b5f0abe182c03e83931eb6215e3a18f868bd70d0414f8b5f00b2215cb5b85eb072641543a190ac8bd720040d79673235a4d1433084e319e621bc439869316ba205c2f595f5047116867e985a10302420242bc341053e182c8d68b5f10ad01f603e860690af12542eb8857206641547dc8da7214a54cc9e0485783520e4c03e93ae8f971d04829460b86820a7c1dfc5d7235a2d7c2af83bf0fcd141e0ec9322877f4d1433087f509d60efc43983cd0f0e1ed21dfc0e7268a19843fa84eb0c1621cc0fc878716ba4b8a14fc341077e0a7c3c183b196be20da0cac1950072053cac897f72c8e03e49dc81d3039e0ec43af96c51a660f8a14fc29f077e0d045af87831062141c3e5903320aa3ee49e087430306221c8568d0d0a6642923e5c7cb10171d0480d4809866226123e5c035236a48bc9e08f9c8a0f20c4b1789170a0e5cfc8838331037654723cac3310a0d0efe1a0829f0f2a0efc5af8f471ed60e6c7ae8f331ece039cbd5888d124a191cb6987d50f963dba2d0cfd31a1a43721dfc3bf1a2a202a1dfcb5f0abe0efc81790791f6a427c01a8bef0302221c686909d2f7e20221dfc0e70f96168401a83bf0c0a1f9a2d0d037204e3e540c685b90b411e5614f834116be1e5468a880b106f3d4c3a08f6a90172d7c4058831a0a21d0484f480ba36a028c0528035031a409a3cac0590f2920261df87fb8e7a428a1dfc537077d0a7e14f834116be12523fccee11dfe1cfc78144959dc21d0477f429f8f060d043fc87fb1dfa0a7c18884948ff7157ca8480e70ed60d0c1889299322e5eec1c785f10fca009c125917305b644140ea93228ff3157c30287e50fcf0c44c8b91732f751f9607387ca8f07039c26f87828fbb5efc78147cb89d61e0a3cac039029e2afc3ce478386860c441c84341817a421c3c18795017a0d043e547cf8d4a407418390288f971f2c7b1902b209a4f0444385d7211637c43b5874321222f140bc81971a1a3ec23e5cee31ac21dac0d487c1978a1d0c78647bd860259643524795817a421c05e83411dee3d8c8159089133241323c1c0bd210e02f41a0875da11a1d463a0904c8683039c3e580e706811cb682c874121811a9618486a48e2745dc39346dd8e823dd235ac74120391a96182904a8d2b1d0482546739e16196e3a08ee28c5300d4308c30914c116a6168803b0b525ea2305c34b102e1354c82414980820ed40d38149246117c61a584d3072117560d4814f0076170c07c958128665c042ea45bb8ac617c42a04555a54e03fc01645338fee2f0a284c3310e5d1406195968488db16e40c194ea83eb07d414ac357126a475487e92188493150c2e186e482d70c6c0a8d4f50e2502f605e81b102a202f40b5835f30de509c2368b3f0b75054605e816b0a024aa40c981c0817b05acafe80171df205ac05e964902d602f4b5b860b064a0d7cc3780170c2205447b2834d0ace4ad406e84790e561aac29980171fe640b4740944921290546305816b06be61bc00b855500a20544816803504ae221c88389072882442c14a81bb0662158cbaa89730e521a5428485850c4e14e42e282488c2305ac05e96b70c160d7cc3780170c123d94816909300a200d47d98205245e425496b88868a67207c165953b08f50b76b3e8700852b510416080170c5240120a8c017200640ec32d8fc4817b054405e8017052a182c2dd816b06be61bc7b282dd09cf079c18897b885bb0d0c188937508f2) (ReplayFast.packedGroup 6 0x4c605c81310bae098a098c195026202e48d6817d1f6605ec77c426382fa40b40be8f65026202e48d6817d04c65adc7d98ef9212a413c68683050b55098e09880b9235a05f483b8fb31df242541848d0d0b5502e60ca817d02622d7c2af80b90a8e509c95e904f212e40b47b290930b660ac41318fb3093605fc5af909709760d0484a864b0e7e56142f5909a868305fc0de85590c720e6cb7c4263a84e413c2a385f10c5641dc84a818b060612ec0e285590c72083c45b88af11aa23ac5788374817305f40988b5f212e06540be82631df23d947d9902d212606f40c480352912221c4468341220e440c45a8925212a53b400580b90c960cc4b69820f1b8e212484d426382fa40b40be8ef921263d940ca80352912223c46a88bf06824254131904f060a0ac439f909b1b8e0cc41ba84bb20ee1fdcc2f829f853e0982131d64902fa04c42af9093032a3be47b2803529120d0484a888d124a223c45f81891bf237d402c90770612098c284912f076209041d386cd04b9098e0be81310abe3be483b8309212606547b2803529120d0484a888d124a223c45f81891bf237d402c8509048244bc13183a707630ec42bc874b2f7e426a1d8d52f2aee054c4b84341911a249445a888711d606240e2855906825ad20cac17d032a3fca1cdc8b1115e228c88394ee851b217c2798669183905f6098828d02fa509c1d8417d82620a3401b942716be06541cd91ad1a5e175c1fc845f20aa3ee483e90a5320605f43218d0d115e5bca22fc741284e1cf422f90588737153c146942702622d7c0ca839b08c2427c82a864f0c2e3ee40de8743215a6234c4e907c8c2f193c5af942720aa151c2f8862b214a41f40e2818b248222d448e961088c30654098828d0736509c230874110464142230c28d284e0654098839b0a8e4af42af85470c565bdc2308917220e23ac3e5854f0b660714308caf12a391186b17846087372d7c7fc94270e823f72146c61102622d7c7b581310abe0a3434c8611051a185cb5b839a8c2f185c30881951e823d1c7b48f5d006a152c32186008c2f3a94308c28d0bae185c308854f02620a348d68b5f0f0640ccc818035214a3ee4a9e817b0f2b002c884478382620a3430b86110a9e46b43ee87410f065adc8298f9d317a1e523eec54f20623e540e28795ac2a05eca674783a35a598401a8bef2e0e028230bc28d0bae04c414686110c2e04c41468b5f2d6e125230bd1ad0c2e3ae40be8eee8c2f46b475c8efd1dde06f43218d0d115e5bcc31f8ee131be3c0a308c28d0262157c34c8131032a2d7c7fc81951faa1844098828d235a06547c587410c2e06047f596b71fb9185e3a080350142221c6868fe50e7a637c80a4611832a3b32146c28d02622d7c7b581310c220a345af88370e7a5efc7b74611851a06547528f411e8e3d9c7b480350bb3152ca50450980720f02146c61102622d7c0ca828d0a123bec8178831006a597c48c928b0f060282284c131032a184414686170a1206242a796112942546ca6780350bb23e52284c6110262065414686172c5e546c48b8eb9220e629c0dd85088c2f2d7c30b909d038a3bec2a788310c06533c3c1d6490885185e30b81890a9e58bca5094cf006a071481846179dfa58bc0e2951b122e3ae488385098f2a5472146c6110a9e0a3483c8efb205e0c243f2428d82621e0c3088b5f0a120a342a78616851b153c14694a1066200d46e387ab8e7a40da30bd83920650a362a7962f2942245c000828c8a13065409886110f06193c2a78b5f0abe3bbc77f962f0316245c48f989b220e22e475c85c90f56185c2c9858d0a1264b458c80ed0e7a1f72284c62b0a122ef440a91350ff114260dd86210a12547230bd30d0c4e185c78147ab8a9e1844098962f31363ae448b910700b206544b983312a3a06ec01c83c105ea584a3c1c7830c22153cb7b8efb20f21ad481747838f5618442a78783031240c4b1781c5299d1eae308854f30721e0e308854f2c5e246448b891f124623ac45c8eef1dfa062c0e2834126491b566328c3b10d5184609881950c223f5436a8ff48c23153c0ca8ff5032a3f5476680350c223faa36acecd006a2d7c7fc962f12321d049458fdd2c92095a35ac0350c030c248db41318262058224dc1b120ed058605e9086826302f47b181950262151c3b5849b017a0c743cd87050d161a14429902b0fa200dc03d9427017a41349e18179063a422c32a81c502c206c483a4161860612ec92088b1115e23d4883845b10125472098c0bd1ec602f40ca849b2056153c05e807b0a6600d4098816106365964212d4a12111058601a807b017a1a9483a80a3111a4a2c45a891902c2175cb08908882c3061c32a904d2116071492041318ed60d0c188991705be11e49ba838d0046007412584a102c25adcbd7842508ca13644b987012d9a5acc1f19193226a1f9c2c786d50262189a0b0c311322e0b7c1a1838d09424dd400e802300f602f40e0842b02c21ad42b197bf226a1804a9380932a5e1b5498a870082c30c44c8b82df06860e342509375003a008c2a193a327560584a9387270daa024a35ac6b50dbb0c2483a46b5adee2f32299c0bd1ded126e0ca80bd0a6640e405e90b50936151ca13831d036202f482d8fff20ee0c0c25d86b50bae4f34859866909e6493235ac0bd1ffe416c83b84bb1c26)))) (q (q (ReplayFast.packedGroup 6 0x210459840c5801204c40088157038e031416586350a9600d48db856b0e820c04352891925160d5cab0922f1ca103162da86350426004401a80c50b6a18d42a5805f1cf223dc9e040c58b6a18d42a5805f2cf647bc0628e6512ba24aa0e3c1570b6a18d42a58131001200d400887090426071c3a082b501720d142b5804700920b9c48c891b25164624917975f06ae02dca59913701e2087410d81d1185a30dc6c28d8707e20cea109c54b00be157c35487250a3a20142c294ad0ad5071e098800902ae0b2c0088357296644dc07881d10c6a152c01a91b70ad60c1448c98951f4d055e098801102ae071c1098ad31d09084eb3d8e86838f055c09880090022071c5698357002252cc89b91f301e206ec0e8802902ce3f420e3c05f2cf647bc0e3864f0c9a4044b579018838f0d3489b81bb00be47bcb3d803504265abc0f381c704ae223494588b5123215ac29695411ff261cc8564213806a4044a448189111a22d49294157826200440ab821315a61d0473b42139d0a5abc39e8e8a82af191c0ab4167830616e4450415780121af4098801102ae0b9c1ab82b5296644dcc7c80f1043a084c0e88b8103061d047d241578abe0d34395913709664ad4358805f23da47bc15a86bd0ed6004429589732a52310431091392cfe0e241c2840d10e6320c3fb830920f5002677d843b0b6a18d42a583b106f604c40ab805f0abe0044b15891711d603148e280090d52117c3924009ac56246c8c4891711d6246445d88a3124618d42a580330abe3bac0d282e725ea01bc00680090016003c0a194e706ae16d402f94b3226e4cdc9b6956d185a0d8c0dd821b17023b0c2bc8613186e06140b385db10661c6a1b1c05f296644dc99b956d185a086c0908c37074e0d8c12e40c580be0d3406291ec8877191c098815707620dec008847908f604c40ab83b106f6004423c843b29463bac79082e70a5631043a1865f1e5110ee21d847b855e3b8221dc01101e225e4948805f0abe10ec5648acb0a56199435486190e4910ee00880f10abe0b9c171840b0d521c9428e86211da6199421d44798abe0d34b3d872b226e3c84230c62112f50ec60ab8131076211762a586352c56245c47585b506ae117222fc9a10a391176a5980c5818a44da1fcc0f10cce2b2a1d8c157026200441bd83b115a61d0477443b18abe0d341a291370e561af429595290c423bf21bdc157026200441bd94a31c890dee098815700220dec7218ad32d5e094a1bdc13102ae004434b82cb8b6a18d42a5805f069a47b489b80c5125e247430141578262055c1654319902a197c27594b91881055e752854f008a0c6477e81571dfe47cc1988d4e82af0114896873d10fa3c0c88381571b8d0c66022854f01723bfc8f983310b4a4462165c0111c750aee2a7910711d61842129c73d1c9104c609880bd211104c609885330576094c05e904d0e86422c18c909084a714cc09882bb0ace02f43a882cb2a1218d42a580350ed646dc12994a10f9e05ac03d42cb8c6a152c01a867320bd0aee01a83b10576159c1a6872b08f24ad43b580bd06f61824355807b0c9e5224446892521165abc40f9091059611ec1fc907509ce1f54b698fb087f30c94a9d43b1806a152c31a94a1236e01ec180813a86f702f484642bba56a1af415d43458b6a18d42a5834d0172010cb1591ed21f61e3c48b4131802202f409883452782222c8c4837b1d1e541c7b9437b817a26647b143459d4e3c1c71e83418a9e538ca369506826302f48448011017a3bdc0988e7f1ec63ec417fd1b53109094eb158919251648bc7d84131817a413405e9089006a3d8c0988bc8849301140c741318612592483a40b986f644b2008c0b9288e0d041a282530172175c12482ff16be04c406e8fb3212a413c816909702f606fc01a83050562029c4478887117e440c39f93f92136004497b9344868b04c4816834105fe0ec41a2825316be04c405c9093212e0fe484a873f0632426a1fcc60500720c1401a81fb0312095cb548639111e221c4469537117e440c45a85791f66425c9fd878105620044a0e43b1826202e406e904e868b0d0417f825316be04c405c805301ba424c827902d212e062401a83050562029c447888d11aa22fc45a89250a12090412e83a70eae18e4b5a812d0af241dc0cd9792868304c477c42ff817204c49d98ff284a70584098c1310172236c1298b5f12ed094e05e902b026302e4a2382ff068202e4129813116be0d149e0928b12321d04b0a90a50e860c64856434596be037482a803501ba0d1439e831920b10d168298f9d28ce180a1a0c25301722d7c06e93b101b60fe217fc25316be3bfc1a280b884c722e4b7c425381720d0405e82530bae422405e80dd00f63bdc82693c1111a22d40c48357017a11746e381bb0ca24242129c0bd017204c41a0807b1dee1dac12993c1110e23acb8681bb04c60ddc49a8fb12116422440285b90a965c72131c26305fe4222131d3c1251624643a0826286834ecc05c4263ac5642f2098c0b931c604c405c824900a603741a08b5f07623bfc852909f04c641521d8c2490e82414c8288ee10a96190c2da8189006a23dc05043418492014c06e80bd1dee4134845908904c74f042a586430b6a23da129c0dd209904c605c825300f62d7c06e83f8817302e48c88130832b157c0bed8df0fcd) (q (ReplayFast.packedGroup 6 0x4c400480b90abe04f418096b70a86645c247817c827b47f44439107002200a48d68f471f2a4bf44d24131802202f4098813d1cfd06560e281870c7d04f6004876b0abe08040088131027a391434b8131002204f40048e4531be094a09ec55f00121dac100813c82d70c6c560413d801204c4008813d032a175c0b54195977e152c01a86a50f1105ae73b87411d3504f60948008826300243b580bd006604c409e8d6102d60ddc75381951dc60abca83887d220e175c78492fd19e23aec03d81970f81065605e8ea70bae3c24b5b804531f601ec0e08f090b8618ecc5f947682d704f409880bd1e16196c0b5813d80121dac2af8201027a152c00491ad026200cc00881fd032a06941094195827a06540044299a502619a109cea52b623ae20fec011001204c40148494832b18140ca413d826226a4004413180121dac05e8131027a0ddc109803305323d8c0fe904c8533152cb5b863b0dba46da09ec131001202f409e875c842704c400480bd0bae422a0b5c009027b1dac2fb413180121dac2af8129027a04c41008213235a05aa0fec04526f105ae0fe854b006647f40b591b7110e4d1432091071f0e4bf47e941318012157c3b5813104031aa4392910f2a12150c2a08bc10d1d04c600481290532175c09882008533175c852413d801204a409e82138f7a080615a80c515260e4a09ec76b06ee04f40fec30520a904f63b58377027a05ae33d80c5055e415209ed6c70abe5e849af4131860a414a094c5d7032903169b893768053157c8d6854300be0d34b3d80c523de44dc39584b303e604f44bd4009802200247348009205e002476d8029001202f48154029801204a401481310173202c81940298252002422e801129462b4c2af802906ae52cc05c80f0825300c40048011025205ac2a586352c5646dc48c891712360c04945910723124b340c68f471abe4cfc19882a9071e0e3407484df204d05ae004812900620044098903302d65efc32383fb0a9e58bc8db8919122e246c180928b220e46249668d5f267e063419882a9071e0e3407484df303905ae0049030826347cc1988f470b32357a094c55f069a44dc39581bb100a04a431a85b5040104a602f91ef006204a4a4592cd04ae5f047ec4129acf640cc1a691370376017c8f7888d116a1cf409496af206d04a67ec864f0312494a05cc05f226e4db40dd81671f31002600880b900123a0a062c55f0251002605c8009006a04c42af816b0c0a152c06286bd056a1d040fe80b7008a4cfca018c6926ee21f48c4817903760c04883891b1abe4d2c19886310e521ac482880112cf203a4155821283fb03143a080b920a200240b580b902623d9c02f91ef03f908062a596510ad507f62a580351a0a3fd48db926f06123ed4b249078818b05ac00480b902620314022937920a218ec0fe40c582d6002405c81311ece0314a51854b006a41ac182878882d7002405c80350262157c008816b0a9e011414c86bd056a44b4a018c6926ee1cf443e918902f206ec1808309220e246c6af934b066218c410087290d6242746e38393201e420426f821285334274022937920a2157c0fe82990d521c9440a91d28533194cbdf90da83fb153c01a934b236e245c48d97ad06020c2488391891abe4cfc19882a923e60e3480684df210905ae05c813102d607f418c82cb05310c663a0906883fb004409880b903f90b2e09882bb80222b4a0fec16b0abe07f45698f591f021aa439288150e863e0a0fecf7f294643520b5c0c5213a05acbdf873d1f0505aeb5787fa82530d34372861f226d03167b3967b213d02e605c80090262157c00880c5025216d431a854f006a58ac8db8919122e0c2494582bb245e02840dd81791caa569c73d41299d0a191c01a854f29424d2c8db891906124a2c9178e550b92457cad28e5e818b02e406280111c9502e6062801102d602e40758128833f571c331412980221af417382b515921af429540b982d6002406280350252152c31a80b92c5652348db804512320c24945922f0142067c3cb8f3e825305ac15a86bd0012031401a81310abe004438481fd0a9e0114a018c69267e52349bb873d02f206340dd887d02520c0488386311abe0cc439486b12cf203a4b618213847253741c641fd82d60024062864703fa0ad400886bd1ed214ac18c873d1edd07f67a081c7856a00d4acc948882d7002406280350262157c0e3854b0c6a07f48f983312a121764bb7816b2926472a0b5c0350ed615ac8db8919060a1a949458f3d245e05ac79741fd838e18d42a58009018a04c40fe8213059601149bc9054859700d43398f5a842718d42a58605006a157c30191b71232245c48d830106124a2c8839189245e084c6af933f06620aa41c682ab89d61f9a109cf612c923cea0fec1c7001200d42ec8ff8838f191c0628011038e03ac00481310abe1c240fe81fb04261aa439281291ea63da440a8838842707ec38482e702523e147ad82af1596197c42b41298a9e00d4339812883fb071c00480c503fa3f741a08f4083fb4fd40a380711ea5071e3238131018a00240e3976f03f60d7c3848f6b025300d42a780452a3e4d2c48c891712364a2c8839189245e02ec88c933f0252127415581fc838f04c40628009002203a4bb780350686157c00887290d62071c8db83012cf1071e2a78f6a82af) (ReplayFast.packedGroup 6 0x60c842439789921d0c4908f290b423e1a1c2d0a5160a427a101c3970abe0dec1ad800906ee0ecc1dd839f2a1201c4c6e820301d60f3407d81050eda08d41c28de10dfd0f3600498dd06ee0e7c2af9509072e0dec1dd833b05a600221c2c237046a219420f8384840701c41cb8b3d0abe0dec004837707760e7ca8498dd01e20f3407c80fb020a3ad43b68a8515462a3c546881d0d9a1cac2518a9912de080c7f343cd873e0cec16941f783ee41da1cbc00906ee0e7c2af9509083600241bb83b3073e157ca84839701ee0ec61f1852b0f650e5e1bb839f00120ecc2af950927ba0104016824700110d5e3bc835705d50e16b9c872a83472a5454b8aa91532068c3df83ee86f712cc257872a86ef0024020834d2a590d8e0c2908086af43fc340418586ae061478f4357831a06047e7434d862e00220fbd33903ee3c3a1a2c345230647440e043458e02301c7f6412d8abe0d2c0968861226d0d0e1ca838d06830d34074433bad2e05c218cc1ff04850ba6b62814085bb1bdc33c9182859701041af986f02ce047429587b324f10aee93c85068557089c114960e830b0614763429f86961cac40b917c84a70104b8c825282cf0104010802701ee606c14083b307c65f24961412d80120c8c096816705a203a214ac3e327ba336c28b96fd0a55094e02094f9297a0a0c09282d122c2090e295851682fb05f43f888a9197610e46614213ad8a49d2100c201089a2f445e985a3169108065a38b990b462e5a0fecbe5172a11345e741f5b1721444453884119d1076e16793dd0b6107060e081db197e111467141db88a6113465c41c198de32742248c7a82cf0d2c0b341b7aa5e55dc90f417d896a32dc3f841678e56129c1c64161af0e1b5a096c34b0e56129c1c84129acfe4f7493a4071abfa0022014c34d226e157c3958009064604ec06e8461008212cc19181f30eea04dc13782670e0211cc1c64011a1ae17e2004c009036200240088029063a02c40be800900e2166c008800900e204a4b348547257a070400481b700e104a61af986f02c101c600481b1001201c4c40812880e300240d88009025a00240d8800906be61bc2a3855f064e1c1433c8703257a01c40b3842c838317042a3831d09fe624c00e80ef035a4f0a0b0c547257a157c2eb83270e0a54249e6935d0d5e635a094c161025106962958514833314ac93a40718a8e158c2a08799064e5424038417d8382059e0048327008504a62a392bd0abe1aa40948725004643f4a6c41618a8e4af42e585cd0abe5424376412d805200443dc40b1807a151c8e6939b016101c62dd80708253157c35487250a3a1f2430d40718e06460cb664043807a06648e6402996d20026004902d001205840048ef902522efc094802900120044bb78043060a413a021c0350abe1aa439291f306621af438480a3111646248278e8100e24bd4021851c80e310bc01a8e810146223c44588d5117e462482782af25ea01c41cb8375001a011c02483f1117a097475b88dd11b2253c3a2882b096e130489c88771b4a10bc01a8e810146223c44588d5117e46248f5806f001a050c45e825d07d6413c1ba84b51d6e069c46e8239129e18543a2882b0cc504a6004907700521aa48f986bd002202f4094812d01d6413c0b382af1d0105aeb4b92bc82cf2fbc44788d506120cc4384835106ea12f43a2894d1286059c5678ae505c60ffc1788af908622c0a0b3c6a30d3e090c33788bc825b5dbc014407d80fa2b5a094d4a3005101f656c843115b500a60048ef9002204b401496b705ce0024103904f060a05ac004812d1bea37e4014854300221b942eb85bf0a56558ca94928121d20ee42c08d8c805300d409691ad001241dc014807d0bae3ecc7b2904f212a0604a99920c80fb04a40964029825a150cc688011005203c42af807d0bae150c1ab8166825b00240968ef882d703ac0b541678abe44dc39581db015904f63ea85fa8263017ca59936d01e104b601a801102620024103904f21263a0418291fd1116462409682bb02f904b600480111d02413c18291fd1116462401a8207212a05f400480111d02413c18291fd111a22d444788d505ce081c2af805f027a3ecc0c1812d1f66060c02f904f060a157c0b3835706364cdc5ba416781e207d2096c009209e41dc0968ff3052a0d5c4b4933704362ddc1b58b7a827b017c00480111d02413c18291fd111a22d444788d505ce081c2af813d02ce002401a8011040e3a04827830523fa223c45f829f0cf6425c37f87f70a75059e827830520ee04b48eb8ff2827b3a0429c813d20ee1bd4078852b159104f6827830523fa223445a888f11aa04b49ad8ff28263002477c800900223a040049097056a04c4180830920ee04f47b290932c925dc47d9413d8abe4ad41a6813b0d621abc89b872b037606940b3813c834b12cc008967d0e021a4c3a988252c925ebc0f983cd05d104c60049097026200d4051888b23120ad401a817da67e3d92098c00902620d3489b81bb056a059e0b390928263157c1a6872b226e12cc0dd805f23de04f415a80350146222c4469189116a44b400688bd0cf604c209ec34d226e079c7d9413182620c9416e4131a0ee5b54c258ff2825b18e409640b98faa0af425f81bb305a116a004c0bd026240ac0988edb0abe00243b58201026202e40088e688173))) (q (ReplayFast.packedGroup 6 0x481401185170222136409483e3026a0ba42984111af460d041ca40298012018419583b50222122429c8087008263742af870100521a4415192db01f645b2088c06100120ed4195855f0ffa1bdc0998253004e07fa014c55f2a12018400483b506565a8c380848b0d2200a429d81a280530184004832b076a122c24484a12d4601042af82cb09b200a40f88294810f0ed4020855f2dca03e40cd97d52d3250cc96d852b2d4204dc8b08bb9025249dca948bb080c304440308009229e61dc2a3832d27421c142af805908624af433c816b2ae209bc2208571010e49d2030c00902220cb42a392bd278a01840c9821324d5018600482030222453c030853f01de151c00496c7257a0cb42af87050cf255c42b8897a80c3002410186910222151cc6e855f06be31ccc3795090cf21db48c180fb00c20ecc36b829f27b9018600486910a8e157c639867906be61bcc6e95090eda4af42b882430abe542401f832d229e008c030828130360dfc40b872a84071e6c088416b8abe0164218803b25f200b425692bc825f00ec9124111825e05ac0888009040601c42af805908620eb41a6927b04ea618420d434d807613b4911969c82d704bc004816b0222157c097800904061a4403883ad16aa09b4113843484db00ec6384111822204bc004816b80b2157c218839e82230024097805902d663741018691069a09b4abc8111037249ec134980b069a04bc02c816b0012080c136855f0862102a088c55f00b210c401d850901f24be413483f1011a04440db426d807609d4136927b07d90d360b5843f032200241a6820308661bdc43c4441807603ec2228122886704bc1a6855f00b210c4219443f801201c421ad36301d90b7634898dd10a505ae0048203025e157c02c843102d60c5c16e84338012102e01d870523be08221f5c88920ed05ae004812f0076080c34898dd18e22d740a783450df205aa1a2c87308ce21aa0b5c6f710f2157c02c843125f205aa11ece250881068e0d181fe84271f34b4f41ff8082049429594f90f6645641408023042505862c88140825f0024097834d0abe01c40ff804101b214ec0b081098212068a0b0c34d00e2002402080d903fe157c1d695090406058400480710abe07fc1a6804101b214ec91241ff891e0d34097855f2a1200241018071008203640ff85330232042408780090766157ca8482030d22637438296cd0dae4f74887837b07e2144c0dc8765271a08f4ab895cf103a21ac331431986de2b220ffc34d00e2002402080d90abe54241018533069a01c4004804101b2123c09782030abe0fac0be84e703fe064487e92c5244a12a41ab840d10d60fec6178c5d07263c5a0ffc34d07d605f4b6680710012010406c812f0abe5424101869131ba06e407c816906320fc4215922506ae102c09181ff0cd6189c1a243eb869a01c4004804101b2080c348855f022e0f9428883198012010406c98dd0abe03e41f892c5244a0d5c206840b10d6048c40a87210a564caa0bac31902ea2bec22b8ad686332a5454884531551068e00d96f4825f0d342af9509040601c4004804101b2068c1d9812f075a4f7436b92c501ee48fa097c0090406068c13c834d00e2010406c83eb091e04bca578319086610d4225843f15f910d656c843515b510ce54b8a9108662a62097c2030012068c137827907660d34038804101b20fac247855f2a12141c87e92c5054612a491f877127ba03dc0978cdb0281141e18c8e25152e2a6421b8aa8863341dc825850712dd068e1a680710012010406c855f2a12080cc6e81a30a760a04011979322860c6229dcb3d080a0d5a0d1c00904060d34038804101b2157ca8481a30a671bdcc8e451581f60494222c56f0eed068e1a68071091e068c08b844f09ce2a642228a94834701c41a6848f0012080c02080d907d6157c128882b0346144687e92c5244a1c9443584a90ef2103487f41a39112068a1f5c0410abe542434898dd2d2e0fac07c943325b6257c12392c50eea48fc1d994f90c5a48920d1c1a320ee412c283c74107990fee1fd884f107a2d0a273cadb2ef62ba2226ca991552113454843e5aab6002203ec3e500f904a63d98128897b41440c68ee0896f31e46368449191512ce3bf955a895f002424ec03b26f9126e18b870086b7157c1bd835a892b12541b5836916f512565bb83731745123e004807108f74d8c075447988f234844278ce288f32124423884119c111ce417884719c911865f28bbb179d070e5a281c32aa62c421b1c1fd06c62eac22b844b19b9117e9b18008838310e40e0445d8b8e5c6a21ecb1f105a2c8a11dc663047510ee02080f925b65e3a21cc845316a34844198ce088631e9cb5d41c183824202216c04126f90fe633380f107f22c341b68ae287d703e419d437793664d1c4354203840600242af950906ee0e7e1cf841a87cb0f9421c94fa87cb2bcc2228afc87770eecc848cd087770eec224843d19810eee65a84371971080e101855f00e20024c6e83eb07ca0ddc1dd810907e20b4a1fdcb11106a2c521f8c37b2a1210a4bbc43e5801201c41f5855f2a120ddc1d993dd05a601041f24287879609141ab828687d70f4c1f540d1b106034421b844915e50fbe439880f268d0a26123831705110fae1e382eb1b71080e2af950900120ddc1cf841b04050f366f28de71f5e) (q (ReplayFast.packedGroup 6 0x414a010c55f00c2016421880090042150cc6e935d257a17042df95710445018601085d7001200842a1812900120084030808301520c7c27940a98a86157c19196b726ae54241d693cd0d2204b4278408380c200848d6800900e2020c1ea83c707a20f4c054876b30de34ec70e8d8f1b4607cc17580f11c3e0adc0df8aac810700842a18009010604a69a287f518ad020e004802102c2055c00491ad0252020a0b0c07100c2008400498dd17c22004194869101e20a643d087a30386388c719874120b10186004806102af0c5c9d5802082530f6c094412db1ba0f1c14c406180120c5c00486910042637403083db07a20a62030c06100121a4401091ad31ba04a461f9867004104a63ad92732ab5020e34898dd053101860048021161e1a44c6e855f0a562ee435040218012157c030802102ae240c16e81290106067c45282d10259020e00489030cd600ec1958b390abe016421898dd02c2207c16080830eda1634ad4408386560edc3fe84830956020a0b0c00902c20b5401d832b167212642af8059086263741f187010ffa1fac129876c82c32294004412985ba00240308157120604a44528851258904a6004806102ae240c16e80110cce00840d2816107b204a40cc8b3104da022cb1085970ada0a7a136c00900c2055c48182dd0022199c010816102522c640ccc00906560224042805900121c0c1ad854727c105860d2800900c2055c48182dd0cce008401d832b1672157c02c843131ba04a4168970b2dc2145c04587010ffa1facb3e876d01fe05843ba82672ad215dc2bc960f04da41640bc819885bb0024010806102ae1592160c7eb0842117214fcb31151216bc592424d961a213c59841a58042002401d806102ae240c0b5c9530511055e0d280090042055c030832b2b8e157c0b5812905a20b54096c3ad09e90046008824d025a4314802424384863da47fb81bd1f6d090e1608f41037e3cca0b5c06102ae0084094800904d205ac004832b0485094e07f896c82d71fac0b5424384f209a424192bd0f9a05aa0d2c00900c20cac0ab80210e0a1fac0d2826902d508261b89058834b018400481350041055e0048021007601648ef855f0862082209ac14f18c1008609a800900c20084038852b0f660bac452413580120184010890302ae19ac0048061004201c41e5850122b21a6a010c52b001201840108071034a04d42af8bb904a50696004815700e20084030855f0dee04d4a84829f075a0b740d2824285bb01840ab84db09ba19aa14fc55f2a1200240308071026a1bdc29c815700420a7c0d282dd04874f7412142dd86f6207c31741a58abe542400486150b1a069439595710952117214fc00900c201c41e586f7053e0b741a291c12df50b7614f866b02ad0b2e1658849109e2d02165cb1110822c4a14fc0610dee002419583af052b069c24541578012018419581570e060024030815700e2008409a82dd0011094e95e81ff8b8a310a0cfc4050a01055e038800900c20cac0ab8135004247e429c98dd0abe1c043fe87eb0eda1634313837b033e0d5c452419f8042157c8fc800900c201c409a815706561c043fe98dd0fd61db42c6819e834b164c1d841a392a6451c141419f875e52f4121415780c200240108071026a055c8fc881b2ae216342af92c50e4206920abd1f90a72157c312858d178d00a6232955a8043067c014800900c20cac01095c70abe04d40d187070fd611c44ba81570505068e004806106560084ae380290d22067c09a855f03fe4af447983b50346055e202815683ff00a4030800908c6556a0cfc0290012018401098dd0abe0d7c3c9935718e661bca848691008211dc23885150ed900a6014800900c20cac010819e80530084004806106561c0c038800900c20cac01095c704a600a42af8691052a0a7c3f580410b9e635c2ba85710ade1ac40ff897b06c107fe82c83b503fe048c0d3915907f2004600890c720110a7e004806106560084382429580424af2129c0092a9a018209ac32b07460f1c1e982eb240900a600480610656008438180710012018419580212b8e157c12992bd31ae4d8c014412d8c8a18dc80140298012010419583610052254c8c79224805303ac1fd94ab0e422cf40969055026a00a2129c00900e2018419581b1076a122c0d380f10a562c8458c884b1615093632c96bd0c82402a109d0930c6e4252101c95323520a0a0ccd09b0e820e120b3cbab0872132c09a845506da62d44218cea82af2cf43bc82eb21fe0a5c3974135826a18dc3269062826f04dc6144135a0d21904830412d958e0dbc6144111849a190cb8840d9825a021e426883b168500a659886d1159500860308029034e00241da8041065663742af950900421ff43f586f7114a2ce4a5e876d033215b45b08548804314ac004806106561c042af95090052069c29c8087076a01043d9811101b200841d6853b240a008c28b81572a5e101c09a83e282af157c0048061065614e40438029034e1c04088804101b2008429d92050046145c34896c4826f0dbc1b28ac2825b055c599402180c200a40d380090a72021c195870102221ecc1da855f090604a43bc91c122b204b401080fb2a0504b6004855f0b62199443991730e4a144c5a7412980c25bec00441118f660024348855f2a1201042a3832b06be04b4c37816703b6) (ReplayFast.packedGroup 6 0x25407f41c38a8e214a07fc0ff00aa158c01080772a1200240b081c301da0c5c04841c38012008405e8323071a0d1c89d81418156423207fc00900aa158ca848021189a206cab8807702c2070c16a82c52e164f2c95391050b1e03fc0a041c38042058400480550ac654240ff81c30df615020e1c5632a12313440d957103fe01dc0978091076600ec95394ff0dae08bc10b85730c4d05ce860816b8152417a0b0c00926c6008429281610012008402a8563017a05ac4618701064609cc1388b3d037e0a1c8e0416b82c2002401080bd04ea463c38285472bfa06fa0b0c009004202f40b088c30e020c8c049416180121a44344805502c21bec42941618012058427d87050a8e008405e81bf211a0e341a380aa82c30104004412d829e53fa086c3d7094e128c389405580120c5c02a409381d62c6c5858ac90d9a0dcc82f405580aa008400487010e0a5acc056950900ee203cab88071021a00ec04a8161012604b427683fd244904b6056880f2ae20254274812d025d024e00480550e021c14b599509004201dc056880f2ae2043404a816b0a42024a0b5c00900aa1c0438296b32a12008403b80ad101e55c40868095017a4234097816710e6148401d8091015608bc1e594fe82c3002402a87010e0a5acca84802100ee02b44079571021a058404ac03b05aa09a42aa970a81270024086803b00e20154b5995090e02008438280770a8e4f3404880ed00a6024c1a280090d222d72048c03b0122025495341618012043401d80552d66542438080210e0a02b4407957100ee489413783af254e00b407f83e306a24b12086c071004201543808705015a5acc00480bd0a4a4234086885d0a7605ca086c1c3004201c438080090a4a1c142a3816104f2070c05e802100e201543808009211a1494b5995090e0a02b440795710a8e05ccb5995090e020024010816104fe100c0b580fb0e52044c08641618042002405e936302c1070e05e802100e20154380908d0a4a1c1405685472d66070c42e853b09c603c461841c38042149403887050a8e02f40e180f116162b741b8904c838701545f4800882e7311c39092c482d71c8461980eb01861baca084167880604b607d92a70dad043e292908d01d230c202ac009062e0152054c73f0e8642d202acbf90012067c004936300aa02a40388009025a109c004803b021e12cc144410f817a0084004803b034a043c0e1412d8012109c05e8009004201c4054805501da069401d812d04664df4044828912a605ca096c0a9001200ec02a810f0cc6474421c410f82d6002202ac009084e02f4010807100aa44ec0d2852102cd041e5738ae9105a2baa02ac009084e0152068c03b29fe024c1fe925c80ab00842908021001201c405e913b01a2117c02a40d1865609d40d2908d03ea34d4055405580e203b40048021015244ec348803b017a015413c808501a2089c63840d1852a41d40d2844f020e08a42304055817a0084004807101da37c4054913b0d221a2401d80d1021e089c10d8233045a0ff43bf88c5012653fcbbc805508b2133c28681a503ee35b4320812c821f02f4010800900e203b46f880a922761a4434481fd20ea069408781072d2e0874114822f118d07f600480a900e244ec07680d104de48120abc57302ad034601d82810046024c11682210916068a056c535189902a600480ad00e2008429281fd01a202a20fec5430042002405e914f06524f1419681ad234203bc37284010bd21e843d181071c35034600486910d12008405685250a8601c412880bd26c603ac0fe87a322e64a042a096b30e3e06fc195928904fa2c7449488670d8e034484141fd81d607f44a98929004902b60108525015a45cc1f24173a3a204b2056c173015a008403880bd03fb059c0d241c19cfe423415b904c8347198c8e881c0815b00842948953001202b40108071017a05cc0d1917304060cac8d880d103f9068e0b98009015a008403882510e12094c20489290ede1d540d1832b229a34d4b9c86b71636219c577828f0d862c72129c1730012254c128802596422bdc5918b0b0f7620cc012420392a6080c1418753167a20920fed0830d2a41da0b9c071001202b4461847a815b00240cf80ac820f041c09698b5107d059e21e8b20825b33fc67e882d19f5043e1b1822902cd02b605e802100e20024846812d0a4a06fc2b38077189a02b437d810f0a7602ac69a929101e22fdc630410f80425acc03b8c4d104a1d8c8b996cd017a01c40048525025a06fc344810f25221adcb77811702fa09e4623908c821f14940df80f104a609bc13f8f4520ea055c0b9810f04522d3a0b9c17303fa07dc1c983cc84a7120c0be9074837f03ac5908b1f1082069639690b8825b01c4004812d033f151c1968704825b0024348892912a600848bc8525017a04b419586fb050a05860758b21161626f483a412d80121a444948953004202f4b598c4d22e604b40b0419980120c8c01083810b510586241907482af04fc2ce412d92a624a40be40218012008409698690abe1aa439287c3221e542434698dd02ae106440a828b0dd24e3c3c293ed15761db20abc55f0d52443c39295090d1a47ccc6e94ab078a24b442c974d07de0b5c1458591180504b6010800902530c5caa140618b221db2010c00900c200ec97c80208153150c11140838c76))))) (q (q (q (ReplayFast.packedGroup 6 0x15400880090fc637c4ab8808f10aa02ac02086f909a2059c91240ab87ae45dc1aa8726811f00840088009017a134402a80410df201c43f18525211a023c2b3809110aa3132047c52501d602a418c904c80cb0634aa04011817a00842688055001200443f080650a8e453c9e28477044e4684a1393570712149408684f1211a0f2c055406580ca175c04740a98a4a03ac56e408f80ca150c0049351017a0084268805500ca004440080090df20104086808f09de0ff42029224811f02f401084d100aa01943f4801112ea002402087e1011e03f42f380a881fb134429280d1a11a024662580ab188e55c407d811280cb117c00880bd0042134402a800900ca03f4082803b01220344048849c820b02f401080fd00ca158c268805500221f84004852501d6069458f80911636041429d8ac8820b1b3c0b540fd80ca158c00880bd0042134402a800906460eb4a84810500760b4407e819907ce1ca433b8280820b019405e802109a2015400887e100121494846809129fa0e24c0c40918d121a4437b885280cb02f401084d100aa00240088065020a00ec048813b017a0024010806509a201540088105012200ec238828881a31014068832b3166304425381390e4d0346144932f08e20eb42774091817a002401084d100aa00440328105021a37c40488405012a1fac2774091817a00842688055002204340328df10df20024082852101222fdc068410581d607044338029229902b6292908d00ee09646184065802202f401084d100aa0024191806505a203f4054932f05060eb41f340a980120b4401d8323002202f401084d100aa0434a5583e7050219dc3938df1033101960048323002202f401084d100aa14948468065265e02a41d6837d2f11019600880bd0042134402a810d29560194047c25906fa1c9a032c021017a134402a801100120104348908d0a4a0c8c3f0810f0156311c26f83dd048a0a941a3808f10060a04c0481050ec6042c4a3401180ca02b42a38563017a008426880550ce2175c004803f00224f1423e8288815b01942eb800926c6002418b80ac827346543aa8761100502b6010852100220024010814102c207f401d8289017a134402a806502e602b400482670f2255a42b19509017a008401d84d101da01d49e5802d0272189c3178a11083d07f60048011093a05820b9c95322e20bca0b0c141002202f401084d100aa00249b18160815b02b458541618a4a03ac585809322e202b658f98190159050600880bd00420024191814105a2578c141867712a62fcc8464141804214940048323002202f42688055211a02a48b88c45232a1d543b082e5100502a6141895329f90196008800900ca150c9ab80bd004202a2032c0bd00420194054c1a50152413209dd55b1b060a22032c02100ca00241688525002202f4268805522e2423433191d119f61b2c67b40ffae06230461b406580124d8c00480112742019405e8021093a024e292809280cb004405e802109a20154004832326ae0e3499782832712497c2a3834b2a12254ca5580650e4a0d0c01d808e802302f401084d100aa002434486910dee214c00840658042002405e838d044a0d1c2928140802302f401084d100aa1bdc004804100e20584032801122e209a412c813b03fa453c9e28075011202142d880ff02ae17d45a7413b8042004412c8009017a134402a806502e604ec3f48df1012a556c8b984a90e4d05ce05e802109a201540048065002209a43f581730e461b220b9c4d11be204b607d9570812b0254ab84011804202f426880550dee0584038800900821be434884fb025a00440b9923903fb109c07681c387f642420b9c8030cce1f0cb0781a4802320043338011034a06c4076824c825b0084290812c82771a441a48802825b002401080bd09a2015437c804100e213ec09683d7040504b60048021017a134402a86f9008201c427d806502e6312c05583cb0259019601080bd09a2015437b816100e2002402086f9027645c459e877904d20964a558727052e0bac03283cf2ab616c43e383a526360d8484880eb07f504ee00480210a4a02f426880550dee058403880410df213ec09d80ef1862423209dc009004202f426880550df2010403884fb0dee04ec0b0c5670dca0bb4626413b884e149409d914f278a0aac848413b81d630c41fd90c081ff199c0088cd919f233ec36280ad909e430203bcb1f0d8a2c7202ac021001201542b180ff001201dc111800918ae01de004849b001204ec03b8055004202b437d87a3103e206cab88095025e025401d826f0e9a1484068413b801204ec111813b03fa015209dc0090276070c010852900ee1edc02a8563017a0584a7e817283870c8c380413b8a8e008429480770f6e02f409d81c3034a03c45908841163d070e09d81c30012015401080ad10361e8cab8856300ee058440f85390a521edc05e81ff0796080e055817283ff07742b194bb180208ccbf194108277070c004802100aa01dc056881f0df604ec95a917707960b9427841c3801257f40e141fd80121a24348885283870024010807700aa02f434486910a4a24a40e181be82c314ec191837d05864e64380407780aa158c010800900ee03fe40a8c4d093501de004849b00421484004936300121a44344816100aa158c0109509189a01dc40d95710386) (q (ReplayFast.packedGroup 6 0x1c6331801080470e240738525188e008a00dc19f00350176398873f20cd00963a183930e6e41ca00dc317003200a4012800900364b14010c6bb3225006e00487010d22006c99a967480370064014802500ba00ec01080090e0256240fa908120b201c4137955b258a12a41ae83dd07be0f2c02b87690a12053c00d810902160614693820121a243741cb90da80e30094097805c804b1c0412880092ae61494038839507220574aef802480e31c04ab9852500420024ac480230462311a011d08d002e425a010c70112a6463cad14019833e0c5c00c803b00b2002401480712d661c043488021313249ecb22815d011614748e196c50245008602c80e7044e08b469a93330a3a470cb62811e80330c5c01480710f6e5acc01084310032008c03b8d770eb65b34004972f050201ccaad94b525c2438c10f8579002235cc7148e231c5a26d48404077879e0f6c04984ee80431c0434496b300e200a40048077229a134c0104077801200a403887b72e5e025469a80eb2cc604dc82c904b00ee08f43bf8174812b1c0434496b3001201c427284d327ba14ac28c94c1071e024e1c092c480e3002403887a10f4607d4043ce231c661ccc71a4071862e00a400496b30e021a24348808700e2016404990ef2352057428e89510345024e3d791d10cc611e482c809301fe31ec1b58c6681270164a60973b12d901c60438009154e1c0404380eb0d2201c43d782ca80e300a404380eb022e002482c81370d7601c41ae844d07ba10ec0c240878e021a4434496b300520024043826923520574010809303ea4cd40be8d3f0cc611e2049d08102fa12a49ba4087871a0cfc1c696cd005201c4aad833d24f2257cba5896a80e301040848247244a5e1c0164029801200a40388095258901de113822b01b100a619588d100525b3c02e8701001201c413c82c509064f3c96240718656234401496cf026a017638080092b121a4429280eb01522c8402e8b0b12525cbc0df807715ea005c867405d90920822014c8d106565b34b5986072d9e0cac38086892d6600248e886630052016409a90ef2e7616c2014c0eb0a562c62010c269059e43bcc0d827b027e300a004c45f001100460438b35106a2cc2004c011001202f4010807100ba134434680930052091caad82d301a20c5c9628b8b2ad204ac42c8725085a0b5c87f84ed039e4b82095c77f31660a0a03fc07f03d5046618b88788227150c4c640af8d7a02ba087c6b308e90436c4084b0820b08640f7401b8036055a07ec84908e5034629a9350815b157420c40ab8b8a4ffa04ac37d098902461b38bac80fb621c3be4075861a2cda02ec009002258d4008805d0ac6542403a80090d0e1a3405e802109a201f46e388150a460244377886b06ee0b5c2e28247062e602c91f81e30b1e18ba03ec01100ba158c03a80092aaa01c407580bd00421a3404a9091015a01f405592c4815b1c9436d83fa812b01d400480110d1a025403e974d2589025600480112aaa01c407580bd004202440e1405d812601743f187ef00ea002400880bd00421a1c34684d1012a0b5c1638247062e4b14c059569265e54243b6923f015a040413b8771027e05c408c8576815b0044004868d00820a22055c7210a461b9a04ac0910012004434680210a461bba02ec0bd00420024008955500e20244075805c812700240948010812301d403ec009062e01f2047c77503f101f600480110d1a550c381932f0a86082c39286db0506091c095407580121c34008405da122109c1fd405588d2556a008c009017a008400884d100aa1fd43fb807100ea1f84432805d0a4201f49d0809101d6606458c90b50c8e42ea03ec0bd00420174290801109a2015403a87e100e21f8c3fb80090082043403e808f01a1017600880bd0042134402a807510b201c43fb80090ace258ca848c4d0e4a19dc02e803b02aa2e74276405d8042004405e84d100aa01d442c856705461c9435b8009189a54244b180710a760172048c093095d023e2688df1012901f637b86f9011e02aa03ac009017a0084268805500221fdc03a807d0122024e01d8247062e4b14c05932f06aa007ca84970a812300249b180bd0042134402a801100e201f4048800900ea4e84075852530324232048cb3d0ef2215420691c121fe0a5c393407d801201d424e80bd0042002403a93a100e24d8c049407580e202f401084d100aa00443f187f700121be437b807d229e024412c80ad01fa023c03a812d0b6103f68a785670e5204b406185b0815b043c70a408fa78a023c8a7409180fa008400880bd09a2015437b800900821be43f187f70fea02b42b395bb189a1494846820b012102b6004807d0042004405e84d100aa010403887e30fee02b407e81050a420242087cdd50e82384a082c00900fa02f401084d100aa00443fa87f700e202b407086f70df242d482f8f752176420c80084bb0dfa0da41b28c2681fb00842908021002202f4268805500121f8c3d0957100821be43f780fd07921ed207ec7a102ce0a043da802323e102b69e2914f0dee1be4047c53d01dd01f600493630042023c12c800904f2004405e84d100aa1be403887e30fee37c483a8c3b0156025440b88710e4e12a403e8889045203b2055c0eb0159023e0108521017a008426880550022002484680410fc6024405e802109a2) (ReplayFast.packedGroup 6 0x13a42b0861d2c8a300a08ec11702020024059c05301b600e40a7969524fa1a0c29096c70ac252cc4bc9445052e075c26391e116b6085409080b3320e43bc28e41178012045c82c90d3219a38847be8333002240fc9e08887220e50e49dd81bb315a3f2208bd04f023a045c33087f51b32048c6bf89b0824701dc84a83330cc2150c3fa96651b3215147d98bc502f206bc1c58956822f01dc7b29635212a045c849411d8012426439a9096822f40b40a780392782221c883980d287206ecac88fb28227044c83c81811f69044e0c683988217029c4698374820f089c9d441018012328a07fd04f216e3d9207ece730a963d4c2b58917220e4bf46f797351f3903ae3d2851a81bf112412e40d9ad8e37c203fc0f92ec201fa06ac2d915c101ce0398b5f1ed9034600b8ef6818f5f448fe40bd80620922059d1c30166049205ac48107d502ce8b0811c8153053c5704073806e147c06a8966805f156ca154019801200640399094805306842e18543054202cc8e780ef22c6031c3a44019803200bc06c4019817a61c441580190cd200bc05a882b0032191405e80092132201cb5b9077097e37e41af986f0a8600a4068870b210e15840548ce5166a0e1c36c40d19df2061c7b2819511624a2c9c2902d0612154205ec0b5005e02f483b8009212603440c580df284e3a0407592131ec903ae0e2962927c618fa06fd09303163be49108927112222e49238195205a4adc7b240bd805e02f406cc00901a3413c39c9098817b006405a802f0362002484c8557100e00a4849882b0cce191477c81892fde209c5fd9853205a00d405e96a708c611ac07e8d24817b3be42da8f65038a5954a4440b5803200bc7f940afad8e3862054c8210f921502017c743015200bc00487371e0261c482b40a9803200bc00480a90e6e3c04909905681531cdc2a58f6d1e0242847fd9057038a509c74492c9113222d415e81b120fd021e83a8e7f030e4b32017c737010e00bc00c80091ff6415c06e80171d12423c9378561127a3eea043c7370e7a00bc00c80091ff63db482b90ab177e41fc0ca818711624a2c9239385206900be39b8019005e00242a58ffb20ae428406e948d1d1100be00c873d00123fec7b69057214242ac00b81c50312423c9828e8905be03d4000802f27ce050c5704019810e1ce400c40958c0e3424bcc935e8127037c94b83252d81006604980190196413a049c737010d023e00b904c810f002484c8743003200240659056803706b4a284019810e1ce400d8019209d021e00d80778012426200dc01900121cdc00d407586360544bfc401b8e86415a00cd8ef00ea01dc78880091e2a201c6b2882b06be61bc00880192d6e41dc2a1801b03520c449d586d90e0a1a143458d090ad21fa43b6857f271a142c35c8be7191a112c2288cdf2bd232f203bc07500120064043808f00121cdc3208eb11ae2024c03b8e46812751dc0dd81cb1281023e39b8f22810f1cf439b8f2680ef039c16f81a908de600203ac009003201d41af986f1bf201dc043978b0a3e15a4045c3110db1021e415835f30de004400c854300ea3d9400496b720ee40b41848077212a42644038df91d020c449d586b90e0a1a143458aeb0fd21db431e805d193e3ecc2fa821d02020cea03bc009005101d60048073001255ac00c96b710560d7cc3780110c82121439b80350c0241fa032c7332065006603280191df1006e0048f150e623c4a00cc065212a0194415835f30de0044849902d0032006c83b40658012019439b8f0080cb20ac1af986f0022002400c806500e71cdc85340658e6e428481a907f00372fbc89889a28033006c1af986f105659ac00c405da5fa008e49994de803701748498ef91d02084c84a8f65004616d400d804520ee081419280731f6653d4a4f954080bb20ac1af986f0022002402e8737214e41fc8508e891e0240d43ea818d0066149a02ec00910560d7cc3780110e6e429c8508f6d1d123c04705903500660114102964f1f75008e8498ef9042642543ea85b50036019200cc0090032462c26f805d004501ce8498ef91bf2060cb278fb280e3429c7b68e8925fa3eea02ec0190ffa1eba00cc019065e0096b5996cd0e91006600880190012017403882cb2e5e0c6c012810680bb004400c800900e20c6c3809681104207d41198c2b004b009402e8f13101a4152038c01100320c6c00487010f0e1a4c3d8867507960f2405a401980120c9426f87012d02208489d81f4802300440048019048e556c18b92c50f8e12a4c89835d07ba0f7c1e580712756044c02083a50ed101c6aad87c700e25bec8c1407180825a3c09d401180224e14038401b80623a02008c01900e2004440085430646002402092c5067a0cfca52811900e6065cac0801b09ca021c1f1401b832e5294ac0833f2ae642b400d8e0f3035006e29580ae8023006403888010a860c8c004918b258a0464020807300360e04008821f23b5006e19192c5001255cc1fd837f0a5602bc00d909680e745c427d40718646006403882472ab61f1c8bf91832d1901c600c955b08d65534962833f048e137c020808f00ea08ea014d0970e624262011c6632c1d006e39e83f4803304a400c8543062e1c1200cc0290036006469a80092cc64b1200cc00900365cbc00c83230e021a44ac48929004601c484d80172121))) (q (ReplayFast.packedGroup 6 0x137c2728106801f153471d8edb0066355c6ad80171dee0504049864729c6246448d918928e23b340a3948700de002c0078049008e0acc0a8984f1d710546451892302fe55449e4809d258e559c2be857b0de21bcc3a74093802e3bdc77e80931dde61fc48f88b902ba3b340c598172f65024e00b8ef70ba200640498f0309c21fdca6a866510e61b7c3698d588283005c77b8709019f0a4c28740cd80ea02f60048f0080eb000403a80cd1cd239ec0c692472516246405e962f1c95033603a8001019a1534067814102a218a40188feb2abe3d720a8c0311e8e557c7ea41418a9a050431483110e6e3d7401896c302b605c20a0cf4702ce409a067c0cd00ea000406780cb0a9a18a42a6948d1fd503a6399908c819f15340ab9026819b01d400080cf019a00247b6907f236a2fba067c0750002033406780e929164a2c48c800920fe0504a718e051c12522c4468925116a222c8c481890c9e00c44ad814724b249b494a820d05661d1c2499531129505060e380e980123fea067c01703f60552066c009206901d6000986f00ea34e47348035017a392c2a780091d12033473080e929121cdc443928b1d161ccc88391032ca63a1c6318e850ffe319472a85c9067e439c0f197d4819b3a2401a84df064a1cdc0668e8b0fee5354b66868b0d0a033c91786f51ca9033e32387f7002e39fc69c8887111a24940a88e550b72060cc0685dd1d0a15e432f81a728025f7a066d7f31d1102f601a80171cfe0024744854d222a52847304075b0de050403a854d291a00c419280bd019a3684c3f891925164b340678256819b0c9401884df019a61fc0adc9171236441c8c497e11abd0336c3f89192516621406640cf82f25fa205ed7e5017a62143998e03019d03366be80cc817b1534c7a4075828201d400480bc80eb0504c3780091c163db47fd807505fe3eea0a0c15b0a9a523400b987f12324a2cc4296a50281056e00b815b2916062444391030012423cb5297b32d4e3eec0dd96ec82b7005c0aac00902c100060aa80011c764adc7528045263a16648de400182b64adc725854f1cf60634b178919122e4a2c88380a100024b6488c416baabe3db20adc0412fce05ac95b8173031a4b34443910702b505ce399907c82d74adcafe816a82e358bc7ae416b9eda41fc0b3c18d236a4b320abc18d02ad058684791151ff5057600b91151ded056e3998f6b25b2357a0abd8f525990556c378154817b522c443910703123db42a780bd260a50ac85381bb314e3eea0aac0172bfa5e44123968f2df658ec0ab8733211a380c0aa4157a11e382c0aad45303b505067d891151f1504fe21180f903365814a6881e08277014c0f383390a1104be2ae99211795007e123955b007610ac00f83a52e164df2084c32d278a00ec962824700421aec0848992825b005c82e410186365b8a07fc55d0ce1023601d970b011902ce31d90a681534ee447f811e8047008c9dd4077807202a2027c0b3009e01dc004873720ad02ce8278077809e1d0c027873900ed013e02780b30012416439d90ae816703fc027876b001202cc047812f00b21574218865f020103fe096805901661574218804f0ed6002401c814f023a147c5e58ae112b2562c2c9858d059a03fc87f412d809e00240964139802e423a09bc1832aca000c3ca4135a36a56ca027d34f009e413a080c51f179604dcac540ff8d4e1b6c09c404f9df202cc027817901fe59cc2de9077275e040207fc04f016604d49198fb30306424a027c0b3009e426c044c5bd1359013e84d80b3009e1fdc32f84e310de206400493b7029e069c5f480db0472188431180ff00b2145c28e80892b7a125207fc13b110e441c07f413ba78240b209bc5930b1a1a9c35691e1057e19fa027c0b320ee457c0a78039060e026400493b7026e424c7b290991be63ecc6fb85b90666156c052888f110e223446a91072206249489194390016003c027804d03924b1c4718413082a1bc4aad902d027621dc0e685e1027e0aa41588ae1212d04ee25c813a827f0ccc8918375001610dc963413b855a0dd209cd1e110320dda09bc307276e4d0407f4135a2be07da080c18122be3f2207fd09901fe421a06dc14f2b0d02ce9a780b281ab00d4b0540b381663b84059800913063be4059c009013204043b580d50166036c482813520b2020c6e9905320ae41342978589026e26c4828413789f216d4a7389091256140c388860e826b0024080876b01aa02cc06d812d802e048e39d908e81b7014c06d851f2d8e5d02059c0d5001202cc096812320b102ce06a8101001204d40599058826b00240598ca481ab04043b580d5026e4164330899d026904de08080090ed60354096873b215e382c4d8412d8256040208bc011206d0356080812d026e414c8288f531ba6005c8268039029e2b8406a82cd203600d408b8c6b1f39045e0a78039022d04de0968101026b0024097d0550e66415a096c101001204b439d90a6825b0404004812b0e76053c01c80171c163db484790a101aa2b8481a82cd2782221cc0681171f7504ae004811d8e76056a08bd8ad2fee074c0e784c68203413c08081170a8a37e408e41298fee130a08ec05301b6053cb4a927d261e471a080c117023a002408081238cc21fd46cc805301b600e40a7969524fa06a495886830a424ebc9a2823709ae) (q (ReplayFast.packedGroup 6 0x151c338879b0b3e1d22001c52b2b1d000600180011ce500be086914e800300bc001800123224142017c0090006415c2f680031ba60004828808f005e15840238247062e556c303807d09fe10a49bd4047800600048288543011e00bc2b090570a9a3b8401894190092020c29591b71ab2563c180804705f101267708dd3283201f40418d15236d00be001808f00024144a0c9053010603f2001c003005e005c73f402f800600040248e82802344540089419005d0126a0c831100324f34745403f82f619b2001c0032426000c00085470366151c7b383270a9e06c4a398043156a3fd48f28fb5028e003e0de93e52855000e004800130de000c00780cf002e03a4847402f8ac2017cbd9941b2d4a5fbc27b894903e500462b097b32d4e05b4303400f802200bc00b800f007e423c03d854d002e00c432a950d236e2464180928b2cb2021a01fc011005e005c06c85610115003e00b9689222a422cb5f96b70c76006483a800f212100be850854d005e00fc00c90a3213a34147fa90a10a9a00c4332950d236e2464180928b259a05e40c3907909c21fdc005886e807f3fd4a86891925164b340bc8881088500be00b91152111004677d8f0101961c2c055400f8fea00ba001c001019a000c008800f017600c4aaf97e5002300c401f400f801e10bc008829b1ecd004600780cd0062557c5df8ff4801f003c7b385430e6e0272007c0cd008a1534018800f0022521c7f54011808a153401887370022521c7fe80e51fa900462a1830930fa01bc7fe400fa90e3fd2001d86f0002033403a800f00223db42a780492ce606bc26f80b3000501268558f6d008a005c8478e0b20fe03d481a8049214e180c48b910706f201c2024d0ab1eda011483f804901eb0ad418493768023003cc37800100ea033400880bb8e663daa008d86f017603d41929673100206bc26f83e9002240c481b81010c7601747ca40f5817603d403294a504aa004207ac049017701142a6801700621ccc8469419214a180c31d8917236e441c18480bb25fa41f40dd973f1f71003ec378001001d03ae03790ae801f01d400780cc813b01bc7b7400f801e06a4012809d0032045a04ed6730093457c2a1941902320122007c1a9013a00640128bbf001d00963308bc509d65dfa007c00f004a42a204ec1a90a86005c32e9643180a15fc3f49419272637c48c94075a14201d4399909e80eb03348508f67013a3d9c2a7909d003201d4851409d9bf6027439b90a2813b457c188803109d6197c0758895112e4a2c8c492cd23ea044c0a197ef013903ae022854f1abe02ec19881bb05f60be41c6824b0552500c0bc811317b608e2066c0cd1df503963fa95f2819b005c055cef728320c4400c93cd1e0502760d384df04720764873838d067a0f8c3d6841080eb00c4301863b00e9024e3d380ea800700c48db856b0602245c48d91072312357cc08800280eb46dc180891b2312245c88380311abe4cfc19882a9071a31441c7406f8fea6012017c4eb0cc221bc43993352b9a0eea012d7d117dd002e99a95750fee121a001c045176654d2000c0011ce6000c000808e8007002400090570a9a0094323802f1b5e3f74a378919123e248c45188b900de588c7ce85b902fe4a542ef800302ca10dc03a40038006002ca43406f8002415c2a68025005e36bc7ee946f123e22e482992571f3a01bc0dd9255031601d60d8904a80df00f402f83c1226e0bd4b6f402f804a00042e88ee1291a538c7ee891925164b34c4284bd1f3a5a448254025801200047a9854f008a58bc48b9107017606ec88c83311236462448c88a32516415c017806f1fba00943b9905329223e72037c0011ea658bc48c928b008a153c48b910722320cc4c51802f8ba23b8496691fd310a12f4180802f1f39011e89e8702805f55848254025a20e0714012806e800f03d400380be804b1c3ca8e40138a9618d4b2b400f80324202000c001001e004c01280e5008e05640d5802e808f0c3c0728e5503264ba2012d2131cc2193c2a68e4b061e00942dc817f0a8e1c143e885df30ea2482012c30f0c9e3954434818b008e3a142da96531246177c3e88024808f005c0238e7e80270004c778012805f151c4c440138002484cc378001001e01d42a685d1002601ec6d08f8b0b7206c455a87371ffa0c9c2a3939315a21c1433a80270fa21e343f1876d005e13242f08ff70af202aa017c925123a538a009c001001e01d40d880130066557c2e88ab50c9e153479983270a8e1f14a7140138ba22ad4327854d01260114066802f0b7206f49f988950736083c27e820d0e6e004c4918145013a4f242ef88f10de61dec21b95ec819b15347ca8d45008a15349c340939e8e151c08c4075a4262cfa007c00f00123a22037c5b531cd003e00098ef001e00cc0009213001200fa023c547287d00fe0b58ffa801f00049098047001e002481a8ffb1eda00fc190864f0a9e151c593817900de3eec2dc8583285501be7b68ffb0b92523c985400f808e003c03795fd009101beafe976f2f7e1eac8194049802e40aa023d213008e002481a90a71ff63db49f493c4808f0024007d60320690006c37800100ea3b6c71d8033019a003c752987f122e246c8c480472abe3b32023cedb0a9a0114883864722320cc4019831126ea009c00e951f00da050c154838f071a) (ReplayFast.packedGroup 6 0xb4406740078026011c0058017000e004c0148037001a002481a87d927821954443888d220e22d4a0c90a7038a54741b58bbf2dba41fa01bc009211d00a6006800701ad004e00380091e02001c00480292142002c0069057023a004c85381c50c86000401b81fb0a9e0274a8d81008053002c0048007016e003482b811d0052004e0048017211e382c3b58048801b003400980478016001c2a78009307240d2009c007001242842a18013003203aa009c009000e005ca0c908e801b0004a1380bd000f02dc003800b03f6011c04f80ed001a1cec00981110e66199482a899b009a02fc829404d8002041c09640478026003400581fb0cca001c39d8111016e00243ec90531dc2071405f89d5159a07c2009c0130016011c2a7873b0e66001c82a80170ed6000480d8dd3018a00d4a448887220e440c631812f1f39011e006873b000e4142009c73b000e1ccc00b876b1ba6031482a80491dc1001e0268047001a01940038001001600d4009851f00b2024c16f8311012e03a419f960d09420e32009c0172116004c8444007809a011c006800b205e001c8184065809a011c00687330016019484f90a5006a004e0099488809b011c026803500160034000854f0e6e1ccc00b876b012201ec84890a31c1e522444391072206318c0978fbc80f7002c399800d008e01340488001014601642ae843100f5028e01a800b002e153c2124091806a153ca50909e809b1cdc3998017206640ac81b8db700f5011e0009427001607ec00680470e6e3bec78180fd01a2147c02686651dfa292c05f404d8002509c6ae807a801b1cec39b811320b21fd4086810b0a861ccc005854f0002019c80d90531ba2373432a8035038a5ab42468bb720961bfc051889b030e19ec443888d117e442488388b5001a0134a8e96dd01220982089c00b0caa04342a187370a9e01bc5df90370d6a4202086c10d02161cec00580b700523b82086c001284e6112085c10d002e042a086d4190b7a1cdc00b82552121042ea0c80c4820f147c58c4101923e3eec45c83c32afe41fa06bc00920ad00a632a8001006e34bc0fd831d00524f3412181f1051901ee00082df00b2025c188807701ad002e005807b01ff00241d0407b8016000403d805900123fec6d087330e6e3fe47fe80f585be0c4404b807701d3000428f80590ed600e44ac93df15c1035e00082df0a3e01643b5855d179614642c9858d0d4e45441f187ad0dde1afc1bb40978496035a03bc4d5067e0e32005c001009e03a400582df002e002403b8001009e039c00b876b0e6e03d48488e0f012e239a07ac001009e0b7c073980280ef01dc847400b80ca00d407f8001009e039c2a78009020242ac70590a10e7a58bc32390af123246dc275928b0612028407a907f02f2002a080c065006a03fc000804f01ce005c2a7876b0e661cdc8468e03213e42b4323805909d60c44a3d839105920cfc16d910501ee00e401683a9236e5354184907c81ff150c000804f001203fc855873d01d503fe2a187330e6e01bc85640658012019481a40e981d200247fd800101fe509c074839c81ff03a476640fd801261047804097867e0cf428f809681eb0004027831101ce1dac0a640e98002013ca1380e700123c0439987371dfe3c0c16f980281cb039c01c814f052206a493d83cf2201037e000902b16be40d206bc6ad067a0a9a067d77d000102562c98094819b01649d3402b81ce137cc6681a7029e077c01595da8027223445a888711d606240e2942d281a004a063c00b0cc5031639d904c816704ccb2292048163091c38a8280812b517c03ac1ed06a644da023c6470caa3b42001c7d7122900060048001002e048c00180090fb60002001c09500020d7c18e80b1012a0c74004876b2d8e15845b58749000602cc68480ba800702543b5804700ea000cb63802f0ac21d2490b847f0f35000e18e80430ac21d2418e8009000613fa03ac547063a002428780ff287e033427b931a808f011c00085610e925b1c2a3831d00120d7c3a1873b0fb21e6c38290af214e1a2c34287f70c6a58acb4b807520fe247c7dd82631ff5011e2b096c7008d0256000812b00020254063800913060c6c00480c4818f033c06380091305031e004873b20fe429c18380c6819f00244c1941900120d7c39d87d9026a41fa04ac009012a00044c18001063603163a1873b215e54e433d868d206a0abc18280c4812b0024067876b0002025439d8f6c812b5b1c2b08094819f033c3b5800113060d7c01880d7176e0c1c3468f5d1bbe037a06bd56b06be46dc39d811b0fb1033e3b580cf01ae15343468f6d1c16037e02f807081af033c2a6852d00020d7c68a8f6d1e02428483f903523fa191cc7c8031031a55041579379111e0cc4085800d117e037a067c001019e0d7c39d87d91e0252347fd40cfa2be0b84000835f0e763454780993f0c8e1f62066d6c7065e151c2ae867100121e6c3a48b6b0b8a464c05dd3330a1d01f618d893b00fa2dac99940aba58a02ac03840b3863a4eaa055c68d227a143a04ed62b28de404a03ac56101ae01d2047c3172ab64b149be828916d612a4263408791d6021a005c32500161fdc36a94d4810f16d4bae94148107150c2de81a92c824f5c8dc857f0fd2218a03ac6e312f101c602092c505120ecc2f9401180120042024c55d008f)))) (q (q (ReplayFast.packedGroup 6 0x5642012c41302021c3c9694003805600d408c800302c259ac088812b027201acb27810080070464012812b000604e2012c11106220092015c09500c200ac15a81112806593c0c18100805704443848139034e137c01c80e70056031c06d40618d7a1c240b0818d3196221c445888d0222440c8c48925138a04e41888039029e039c02c8abf0f3a04042dc813d0026046c013824f075213dc275870107224cbc3f787e3067e0a74030851c812b1af4290809502c2026c09c911d0255026e0d384df0072053c0739301023e08fc3af9821005653543314095b19601b64438497025501ae27c855b013616e40c1922f262e221c88388e30e32472a001c0350136632c443805109f209944468925111646244839107061206342ad91cb2d625524036929f00d60cd419b879f0b0e162c2d3869d056654dc2f188770b6e000a048c00d024501be8839103018220240b1402581ce0b7cbf5927a804700c4a42400d822e008c00681a9004a01bc0488b590299024603780310d7a02440ac815b0d82224c1b791fc80df013c051816b02ce2f1439c80bc804b008c1af986f0352009403780818032046a011c00d01c2019c018852b02fa61bc0408023022d02060b9938a8047156c011806f023200c415a8c69037605b48ed810080df044402bc3110105008e0d480670a561c2402b8543062201bc0408083012a201c31e805d01fe501c2e191db266a105c0114083ace6457c04140e1822e0384072c04f02710386006835f30de0614072817501c103960d48709029e039c642819301ca065407380590352053c64280390032065cb87811f004e055457f9348832f039c2a181a9029e32140aa80070bde60120cac1a9029e039c64281930072608c29085690b2a4c045a7811f0bca181a072c54301ce06a40a78c852ce61974647829101ca46e40b0878b070605541848c2a8327254cb0f8120830b06a4384903300f6061402b8039029e001c148846f3046321404a8235010234c422387a9100e2cbc5458b430b46587c595418581ce01ca0bed8f7112505d62a1806f0e6202f20a0c4bb06060dd2083d191001503de0198045055e4e42058c7ed2b2902b605683e2811b0c2c17c403b80b200ec4b6955b258a0c5c07b84a9004202c4046401f92da556c214801e816b003405a98a3020d02d600681408003000405a41738002081a0b8c0012da905b6000951882d7000469d4167800234f20b2c0011b210586000907682bb000478a415b800236ea0acc0011b7d055e0008ece82ab00047114151800236020a6c001209d0516000906082830004787413980023a0209ac0011be504b60008df68257000484341238002424a08ec0012129046e000909a8233000484b411780023fca089c0011ec904460008df8821b000484c410b80023a52084c0011fc1041e0009002820300047d940ff80023e5a07ec0011f8903d60008e5681d700047df40e980023e82070c0011d25037e000900681af000474640d1800240e2067c0011e09031600090b0817f000482d40bd80023a5a057c0011cc5028e0008e74813b00048164095800240f2048c001203d0206000903e80f70004735407380023f5a032c0011db9015e0008dc0809b00047bd404980023dda023c0011afd00de0008f7c805300047ab40238bfe462c67f40178c7a008a006c001001a4644767400d8036002e0008ef8800f06a40054001800200340048029009a012400b8007006e55ac85096353072037a003c007001200a400b8047211d013600b8056808f02bc02340378052003401b80010a3e001c6ac86a70ac2002400b80af0ed6181c684935e806f005c0148036800f001c00480291ed90126024800106be013202bc029001a001c00480011e0201cc84740498052001c00480011eda037482b40298e7600a402b80650002012406e9051001a1534003963530722382032c05700ca0124014801701b200343b580012c6a01ec01a96ad0102158439b86070b8634249a28fbc8103000402480dd018901ee00380010e762382032c0490dc2000402480dd0e76414a02bc00100920374026c04f01fd0126000800d000e35f400b87371ec61cec7b7805901ea3d4a014c0010052511c014800101ba0f82023c00d000215845e5876b012900a639d8028801b002400690ab0002011c06e800d00121d0482b4047801a001c0048f6c807f0b442f34029800e00047a994271d49003639d800c80270bf4993802c801b17b400380010e661f7a005c46f2561001e00080072c6a004c00080170016002484780590019004e000801306be013c00580090755004e000801300b200a4006c00d0016001c2a780090002597c01f840f1f7500a6000801300b2002400580071ff64e9c82b40138012002c09c400d8002004c1af8007016e0024084800c8027002c003854f00120004006942701c20cb47f4965f1232245ca4a80431146441c8368c631f5100360048f010017003405b8013001607ec07680290002001c01d80b70ed60024962824700421aec140835d07ba0f7c02b8715011900360038013001a0002014c317000d004e00080072c6a004c00587331c06005c84680070a9e1dac000955b258a0cfc4b684130662007c0af8fb880270004a138081000d002e00080072c6a5f940038001009e039c005400d816e0024084400bac6a) (q (ReplayFast.packedGroup 6 0x74409884a522be09ac0c88429110e20a408e82f11742155c31989b916c6183404340058ac2017c0b0804f030200140b982e70a563564ac78b7d0206085499b8b4d188253042d69907187900160b097ab111a249444788d506125b1c2b0805f0d7a04d40968545029a048c07282af027a046c002811d03ba5d3c32f8331069e0dd425a800e800b5eac4468925111e22fc4438181006a0c242ab8633004a5b4c2bd857d0fa60014ba992d3002a23a2002c8bf11aa1bc400e887b089224dc33e800480470c245cd4021898212ec17b401d8e1e0dd200bc04100e2016c047400f802e19c42a085c52326003c37f40178a722ef431388110b1a164c8c9867f001f5e649a3400d83121242003c11d0b1204aa000c00900020432001ca9117262e34042836716e9000600181170002027c00381070245001e00680010362058425d83330c96062cac28acd0201000600680070002000c38480b701da04e42a281110016003c09180172c6a04640f2803b0255005e01c809d060a00740b08017003f1cd408c401dad360c6c0da8c590201005e1828035066612ec0c380a7111e221c46a910706ea42dc15495970255003e0888545000e04e400080b7000603b4384800f2ab658d4962803b0952008429093f0801f003400581110a8a001c09c855b013a4f0439a8887001e04648839103023a42dc631812b025e0402007c88d116a221c47581890c9607141df942c801b00040a64007800e019c0008003016e03bc006815702122d648a78072801b019c00080b7000603bc00381470016053407b914f0139001e0018117000e00c4000855b028e335ca428333037606f48ed80e8800f0004001855b000e04241998aab0999001e000855b028e4fd466b833302890006003813900020c2c00e8147001a091c2ad8cd706620be2000c001001e0074006855b028e04040de8022801f003c00e8001028e0034018855b319d003e00e8001001a4fd4091400780ce0004b1a8119001a0d7cc37801d0ab6044498e955b001e104c095815f003e0402000c13900020d7cc378017001a00742ad82df013a00d401c81230312192ca44888d116a001c02c851f0126018c57089590286052c10883e3096a0cfc188838c800f00d4a448887220e440c631888d116a223c47c835f30de040407c81110256001c0288161031e0c2408e81e90b9200ac1af986f022204ac08d83112216510412f8045066206ecb069375192600fc215824f0b1e1db2000c0010231005e000800d003a0464088809d006a150c18898df01061c1408d8bbf0fa200640b0855d030e0c2425f812b014e223c44388f9220e116cb948413280e0402000c017001a0c44022986d00021af400e80030ab602dc3848111027202740918059006a522444391072206318c080803901f2142427b804302c25fbc211819b2b4a5344056816f2cce02a2021c059001a007404e80352912221c883855b2206318c0808509049e1af438484f7048203e44468925116a223c47c818902220c44022986d0612010c02a867b075222f40a58153055201dc1f1405582224cbc380851d0fa21fbc3f196270eda163408e4043803a046c04085c90055005e000941931be0202000c35f016e61bc088804302c20c9402a801701f2066c09c80390e3a108cad383b927720414000405580865adc0b04043801a00740c3809d006a0c2403680a6802f003400e855b008600d402a80eb018a05fc0de85b9245e04dc4438301002d0156006801d0162565407e97b52911010e00e80d1016203fa007c1272b2900362ad800d003a051c0058327292a010c091864b001e040200ec003022d003e0bf800e802f440cac1806e800f066c045400383f602dc00e809f0006001c2ad931d002e00c48e5889525160284917818d020255340b04025a6424bea00bc1fb016e007404f8003002e04e200ed8a30015005eb1a801c801b002ca138138800f001c0fd80b7016a027c001800d024604740888545027200c498e9395112e242ca9f812b004a0534650811903520de45e28101002e046a012c1fb016e027c09c800d023a000c98e9395112e242ca9f812b02220c8c0d483e9023618f402e83790201001e01281fb016e02d404f800302461514003804e804b003408e400781ce04442ea8007019a040431885d302550036c51800b001a0094302813925ce00c444a928b00aa048c050922f0a6e48cc0804055827200c4b398161241a04040ea91da804b61bc0fd80b70016000c0068025027205346e295f3270a048c02a80310d7a04d409682510c0a14dc61c400d816e07ec9a7800c81170c6cbf4400781ce001a041d86d011501ae33080e280c7018c04b4061862e5a7a022c24b277900febab87168057062c05c4027874606da012c0250ab61c240a6852b027200c48af810100d648bc09588870aba563c88391cb06620232012c14d024604441858082803b5fc4027400d80060034066804e801b000cb1a803f009d000e08b809d0016000c027814d2782221c88392e70271000e04e800b006a00342ad835f30de02440158003023259b400e84df064a009402281112fde593c080922f040a221c08e910723960cc49ba838d004e092c15d90e6804b59b409c401d806a156c0b0818d3196221c8838139008a472c8848111066206ec9ba960d003a092c012842924f2) (ReplayFast.packedGroup 6 0x43400b809d000600ec08885450e1604ac2b080250b02007c3504007802e027401d8007256e0532003c117006604e400b809d060e001c44788d5002600a2019c0170072027200bc01700122efc012402d82f60624080969b0245005e015803b005a053406e81390066058408b801700160c240c3954f111622348c488b5252604acbd981bb0cae637c08d40178076005c016c021022e00ac0b083030016061c01a80a7111a22d401d803d02025f5c016403d8076476cb4981bb21960472001c0030016008618e949500550076001800a802f484c0a640138222151401d82af056e027400b8118800700ac0018117035200440a68003022e0024086990f0e72046a001c011029a000c0bd801d02010046088803b00260084385812b0ac200bc0918083002100de01786e102450086065803a803b06240c3812306b20582009c0090219000e08885450076000c0098301060a0c1c04e800902c2005c01d8b6b021a04e408c849f025602ecb47401383f6027c001835f01e204e4018803b2f7a223c44588d5231200dc014809d00420c6c0b08013003900861af8ac105ce1af401040298012043498e83750e6a00a408c4037800604e4157809d056e0464014868d00120434bde888f11f21ce408d8129093605843e898d308b500a634684c10976046c481816080270cc4a59801280070024001400180020542013c001009900560008046801b000401b4005800200a2001c001000a00540018045007e00ec06e804f007a009c0ab819d1f1600ec06e800c804f000c013819d0201009e01d8015007e000c0b08045007a05e4088800b023a043c04e985901a900560008043000701240808045021a000c0798015004d00e6088810f0075005601d8111002a00ec06e804f022e00fc005817b01aa221c88193fb005b1b8408e4003800200e408f8005024a01e40a198550076014c01680490d065c3c022803f01ba013c08b81110016040493f824702f6027418280d50006223412d88b516e617f4a1780d28093000401d80530072142407c9855000a170cbc9835927ae091c1de4045807603740a64043836a001201fd447007500f6370803b8002044a017c5d1005500865b58ac105c60ffc202840d15ae2b6c0108ae6802f1a3400b402b8002002400240278e120096000800480470004024401f8d122f8200ec2af028100360068111002b043c04e400d809e058401a920d111a22d408b97d7023900160898123000a484c00280cb001a007c00e801505710036005800d01960094b528161309e037405781890c96199406e8311256e5a9cbd9802300f50096c1b80cb022d008e0b48022803f057438580ce803b037400e400d8016032c06e800d0572005400ec10b0e16035a00ac0312916222c8c48013a52604aa006c0cb0026037407a800d256e5a9cbd9807b082606ec01a8257233e2602009c0cb00620034b5397b3082606ec12b8887111a440c45a89811f16192c9294005800a048a003c3072a9d0016002814d000e045c00a81b100160434088810f003e1af418d8b6b07e6062404c803900a61a0c325813f003a04042dc8135025a02740958035060a4f0427c855308da223c44388e30af215ec2be88bf22061bc4379801310f609040138937074e26aa00ec03900a61a0c18d83f30ac2147ca2f8bcb1ab2052c2c98ae12c8a54e40404015800e045c0d880f10362002c3258189027200c40a3948b111622348c488b525260834ba4812a800f05340038015288e002a00ac117000e003c005813902c2255445888bb002a051c0b08955116646242a3934d159a032404e812b055e012c034401582c25b1c00a8303005e027200ad6c70ac2151c017831d159a1d2427f8241013a00cc157932904c1001e0a68015003a05840b881170c960c1c05288870132043409584f90aa60094080813b023a001c04340258aa613e418380a5111a22d432584bb042224944438907013216e4a4188e30b46580200ac16102e2005409c401d82c205c418380a5111a22d400a801d30ae5b1c02f816102e20c1c052888d116a043c08681170c961ce4305811b0376009489b850901f2093c17782f502ee5de43f796cc804b058408b8171060e029444688b50c96182c0dd84bb2d8e249404f81b902021414a4196f9028615e42d7811d02425a1c46f80752b9a0d3cbac8bd6803b027c05780f10c9625e40dd860a802b027c033803101e20284445888d231222d400a81090c964a4c0a380bf2e92083200ac0310142223445a8955022d00160028122801f00f40054005800a003c5a8800a801f0434002800f034e0104027875901ca0ed45f4832b002a069c0a4832b2ab6553455c968f16d610740b2957101f649da00ac031034e16e40c1922f110e222c446811b120e462449286492da617743e88579253e122c090812b045a454c4bc400f829a0014072800f2d220402007c031034e013c0c1922f111a02742a28111124a0abc182831b07e62dd45b5927905c610141ff8b4709161f441fb4005800a003c4c5800a801f048c0b0800f009e148c18b955b258a61840a684a9031a0c1c56e8b95018606441138767022217cc1d984b6801f013c0208d752d8e017c0554005821a00146d7800a800b001404e80e5029a4d540954005813a05841848561013e026402780050246039408091fd031a))) (q (ReplayFast.packedGroup 4 0x4400081a90052010403280ff002a2df40c0802d02c1006e06f9033000201040048028801f008412880130272005400d852b1592008c00881a916fa007c0008021001e00740408101022a551c330818129e20582009c0130005006e1288067002a00842958ac90022002400080288017000c015800b000202040d4801f275e2fa42e08060801700ac00d80130272027400b804b26f2002a017c0d9007500b603e803a80535bc401d40279ab200ea011d5290075007e49c803a8023004407840178022053200ac01105cd00362b0803a800b00ec2b0952912f218742a04001805e00140448000800b00dc0114001806e008c0028037002a000402b4005806e00340028739002d004e009804e802f0024013401381ba00ea003c1fb000700240128017013a000c0058315000652540054003806604e400191fd000e058408b80330272000ca458123036a027c004810d002e027401d80130256148c38580f1005a2a6a009c301005200ea001c00702c200cc09c8009002e027401d81171116462400980030602007c0958029848e0ed40208281026602ccbb58d58803f045c0198ebf0271004e0208031022206240bd812302025da403f40038026000c0a64013802e027400381610066027c004835f01e20c4c54881b50049000e00381610012) (q (ReplayFast.packedGroup 1 0x46c01281a900d500160158017000e004c005800502720adc157852b0035002e005812a800b003c009852b004e0034010800b005e00242a18005127a) (ReplayFast.packedGroup 0 0x3000a000400c80090a8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39608 : (runProg 6 (evenMask 217) (s39608,get4 s39608 0) p39608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h56 h74 h85 h98 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u118 Z3204 118),Z7457,(R u1 Z3 1)⟩,⟨Z781,Z4344,Z781,Z781⟩,⟨(R u91 Z1423 91),Z5182,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,(R (R Z6554 u34 34) u98 98),Z2380,Z2380⟩⟩,⟨⟨Z181,Z3353,(R (R Z7696 u34 34) u98 98),Z181⟩,⟨Z930,Z4724,Z930,Z930⟩,⟨Z1547,Z5463,Z1547,Z1547⟩,⟨(R (R Z2564 u34 34) u54 54),(R (R (R Z6840 u34 34) u98 98) u104 104),(R (R Z2564 u34 34) u54 54),(R (R Z2564 u34 34) u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3616,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1095,(R Z4842 u8 8),Z1095,Z1095⟩,⟨Z1765,(R Z5774 u36 36),Z1765,Z1765⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R Z6999 u34 34) u98 98),(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨Z679,Z3886,Z679,Z679⟩,⟨Z1235,Z5081,Z1235,Z1235⟩,⟨(R u74 Z2162 74),(R Z6140 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2955 57),Z7159,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3258,Z7506,(R u65 Z25 65)⟩,⟨Z814,Z4460,Z814,Z814⟩,⟨Z1477,Z5283,Z1477,Z1477⟩,⟨Z2427,(R Z6626 u104 104),Z2427,Z2427⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3441,(R (R Z7757 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z979 91),(R Z4761 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1580 91),Z5506,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,Z6886,Z2616,Z2616⟩⟩,⟨⟨(R u74 Z508 74),Z3742,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1133,(R (R Z4866 u8 8) u36 36),Z1133,Z1133⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5850,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2850,Z7027,Z2850,Z2850⟩⟩,⟨⟨Z706,(R Z4032 u8 8),Z706,Z706⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5101,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2226 44),(R (R Z6312 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7335 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u56 Z3275 56),Z7552,(R u74 (R u65 Z69 65) 74)⟩,⟨Z830,Z4544,Z830,Z830⟩,⟨Z1509,(R Z5375 u36 36),Z1509,Z1509⟩,⟨Z2443,Z6725,Z2443,Z2443⟩⟩,⟨⟨Z326,Z3508,Z7793,Z326⟩,⟨Z1015,(R Z4784 u8 8),Z1015,Z1015⟩,⟨Z1626,Z5656,Z1626,Z1626⟩,⟨Z2649,Z6927,Z2649,Z2649⟩⟩,⟨⟨Z560,Z3786,Z560,Z560⟩,⟨(R u85 Z1177 85),(R Z4901 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6010,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u56 Z2878 56),(R (R Z7072 u34 34) u98 98),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z729,(R Z4152 u36 36),Z729,Z729⟩,⟨(R u27 Z1364 27),Z5129,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),(R Z6372 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z7364,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3302,(R Z7661 u104 104),(R u65 Z129 65)⟩,⟨Z906,Z4621,Z906,Z906⟩,⟨Z1528,Z5416,Z1528,Z1528⟩,⟨Z2477,(R (R Z6783 u34 34) u98 98),Z2477,Z2477⟩⟩,⟨⟨Z390,Z3572,Z390,Z390⟩,⟨Z1035,(R Z4805 u8 8),Z1035,Z1035⟩,⟨Z1647,Z5735,Z1647,Z1647⟩,⟨Z2688,(R (R Z6972 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z640,Z3860,Z640,Z640⟩,⟨Z1202,Z5039,Z1202,Z1202⟩,⟨(R u101 Z1997 101),Z6068,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2939 121),Z7124,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z761,Z4260,Z761,Z761⟩,⟨(R u91 Z1392 91),(R Z5152 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6498,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3184 u54 54),(R Z7426 u104 104),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3233,(R Z7467 u104 104),(R u1 Z8 1)⟩,⟨Z793,Z4368,Z793,Z793⟩,⟨(R u91 Z1427 91),Z5191,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R (R Z6563 u34 34) u98 98),Z2389,Z2389⟩⟩,⟨⟨Z186,Z3373,(R (R Z7735 u34 34) u98 98),Z186⟩,⟨Z934,(R Z4744 u8 8),Z934,Z934⟩,⟨Z1551,(R Z5470 u36 36),Z1551,Z1551⟩,⟨(R u118 Z2574 118),(R (R Z6846 u34 34) u98 98),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R u74 Z491 74),Z3644,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1112,(R Z4848 u8 8),Z1112,Z1112⟩,⟨Z1791,Z5789,Z1791,Z1791⟩,⟨Z2806,Z7004,Z2806,Z2806⟩⟩,⟨⟨Z686,(R Z3988 u8 8),Z686,Z686⟩,⟨Z1244,Z5086,Z1244,Z1244⟩,⟨(R u44 Z2175 44),Z6248,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2975 121),Z7296,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z7513,(R u65 Z32 65)⟩,⟨Z818,(R Z4476 u36 36),Z818,Z818⟩,⟨(R u85 Z1487 85),Z5318,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,Z6672,Z2431,Z2431⟩⟩,⟨⟨Z284,Z3458,(R (R Z7762 u34 34) u98 98),Z284⟩,⟨Z989,(R Z4766 u8 8),Z989,Z989⟩,⟨(R u91 Z1590 91),Z5535,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,(R Z6893 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u27 Z518 27),Z3750,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1138,(R Z4874 u8 8),Z1138,Z1138⟩,⟨(R (R Z1869 u104 104) u108 108),Z5866,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2855 u117 117) u120 120),Z7033,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z710 74),Z4080,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1329,Z5107,Z1329,Z1329⟩,⟨(R u44 Z2233 44),Z6332,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u44 Z3069 44),Z7341,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u56 Z3279 56),Z7566,(R u1 Z91 1)⟩,⟨(R u65 Z866 65),(R Z4560 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1513,(R Z5380 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2447 44),Z6730,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨Z336,Z3536,(R Z7808 u104 104),Z336⟩,⟨Z1021,(R (R Z4789 u8 8) u36 36),Z1021,Z1021⟩,⟨Z1631,(R Z5671 u36 36),Z1631,Z1631⟩,⟨Z2656,Z6934,Z2656,Z2656⟩⟩,⟨⟨(R u74 Z592 74),Z3823,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1182,Z4910,Z1182,Z1182⟩,⟨(R u37 Z1959 37),Z6038,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2915 57),(R Z7087 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z738,Z4172,Z738,Z738⟩,⟨(R u91 Z1379 91),Z5135,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),Z6395,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),(R Z7376 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3311 u120 120),Z7673,(R Z162 u8 8)⟩,⟨Z913,Z4648,Z913,Z913⟩,⟨Z1533,Z5431,Z1533,Z1533⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6796 u34 34) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z401 u104 104),Z3579,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1039,(R Z4811 u8 8),Z1039,Z1039⟩,⟨Z1651,Z5751,Z1651,Z1651⟩,⟨(R Z2695 u120 120),Z6977,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,⟨(R u56 Z1208 56),(R Z5063 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2009 u104 104),Z6080,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2943 121),(R (R Z7132 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z766,(R Z4276 u36 36),Z766,Z766⟩,⟨(R u27 Z1396 27),Z5158,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2359,Z6518,Z2359,Z2359⟩,⟨(R u118 Z3192 118),Z7432,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3240,Z7479,(R u1 Z15 1)⟩,⟨(R Z803 u8 8),Z4412,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1446,Z5205,Z1446,Z1446⟩,⟨Z2404,(R Z6570 u104 104),Z2404,Z2404⟩⟩,⟨⟨Z190,Z3380,(R (R Z7740 u34 34) u98 98),Z190⟩,⟨(R u27 Z945 27),(R Z4753 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1558 27),Z5478,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u118 Z2585 118),(R Z6858 u104 104),(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3661,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z4856 u8 8),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1801,Z5809,Z1801,Z1801⟩,⟨(R u56 Z2811 56),(R Z7011 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4004 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1251 u120 120),Z5090,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2211,(R Z6264 u104 104),Z2211,Z2211⟩,⟨(R u121 Z2979 121),Z7303,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3267,(R (R Z7526 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z822,Z4508,Z822,Z822⟩,⟨Z1501,(R Z5353 u36 36),Z1501,Z1501⟩,⟨Z2435,Z6696,Z2435,Z2435⟩⟩,⟨⟨(R Z296 u69 69),Z3470,(R Z7770 u104 104),(R Z296 u69 69)⟩,⟨Z1002,(R Z4773 u8 8),Z1002,Z1002⟩,⟨(R u91 Z1597 91),Z5584,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z6899,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z544 91),Z3756,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1148,(R Z4886 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z5966,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2864 56),Z7057,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z714 74),Z4096,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u74 Z1345 74),Z5112,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2242 44),(R (R Z6361 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3100,(R (R Z7353 u34 34) u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3283,(R (R Z7646 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z883,(R Z4580 u36 36),Z883,Z883⟩,⟨Z1517,Z5388,Z1517,Z1517⟩,⟨Z2451,Z6767,Z2451,Z2451⟩⟩,⟨⟨(R Z350 u69 69),Z3545,(R Z7814 u104 104),(R Z350 u69 69)⟩,⟨Z1027,(R Z4796 u8 8),Z1027,Z1027⟩,⟨Z1636,Z5691,Z1636,Z1636⟩,⟨(R u56 Z2665 56),Z6940,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u74 Z603 74),Z3830,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u85 Z1187 85),(R Z5014 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1969 37),Z6056,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),Z7094,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z752,Z4212,Z752,Z752⟩,⟨(R u91 Z1383 91),Z5139,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,(R (R Z6455 u34 34) u98 98),Z2329,Z2329⟩,⟨Z3158,Z7388,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z3315 u120 120),Z7680,(R (R Z167 u8 8) u36 36)⟩,⟨Z920,Z4672,Z920,Z920⟩,⟨Z1539,Z5441,Z1539,Z1539⟩,⟨(R u57 Z2499 57),Z6804,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z405 u104 104),Z3595,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1070 85),(R Z4824 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1655,(R Z5761 u36 36),Z1655,Z1655⟩,⟨(R u37 Z2712 37),Z6983,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z666 u69 69),Z3876,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u56 Z1216 56),Z5070,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2102 121),Z6096,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R Z7137 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z772,Z4296,Z772,Z772⟩,⟨(R u27 Z1400 27),Z5165,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,(R (R Z6536 u34 34) u98 98),Z2368,Z2368⟩,⟨Z3196,(R (R Z7444 u34 34) u98 98),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3247,Z7485,(R u65 Z19 65)⟩,⟨Z809,Z4428,Z809,Z809⟩,⟨Z1470,Z5221,Z1470,Z1470⟩,⟨Z2418,Z6596,Z2418,Z2418⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3386,(R (R (R Z7746 u34 34) u98 98) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z970 91),(R Z4757 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1565 27),Z5487,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2600,Z6870,Z2600,Z2600⟩⟩,⟨⟨(R u74 Z504 74),Z3690,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1129 85),(R (R Z4861 u8 8) u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1814,Z5818,Z1814,Z1814⟩,⟨Z2819,Z7022,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z702 74),(R Z4020 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5094,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2220 u108 108),Z6308,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7315,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3271,(R Z7531 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨Z826,Z4524,Z826,Z826⟩,⟨Z1505,Z5370,Z1505,Z1505⟩,⟨Z2439,Z6719,Z2439,Z2439⟩⟩,⟨⟨(R Z321 u8 8),Z3475,(R Z7775 u104 104),(R Z321 u8 8)⟩,⟨Z1011,(R Z4777 u8 8),Z1011,Z1011⟩,⟨Z1617,Z5601,Z1617,Z1617⟩,⟨Z2645,(R (R Z6922 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z554 91),Z3776,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1170 u21 21),(R Z4891 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1891 101),(R (R Z5992 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2868 56),Z7063,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,⟨(R u74 Z1352 74),Z5116,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2285 37),Z6366,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,(R (R Z7358 u34 34) u98 98),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3294,(R (R Z7651 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z898,Z4596,Z898,Z898⟩,⟨Z1521,Z5405,Z1521,Z1521⟩,⟨Z2455,Z6773,Z2455,Z2455⟩⟩,⟨⟨Z382,Z3564,Z7838,Z382⟩,⟨Z1031,(R Z4801 u8 8),Z1031,Z1031⟩,⟨Z1643,(R Z5710 u36 36),Z1643,Z1643⟩,⟨Z2681,Z6947,Z2681,Z2681⟩⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,⟨Z1193,Z5022,Z1193,Z1193⟩,⟨(R u37 Z1973 37),(R (R Z6062 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),Z7112,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z757,Z4244,Z757,Z757⟩,⟨(R u91 Z1388 91),Z5146,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6472,Z2348,Z2348⟩,⟨(R Z3179 u54 54),Z7406,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z175,Z3339,(R (R Z7691 u34 34) u98 98),Z175⟩,⟨Z924,Z4692,Z924,Z924⟩,⟨Z1543,(R Z5454 u36 36),Z1543,Z1543⟩,⟨(R Z2537 u117 117),Z6825,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3603,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z4833 u8 8),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5769 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u118 Z2797 118),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,⟨Z1229,Z5076,Z1229,Z1229⟩,⟨Z2117,Z6128,Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R Z7147 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z776,Z4316,Z776,Z776⟩,⟨(R u27 Z1404 27),Z5176,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2376,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2376,Z2376⟩,⟨Z3200,(R (R Z7449 u34 34) u98 98),Z3200,Z3200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3207,(R Z7462 u104 104),(R u1 Z5 1)⟩,⟨Z783,Z4348,Z783,Z783⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2381,(R (R Z6556 u34 34) u98 98),Z2381,Z2381⟩⟩,⟨⟨Z182,Z3357,Z7701,Z182⟩,⟨Z931,Z4728,Z931,Z931⟩,⟨Z1548,(R Z5466 u36 36),Z1548,Z1548⟩,⟨(R (R Z2567 u34 34) u54 54),(R (R Z6842 u34 34) u98 98),(R (R Z2567 u34 34) u54 54),(R (R Z2567 u34 34) u54 54)⟩⟩,⟨⟨(R u74 Z486 74),Z3619,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1106,(R Z4844 u8 8),Z1106,Z1106⟩,⟨(R Z1786 u36 36),(R Z5776 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R Z7000 u34 34) u98 98),(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨Z680,(R Z3976 u8 8),Z680,Z680⟩,⟨Z1238,Z5082,Z1238,Z1238⟩,⟨(R (R Z2164 u98 98) u108 108),Z6148,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2956 57),Z7162,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3259,Z7507,(R u65 Z26 65)⟩,⟨Z815,Z4464,Z815,Z815⟩,⟨(R u85 Z1481 85),Z5305,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2428,(R Z6628 u104 104),Z2428,Z2428⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3443,(R (R Z7758 u34 34) u98 98),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z980 91),(R Z4762 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1584 91),Z5507,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2619,Z6889,Z2619,Z2619⟩⟩,⟨⟨(R u74 Z509 74),Z3743,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u118 Z1134 118),(R (R Z4867 u8 8) u36 36),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5851,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2852,Z7029,Z2852,Z2852⟩⟩,⟨⟨Z707,(R Z4040 u8 8),Z707,Z707⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5104,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2227 44),(R Z6318 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7337,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3276,Z7555,Z88⟩,⟨(R u1 Z833 1),Z4548,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1510,(R Z5376 u36 36),Z1510,Z1510⟩,⟨Z2444,Z6726,Z2444,Z2444⟩⟩,⟨⟨Z332,Z3509,Z7796,Z332⟩,⟨Z1016,(R Z4785 u8 8),Z1016,Z1016⟩,⟨Z1628,Z5661,Z1628,Z1628⟩,⟨Z2651,Z6928,Z2651,Z2651⟩⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,⟨(R u85 Z1178 85),(R Z4902 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6022,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u56 Z2879 56),(R Z7074 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z732,Z4156,Z732,Z732⟩,⟨(R u27 Z1371 27),Z5130,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2311 101),Z6380,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z7366,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3303,(R Z7662 u104 104),(R u65 Z130 65)⟩,⟨Z908,Z4624,Z908,Z908⟩,⟨Z1529,Z5417,Z1529,Z1529⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6785 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z391,Z3574,Z391,Z391⟩,⟨Z1036,(R Z4806 u8 8),Z1036,Z1036⟩,⟨Z1648,Z5736,Z1648,Z1648⟩,⟨Z2689,Z6973,Z2689,Z2689⟩⟩,⟨⟨Z642,Z3861,Z642,Z642⟩,⟨Z1203,Z5058,Z1203,Z1203⟩,⟨(R u101 Z1998 101),(R Z6070 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2940 121),(R (R Z7128 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z763,Z4264,Z763,Z763⟩,⟨(R u91 Z1393 91),(R Z5154 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),Z6500,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u118 Z3186 118),Z7428,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3234,Z7474,(R u1 Z9 1)⟩,⟨Z796,Z4380,Z796,Z796⟩,⟨(R u91 Z1428 91),Z5192,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R (R Z6564 u34 34) u98 98),Z2392,Z2392⟩⟩,⟨⟨Z187,Z3375,(R (R Z7736 u34 34) u98 98),Z187⟩,⟨Z935,(R Z4750 u8 8),Z935,Z935⟩,⟨Z1552,(R Z5471 u36 36),Z1552,Z1552⟩,⟨(R u118 Z2578 118),(R (R Z6847 u34 34) u98 98),(R u118 Z2578 118),(R u118 Z2578 118)⟩⟩,⟨⟨(R u74 Z495 74),Z3645,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u85 Z1122 85),(R (R Z4849 u8 8) u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1796,Z5793,Z1796,Z1796⟩,⟨(R u56 Z2807 56),Z7005,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z687,(R Z3992 u8 8),Z687,Z687⟩,⟨Z1248,Z5087,Z1248,Z1248⟩,⟨(R u44 Z2179 44),Z6252,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2976 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3264,(R (R Z7522 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z819,Z4480,Z819,Z819⟩,⟨(R u85 Z1493 85),Z5331,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2432,Z6684,Z2432,Z2432⟩⟩,⟨⟨Z287,Z3463,(R (R Z7764 u34 34) u98 98),Z287⟩,⟨Z992,(R Z4767 u8 8),Z992,Z992⟩,⟨(R u91 Z1591 91),(R Z5550 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,Z6895,Z2627,Z2627⟩⟩,⟨⟨(R u27 Z522 27),Z3752,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u118 Z1139 118),(R Z4875 u8 8),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5872,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2856 u117 117) u120 120),Z7036,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z711,(R Z4084 u36 36),Z711,Z711⟩,⟨(R Z1330 u10 10),Z5108,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2235 44),Z6333,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3074,(R (R Z7343 u34 34) u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3280,(R (R Z7633 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4563 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1514,(R Z5381 u36 36),Z1514,Z1514⟩,⟨(R u44 Z2448 44),(R (R Z6738 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R Z347 u69 69),Z3539,(R Z7810 u104 104),(R Z347 u69 69)⟩,⟨Z1022,(R Z4792 u8 8),Z1022,Z1022⟩,⟨Z1632,Z5675,Z1632,Z1632⟩,⟨(R u56 Z2658 56),Z6935,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u74 Z593 74),Z3826,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1183,Z4937,Z1183,Z1183⟩,⟨(R u37 Z1960 37),Z6040,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2916 57),Z7089,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z739,Z4180,Z739,Z739⟩,⟨(R u91 Z1380 91),Z5136,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),Z6396,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),Z7383,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3312 u120 120),Z7674,(R (R Z163 u8 8) u36 36)⟩,⟨Z914,Z4656,Z914,Z914⟩,⟨Z1536,Z5432,Z1536,Z1536⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6798 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R Z402 u104 104),Z3586,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1040,(R Z4812 u8 8),Z1040,Z1040⟩,⟨Z1652,Z5752,Z1652,Z1652⟩,⟨(R Z2696 u120 120),Z6978,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z648,Z3873,Z648,Z648⟩,⟨(R u56 Z1210 56),Z5065,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6084,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2944 121),(R (R Z7133 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z768,Z4284,Z768,Z768⟩,⟨(R u27 Z1397 27),Z5159,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2361,Z6520,Z2361,Z2361⟩,⟨(R u118 Z3193 118),(R (R Z7434 u34 34) u98 98),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3241,Z7481,(R u1 Z16 1)⟩,⟨Z805,Z4416,Z805,Z805⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨Z2406,(R Z6572 u104 104),Z2406,Z2406⟩⟩,⟨⟨Z191,Z3382,(R (R (R Z7742 u34 34) u98 98) u104 104),Z191⟩,⟨(R u27 Z954 27),(R Z4754 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1559 27),Z5479,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2591 u98 98),(R Z6859 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u74 Z499 74),Z3663,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1126 85),(R Z4857 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1811,Z5814,Z1811,Z1811⟩,⟨(R u56 Z2813 56),(R Z7012 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z699,(R Z4008 u8 8),Z699,Z699⟩,⟨(R Z1252 u120 120),Z5091,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2214,Z6272,Z2214,Z2214⟩,⟨(R u121 Z2980 121),Z7308,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3268,(R (R Z7527 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z823,Z4512,Z823,Z823⟩,⟨Z1502,Z5354,Z1502,Z1502⟩,⟨(R u44 Z2436 44),Z6700,(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R Z297 u69 69),Z3471,(R Z7771 u104 104),(R Z297 u69 69)⟩,⟨Z1003,(R (R Z4774 u8 8) u36 36),Z1003,Z1003⟩,⟨(R u91 Z1598 91),Z5587,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2641,Z6900,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z546 91),Z3757,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1158,(R Z4887 u8 8),Z1158,Z1158⟩,⟨(R (R u37 Z1888 37) u38 38),Z5986,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2865 56),(R (R Z7058 u34 34) u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z715 74),Z4104,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u74 Z1347 74),Z5113,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2276,(R (R Z6362 u34 34) u98 98),Z2276,Z2276⟩,⟨(R Z3101 u108 108),(R (R (R Z7354 u34 34) u98 98) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u56 Z3284 56),(R (R Z7647 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z888,(R Z4584 u36 36),Z888,Z888⟩,⟨Z1518,Z5389,Z1518,Z1518⟩,⟨(R u44 Z2452 44),Z6768,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z352 u69 69),Z3546,(R Z7817 u104 104),(R Z352 u69 69)⟩,⟨Z1028,(R Z4797 u8 8),Z1028,Z1028⟩,⟨Z1640,Z5700,Z1640,Z1640⟩,⟨Z2675,Z6941,Z2675,Z2675⟩⟩,⟨⟨(R u74 Z605 74),Z3833,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1188 85),(R Z5018 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1970 37),Z6058,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),(R (R Z7108 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z753,Z4224,Z753,Z753⟩,⟨(R u91 Z1384 91),Z5140,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,(R (R Z6456 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3168,Z7394,Z3168,Z3168⟩⟩⟩,⟨⟨⟨Z172,(R Z3316 u120 120),Z7683,Z172⟩,⟨Z921,Z4676,Z921,Z921⟩,⟨Z1540,Z5443,Z1540,Z1540⟩,⟨(R u121 Z2516 121),(R (R Z6819 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z406,Z3596,Z406,Z406⟩,⟨(R u85 Z1073 85),(R Z4826 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1656,(R Z5765 u36 36),Z1656,Z1656⟩,⟨(R u37 Z2714 37),Z6986,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z668 u69 69),Z3877,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u56 Z1219 56),Z5072,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2106 121),Z6100,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),Z7139,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z773,Z4304,Z773,Z773⟩,⟨(R u27 Z1401 27),Z5171,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2369,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2369,Z2369⟩,⟨Z3197,(R (R (R Z7445 u34 34) u98 98) u104 104),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3251,(R (R Z7502 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z811,(R Z4432 u36 36),Z811,Z811⟩,⟨(R Z1473 u21 21),Z5233,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2420,Z6600,Z2420,Z2420⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3388,(R (R (R Z7747 u34 34) u98 98) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z971 91),(R (R Z4758 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1566 27),Z5491,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2604,Z6874,Z2604,Z2604⟩⟩,⟨⟨(R u74 Z505 74),Z3691,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R (R Z4862 u8 8) u36 36),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1815,Z5820,Z1815,Z1815⟩,⟨Z2821,Z7023,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z703 74),(R Z4023 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5095,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2221 u108 108),(R (R Z6309 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7318,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z3272 56),(R Z7540 u104 104),(R u65 Z64 65)⟩,⟨Z827,Z4528,Z827,Z827⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,⟨(R u44 Z2440 44),(R (R Z6721 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R Z322 u8 8),Z3489,Z7783,(R Z322 u8 8)⟩,⟨Z1012,(R Z4781 u8 8),Z1012,Z1012⟩,⟨Z1620,Z5606,Z1620,Z1620⟩,⟨Z2646,Z6923,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z555 91),Z3780,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1173,(R Z4893 u8 8),Z1173,Z1173⟩,⟨(R u101 Z1894 101),(R Z5998 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2869 56),Z7064,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,⟨(R u74 Z1353 74),(R Z5117 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2291 37),(R Z6369 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),(R (R Z7360 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3296,(R Z7652 u104 104),(R u65 Z125 65)⟩,⟨Z901,Z4604,Z901,Z901⟩,⟨Z1524,Z5409,Z1524,Z1524⟩,⟨Z2464,Z6775,Z2464,Z2464⟩⟩,⟨⟨Z384,Z3566,Z7839,Z384⟩,⟨Z1032,(R Z4802 u8 8),Z1032,Z1032⟩,⟨Z1644,(R Z5714 u36 36),Z1644,Z1644⟩,⟨Z2682,(R (R Z6949 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,⟨Z1194,Z5026,Z1194,Z1194⟩,⟨(R u37 Z1974 37),(R (R Z6063 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),Z7114,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z758,Z4248,Z758,Z758⟩,⟨(R u91 Z1389 91),(R Z5149 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),Z6488,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3180 u54 54),Z7410,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z176,Z3341,(R (R Z7692 u34 34) u98 98),Z176⟩,⟨Z925,Z4700,Z925,Z925⟩,⟨Z1544,Z5457,Z1544,Z1544⟩,⟨Z2541,(R (R Z6829 u34 34) u98 98),Z2541,Z2541⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3613,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z4836 u8 8),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5771 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 Z2798 118),(R (R Z6995 u34 34) u98 98),(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨Z673,Z3882,Z673,Z673⟩,⟨Z1230,Z5077,Z1230,Z1230⟩,⟨(R u44 Z2118 44),(R (R Z6130 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2952 57),(R Z7150 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z777,Z4320,Z777,Z777⟩,⟨Z1420,Z5177,Z1420,Z1420⟩,⟨Z2377,(R (R Z6548 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u118 Z3201 118),(R (R Z7451 u34 34) u98 98),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R Z7463 u104 104),(R u1 Z6 1)⟩,⟨Z784,Z4360,Z784,Z784⟩,⟨(R u91 Z1425 91),Z5185,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R (R Z6561 u34 34) u98 98),Z2382,Z2382⟩⟩,⟨⟨Z184,Z3359,Z7719,Z184⟩,⟨Z932,(R Z4733 u8 8),Z932,Z932⟩,⟨Z1549,(R Z5467 u36 36),Z1549,Z1549⟩,⟨(R u118 Z2568 118),(R (R Z6843 u34 34) u98 98),(R u118 Z2568 118),(R u118 Z2568 118)⟩⟩,⟨⟨(R u74 Z488 74),Z3620,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1107,(R Z4846 u8 8),Z1107,Z1107⟩,⟨(R Z1787 u36 36),(R Z5780 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),(R Z7001 u104 104),(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨Z681,(R Z3980 u8 8),Z681,Z681⟩,⟨Z1239,Z5083,Z1239,Z1239⟩,⟨Z2170,Z6245,Z2170,Z2170⟩,⟨(R u121 Z2973 121),Z7163,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3260,Z7510,(R u65 Z27 65)⟩,⟨Z816,Z4468,Z816,Z816⟩,⟨(R u85 Z1482 85),Z5312,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2429,Z6656,Z2429,Z2429⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3446,(R (R Z7759 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z982 91),(R Z4763 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1585 91),Z5508,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,(R (R Z6891 u34 34) u98 98),Z2621,Z2621⟩⟩,⟨⟨(R u74 Z510 74),Z3746,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u118 Z1136 118),(R Z4869 u8 8),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5852,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2853 u117 117) u120 120),Z7030,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4044 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5105 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2229 44),(R Z6319 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7338,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3277,Z7556,(R u1 Z89 1)⟩,⟨(R u65 Z859 65),Z4552,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1511,(R Z5377 u36 36),Z1511,Z1511⟩,⟨Z2445,Z6727,Z2445,Z2445⟩⟩,⟨⟨Z334,Z3510,(R Z7803 u104 104),Z334⟩,⟨Z1018,(R Z4787 u8 8),Z1018,Z1018⟩,⟨Z1629,(R Z5663 u36 36),Z1629,Z1629⟩,⟨(R u56 Z2652 56),Z6930,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z582,Z3792,Z582,Z582⟩,⟨Z1180,(R Z4903 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1940 101),Z6030,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R Z2880 u54 54) 56),Z7076,(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨Z733,Z4160,Z733,Z733⟩,⟨(R u27 Z1377 27),Z5131,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2313 101),Z6382,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),(R Z7371 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z139,Z3306,(R Z7663 u104 104),Z139⟩,⟨Z909,Z4632,Z909,Z909⟩,⟨Z1530,(R Z5421 u36 36),Z1530,Z1530⟩,⟨(R (R Z2483 u104 104) u108 108),Z6789,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z393,Z3575,Z393,Z393⟩,⟨Z1037,(R Z4808 u8 8),Z1037,Z1037⟩,⟨Z1649,Z5737,Z1649,Z1649⟩,⟨Z2693,(R Z6974 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z643,Z3862,Z643,Z643⟩,⟨(R u56 Z1205 56),Z5059,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1999 101),(R Z6072 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2941 121),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z764,Z4268,Z764,Z764⟩,⟨Z1394,(R Z5155 u36 36),Z1394,Z1394⟩,⟨Z2356,Z6510,Z2356,Z2356⟩,⟨Z3187,Z7429,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3236,Z7475,(R u1 Z10 1)⟩,⟨(R Z799 u8 8),(R Z4384 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1429 91),(R Z5198 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,(R (R Z6566 u34 34) u98 98),Z2401,Z2401⟩⟩,⟨⟨Z188,Z3376,(R (R Z7737 u34 34) u98 98),Z188⟩,⟨Z936,(R Z4751 u8 8),Z936,Z936⟩,⟨Z1553,(R Z5472 u36 36),Z1553,Z1553⟩,⟨(R u118 Z2580 118),(R Z6848 u104 104),(R u118 Z2580 118),(R u118 Z2580 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3647,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1123 85),(R Z4852 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1797,Z5799,Z1797,Z1797⟩,⟨(R u56 Z2808 56),Z7008,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z691,(R Z3996 u8 8),Z691,Z691⟩,⟨(R Z1249 u120 120),Z5088,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2207,(R (R Z6254 u34 34) u98 98),Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z7299 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3265,(R (R (R Z7523 u34 34) u98 98) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z820,Z4496,Z820,Z820⟩,⟨Z1496,Z5333,Z1496,Z1496⟩,⟨Z2433,Z6688,Z2433,Z2433⟩⟩,⟨⟨(R Z294 u69 69),Z3465,(R (R Z7765 u34 34) u98 98),(R Z294 u69 69)⟩,⟨Z1000,(R Z4768 u8 8),Z1000,Z1000⟩,⟨(R u91 Z1592 91),Z5556,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,Z6896,Z2630,Z2630⟩⟩,⟨⟨(R u27 Z531 27),Z3753,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u118 Z1140 118),(R Z4876 u8 8),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1879 37),Z5956,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2857 u120 120),Z7054,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z712,Z4088,Z712,Z712⟩,⟨(R Z1331 u10 10),Z5109,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2236 44),Z6335,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3096,Z7347,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u56 Z3281 56),(R (R Z7643 u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R u65 Z872 65),(R Z4564 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1515,Z5385,Z1515,Z1515⟩,⟨Z2449,(R Z6740 u104 104),Z2449,Z2449⟩⟩,⟨⟨(R Z348 u69 69),Z3540,(R Z7811 u104 104),(R Z348 u69 69)⟩,⟨Z1025,(R Z4793 u8 8),Z1025,Z1025⟩,⟨Z1634,Z5677,Z1634,Z1634⟩,⟨(R u56 Z2660 56),(R (R Z6936 u34 34) u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z596,Z3828,Z596,Z596⟩,⟨Z1184,(R Z4942 u36 36),Z1184,Z1184⟩,⟨(R u37 Z1961 37),Z6044,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2923 57),Z7090,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z747,Z4184,Z747,Z747⟩,⟨(R u91 Z1381 91),Z5137,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R (R Z6453 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),Z7384,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3313,Z7676,(R (R Z164 u8 8) u36 36)⟩,⟨Z916,Z4664,Z916,Z916⟩,⟨Z1537,(R Z5433 u36 36),Z1537,Z1537⟩,⟨Z2488,Z6800,Z2488,Z2488⟩⟩,⟨⟨(R Z403 u104 104),Z3589,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1041,(R Z4814 u8 8),Z1041,Z1041⟩,⟨Z1653,(R Z5758 u36 36),Z1653,Z1653⟩,⟨(R Z2698 u120 120),Z6980,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z660,Z3874,Z660,Z660⟩,⟨Z1212,Z5066,Z1212,Z1212⟩,⟨(R u121 Z2093 121),Z6088,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z770,Z4288,Z770,Z770⟩,⟨(R u27 Z1398 27),Z5162,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2365,Z6526,Z2365,Z2365⟩,⟨Z3194,Z7438,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3245,Z7482,(R u1 Z17 1)⟩,⟨Z807,Z4420,Z807,Z807⟩,⟨Z1457,Z5214,Z1457,Z1457⟩,⟨Z2414,Z6588,Z2414,Z2414⟩⟩,⟨⟨Z192,Z3384,(R (R (R Z7743 u34 34) u98 98) u104 104),Z192⟩,⟨(R u91 Z964 91),(R Z4755 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1560 27),Z5480,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,(R Z6861 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u74 Z500 74),Z3665,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1127 85),(R Z4858 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1812,Z5815,Z1812,Z1812⟩,⟨(R u56 Z2815 56),(R Z7014 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z700,(R (R Z4012 u8 8) u36 36),Z700,Z700⟩,⟨(R Z1253 u120 120),(R Z5092 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2217 u108 108),Z6276,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2981 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z3269 56),(R (R Z7529 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z824,(R Z4516 u36 36),Z824,Z824⟩,⟨Z1503,Z5361,Z1503,Z1503⟩,⟨Z2437,Z6712,Z2437,Z2437⟩⟩,⟨⟨(R Z298 u69 69),Z3472,(R Z7772 u104 104),(R Z298 u69 69)⟩,⟨Z1005,(R Z4775 u8 8),Z1005,Z1005⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨Z2642,Z6917,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z548 91),Z3763,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1167,(R Z4888 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1889 101),Z5988,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2866 56),(R Z7060 u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z716 74),Z4112,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u74 Z1350 74),Z5114,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u37 Z2278 37),(R (R Z6363 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3102 u108 108),(R (R Z7356 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3291,(R (R Z7648 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z894,(R Z4588 u36 36),Z894,Z894⟩,⟨Z1519,Z5401,Z1519,Z1519⟩,⟨(R u44 Z2453 44),(R (R Z6769 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z380,Z3550,Z7833,Z380⟩,⟨Z1029,(R Z4799 u8 8),Z1029,Z1029⟩,⟨Z1641,Z5705,Z1641,Z1641⟩,⟨Z2676,Z6942,Z2676,Z2676⟩⟩,⟨⟨Z608,Z3835,Z608,Z608⟩,⟨(R u85 Z1189 85),(R Z5020 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1971 37),Z6060,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),Z7109,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z754,Z4227,Z754,Z754⟩,⟨(R u91 Z1385 91),Z5141,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,Z6460,Z2342,Z2342⟩,⟨Z3174,(R (R Z7401 u34 34) u98 98),Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z173,Z3317,(R (R Z7688 u34 34) u98 98),Z173⟩,⟨Z922,Z4684,Z922,Z922⟩,⟨Z1541,Z5445,Z1541,Z1541⟩,⟨(R u121 Z2523 121),(R Z6821 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z429 u10 10),Z3599,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1079 85),(R Z4827 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1657,(R Z5767 u36 36),Z1657,Z1657⟩,⟨(R (R Z2722 u21 21) u54 54),Z6988,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R Z669 u69 69),Z3879,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1222 u8 8),Z5073,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2109 121),Z6114,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z7141,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z774,Z4308,Z774,Z774⟩,⟨(R u27 Z1402 27),Z5172,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2371,Z2371⟩,⟨(R u118 Z3198 118),(R (R Z7447 u34 34) u98 98),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3252,Z7503,(R u65 Z22 65)⟩,⟨Z812,Z4448,Z812,Z812⟩,⟨(R u85 Z1475 85),Z5261,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2421,(R Z6610 u104 104),Z2421,Z2421⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3390,(R (R Z7754 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z973 91),(R Z4759 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1570 27),Z5492,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2606,Z6880,Z2606,Z2606⟩⟩,⟨⟨(R u74 Z506 74),Z3692,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R (R Z4863 u8 8) u36 36),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1817,Z5822,Z1817,Z1817⟩,⟨Z2824,Z7025,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z704 74),(R Z4024 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5099,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,(R (R Z6310 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7333 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u56 Z3273 56),(R Z7541 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z828,Z4532,Z828,Z828⟩,⟨Z1507,(R Z5373 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2441 44),Z6722,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨(R Z323 u8 8),Z3491,Z7787,(R Z323 u8 8)⟩,⟨Z1013,(R Z4782 u8 8),Z1013,Z1013⟩,⟨Z1621,(R Z5616 u36 36),Z1621,Z1621⟩,⟨Z2647,(R Z6924 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z557 91),Z3783,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1175 85),(R Z4895 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1895 101),(R Z6000 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2876 56),Z7070,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z726,Z4144,Z726,Z726⟩,⟨Z1355,Z5127,Z1355,Z1355⟩,⟨(R u101 Z2304 101),(R Z6370 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3110 57),(R (R Z7361 u34 34) u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3297,Z7654,(R u65 Z126 65)⟩,⟨Z904,Z4612,Z904,Z904⟩,⟨Z1526,Z5410,Z1526,Z1526⟩,⟨Z2465,Z6781,Z2465,Z2465⟩⟩,⟨⟨Z385,Z3568,Z7845,Z385⟩,⟨Z1033,(R (R Z4803 u8 8) u36 36),Z1033,Z1033⟩,⟨Z1645,(R Z5715 u36 36),Z1645,Z1645⟩,⟨Z2683,(R Z6951 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z621,Z3858,Z621,Z621⟩,⟨Z1199,Z5029,Z1199,Z1199⟩,⟨(R u101 Z1995 101),(R (R Z6064 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2936 121),(R (R Z7118 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z759,Z4252,Z759,Z759⟩,⟨(R u91 Z1390 91),(R Z5150 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R (R Z6494 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3181,(R (R Z7424 u34 34) u98 98),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z179,Z3351,(R (R Z7693 u34 34) u98 98),Z179⟩,⟨Z927,Z4704,Z927,Z927⟩,⟨Z1545,Z5461,Z1545,Z1545⟩,⟨(R (R Z2562 u34 34) u54 54),Z6833,(R (R Z2562 u34 34) u54 54),(R (R Z2562 u34 34) u54 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3614,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z4838 u8 8),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5772 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u118 Z2799 118),(R (R Z6996 u34 34) u98 98),(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z674,Z3883,Z674,Z674⟩,⟨Z1232,(R Z5078 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2129 44),(R (R Z6132 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2953 57),(R Z7151 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z778,Z4324,Z778,Z778⟩,⟨(R u91 Z1421 91),Z5180,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2378,(R (R Z6550 u34 34) u98 98),Z2378,Z2378⟩,⟨(R u118 Z3202 118),(R (R Z7452 u34 34) u98 98),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3219,(R Z7464 u104 104),(R u1 Z7 1)⟩,⟨Z790,Z4364,Z790,Z790⟩,⟨(R u91 Z1426 91),Z5190,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z6562 u34 34) u98 98),Z2388,Z2388⟩⟩,⟨⟨Z185,Z3372,(R (R (R Z7733 u34 34) u98 98) u104 104),Z185⟩,⟨Z933,(R (R Z4741 u8 8) u36 36),Z933,Z933⟩,⟨Z1550,(R Z5468 u36 36),Z1550,Z1550⟩,⟨Z2571,(R (R Z6844 u34 34) u98 98),Z2571,Z2571⟩⟩,⟨⟨(R u74 Z489 74),Z3642,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1109,(R Z4847 u8 8),Z1109,Z1109⟩,⟨(R Z1788 u36 36),(R Z5787 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R Z2804 u117 117) 118),Z7003,(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨Z685,(R Z3984 u8 8),Z685,Z685⟩,⟨Z1241,Z5085,Z1241,Z1241⟩,⟨(R u44 Z2172 44),Z6247,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2974 121),Z7169,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3262,(R (R Z7512 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z817,Z4472,Z817,Z817⟩,⟨Z1483,Z5316,Z1483,Z1483⟩,⟨Z2430,Z6660,Z2430,Z2430⟩⟩,⟨⟨(R Z272 u38 38),Z3456,(R (R Z7761 u34 34) u98 98),(R Z272 u38 38)⟩,⟨Z985,(R Z4765 u8 8),Z985,Z985⟩,⟨(R u91 Z1586 91),Z5530,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,Z6892,Z2623,Z2623⟩⟩,⟨⟨(R u74 Z511 74),Z3749,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u118 Z1137 118),(R Z4871 u8 8),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5854,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7032,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4048 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u44 Z2230 44),Z6328,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7339,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u56 Z3278 56),Z7559,(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4556 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1512,(R Z5379 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2446 44),Z6729,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z335,Z3512,(R Z7807 u104 104),Z335⟩,⟨Z1019,(R Z4788 u8 8),Z1019,Z1019⟩,⟨Z1630,(R Z5670 u36 36),Z1630,Z1630⟩,⟨(R u56 Z2654 56),Z6931,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u44 Z583 44),Z3805,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1181,Z4906,Z1181,Z1181⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6032,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u56 (R Z2881 u54 54) 56),(R (R Z7085 u34 34) u98 98),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨Z737,Z4164,Z737,Z737⟩,⟨(R u91 Z1378 91),Z5132,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2316 101),Z6394,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3138 121),(R Z7372 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z141,Z3309,(R Z7665 u104 104),Z141⟩,⟨Z911,Z4640,Z911,Z911⟩,⟨Z1531,Z5424,Z1531,Z1531⟩,⟨(R Z2485 u104 104),Z6791,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z396,Z3577,Z396,Z396⟩,⟨Z1038,(R Z4810 u8 8),Z1038,Z1038⟩,⟨Z1650,Z5750,Z1650,Z1650⟩,⟨(R Z2694 u120 120),Z6976,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z644,Z3866,Z644,Z644⟩,⟨Z1206,Z5061,Z1206,Z1206⟩,⟨(R u101 Z2000 101),Z6078,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2942 121),(R (R Z7131 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z765,Z4272,Z765,Z765⟩,⟨(R u27 Z1395 27),(R Z5156 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,Z6512,Z2358,Z2358⟩,⟨Z3188,Z7430,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3239,Z7478,(R u1 Z11 1)⟩,⟨(R Z801 u8 8),Z4404,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1430 91),Z5199,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,(R (R Z6568 u34 34) u98 98),Z2403,Z2403⟩⟩,⟨⟨Z189,Z3378,(R (R Z7739 u34 34) u98 98),Z189⟩,⟨(R u27 Z941 27),(R Z4752 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1554 27),Z5476,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2582,Z6850,Z2582,Z2582⟩⟩,⟨⟨(R u74 Z497 74),Z3651,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1124 85),(R Z4853 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1799,Z5808,Z1799,Z1799⟩,⟨(R u56 Z2810 56),(R Z7010 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4000 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1250 u120 120),Z5089,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2209,(R Z6262 u104 104),Z2209,Z2209⟩,⟨(R u121 Z2978 121),Z7301,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z3266 56),(R (R Z7525 u34 34) u98 98),Z35⟩,⟨Z821,Z4504,Z821,Z821⟩,⟨Z1500,Z5338,Z1500,Z1500⟩,⟨Z2434,Z6694,Z2434,Z2434⟩⟩,⟨⟨(R Z295 u69 69),Z3469,(R (R Z7768 u34 34) u98 98),(R Z295 u69 69)⟩,⟨Z1001,(R Z4770 u8 8),Z1001,Z1001⟩,⟨(R u91 Z1596 91),Z5579,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩⟩,⟨⟨(R u91 Z541 91),Z3754,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u118 Z1141 118),(R Z4882 u8 8),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 Z1880 37),Z5958,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2858 u117 117),Z7056,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z713,Z4092,Z713,Z713⟩,⟨Z1344,Z5110,Z1344,Z1344⟩,⟨(R u44 Z2239 44),Z6358,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z3099 u108 108),Z7349,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 Z3282 56),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u1 Z100 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4572 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1516,Z5387,Z1516,Z1516⟩,⟨Z2450,Z6744,Z2450,Z2450⟩⟩,⟨⟨(R Z349 u69 69),Z3542,(R Z7813 u104 104),(R Z349 u69 69)⟩,⟨Z1026,(R Z4794 u8 8),Z1026,Z1026⟩,⟨Z1635,Z5678,Z1635,Z1635⟩,⟨Z2662,(R Z6938 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u74 Z602 74),Z3829,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u85 Z1186 85),(R Z5013 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1962 37),Z6046,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),Z7093,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z751,Z4192,Z751,Z751⟩,⟨(R u91 Z1382 91),(R Z5138 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2325,(R (R Z6454 u34 34) u98 98),Z2325,Z2325⟩,⟨(R Z3155 u117 117),Z7387,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z3314 u120 120),Z7678,(R (R Z166 u8 8) u36 36)⟩,⟨Z918,Z4668,Z918,Z918⟩,⟨Z1538,Z5436,Z1538,Z1538⟩,⟨(R u57 Z2490 57),Z6801,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z404 u104 104),Z3591,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1069 85),(R (R Z4816 u8 8) u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1654,(R Z5760 u36 36),Z1654,Z1654⟩,⟨(R Z2699 u120 120),(R (R Z6982 u34 34) u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3875,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u56 Z1214 56),Z5067,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2096 121),Z6094,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,(R (R Z7136 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z771,Z4292,Z771,Z771⟩,⟨(R u27 Z1399 27),Z5163,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,(R (R Z6534 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u118 Z3195 118),Z7440,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3246,Z7484,(R u1 Z18 1)⟩,⟨Z808,Z4424,Z808,Z808⟩,⟨(R Z1469 u21 21),Z5215,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2415,Z6594,Z2415,Z2415⟩⟩,⟨⟨Z193,Z3385,(R (R (R Z7744 u34 34) u98 98) u104 104),Z193⟩,⟨(R u91 Z967 91),(R Z4756 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1564 27),Z5481,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2597,(R Z6862 u104 104),Z2597,Z2597⟩⟩,⟨⟨(R u74 Z501 74),Z3689,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R (R Z4860 u8 8) u36 36),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1813,Z5816,Z1813,Z1813⟩,⟨Z2817,(R Z7015 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z701,(R Z4016 u8 8),Z701,Z701⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5093,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2219 u108 108),Z6280,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7312 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3270,(R (R Z7530 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z825,Z4520,Z825,Z825⟩,⟨Z1504,Z5366,Z1504,Z1504⟩,⟨Z2438,Z6713,Z2438,Z2438⟩⟩,⟨⟨Z300,Z3473,(R Z7774 u104 104),Z300⟩,⟨Z1008,(R Z4776 u8 8),Z1008,Z1008⟩,⟨Z1615,Z5596,Z1615,Z1615⟩,⟨Z2644,Z6921,Z2644,Z2644⟩⟩,⟨⟨(R u91 Z550 91),Z3775,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1168,(R Z4889 u8 8),Z1168,Z1168⟩,⟨(R u101 Z1890 101),(R (R Z5990 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2867 56),Z7062,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z717,Z4116,Z717,Z717⟩,⟨Z1351,Z5115,Z1351,Z1351⟩,⟨(R u37 Z2284 37),(R (R Z6364 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3103 u108 108),(R (R Z7357 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3293,(R (R Z7650 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z896,Z4592,Z896,Z896⟩,⟨Z1520,Z5403,Z1520,Z1520⟩,⟨(R u44 Z2454 44),(R Z6771 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨Z381,Z3563,Z7836,Z381⟩,⟨Z1030,(R Z4800 u8 8),Z1030,Z1030⟩,⟨Z1642,Z5707,Z1642,Z1642⟩,⟨Z2677,Z6945,Z2677,Z2677⟩⟩,⟨⟨(R Z616 u108 108),Z3837,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u85 Z1190 85),Z5021,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1972 37),(R (R Z6061 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),(R Z7110 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z755,Z4228,Z755,Z755⟩,⟨(R u91 Z1387 91),Z5145,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R Z6462 u104 104),Z2345,Z2345⟩,⟨Z3177,(R Z7403 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z174,Z3319,(R (R (R Z7689 u34 34) u98 98) u104 104),Z174⟩,⟨Z923,Z4688,Z923,Z923⟩,⟨Z1542,Z5452,Z1542,Z1542⟩,⟨(R u121 Z2529 121),Z6824,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3602,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4828 u8 8) u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1658,(R Z5768 u36 36),Z1658,Z1658⟩,⟨(R u118 Z2796 118),(R (R Z6992 u34 34) u98 98),(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R Z670 u69 69),Z3880,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1228,Z5074,Z1228,Z1228⟩,⟨Z2112,Z6126,Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R Z7146 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z775,Z4312,Z775,Z775⟩,⟨(R u27 Z1403 27),Z5175,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2374,Z2374⟩,⟨(R u118 Z3199 118),(R (R Z7448 u34 34) u98 98),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R Z7504 u104 104),(R u65 Z23 65)⟩,⟨Z813,Z4452,Z813,Z813⟩,⟨Z1476,Z5282,Z1476,Z1476⟩,⟨Z2424,(R Z6614 u104 104),Z2424,Z2424⟩⟩,⟨⟨Z247,Z3405,(R (R Z7755 u34 34) u98 98),Z247⟩,⟨(R u91 Z977 91),(R Z4760 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1571 27),Z5493,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2615,Z6885,Z2615,Z2615⟩⟩,⟨⟨(R u74 Z507 74),Z3696,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1132,(R (R Z4865 u8 8) u36 36),Z1132,Z1132⟩,⟨Z1854,Z5837,Z1854,Z1854⟩,⟨Z2849,Z7026,Z2849,Z2849⟩⟩,⟨⟨Z705,(R Z4028 u8 8),Z705,Z705⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5100,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2224 44),(R (R Z6311 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7334,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3274,(R Z7545 u104 104),(R u65 Z67 65)⟩,⟨Z829,Z4536,Z829,Z829⟩,⟨Z1508,(R Z5374 u36 36),Z1508,Z1508⟩,⟨(R u44 Z2442 44),(R Z6723 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨(R Z324 u8 8),Z3495,Z7789,(R Z324 u8 8)⟩,⟨Z1014,(R Z4783 u8 8),Z1014,Z1014⟩,⟨Z1622,Z5636,Z1622,Z1622⟩,⟨(R u56 Z2648 56),Z6926,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3784,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1176 85),(R Z4896 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1898 101),Z6008,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2877 56),Z7071,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z728,Z4148,Z728,Z728⟩,⟨(R u27 Z1363 27),(R Z5128 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),(R Z6371 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),(R Z7362 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3300,Z7656,(R u65 Z127 65)⟩,⟨Z905,Z4616,Z905,Z905⟩,⟨Z1527,Z5415,Z1527,Z1527⟩,⟨Z2471,Z6782,Z2471,Z2471⟩⟩,⟨⟨Z387,Z3570,Z7851,Z387⟩,⟨Z1034,(R Z4804 u8 8),Z1034,Z1034⟩,⟨Z1646,(R Z5716 u36 36),Z1646,Z1646⟩,⟨Z2687,Z6953,Z2687,Z2687⟩⟩,⟨⟨Z639,Z3859,Z639,Z639⟩,⟨Z1201,Z5033,Z1201,Z1201⟩,⟨(R u101 Z1996 101),Z6066,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),Z7122,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z760,Z4256,Z760,Z760⟩,⟨(R u91 Z1391 91),(R Z5151 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R (R Z6496 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3182 u54 54),Z7425,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z180,Z3352,(R (R Z7695 u34 34) u98 98),Z180⟩,⟨Z929,Z4708,Z929,Z929⟩,⟨Z1546,Z5462,Z1546,Z1546⟩,⟨(R Z2563 u54 54),(R (R Z6839 u34 34) u98 98),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),Z3615,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z4840 u8 8),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5773 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R Z6997 u34 34) u98 98),(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨Z675,Z3884,Z675,Z675⟩,⟨Z1233,Z5079,Z1233,Z1233⟩,⟨(R u74 Z2150 74),(R Z6138 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2954 57),Z7158,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z780,Z4328,Z780,Z780⟩,⟨(R u91 Z1422 91),Z5181,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,(R (R Z6552 u34 34) u98 98),Z2379,Z2379⟩,⟨Z3203,(R Z7453 u104 104),Z3203,Z3203⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39608 ok39608)
