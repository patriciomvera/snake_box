import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s36505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211577) (lf 8191183113528157863958) (lf 90117)) (node (lf 125906229436579) (lf 1026933973664432206) (lf 891820483728162884) (lf 125906229436579)) (node (lf 15369576645) (lf 1135019264605601868) (lf 15369576645) (lf 15369576645)) (node (lf 892971) (lf 138003205521488) (lf 892971) (lf 892971))) (node (node (lf 1384593) (lf 3506535) (lf 1153043560733065242) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1135033558861054054) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 1022413881831981068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753462165680) (lf 8191183108030599725068) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1812111379) (lf 119855693643820) (lf 6936768495413189017636) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 1035947767908483116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 1130491477735243802) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 8191093037137563779086) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120409073868947) (lf 1116991672560844852) (lf 882802290162434096) (lf 120409073868947)) (node (lf 1548349) (lf 8412643138097551884340) (lf 1548349) (lf 1548349)) (node (lf 17181687968) (lf 1022424879364341808) (lf 17181687968) (lf 17181687968)) (node (lf 3227907) (lf 6936723450620822208532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3195205) (lf 891795195766030358) (lf 1335431)) (node (lf 15503532199) (lf 125351037157381) (lf 118753430536272) (lf 15503532199)) (node (lf 127007486173379) (lf 1144027563506188366) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 639588118269378572) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 3252619) (lf 7010555469509138186272) (lf 13624270987)) (node (lf 105015240155307) (lf 810743593928343596) (lf 105015240155307) (lf 105015240155307)) (node (lf 43435743043599) (lf 1130500273023090702) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007251) (lf 999876089399181324) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 138547525812268) (lf 8191210142822503530532) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 9297969756748374245422) (lf 12819308711) (lf 12819308711)) (node (lf 1549304248486395928) (lf 1022407286104293408) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1024123) (lf 828740402936217614) (lf 1024123) (lf 1024123))) (node (node (lf 103364831690892) (lf 102263641784378) (lf 8191210153817619808312) (lf 103364831690892)) (node (lf 1564735) (lf 9298194940028278063156) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1022425979412856888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 1153024868632461332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3342673) (lf 6936696432321592819738) (lf 1351813)) (node (lf 7046897705) (lf 1026940570734198874) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1117018059967332438) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 675616916093714444) (lf 1941709) (lf 1941709))) (node (node (lf 5301723147) (lf 3359103) (lf 8191201133424225517600) (lf 5301723147)) (node (lf 1450033) (lf 1144013269854748716) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 1130485979774369812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131061) (lf 6789077437138304417806) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 1026916381478387758) (lf 8560081975002093977638) (lf 1677910037)) (node (lf 1107989973884518550) (lf 8043708253324154880046) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126021967331868826) (lf 1044959918857977888) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852565098911132447113276) (lf 8191237152325639897102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228079631) (lf 1144016568389681157) (lf 8560145037491505184828) (lf 4228079631)) (node (lf 4228358201) (lf 9298086856935755857978) (lf 4228358201) (lf 4228358201)) (node (lf 128108608413863) (lf 972880880249536572) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408159) (lf 7010456384819777716246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204817) (lf 3539291) (lf 8191201130125690634266) (lf 204817)) (node (lf 3959775267) (lf 1035953267547095140) (lf 3959775267) (lf 3959775267)) (node (lf 13758980235) (lf 9298276025712291807322) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 7231862344203410636812) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957263) (lf 136348502523909) (lf 87967104892960) (lf 5435957263)) (node (lf 11289668610479358230546) (lf 1135019264605519916) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728659) (lf 140752723279892) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 693632413309550606) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 918833289090400308) (lf 7010591507102250238000) (lf 14563877013)) (node (lf 1531963) (lf 9371981913024715604014) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1022413883576811558) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099734106302) (lf 1153049057485979662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 1035940071326973957) (lf 1153043563014766652) (lf 1335331)) (node (lf 13356277955) (lf 9298194943326812946490) (lf 13356277955) (lf 13356277955)) (node (lf 108807751456828358694338600) (lf 124807723745348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440941) (lf 8191075027137100775446) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 7969840199041750106134) (lf 548871)) (node (lf 8412526037914533249156) (lf 1035941173053407310) (lf 140750642348100) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 9371927886321861476428) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 17181728848) (lf 811083) (lf 811083))) (node (node (lf 1646761) (lf 3342697) (lf 7010501426313609642016) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 1144040757645852679) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 1022421578413490188) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 855760900383555596) (lf 958547) (lf 958547))) (node (node (lf 82814444134824463330082835) (lf 125351036813319) (lf 7010591500505180471332) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 1035953265466703916) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1022418280818081818) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238713) (lf 6936723447322287325198) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805797005) (lf 1135006071070359604) (lf 140749300170800) (lf 10805797005)) (node (lf 33539064504365) (lf 9371873829932193398836) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 1022435874480783408) (lf 843875) (lf 843875)) (node (lf 3449251) (lf 792714903646765076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3342661) (lf 999881586957221910) (lf 1597579)) (node (lf 15503581351) (lf 126452897726550) (lf 17180622928) (lf 15503581351)) (node (lf 1035941177416278150) (lf 9371927887421373104206) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056363) (lf 1152999579327774732) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 3449251) (lf 1153018272367902752) (lf 1155085)) (node (lf 105015240155279) (lf 1035923578652311596) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929432590) (lf 1022421578547707918) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023635) (lf 6051198666989325418510) (lf 2023635) (lf 2023635))) (node (node (lf 1220755) (lf 139647037456428) (lf 1153030367264423972) (lf 1220755)) (node (lf 16577405079) (lf 837765193974366254) (lf 16577405079) (lf 16577405079)) (node (lf 16711885001) (lf 846764697520144416) (lf 16711885001) (lf 16711885001)) (node (lf 2072827) (lf 7010609502809062080526) (lf 2072827) (lf 2072827))) (node (node (lf 2214813711) (lf 1026922978548154426) (lf 1153029269094957112) (lf 2214813711)) (node (lf 516143) (lf 9372080995515052818484) (lf 516143) (lf 516143)) (node (lf 128108474179749) (lf 999900278990553144) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211535) (lf 882786896999645204) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3490135) (lf 720660608143589402) (lf 188423)) (node (lf 15637749927) (lf 1035947770123173978) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1135033558256894038) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 693631314603229196) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431691) (lf 3473791) (lf 855771896305139744) (lf 113809185431691)) (node (lf 3288703017) (lf 981886979388424236) (lf 3288703017) (lf 3288703017)) (node (lf 12396576851988690042896) (lf 1022408384810631188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980582645) (lf 7305586271203111387150) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 1116988374025961518) (lf 1153022670817132582) (lf 2214797333)) (node (lf 8120639541) (lf 981880382318886958) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605901) (lf 1022418281489170468) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910140) (lf 1153030365788028942) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6375530511) (lf 927853682350473292) (lf 1153029269363392572) (lf 6375530511)) (node (lf 4228325409) (lf 1116994970223034426) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 124807186972732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 693636812161368086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3277149) (lf 1153025968546758682) (lf 598041)) (node (lf 11745452171) (lf 1117018059967332359) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 9298276031209849946212) (lf 14698504387) (lf 14698504387)) (node (lf 16040714415) (lf 1153011673955860492) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288604689) (lf 98964972404780) (lf 972865486616985632) (lf 3288604689)) (node (lf 12148170899) (lf 1026933971449659436) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 846759199962005526) (lf 14564352149) (lf 14564352149)) (node (lf 7986798679) (lf 6493974567954688507918) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 98964972683316) (lf 8560118009296671146032) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 7527109350565335220276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070927) (lf 1022425978204897318) (lf 14967070927) (lf 14967070927)) (node (lf 17249067261) (lf 6051252713483388846100) (lf 17249067261) (lf 17249067261))) (node (node (lf 11208532131) (lf 1117004866700378188) (lf 8191246185913173721150) (lf 11208532131)) (node (lf 14161633475) (lf 9372080998813587701818) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 140752723673156) (lf 15638257865) (lf 15638257865)) (node (lf 3408175) (lf 747680006884605974) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 855766397941694486) (lf 286739)) (node (lf 56627600613411) (lf 1135020364117164037) (lf 999907975236288582) (lf 56627600613411)) (node (lf 56630687883331) (lf 9371981929517390020684) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958125) (lf 140752387334238) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3539307) (lf 1153011675298037792) (lf 1812045835)) (node (lf 34637904994319) (lf 1135043453861691399) (lf 34637904994319) (lf 34637904994319)) (node (lf 129756131049612) (lf 140752723214348) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 882782498953134092) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 126450682658823) (lf 7010609514903689986084) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1135033558256893996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 1022424877887946778) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956054201) (lf 6789194530728616263694) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12684845197) (lf 1144013270459334708) (lf 1153043562209460272) (lf 12684845197)) (node (lf 8389107765) (lf 1144013269855027252) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 1044959919931719728) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 828743700665794580) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 999881586957320214) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 136348502523990) (lf 140751984623704) (lf 3288670247)) (node (lf 5436416071) (lf 9298276019115222040654) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 7231790286609372577804) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 828750297735561248) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 837768490630152236) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 1022435872199081998) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056371) (lf 666610816350584846) (lf 2056371) (lf 2056371))) (node (node (lf 1482901) (lf 918829990421299246) (lf 999889283538714660) (lf 1482901)) (node (lf 16577454247) (lf 9150422825756193669166) (lf 16577454247) (lf 16577454247)) (node (lf 104576584825608357357961290) (lf 1022424878290599968) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 8560136005003482988558) (lf 2072701) (lf 2072701))) (node (node (lf 4228128791) (lf 1035930177937129530) (lf 999900278654992440) (lf 4228128791)) (node (lf 69823216705583) (lf 8412634134196832010298) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 1022421581634715708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 8191327227616722354196) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3277145) (lf 8191093043734633545754) (lf 1237127)) (node (lf 12416589993) (lf 1135026961187028997) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1144052852273938518) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 6936696424625011425292) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 95666437472263) (lf 7969876233336327274528) (lf 927820697673220230)) (node (lf 11879702673) (lf 1135009369000722476) (lf 11879702673) (lf 11879702673)) (node (lf 1513254010118275088) (lf 1022420479438716948) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16980549861) (lf 1153003977508569102) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 1135002771930857479) (lf 8191210143922015158310) (lf 5972959257)) (node (lf 12416622761) (lf 1144009971320143918) (lf 12416622761) (lf 12416622761)) (node (lf 191323345494092) (lf 124805576261668) (lf 191323345494092) (lf 191323345494092)) (node (lf 14093884496544902529086) (lf 140747018469390) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551960982613844508686) (lf 112159246434380) (lf 103360267681852) (lf 10551960982613844508686)) (node (lf 4094042145) (lf 9150566947541339553850) (lf 4094042145) (lf 4094042145)) (node (lf 66527500755045) (lf 1044959920737026108) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162407) (lf 6493974572352735019030) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3375461) (lf 1153030366593335322) (lf 1253511)) (node (lf 33538124898341) (lf 1144039658134208517) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 9372063008604333998182) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248919785) (lf 7231916387398939181068) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805715087) (lf 112159112134700) (lf 1044923081460252704) (lf 10805715087)) (node (lf 12550824099) (lf 1144027563506122796) (lf 12550824099) (lf 12550824099)) (node (lf 16443449493) (lf 124804636737558) (lf 16443449493) (lf 16443449493)) (node (lf 17114783975) (lf 7231844330904412749838) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959644171) (lf 981883680853491719) (lf 846773493143404592) (lf 3959644171)) (node (lf 105016045559979) (lf 9297996781644673400884) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943790286) (lf 1130525563401519142) (lf 139652943790286) (lf 139652943790286)) (node (lf 17249050873) (lf 720657309608706068) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013854883) (lf 1135019264605519879) (lf 140750239694910) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8486430127586663841868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 1130522267014070342) (lf 15638241449) (lf 15638241449)) (node (lf 3260721) (lf 6936768487716607623190) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 882787995705966614) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1144027563976278094) (lf 999907975236386886) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 981897974504931406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 5534662810227242549260) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3391859) (lf 8560036935707285307424) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1144050653250650119) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 1130488178395004942) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395718072385586) (lf 8191246158425383026700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 136348502523948) (lf 8191201135623248773156) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1144052852273938476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 137999044804634) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812229816) (lf 792711605917188110) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684796045) (lf 918836587625283642) (lf 846777891189915704) (lf 12684796045)) (node (lf 139100906021045) (lf 9150611980239078457396) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 846777891659677752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 846758099175309332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3490127) (lf 1153049058022850582) (lf 303109)) (node (lf 3825541157) (lf 139646433148933) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1035947767908483158) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 7010438364923710062604) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 3441021) (lf 7010609512704666730528) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 981883680853491756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770998051014) (lf 1044959917650018318) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056518695862450) (lf 5682272792713718054926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777027746147745798) (lf 95666572017710) (lf 1153049058962374692) (lf 10256777027746147745798)) (node (lf 1107989974287270054) (lf 9150503890549486485550) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 124805307924512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347548) (lf 8191210130727875624974) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375858209) (lf 1135009369000722437) (lf 1153049060304551992) (lf 6375858209)) (node (lf 17114325179) (lf 9371864826031473524794) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1022425979681292348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 5903651740395191353366) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204807) (lf 3391835) (lf 828747000005984282) (lf 204807)) (node (lf 3154485291) (lf 1144034161046044762) (lf 3154485291) (lf 3154485291)) (node (lf 6107521035) (lf 9371972930014716657754) (lf 6107521035) (lf 6107521035)) (node (lf 2089199) (lf 7969714092754625363980) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 113258757996549) (lf 891800693324169248) (lf 1187857)) (node (lf 3557187619) (lf 981896874993221676) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 124804502519828) (lf 5839151123) (lf 5839151123)) (node (lf 16443547829) (lf 6936669404126758780942) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 1144009971924451374) (lf 140748629082150) (lf 12416393367)) (node (lf 16711622809) (lf 9150611976940543574062) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 124805576359972) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953183) (lf 999877188910809102) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 270361) (lf 1026932871938015237) (lf 1153040264479834172) (lf 270361)) (node (lf 1441185969645944864) (lf 9150611983537613340730) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500754985) (lf 124807321092158) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326247) (lf 7231844335302459260950) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253509) (lf 3359079) (lf 1153040262198132762) (lf 1253509)) (node (lf 33538393350157) (lf 1117019159478976517) (lf 33538393350157) (lf 33538393350157)) (node (lf 59929625501773) (lf 1022399588180606988) (lf 59929625501773) (lf 59929625501773)) (node (lf 140753462198504) (lf 6936804511016068513804) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11879587985) (lf 113258757996588) (lf 8191102056431446442020) (lf 11879587985)) (node (lf 33538930286613) (lf 136347495612460) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154915823764) (lf 1022439171270885398) (lf 134154915823764) (lf 134154915823764)) (node (lf 66527500640313) (lf 720654011879129102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 1035926877187244037) (lf 855780692398161968) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9150503893848021368884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248755873) (lf 846773493613166640) (lf 17248755873) (lf 17248755873)) (node (lf 3162371) (lf 6493992585651732906004) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 1144026464598868044) (lf 1044939574134669374) (lf 55528894341157)) (node (lf 13758931139) (lf 981896874993303628) (lf 13758931139) (lf 13758931139)) (node (lf 909421) (lf 1130525565549002822) (lf 909421) (lf 909421)) (node (lf 3375413) (lf 1153018271696814102) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 7010609507207108591638) (lf 90119)) (node (lf 125906229469349) (lf 1026933973798649934) (lf 891820484533469252) (lf 125906229469349)) (node (lf 15369609413) (lf 1144026463994560588) (lf 15369609413) (lf 15369609413)) (node (lf 909411) (lf 15234465872) (lf 909411) (lf 909411))) (node (node (lf 1646737) (lf 3211625) (lf 6125057710773940551712) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 1135033558995271782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827885064449117683724) (lf 1022418279878557708) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140753327947952) (lf 1153022669072302092) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 5570207763) (lf 119855827861548) (lf 7010555471708161441828) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 1117012562409111596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775720983) (lf 1022407285701640218) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 8560027918612425900046) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 120409073868939) (lf 1116991671687872519) (lf 1153029268558086192) (lf 120409073868939)) (node (lf 4094124085) (lf 8486430114392524308532) (lf 4094124085) (lf 4094124085)) (node (lf 140752388292768) (lf 1022425978875985968) (lf 140752388292768) (lf 140752388292768)) (node (lf 3260675) (lf 747678907372978196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3227973) (lf 8191246163922941165590) (lf 1597575)) (node (lf 11745419427) (lf 125353251864662) (lf 999917870841004112) (lf 11745419427)) (node (lf 927851487757353094) (lf 8486484171881704013902) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859787) (lf 639588119074684940) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 3375481) (lf 792721500716531744) (lf 11476885643)) (node (lf 97318524510351) (lf 837765192095219756) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 1022418280012775438) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 140746884349964) (lf 2007219) (lf 2007219))) (node (node (lf 1243022086067363844) (lf 139646432804869) (lf 882795692287361060) (lf 1243022086067363844)) (node (lf 12819308695) (lf 9371756733043346669614) (lf 12819308695) (lf 12819308695)) (node (lf 1777865) (lf 1022408385615937568) (lf 1777865) (lf 1777865)) (node (lf 1040507) (lf 8191183109130111352846) (lf 1040507) (lf 1040507))) (node (node (lf 103364428988556) (lf 981886982274367546) (lf 1153025970560024632) (lf 103364428988556)) (node (lf 4228341807) (lf 9371981916323250487348) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132933) (lf 124806918438968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 855765299235373076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3359063) (lf 7010483408616565243930) (lf 1613957)) (node (lf 11342766245) (lf 1026940570868416602) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1135032458745249878) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 8191029985643268849676) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3383707) (lf 8560136014899087638560) (lf 5301985295)) (node (lf 3288719405) (lf 918836583665713196) (lf 3288719405) (lf 3288719405)) (node (lf 44535523156041) (lf 1022401787740766228) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566565) (lf 6936651389728249266190) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 1035923578652311557) (lf 1153018272770555942) (lf 2214797335)) (node (lf 1515577) (lf 8486430111093989425198) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 140752723378208) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975724) (lf 1153029266276384782) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6375563279) (lf 1144016568860000314) (lf 1153025970828460092) (lf 6375563279)) (node (lf 4228358193) (lf 9371873833230728282170) (lf 4228358193) (lf 4228358193)) (node (lf 131407143297191) (lf 1022435875286089788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490079) (lf 7231817313704694988822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3178845) (lf 1153024869035114522) (lf 335889)) (node (lf 90067113590792198824411146) (lf 1035953267681312868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 9372063002007264231514) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 738667310071709708) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 138547525812229) (lf 999887084515360800) (lf 2214731789)) (node (lf 1482931) (lf 1144026463994478636) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 1022401787874983958) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 693632414114856974) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 927840488210939956) (lf 828759093828583472) (lf 12416458905)) (node (lf 33539064487979) (lf 9298276001523035996206) (lf 33539064487979) (lf 33539064487979)) (node (lf 6376054863) (lf 846767996055027750) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 675621313334919188) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2617548835) (lf 1035940073407561804) (lf 1153049060572987452) (lf 2617548835)) (node (lf 13624713411) (lf 9371981919621785370682) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 124807723843652) (lf 15638257893) (lf 15638257893)) (node (lf 3457325) (lf 1153009475603660822) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 846759199492243478) (lf 155659)) (node (lf 1026919682161262724) (lf 1117005965339246597) (lf 999906875724759108) (lf 1026919682161262724)) (node (lf 56630151028807) (lf 8486529206778466173004) (lf 56630151028807) (lf 56630151028807)) (node (lf 811051) (lf 1044959922616074328) (lf 811051) (lf 811051))) (node (node (lf 7379454317793767374980) (lf 3359083) (lf 7305649331493499338784) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1144040758250029158) (lf 1433647) (lf 1433647)) (node (lf 129756131049668) (lf 1022424876948422668) (lf 129756131049668) (lf 129756131049668)) (node (lf 958515) (lf 855760901188861964) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 125353386082348) (lf 828752496758816804) (lf 10134659219)) (node (lf 103916265447573) (lf 1117018059967332396) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 846761398985261082) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 747675609643401230) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12684894363) (lf 1135006071204577332) (lf 1153040263674527792) (lf 12684894363)) (node (lf 68723570860085) (lf 981883680853770292) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 1130522265537675312) (lf 811075) (lf 811075)) (node (lf 3482023) (lf 792714904452071444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1044917583902015510) (lf 1335443)) (node (lf 8486285992611741450374) (lf 136347495612421) (lf 140752387293264) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 9298185947122674466894) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1663147) (lf 5534689831825006821388) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 6936804522011184791584) (lf 9887652990688889487364)) (node (lf 131404458762415) (lf 1116988373152940076) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 1022424877082640398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023603) (lf 6124985643284297842702) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 810743599364210734) (lf 90166128148516) (lf 12147925139)) (node (lf 12819259543) (lf 8043618181331607306286) (lf 12819259543) (lf 12819259543)) (node (lf 1794139) (lf 1022420480244023328) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 846754800640425998) (lf 2089211) (lf 2089211))) (node (node (lf 4228128795) (lf 1026922978682372154) (lf 101161244426296) (lf 4228128795)) (node (lf 8523341871) (lf 7600977394952135344186) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 1044959920468590648) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490067) (lf 8191246162823429537812) (lf 3490067) (lf 3490067)))) (node (node (node (lf 319495) (lf 3178841) (lf 720660608948895770) (lf 319495)) (node (lf 11879653541) (lf 1117012562409111557) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1144040757645852758) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 6051252709085342334988) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198713999) (lf 3506559) (lf 8191210140623480274976) (lf 113811198713999)) (node (lf 3288702993) (lf 1026922976333217836) (lf 3288702993) (lf 3288702993)) (node (lf 12396576851988690042896) (lf 1022413882368851988) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712114405) (lf 675618014800035854) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 1116988373152940039) (lf 8191201136722760400934) (lf 3825410069)) (node (lf 8120639529) (lf 1026916379263680558) (lf 8120639529) (lf 8120639529)) (node (lf 191321265094732) (lf 846766896543399972) (lf 191321265094732) (lf 191321265094732)) (node (lf 1139548161054703804) (lf 78071500242958) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6375858199) (lf 927853682484691020) (lf 7969885255928744820796) (lf 6375858199)) (node (lf 4228259873) (lf 1135009369000951866) (lf 4228259873) (lf 4228259873)) (node (lf 9076843046387410583718) (lf 999902478013808700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 8191048005539336503318) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3342685) (lf 882790195534528538) (lf 598057)) (node (lf 12550758563) (lf 1135032458745249797) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 9372063007504822370404) (lf 14698504331) (lf 14698504331)) (node (lf 17248936169) (lf 8191102043237306908684) (lf 17248936169) (lf 17248936169))) (node (node (lf 5436088337) (lf 102263507337260) (lf 8191327234213792120864) (lf 5436088337)) (node (lf 1532083) (lf 1035941170838618156) (lf 1532083) (lf 1532083)) (node (lf 14161584277) (lf 1022420479572934678) (lf 14161584277) (lf 14161584277)) (node (lf 17114800375) (lf 6789122473134578204686) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 98965106901044) (lf 1153022671488221232) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 7600896326860307644468) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587355) (lf 124805710479398) (lf 17114587355) (lf 17114587355)) (node (lf 17249067257) (lf 6789122476433113088020) (lf 17249067257) (lf 17249067257))) (node (node (lf 11476967587) (lf 1117004866834595916) (lf 1153030369009254462) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 927853679196356684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 124807857963078) (lf 15638257833) (lf 15638257833)) (node (lf 3457327) (lf 8191102048734865047574) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 855766398747000854) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 1135020364721520718) (lf 140750776565830) (lf 56628003266595)) (node (lf 56630687948871) (lf 9298276018015710412876) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 140752723886174) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 3285391) (lf 6789149504627947126816) (lf 1812062219)) (node (lf 25841409253391) (lf 1135043454599921784) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 1022398488803180558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 8191237151226128269324) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 126452897726508) (lf 7231970443788607258660) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1144040757645852716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1022425977399590938) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136904835801273) (lf 7010555459613533536270) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805747853) (lf 918836583665713157) (lf 1153049059767681072) (lf 10805747853)) (node (lf 8389107757) (lf 9150566944242804670516) (lf 8389107757) (lf 8389107757)) (node (lf 1859779) (lf 140749300326448) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 828743701471100948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3457357) (lf 140747555438614) (lf 1089541)) (node (lf 3825541159) (lf 138546787303429) (lf 1153043564893814872) (lf 3825541159)) (node (lf 5973286983) (lf 9372062995410194464846) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 666609716838957068) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731940491) (lf 3375485) (lf 828750298540867616) (lf 9731940491)) (node (lf 105015105872015) (lf 918833285130780716) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 124804099964942) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859795) (lf 8191020979543525720078) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 927837189676056622) (lf 1044925280483508260) (lf 1237015)) (node (lf 16577454231) (lf 9297996778346138517550) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825608357357961242) (lf 1022425977802244128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 1153024868229808142) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375612439) (lf 1116994970222804997) (lf 1044936275599786040) (lf 6375612439)) (node (lf 8523341883) (lf 8486421110491804434490) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 882808887701962812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 999880487445692436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3293529) (lf 8191102050933888303130) (lf 1368199)) (node (lf 15637815465) (lf 1135026961791287386) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 8486529214475047567450) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 7010483400919983849484) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 98965106622469) (lf 882793494069411872) (lf 7600842263877932630150)) (node (lf 97318457376912) (lf 1144016568389681196) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (node (lf 2072821) (lf 5903651735997144842254) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 1135002772669693998) (lf 8191246172719034187814) (lf 5973155865)) (node (lf 12416622745) (lf 9150566940944269787182) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 137999715794980) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 972855591012335630) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613844475918) (lf 981896874993221637) (lf 140750105477180) (lf 10551960982613844475918)) (node (lf 3825606689) (lf 9298140900131284402234) (lf 3825606689) (lf 3825606689)) (node (lf 57731273498697) (lf 140750105632828) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211559) (lf 6789122477532624715798) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3391845) (lf 84668570009626) (lf 1384583)) (node (lf 33538124898317) (lf 1144039658604183652) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458688525) (lf 9372081023002843512934) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906709681) (lf 792710505600253964) (lf 15906709681) (lf 15906709681))) (node (node (lf 11879456911) (lf 112155286667271) (lf 140748226527264) (lf 11879456911)) (node (lf 12550824083) (lf 119852807929900) (lf 12550824083) (lf 12550824083)) (node (lf 16443285653) (lf 137998776270870) (lf 16443285653) (lf 16443285653)) (node (lf 2089207) (lf 7305631307199385174030) (lf 2089207) (lf 2089207))) (node (node (lf 6107127819) (lf 981883683873701940) (lf 8191201142220318539824) (lf 6107127819)) (node (lf 105016045559963) (lf 9371783757939645825076) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248805081) (lf 1044959919260631078) (lf 17248805081) (lf 17248805081)) (node (lf 17249050873) (lf 720657310414012436) (lf 17249050873) (lf 17249050873))) (node (node (lf 8338730055520019054755) (lf 1135019265344110668) (lf 972881979291402302) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 9150512914241415659596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016073) (lf 124807858061382) (lf 16712016073) (lf 16712016073)) (node (lf 3309873) (lf 7010555464011580047382) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 882787996511272982) (lf 1597573)) (node (lf 10847144907794660253702) (lf 1144027564110495822) (lf 140750776664134) (lf 10847144907794660253702)) (node (lf 98531217821735768226848774) (lf 1026933971449725006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 5903597691702104670220) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 3424627) (lf 1153012774809681952) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 1144050653854679160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784583) (lf 1022405085873045518) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 1153030365653811212) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 138546786959365) (lf 1153024869706203172) (lf 1220629)) (node (lf 9002857885867424645268) (lf 6862999539014284247086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549287205854838808) (lf 1022439171539320858) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9187586568371679461560) (lf 1153018271159943182) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 846764701211852940) (lf 927843786880041018) (lf 8191201146618365050936) (lf 846764701211852940)) (node (lf 16980091067) (lf 9298185932829023305780) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 1022420481854636088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 7969840197942238478356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3211601) (lf 6051252716781923729434) (lf 565253)) (node (lf 7046766629) (lf 139646903238742) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1117012562409111638) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 7231799293808627335180) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 3473789) (lf 846764696245076000) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1026919677798285356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071970524325265550) (lf 140752723230734) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 5903633721598635327502) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 981880385204600878) (lf 6789194543922755797030) (lf 10268893331)) (node (lf 1107989974287270038) (lf 9298077843139431333934) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245066907) (lf 137999447457824) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347516) (lf 1153025967741452302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812127759) (lf 1135009369605242938) (lf 855787288662622268) (lf 1812127759)) (node (lf 140200551866543) (lf 8043708259921224646714) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 103360737443900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 6493947550754970746902) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335879) (lf 3440987) (lf 8191183115727181119514) (lf 335879)) (node (lf 3959791659) (lf 1144034160575987719) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 9150621008329054142554) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 720652912367501324) (lf 1958095) (lf 1958095))) (node (node (lf 1140973581) (lf 9060401157) (lf 8191246169420499304480) (lf 1140973581)) (node (lf 3557187603) (lf 1026932871938015276) (lf 3557187603) (lf 3557187603)) (node (lf 6107586579) (lf 1022435872601735188) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 7010456380421731205134) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 837768495663366196) (lf 999890383050342438) (lf 14563877015)) (node (lf 136901614280873) (lf 9298185929530488422446) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364451407) (lf 1022439172210409508) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358756543) (lf 1044913185855602702) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 270353) (lf 1026932874152804428) (lf 999902477678247996) (lf 270353)) (node (lf 1441185969377509408) (lf 9298185936127558189114) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66527500738633) (lf 124807321190462) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260715) (lf 7305631311597431685142) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1384581) (lf 3408231) (lf 999883785980575770) (lf 1384581)) (node (lf 33538124849165) (lf 1117019160351539302) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 1022401787203895308) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153052362330144944) (lf 7231952416195958210572) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 792721505079378060) (lf 8926183468) (lf 8560036937906308562980) (lf 792721505079378060)) (node (lf 31339638464533) (lf 138546787303468) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070428668052) (lf 1130525562327777302) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496543863466164312) (lf 8191075022739054264334) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627467) (lf 1035926879268028468) (lf 8191210149419573297200) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 9298077846437966217268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17181688024) (lf 1022420481317765168) (lf 17181688024) (lf 17181688024)) (node (lf 3187075) (lf 7010501419716539875348) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 113258623844430) (lf 140750239793214) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1026932871938097228) (lf 125907840311491) (lf 125907840311491)) (node (lf 893027) (lf 1044959921408114758) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 7305739397988488773654) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 7305757412386998288406) (lf 155655)) (node (lf 810740302977712260) (lf 1035941170838618117) (lf 8560181070686570725444) (lf 810740302977712260)) (node (lf 8412634141899923931268) (lf 8412697194487219961932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 124809468690512) (lf 909387) (lf 909387))) (node (node (lf 1384601) (lf 3260777) (lf 6789140497428692369440) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1144040757645852677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 846753702403866636) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974965) (lf 846753701934104588) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 125351036813317) (lf 792723700545093668) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 1135026961187029036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1022408385213284378) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 1153011674090078222) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 981886983751221386) (lf 1116991672695062580) (lf 1153030368069730352) (lf 981886983751221386)) (node (lf 4094124077) (lf 9150512901047276126260) (lf 4094124077) (lf 4094124077)) (node (lf 17181638816) (lf 124806381568048) (lf 17181638816) (lf 17181638816)) (node (lf 3326211) (lf 747678908178284564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1153030366324899862) (lf 1204363)) (node (lf 127005338427555) (lf 125353386082390) (lf 122052099670096) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 9150566958536455831630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 8190993956846249820172) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 3408249) (lf 792721501521838112) (lf 13624369291)) (node (lf 105015240155303) (lf 981880382318559276) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 846754801915494414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056439) (lf 1153043559793541132) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 139646903238700) (lf 882795693092667428) (lf 10268876947)) (node (lf 16577454265) (lf 7527109347266800336942) (lf 16577454265) (lf 16577454265)) (node (lf 2040025) (lf 1022413883174158368) (lf 2040025) (lf 2040025)) (node (lf 1007707) (lf 8560117990604973473806) (lf 1007707) (lf 1007707))) (node (node (lf 103364831641740) (lf 981886979388424199) (lf 882806687403638840) (lf 103364831641740)) (node (lf 516155) (lf 9298276004821570879540) (lf 516155) (lf 516155)) (node (lf 130307766132901) (lf 1022435875017654328) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 8191210134026410508308) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3424599) (lf 7231844337501482516506) (lf 1105927)) (node (lf 11879653543) (lf 1035947767908483077) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 1144039658134208598) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 8559964867118130970636) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 1153024869437767712) (lf 81605370723237347941498886)) (node (lf 3288719401) (lf 927843783054671916) (lf 3288719401) (lf 3288719401)) (node (lf 44535523155985) (lf 1022405086275698708) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566517) (lf 7010438366023221690382) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1035923580733145134) (lf 8191183122324250886182) (lf 3825410071)) (node (lf 3825639465) (lf 9150512897748741242926) (lf 3825639465) (lf 3825639465)) (node (lf 1126020317460381850) (lf 1022408385884373028) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345131196) (lf 891790797719519246) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6375858203) (lf 1144016568389681159) (lf 882808887232200764) (lf 6375858203)) (node (lf 4228358177) (lf 981886979388653626) (lf 4228358177) (lf 4228358177)) (node (lf 135805189808295) (lf 1130522266342981692) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522847) (lf 7305604289999667413014) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3195229) (lf 855768597770256410) (lf 598033)) (node (lf 11745452195) (lf 1117018059967332357) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 9372081016405773746266) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 738667310877016076) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 139647037456389) (lf 1044923081460154400) (lf 3288473613)) (node (lf 12550840499) (lf 113255469662252) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1022405086409916438) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 8191048001141289992206) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 927840488345157684) (lf 828759094633889840) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 9372062977818008420398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604055) (lf 1022420480646676518) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 675621314140225556) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2886000675) (lf 1035940073541779532) (lf 1153029269497610302) (lf 2886000675)) (node (lf 13624729795) (lf 9298276008120105762874) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659625) (lf 1022439174357893188) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522861) (lf 8191093041535610290198) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 8191201127926667378710) (lf 286731)) (node (lf 1026919682362613892) (lf 1117005966212005966) (lf 140750642446404) (lf 1026919682362613892)) (node (lf 47834057990211) (lf 9371972922318135263308) (lf 47834057990211) (lf 47834057990211)) (node (lf 614443) (lf 124809468690524) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 3391851) (lf 738678305993293856) (lf 1138699)) (node (lf 34637904994343) (lf 1135043453861691397) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713499443340) (lf 124803965648908) (lf 112713499443340) (lf 112713499443340)) (node (lf 974947) (lf 1153025967607234572) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 126450682658821) (lf 828752497564123172) (lf 10403094675)) (node (lf 101716973625493) (lf 1135032458745249836) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1022420479841370138) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185305) (lf 8191102044336818536462) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094669) (lf 1144013270325116980) (lf 999895880608481328) (lf 10403094669)) (node (lf 68723570860077) (lf 1116991671688151092) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 124806381666352) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 1153018271562596372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3342663) (lf 140747555340310) (lf 1597587)) (node (lf 1384489) (lf 136348368306262) (lf 140753058463824) (lf 1384489)) (node (lf 1646665) (lf 9298194954321929224270) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 6051198665889813790732) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797105876965343236) (lf 3539321) (lf 7010591498306157215776) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 1135002771930857516) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 1022425976594284558) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056419) (lf 6493920524759159963662) (lf 2056419) (lf 2056419))) (node (node (lf 12147957909) (lf 837765197128482862) (lf 999889283538616356) (lf 12147957909)) (node (lf 12013854871) (lf 8412553062806469427246) (lf 12013854871) (lf 12013854871)) (node (lf 52233044189211) (lf 1130506871300915232) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056411) (lf 846754801445732366) (lf 2056411) (lf 2056411))) (node (node (lf 6375612443) (lf 1035930175722176517) (lf 999900278654894136) (lf 6375612443)) (node (lf 1040447) (lf 918836584336949306) (lf 1040447) (lf 1040447)) (node (lf 9003074085041039229092) (lf 140752723574840) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 81370035126292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3211609) (lf 8191075029336124031002) (lf 581639)) (node (lf 12416524453) (lf 1117012563281772634) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1135043453861691478) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 6493974566855176880140) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198697611) (lf 3539327) (lf 1153025968949411872) (lf 113811198697611)) (node (lf 11215841098488869093392) (lf 1035930175722176556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513254010252525584) (lf 1022418280415428628) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2040053) (lf 675618015605342222) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 1116988374160179246) (lf 1153024869840420902) (lf 5972893717)) (node (lf 8120639513) (lf 1116988373153267758) (lf 8120639513) (lf 8120639513)) (node (lf 191323345494106) (lf 1022420480512458788) (lf 191323345494106) (lf 191323345494106)) (node (lf 2089087) (lf 999877188910710798) (lf 2089087) (lf 2089087))) (node (node (lf 6375858191) (lf 112155958018053) (lf 8191246184813662093372) (lf 6375858191)) (node (lf 4094107697) (lf 1144016568389910586) (lf 4094107697) (lf 4094107697)) (node (lf 9076870067985174806694) (lf 1022439173821022268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260709) (lf 1153006177068728342) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 891797394789285914) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1135032459349426276) (lf 12550758539) (lf 12550758539)) (node (lf 8043708269824413548682) (lf 9372081021903331885156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040927409) (lf 6789194529629104635916) (lf 16040927409) (lf 16040927409))) (node (node (lf 5436219409) (lf 102263641554988) (lf 8560262115688654241824) (lf 5436219409)) (node (lf 1466531) (lf 1117005965339246636) (lf 1466531) (lf 1466531)) (node (lf 16443449541) (lf 1022424877619511318) (lf 16443449541) (lf 16443449541)) (node (lf 16712130791) (lf 6936696425724523053070) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 981883680853491717) (lf 7010609521500759752752) (lf 3959644179)) (node (lf 94905178124557991190806554) (lf 8486340042399976734772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587343) (lf 1022435873809694758) (lf 17114587343) (lf 17114587343)) (node (lf 17249067257) (lf 6936696429023057936404) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013838499) (lf 1135019264605519877) (lf 104459779309630) (lf 12013838499)) (node (lf 1613893) (lf 8043708269816829296716) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 138001997496390) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 1153012774138593302) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8191210135125922136086) (lf 1138821)) (node (lf 10846892702916925472774) (lf 1135020364855738446) (lf 972886377337913414) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 9372062994310682837068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 140754334580840) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 3482023) (lf 7969741125347505913888) (lf 9597722763)) (node (lf 34637770711055) (lf 1144050653250650117) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756131000460) (lf 1022399588314824718) (lf 129756131000460) (lf 129756131000460)) (node (lf 811059) (lf 1153029266142167052) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 136347495268357) (lf 846766895268331556) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1135043453861691436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 124804905173018) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 7231916388498450808846) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684894357) (lf 918836587491065914) (lf 7010609525898806263864) (lf 12684894357)) (node (lf 68723570810925) (lf 9298140896832749518900) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859747) (lf 140752723509296) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 7010609506107596963860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3440975) (lf 8560289131788860375062) (lf 106501)) (node (lf 7046766631) (lf 138547391594582) (lf 140752387293276) (lf 7046766631)) (node (lf 7047028807) (lf 9372081009808703979598) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758472331) (lf 3391869) (lf 8191183119025716002848) (lf 13758472331)) (node (lf 131403384938639) (lf 927840484519739436) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 999877189246369806) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 8559955861018387841038) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 927837189810274350) (lf 140748494962724) (lf 5838675991)) (node (lf 16577257623) (lf 9371783754641110941742) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357895706) (lf 124805307826208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 855761999895183374) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4228128783) (lf 1116994971095728186) (lf 140749837140024) (lf 4228128783)) (node (lf 8523341871) (lf 9150503897146556252218) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1022424880169648188) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 140747421220884) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3342681) (lf 8191147086930162090010) (lf 1630343)) (node (lf 15637881001) (lf 1135026961187028999) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 9150612001129799385178) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 7231844329804901122060) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190414786694) (lf 102263641554949) (lf 1153029267484344352) (lf 927837190414786694)) (node (lf 1466419) (lf 927853678659469356) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1022425976996937748) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 6493947546356924235790) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 1144009971790233646) (lf 1153030367398641702) (lf 10268893333)) (node (lf 16711622837) (lf 9298140893534214635566) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 1022435873675477028) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544365527102) (lf 8191327224318187470862) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613441822734) (lf 981896877879017548) (lf 972880879779774524) (lf 10551960982613441822734)) (node (lf 1441185969646010416) (lf 9371927876426256826426) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731273498665) (lf 140752723607612) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227943) (lf 6936696430122569564182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3424613) (lf 140747823775770) (lf 1646727)) (node (lf 33538393350181) (lf 1144039658134208519) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140421) (lf 9372081032898448162936) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248919729) (lf 792710506405560332) (lf 17248919729) (lf 17248919729))) (node (node (lf 10805715085) (lf 112159246352428) (lf 1153043561135718432) (lf 10805715085)) (node (lf 1482805) (lf 125351037157420) (lf 1482805) (lf 1482805)) (node (lf 134154915823812) (lf 1022435872735952918) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023655) (lf 720654011073822734) (lf 2023655) (lf 2023655))) (node (node (lf 6107389979) (lf 1026919680013271092) (lf 1153024870511509552) (lf 6107389979)) (node (lf 105015911211163) (lf 7600977391653600460852) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967054497) (lf 140754334040102) (lf 14967054497) (lf 14967054497)) (node (lf 2105597) (lf 8191075026037589147668) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 1144026463994478597) (lf 1153040264614051902) (lf 1351717)) (node (lf 11953940561512599404548) (lf 9298086866831360507980) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016041) (lf 999907975571947590) (lf 16712016041) (lf 16712016041)) (node (lf 3162419) (lf 792716003963699222) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8191237156723686408214) (lf 1138823)) (node (lf 10847144907794593103878) (lf 119855693643862) (lf 1153043563685855302) (lf 10847144907794593103878)) (node (lf 113812943986883) (lf 1117005965339312206) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056431) (lf 6051171644292049518604) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 3506547) (lf 6789194540624220913696) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 1144052852743716988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 1022407284896333838) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 999876089399083020) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 138547391594540) (lf 855774094523088932) (lf 10182836929063844724740)) (node (lf 12819308723) (lf 8043591159733843034158) (lf 12819308723) (lf 12819308723)) (node (lf 12691900403601495359512) (lf 1130525562596212762) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302006923448) (lf 6936804512115580141582) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 87971266199692) (lf 102263507566650) (lf 1153024871048380472) (lf 87971266199692)) (node (lf 16980091061) (lf 9371972909123995729972) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1130506872911527992) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 846758099980615700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3244369) (lf 6493974574551758274586) (lf 1155205)) (node (lf 3825606697) (lf 139647037456470) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1135026961187029078) (lf 5973352521) (lf 5973352521)) (node (lf 1941733) (lf 7305586270103599759372) (lf 1941733) (lf 1941733))) (node (node (lf 3154255887) (lf 3506557) (lf 7969840204539308245024) (lf 3154255887)) (node (lf 8781505959783715651726) (lf 1116991671687872556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770998050958) (lf 140754333843470) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389599349) (lf 6124994650483552600078) (lf 8389599349) (lf 8389599349))) (node (node (lf 83573018345606) (lf 981880382318559239) (lf 792724800056721446) (lf 83573018345606)) (node (lf 1107986675349635222) (lf 9371864819434403758126) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245001371) (lf 1022439171941974048) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675216444) (lf 882783597659455502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4228079639) (lf 1135009369000722439) (lf 855787289467928636) (lf 4228079639)) (node (lf 17114325167) (lf 8412643141396086767674) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 124807186874428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 6789095455934860443670) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598023) (lf 3473755) (lf 7010609509406131847194) (lf 598023)) (node (lf 3154468899) (lf 1144034161180262490) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 9298194960918998990938) (lf 13758980291) (lf 13758980291)) (node (lf 1958063) (lf 1153009474932572172) (lf 1958063) (lf 1958063))) (node (node (lf 2214731791) (lf 119855827861509) (lf 1153030366995988512) (lf 2214731791)) (node (lf 3959840803) (lf 1035940071326973996) (lf 3959840803) (lf 3959840803)) (node (lf 1794259) (lf 124804502618132) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 7231817309306648477710) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 837768495797583924) (lf 1153043561538371622) (lf 10805780629)) (node (lf 136901614280857) (lf 9371972905825460846638) (lf 136901614280857) (lf 136901614280857)) (node (lf 6376087631) (lf 1044959919126413348) (lf 6376087631) (lf 6376087631)) (node (lf 140204310257855) (lf 140747018567694) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319065) (lf 1026932871938015239) (lf 1044938474623041596) (lf 1319065)) (node (lf 1441184869865881632) (lf 9371972912422530613306) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66527500738601) (lf 138001460723774) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375405) (lf 720658409120333846) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3424615) (lf 1044919782925369370) (lf 1646725)) (node (lf 59926403915789) (lf 1117019160485757030) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1022405085738827788) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723297968) (lf 828739302619283468) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1204243) (lf 9060401196) (lf 1153012775078117412) (lf 1204243)) (node (lf 33538661720085) (lf 139646433148972) (lf 33538661720085) (lf 33538661720085)) (node (lf 134154513055892) (lf 1044959918186889238) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872496543863466164280) (lf 1153009475066789902) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111115) (lf 1035926879402246196) (lf 1153025970023153712) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 9371864822732938641460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14899937440) (lf 1130506872374657072) (lf 14899937440) (lf 14899937440)) (node (lf 3195139) (lf 738671708118220820) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414891845003001860) (lf 113258758062158) (lf 1153043563148984382) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 1035940071327055948) (lf 15369543875) (lf 15369543875)) (node (lf 1007725) (lf 140754334302278) (lf 1007725) (lf 1007725)) (node (lf 3473717) (lf 828744800177422358) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286727) (lf 3359035) (lf 846759198686937110) (lf 286727)) (node (lf 1026913085091496068) (lf 1035941172919189582) (lf 999906875724660804) (lf 1026913085091496068)) (node (lf 1630279) (lf 9298140910026889052236) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 127558583386192) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3309929) (lf 6936714450018637217824) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1144040758115811430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1022420478901846028) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 1153024868095590412) (lf 958563) (lf 958563))) (node (node (lf 3422773267) (lf 125353251864620) (lf 1153018272636338212) (lf 3422773267)) (node (lf 93091568025198314593222676) (lf 1144034160575987756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 1022413882771505178) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 6789149494732342476814) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805797013) (lf 1135006070465789957) (lf 96763197915184) (lf 10805797013)) (node (lf 8389107771) (lf 9298086853637220974644) (lf 8389107771) (lf 8389107771)) (node (lf 827491) (lf 138000521101360) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 8191102047635353419796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3293509) (lf 82469546754070) (lf 1335435)) (node (lf 15503515811) (lf 126452763508822) (lf 127550328897616) (lf 15503515811)) (node (lf 1035937878814244998) (lf 9298140911126400680014) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056395) (lf 8559928838321111941132) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 8191147090228696973344) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1026916379263352876) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 1022420479036063758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 139646432804871) (lf 8191246171619522560036) (lf 12147925139)) (node (lf 12416508055) (lf 7600896323561772761134) (lf 12416508055) (lf 12416508055)) (node (lf 1777817) (lf 1022418281220735008) (lf 1777817) (lf 1777817)) (node (lf 1007675) (lf 1153022669206519822) (lf 1007675) (lf 1007675))) (node (node (lf 2214813719) (lf 981886982408585274) (lf 882806688208945208) (lf 2214813719)) (node (lf 8523341883) (lf 9372062981116543303732) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 124806918537272) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 1153025968144105492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3473751) (lf 7305631313796454940698) (lf 122887)) (node (lf 12416524455) (lf 1035947769988956250) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1117019159478976598) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 1153003977374351372) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 3441023) (lf 855771895499833376) (lf 96216999387275)) (node (lf 3288719377) (lf 102260353220652) (lf 3288719377) (lf 3288719377)) (node (lf 1513254010252525640) (lf 1022407285298987028) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7852564533) (lf 7231799294908138962958) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 1035923580867362862) (lf 8560118003799113007142) (lf 5972893719)) (node (lf 3825639449) (lf 9298086850338686091310) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956382669815962) (lf 1022413883442593828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 8191246159524894654478) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4228046863) (lf 1144016568994218042) (lf 8191237177614407335996) (lf 4228046863)) (node (lf 4228325425) (lf 1035930175722405946) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 103360737542204) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 693636811356061718) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3244381) (lf 8191210137324945391642) (lf 335897)) (node (lf 12550791339) (lf 1117018060839911524) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 9371981942711529554020) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 8191093036038052151308) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 95666437472300) (lf 140748226428960) (lf 5435957261)) (node (lf 12148170915) (lf 981897974504865836) (lf 12148170915) (lf 12148170915)) (node (lf 14564352197) (lf 1022407285433204758) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 1153006176531857422) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 98961818288133) (lf 8191183127821809025072) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 9372080992216517935150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604047) (lf 1022424878693253158) (lf 8523604047) (lf 8523604047)) (node (lf 17249067261) (lf 8191048004439824875540) (lf 17249067261) (lf 17249067261))) (node (node (lf 3422871587) (lf 1117004865827602437) (lf 891817185998585918) (lf 3422871587)) (node (lf 14161600707) (lf 9372062984415078187066) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 1044959921273897028) (lf 16712016103) (lf 16712016103)) (node (lf 3359023) (lf 6789149499130388987926) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 1153024868766679062) (lf 548875)) (node (lf 1368103) (lf 1117005966346223694) (lf 108857825820742) (lf 1368103)) (node (lf 56630151012419) (lf 9298194953222417596492) (lf 56630151012419) (lf 56630151012419)) (node (lf 109412288176133264657432618) (lf 17181728860) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 3457387) (lf 8560027928508030550048) (lf 1006739467)) (node (lf 26941189316623) (lf 1135043454465704056) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1044959917515800588) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 7305793435686459179020) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 126452763508780) (lf 1153022670682914852) (lf 10403111059)) (node (lf 103915996881045) (lf 1144039658134208556) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 1022421579353014298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 1153012773601722382) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684845205) (lf 1144013269854748679) (lf 140749300269104) (lf 12684845205)) (node (lf 4094074925) (lf 1135006070466068532) (lf 4094074925) (lf 4094074925)) (node (lf 1876195) (lf 999895880944042032) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 7010591491709087449108) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3375437) (lf 972859989058846742) (lf 1597603)) (node (lf 2751782949) (lf 136347495612423) (lf 999917870841036888) (lf 2751782949)) (node (lf 4899528773) (lf 9371981930616901648462) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 6936642381429482881036) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 7305739403486046912544) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 1144009971319816236) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 124804099866638) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056403) (lf 666610815545278478) (lf 2056403) (lf 2056403))) (node (node (lf 1253525) (lf 837765197262700590) (lf 140748494864420) (lf 1253525)) (node (lf 12819161239) (lf 8486340039101441851438) (lf 12819161239) (lf 12819161239)) (node (lf 51133398212635) (lf 1022421579755667488) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056379) (lf 8191201123528620867598) (lf 2056379) (lf 2056379))) (node (node (lf 2214780943) (lf 1035930177802911802) (lf 140749837041720) (lf 2214780943)) (node (lf 4228341807) (lf 8043699252721969889338) (lf 4228341807) (lf 4228341807)) (node (lf 8707908163813707907236) (lf 855787289937690684) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195157) (lf 999880487445594132) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3227993) (lf 1153009475872096282) (lf 1171591)) (node (lf 15637749925) (lf 1117012563415990362) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 1144050653250650198) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 6789122472035066576908) (lf 7449927727) (lf 7449927727))) (node (node (lf 783705509597364358) (lf 8925839367) (lf 882793493264105504) (lf 783705509597364358)) (node (lf 11879702697) (lf 1116994970222805036) (lf 11879702697) (lf 11879702697)) (node (lf 1513254010252492816) (lf 846758100450377748) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712114357) (lf 8191029986742780477454) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 1135002772535476270) (lf 855775194840023078) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1135002771931185198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1567320846287716428) (lf 1022425978070679588) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 14093884496544902529118) (lf 1044913185855504398) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613844508694) (lf 112159112216652) (lf 1153030368875036732) (lf 10551960982613844508694)) (node (lf 4094107681) (lf 8486484160886587736122) (lf 4094107681) (lf 4094107681)) (node (lf 1908841) (lf 1044938474623098940) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 6051252714582900473878) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3514795) (lf 8191246166121964421146) (lf 1187975)) (node (lf 837765199679471754) (lf 1135032459483644004) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 9298276032309361573990) (lf 1679437) (lf 1679437)) (node (lf 17248936113) (lf 6936768482219049484300) (lf 17248936113) (lf 17248936113))) (node (node (lf 9731956877) (lf 112155286667269) (lf 999887084515459104) (lf 9731956877)) (node (lf 1466515) (lf 1135020364117164076) (lf 1466515) (lf 1466515)) (node (lf 14564237461) (lf 1022425977131155478) (lf 14564237461) (lf 14564237461)) (node (lf 2040055) (lf 7010483402019495477262) (lf 2040055) (lf 2040055))) (node (node (lf 6107127827) (lf 981883683739484212) (lf 846773492338098224) (lf 6107127827)) (node (lf 105016045559987) (lf 9150422829054728552500) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699612367) (lf 1130522264866586662) (lf 140202699612367) (lf 140202699612367)) (node (lf 2105599) (lf 7305631310497920057364) (lf 2105599) (lf 2105599))) (node (node (lf 11476983971) (lf 1135019265209892940) (lf 999903577189777470) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 8412643151291691417676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241481) (lf 1022435875957178438) (lf 15638241481) (lf 15638241481)) (node (lf 3244337) (lf 6789194535126662774806) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1153025968278323222) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1144027563506122757) (lf 8191327255104513048646) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 9372081008709192351820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 5460875833932270125068) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 3359091) (lf 8191102054232423186464) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1144050653720461432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 1022401787338113038) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 891789698207891468) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 136348368306220) (lf 846766896073637924) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1144050653250650156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 1022435873004388378) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360888) (lf 792711605111881742) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684894349) (lf 918836583665713159) (lf 846777890384609336) (lf 12684894349)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 140754334122032) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 7231970434992514236436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3457359) (lf 1153043560464629782) (lf 172037)) (node (lf 3288670245) (lf 138547525812310) (lf 1153049062854688862) (lf 3288670245)) (node (lf 5436416069) (lf 1026940568519524438) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 6124994649384040972300) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758505101) (lf 3416479) (lf 1153022670414479392) (lf 13758505101)) (node (lf 131404458745999) (lf 98961818288172) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 1130525561790906382) (lf 131406606491791) (lf 131406606491791)) (node (lf 1728691) (lf 1153002877996924942) (lf 1728691) (lf 1728691))) (node (node (lf 5838659603) (lf 95666437799982) (lf 1153043561404153892) (lf 5838659603)) (node (lf 855785096216887446) (lf 918829987267182638) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584816600607743361050) (lf 1022435873407041568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 68726792364093) (lf 855762000700489742) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375612431) (lf 1116994971229945914) (lf 1153043562746331192) (lf 6375612431)) (node (lf 12819325103) (lf 9298077849736501100602) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 891816086956720188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 1153043560330412052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3359067) (lf 1153018271965249562) (lf 139271)) (node (lf 1400875) (lf 1135026961925505114) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 9298185953719744233562) (lf 6107521091) (lf 6107521091)) (node (lf 1958119) (lf 720652911562194956) (lf 1958119) (lf 1958119))) (node (node (lf 927837190347636870) (lf 112159246352389) (lf 7969885240535582031904) (lf 927837190347636870)) (node (lf 3959857203) (lf 112155958018092) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 1130512368053829652) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 6789095451536813932558) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 1144009971319816199) (lf 999890383050244134) (lf 10805780631)) (node (lf 16711622825) (lf 9371927869829187059758) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 1130522264732368932) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 1153040261392826382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1318945) (lf 981896878013235276) (lf 8191327249606954909756) (lf 1318945)) (node (lf 1441185969646010400) (lf 8486529196882861523002) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66527500755017) (lf 140754334220348) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309863) (lf 7010483406417541988374) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3457381) (lf 972862188082102298) (lf 1187973)) (node (lf 26941055082509) (lf 1144039658738401380) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 138001326563388) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248886961) (lf 1153018271025725452) (lf 17248886961) (lf 17248886961))) (node (node (lf 11879456909) (lf 113258623778860) (lf 747687703466000420) (lf 11879456909)) (node (lf 33538930286629) (lf 126450683002924) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761350267028) (lf 124804636835862) (lf 118761350267028) (lf 118761350267028)) (node (lf 2039929) (lf 7969714093854136991758) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1026919677798285319) (lf 855780691592855600) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 918833285802065972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248805025) (lf 1022418282294476848) (lf 17248805025) (lf 17248805025)) (node (lf 2105593) (lf 1153009475469443092) (lf 2105593) (lf 2105593))) (node (node (lf 55528357404707) (lf 1144026464464650316) (lf 999903577189875774) (lf 55528357404707)) (node (lf 11953940561512800755716) (lf 9371873843126332932172) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9150634525732254580904) (lf 1022439174492110918) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277107) (lf 8191147084731138834454) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 891795194960723990) (lf 1204359)) (node (lf 11745435815) (lf 119855827861590) (lf 1153049061244076102) (lf 11745435815)) (node (lf 127007486189767) (lf 1135020364117229646) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958091) (lf 7010402336126691033100) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 3539315) (lf 6936768493214165762080) (lf 11476787339)) (node (lf 97318524510375) (lf 1144052852877934716) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784527) (lf 1022408384407977998) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007267) (lf 140746884251660) (lf 2007267) (lf 2007267))) (node (node (lf 1243006692703223812) (lf 138546786959367) (lf 855774095328395300) (lf 1243006692703223812)) (node (lf 12416606359) (lf 9150395804158429397038) (lf 12416606359) (lf 12416606359)) (node (lf 12691900403601495359512) (lf 1044959918455324698) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854496202495295672) (lf 7305739393590442262542) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103364831690900) (lf 102260353220615) (lf 855785090444673080) (lf 103364831690900)) (node (lf 138551150198964) (lf 9150620987438333214772) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598382910851810972958756) (lf 1022421581366280248) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178765) (lf 8191201126827155750932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3260753) (lf 6789122479731647971354) (lf 1220741)) (node (lf 7046832169) (lf 1026940568519524357) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1144034160575987798) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 675616915288408076) (lf 2072813) (lf 2072813))) (node (node (lf 5301739535) (lf 3539325) (lf 846764697050382368) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 1135006070465789996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 1022399588717477908) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121131109) (lf 6493929531958414721038) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 981880385338818606) (lf 8191147093527231856678) (lf 1253401)) (node (lf 1107989974287171734) (lf 927837186521940014) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126021967331868874) (lf 1130525562998865952) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050138345532) (lf 882783598464761870) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6375563287) (lf 1135009369739460666) (lf 8191210156016643063868) (lf 6375563287)) (node (lf 139650796044462) (lf 8486430117691059191866) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288199) (lf 138001326407740) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359007) (lf 6936669408524805292054) (lf 3359007) (lf 3359007)))) (node (node (node (lf 204805) (lf 3490139) (lf 846761398515499034) (lf 204805)) (node (lf 3959808043) (lf 1035953265466703877) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 9371981937213971415130) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 6936714439023520940044) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 126452897726469) (lf 972865486348484640) (lf 3288473615)) (node (lf 3959840787) (lf 1117004865827602476) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 1044959918052671508) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 7305604285601620901902) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 918833288956182580) (lf 6936804530807277813808) (lf 12416393365)) (node (lf 1116994424494424216) (lf 9298194936729743179822) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604059) (lf 140752723410980) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106334) (lf 1153043559927758862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319057) (lf 1026932874287022156) (lf 140750105575484) (lf 1319057)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 1022425980218163268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391789) (lf 720658409925640214) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3457383) (lf 140747823874074) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 1135033558256893957) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458639373) (lf 1022407284762116108) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753462198448) (lf 828739303424589836) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1543675923) (lf 119852807585797) (lf 6789194542823244169252) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 1026940568519524396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134154915709076) (lf 1022405086678351898) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466033208) (lf 738668410388643854) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698373275) (lf 1116991671687872517) (lf 882802289357127728) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 8043708256622689763380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752388292768) (lf 1022421580829409328) (lf 140752388292768) (lf 140752388292768)) (node (lf 3219847) (lf 738671708923527188) (lf 3219847) (lf 3219847))) (node (node (lf 125905424130211) (lf 981897977524863054) (lf 1153049060707205182) (lf 125905424130211)) (node (lf 13758963909) (lf 1117004865827684428) (lf 13758963909) (lf 13758963909)) (node (lf 893003) (lf 124809065988176) (lf 893003) (lf 893003)) (node (lf 3178809) (lf 828744800982728726) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p36505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a9aec7230ea94d6e9838752a6b30e6c9abc72f0da61d1a9aac3b7163d4d4e3288754a6a34bc48f0534f87b24d3645a88b7102d4d2e0618f38a68f1c8446088c50f221e1c4598859268d4d263338764a68f14d429985ff0d121ce29a2c72f05d60de29a1c4df09c200c29a0d2d70fcd4cfe12982d2a5b72e3496d933d172611949a0533d8ab22e3296dcb8d25b615645c952db8aa61cbc99f92db265e2e9c2a9872f0d524cf29a0c56317094cfe0bf8546a67b0ee43b2533ba5e21cfa99cc17f17254cde233846300614cd6391873926674bdc998c7230dca192c3a845bd8b1216f2997c56517194cb697b873ea6530eec3b05327877a1d82981c5910b2a08aa974d25d0e9d4b76349860e91171e44445860e8fd7183c45988c3111508965c98225157a1cbc96e87eb25d22e9431f862d0d3e4c0a3f5c55b0ca21faa42fc78d10bd4bfe293808a8fd7095c1338b1f041e4bfc1d587eaa5d31cbc96e898513024cac9938b790c8218b498787ed816a1242112cb930ab611543288723041e185c311862b265207a40f892e90e9e230446288c70f221e1c3c488b310b221f49968ba5265e0e0455e92eb0c722c7c39d82250d0e1fb45cf85cf0b754cbe397837d02d614e43448abd072618e439d532d8da64c0e3979302a653185c397932916f24cac5d286d326054cae31b854926494ca6315898513024c74993c2f30e5e05dc09484e106fe0cbc08c53258ab61c8c992873911661e4442b88c125094c962ad84550ca21c8c34286890e9e4a542985323916e216298fc46b263d4c860528181263f11a4018531d88c211740185295a52a21621f4c0a507d2045c018531b85e600c298cd2f5118d4c5e3aa83a1262b0bac1bf531387264c22988c68f0e9d4c3e2c9859500614c263238645174a4c245cc52ff8e461d3c3aa86e507564bfc5cf530d8dce15843a7530b917620ce44a8832a6131b0c39d53078dce2e32982c3930e754c0e1cd874aa60323143c3885911821e4445985490e721a2429852ff84522c7a97ec7230ea14bee0bf8b790a922e4a97cc6450c594bde96b88c0a5e30e4c55e47ed8d761b0c2d68b988f1f1e3c3f652dda5ba2af2970c66917094b7696e92f125c22e9c3728221173d4b86978865f25c22e7a978d2f125b64b74324820f25d6087c58f52eb8e464baa97ac8a910f94b7696e92f38cba2c7a96ed2dd25e319645d3525ba4b6183a977c4130b794b7e43f8895108d4b7696f8b9325ba156c976c65b17094b7696e92ed25d31b9497452eda5be2e4c55e820f0e4a1924975c25907561d5c3f5c8c90f161fac1618296a5bf4b7496f92e9844e2e7a96fd2df25c31ba45c652dfa5b64b7c5d287210b121924107865d0cb2196c58f8ba7170a0ed43ab88c70f1221f497085bca5bf1624107864925ba07c496f85bd0cb62e14970c41317194b7e43e8789118e4b7a96dc65b170a196496d8ba6a5bf192430f861d0c36184426e86d30d7214fc3a187590aa62e9c3a7c7230e9d4b765c692df25ba198c5cf8667174e1b9439185890cd22e14324820f08264b82973c6d30e854b9642b88c3105d4b8e0b3835ea5c316f443e8789118e1d3a96fd2dd0cce2e9c33492db17094b764c2865704554b6e2b08b8ca5b3215c96bc8c311654b56391875725a20a6a969c8950fd54b463f588951191200e0368803259f224c3cc52cd85de1ae4089833aa5970f84212431b8082090c0f4820886230c44351831aa5930b941bb52c785c60cea91ec6f524794b160a781531ded4b0e2bb867ea58300fc0af808aa57f16442e1862ca57b07a410352bb8db60c5295cc05507ca116c21152b7871a49b2256c4ad07ca108a95ac1ef04dd423e8479099084e0f8424550998886122a847c4ad24750006007800107dd420e8419099045e423a841c2350476420a123c053048e022a959c45f0c594ac602a844701154abe0c3818b06314ab60c9819706311f2645887c8a5571c84955853506ce215c345879111661d02955c721100e203c3c8878d1166217c29985350d1217fc3a052a9875e4a9e06181d0a54b1a5c29b52a38e52190c3688744a54322cc3c88807112e0d943058698a53f17ec300869906ca4a7644d88a910154a6e292857ea533137493ec72d0ad249f2260c66909814a5e4618806a52b1e1c46252698b0e1b1c31a9268a5270b9418c52918b1e16aa947c1f505820a02946c2c105094a2e26e8540a5131cb422f8544a50f04c40cf52858e46194422a874f0d1e14c2941c25b06d14a0646683d910371e3c40d527f82ea0db293ec4650a7d49ee2c784030b6549e63628639072a1cea93bc72f24eb0bac1bb52738e4649ca936c72324da1e44459926710121e1c46292738ea61d5434285f90e75499e1b3868b24cd49c6462926f916e2022936c723100e23041b386910ea549ae16b8364a4d307e42d0526786d2180439d52658e46215c42c87910f0e22cc46287390bf21d3a931c5cf0df94986175837ca4bf1c8c32982590ea2497630788c524b722dc44652598d7a18dc39d52578d820d2437f52558e4a05d41b452538586194c1d583d50ea2494640a924f91862302926c63907261cfa925c13106294926369874aa48f0edc1bb52458f1a232a921c5450d6e0df2920c4dd0a8948fe2a284e309ca00c291ec5910cc608a42e6523b87ca10aa91cc6f30ec9) (ReplayFast.packedGroup 6 0x22345d28755163e099c391872f130a26042a48b79157a18e49b8936b260e23043c888b30e761aec3618b99080616cc2d5824f040a009c0f4865d0c5a4d9424a845b058202dc06882baa4c34ce49a393109003200482ac16b0eaa2c7c133872325b61cbc4c2898102ee05fc0bd8b93261e22d482a52338d460bc427a8e1387f200c245ac44f08aa4b84316488d87361d5458f82670e5e49d43aa935490031d5458f82670e5e0edc1bd478d84a20d7a3aac72325b6194c1d592dd0eaa0e0432987230fbe223445a839b174a2af412c863905864cb4142873b01521a1c361860f1732113c2398b792612100c249475590024ce432987230e5e1d545d2878d0f0e2234919478d8756194c39192db24c11d563c6880102d60eac32992db0e464d1c3aa478d8756194c39192db0f1a18bc7098ba50a922de43228abd17321b0c3aa88c10f2222cc9824e138f1a0eac329872325b6384c44692dd8f0e498646287548f1b1cbc3c6924917491e3696d83ab100226044c2817702f64c3c3c6816b0ca61c8c3978755118a1e1c42c888d157a096431c9261089e1154976862ca4c34b7429c478d900226144c086190c5609ac136878d174a15245bc8177006248fe1fc848a8f1b18643c648018e5e20045d292490e5e18649304801a47e20045c983ab0ca61c8c10992db0a922de43aa88c10f222054459931f2626075c55e934987264c5e16183d8a6271d34391819f262e2af43179312a63f4b6c3298801172648fc2a48b7907561c8c3aa88c10f22084c4c289810aee19040d0819f26ce02d40948abd261e0e4c9b253178b0a13bc2b892f388b6122a975c44b011548fe4008b930756194c39192db0eaa23043c888b3247e2e949808b79157a1c8c31c93250e722e14361845b0fda2e6291fd2db0756194c3918755118a1e1c446880117261cbc919d2491c2718bc323864316f22af45cc845304b2161c3074e118e7e18dc5bc880588be4902400c98513021ffe397852f06fa490c17882f3263d1fb632293628eff4b3c036452f8e5e18ac135826d247d084e109861f0c224d5c5d2928b1726089496d92350a922de42978ba70fda1ffa297c77f25162e4c96d82130c921884392872f262e23143c3888d25162e4c96d8225246a1dfc840852f26ae2e9470882130c921c9455e86390c1e0964979477fa5b60894109817b0ffe2e9c3bf8373075a47f23ffc9850cce199458f8b8501ae030c7af477fa6ae2e9496d822526a1084e10983b725b60894397934923f9084e9c28ba7163e084c11292db075647f2109d385174e2c7c329928b1726089496d8213260e231c3c488450efe4e145d3865325162e4c98388c70f12211496d822505d62e3426a86e70ffe4bac55e47ff971a04cc107833d0ffe143428a857a8fff083c70984070a0a17349198b9f0a4e16dc1af8255246d1dfe81b8323065e46dc8ae8233171a1b9c26a83310a2610cc0a98521069e214c3bdc86d10090cc626a850e84272e349458b9309aa4b6c5d383a1163e194c39286dd0eae23143c3889926ae2e94112836112fe0ccc19286f50662384491a91b7206e2e7c8ae8233026a04dc109834f0ffe20043bd877f0fea1ebc17081230d323edc39a91e106e6065484081a721e94e16112872f0de61d7a9c1c5c10bed4e063c887dca6ff190433c537d8d560dda9abc39b26ad223e447860ea6f719643af5357844a4d5a9bcc65d05714dde26e853ea51705fc94553758e421b9c3a95349a6920eb43798ba6a6930eb41d48ba726922c7a9b9c72f0a821adc1bf4225844a2e4c0bf822525162e4a9b6c78711694a2e397928aa6031c942298637260108963ba8abd044a2de431d84530e4a4b6c5d2854926da0e0439f88b30f22215c68dcd1b0a614db696d839323b50896392822502d61dbc5d38abd26e219049b65371a5b61cbc2c785910c4a1ad45cc8b9f06fa18d4372864b07020e6c3a78ba511821b0c9b7c79111661cea9b6d36d15794cb631c8393265a4c1a9b6c775174a18e43b78ba726d61c944c2898107264c1c460879111664d9439d82c126ce1b0c58f8b990cba100c33e84950be217bc05b808b0a4e07742be536b8e5e19243288653170a2c7c22d936984ce18b29b2c6390fba22cc39d86bb0d862e6420184950b6602a40fa8288844b08949afc76f174d0896112874d26bd089611283810e4a4b6c3ba8ba50a922de43208abd0c722e3437384d526ca0eb43a953658e4a230446287910f0e22cc42c873b0a721b0c2278b9926c7100c2454225a5e208943b7935f174e075c96d89850a922de4320857d0a4e4d8c05a80b7157a0e4c8308177027a0eb480691bf035e3cbc1db80cea6c706942778494844b1dbc112535b8d461adc27c4225844a4bc63ba8ba4a0ab14e468dc4d517191e363979248844b2e9c9b1872525b626144c0854916f20eb468d817b02ee4c3c11292f126b508961d686410e4a14ac96d872f05824d9c58f82670cba18b422d8b8526a6089446582bb0f1a02ec9b24d1ba5b60eb48338d1b26ce4d5268dd2db1a360eb439290550cee19bc97887550ea64cc432986dd173e2c7c11485c8a5e323049788791102a0f629b3c2c315794d963e181d0a6c71dbc9af53619186215a9afd2db0eea2e949a38725174e4c4442b879111664c1c2fc933aa6231c9429a85330c0a4c42983d2db260e)) (q (ReplayFast.packedGroup 6 0x31929e4d1b707a643d29e3c6530c962d7a38fd0d30b32423238ec71d0d361c7a9e2c65b23df116c25e4f6f8d9a137435c4ea79ee23a9c24e8f6ea3d301cc0108208a08b3ebc759849d1f553f6679c91ef093a47a2778cef11fb206ec82253c3a0963f7c0dd8ef8a6df1c849b753818762194c920c7212481201e9c08806a7831b0c318873b8e421cea9dfc59127554ef63759386a7770e4c1c388eaa77315246ac53b7875a4cca3f1c8950fc54ed601f80432767149427b53b1807a010c24a53af807e01046688d4d05f6366a25fc65b097d4eb692883d68e7b1c8439e526b84be49aa9d5c5e70dda46e214bc20f05820a5a9d4c65b0cfd4e9e1dc9386a5af13542ab8532a4831cec96b9240906f225441b53a587560e9c49653a38aae1d3a9b7d36f100d4e8645f881b07a94cce39093330e754e7e0c2819c8fc307e43f0539d85ae0c029cdc6b709f94e6601f8041272f0b941cb831890ef21dc44a87fca72b26249c7c6cf271d1f8636385870c6a0b0c12c838f0b3a0a0443a88a90fc14dc61619370a727188433f5391a5a6203294ed29d0d314e3e01f804105c64e3a3f3c8c30fcd4e3e1aa8316a71b08bc6b9538b85460aa41bf531380da4c4c05853898cba099c1db82bea70f19643b051b98cae1722887d1b9221e16648d45385a52e20529bec65b0cf14dc612c8296a6d7137427e53678a4a1c522d5c58f0b554d9617583388b571b2c2f685aaa6c701dc03d82d2a6b3225443b53578e561cbc15483bea6ab192c2dc479791421e5c0365351899e4b86970806ca6771b0c3188587062e0c540fa83810b3a1cec99cc875115222e299ac2a504554cb642587b9915e1ee270ac1631c29226645b88990d314ca624e850513f91e663cc806ca63f21343d7c8b10f5d4c6e21c8520a62b01b405593138f421e52988c05100a60d0244dc8a911361a62427c8a1109d4b7e374850d25be16e2984c83b0f4322c43d0530782ca385607c808a9bfb0e341c588e89aeb38546ba85b71bf9290e5218a4101154c162ab855b18354bee357869d09f11e663cc811f11261eca977c521259f01b49678850a5c34b843cb52ed887a054429084d125cf213c970c8a110791f2e45087caa5b729cc53b808aa54b49441ea528582ce022a941c25b071a0da2924c65d0579491e0a281530a1d346e39492488f230da43c8853891830f9c21144ff86820ce40878159027913de27b86a109fd215e0c590c890131cac33393288f23204440e88608eab1cac378865f0ec1089639492e6842708944048b6f04264d645d242138f222e4c392880916de1d545d3821325060e0432088c116f222cc92384531186215c3c88b930e4a20245b792db1a354a0e4048b6f0eaa2e9c11286190c2a18441dc937d0ec1211645488448f2320243c88b6e9013202431f8ba4a4eb21bc41c5261903a2042923c5490ad62e4a404c809157921fe44a887e918318bc30b86150c8218f45bc8b990d861d042a48b9309ba15ac29f48099012230c459838d0e4e18bc39d86c30c7a2e62404c25b071a1c9c3f38807118220245c99247174e0ecc1b28691265e1d4a923c25b044a185430886f30ec21d7c1d083bd0ade2c7c5c286550186223616182989013201c12d838d044a18543089255248e0e845d386f30ec108961128ba70eaa2dbc4048b930c8218fc5bc8abd174a0e3412d8549111a22cc4618807248f0ecc92a52419182201c3a8c7230ea21a441b2480989ba08945d3875516de1c8c30b86150a7e15142a9816b0ad22e345c286e70ca20ecc3a788c5116e202455e8385250508961128b930ad608945c986170c2a4dda400d297116508961128b6f10021da45d2888d1166230c4038857070e22d639383a502ea1e241b3860d25492236393862f0e7e0e3455e4801844a2dbc393862f0ed22e941c3854916f24c2455e88b304b6230c4038789874a4952112c8010f222e945c982250a9219045bc42258c3208943ad86150f1205ac98a47898f222e4c5c684d510022e9439092db0c5e14cc42b88c30f1120063aa8ba70ed24d623c8c755174e15ac109478991664cea3c3c58925dd1d563c488590f0e231442b8791116622345d28755163e099c96d872f075a49cc1c082eb248d1e263c4888d174a4b6c5c683ad26e91e264008b79116a1e2430b888d174a4b6c397930124822e4a45ac88d174a4b6c0b588b524c14156372864b0e9d384611482ba916b22345d292fb100319043c4478b81e603423c4c88d174a1d5458f82670e5e200482a87890f16163c2c886b517322e7c1bf86c30c620e8499a478b8e4620041c090550f121e2c5c992db0e5e1d5458f8267116a14c43478689111a2e944c289810e7a22cc3c888c1250a4c1c3a98b850c920e84316837f08c6119c178931a8f1722345d28755163e099c391872f0f164c1c4608791116638423c4c72f24ea2e4c3c4887d8c461acc2a24789a4ea2e4c4468ba50eaa2c7c133872f0f164c1c46087910f1218dc5bc865d25651e2e32486510c5a11945c24789a4ea2e4c1c0888d174a1d5458f872325b61cbc40a88b30e761a1434386890d761b0c5cc84dd0a8a113c30f846508d22e14328874f118e23243c4878b108a21f441b83ad171a2e149708b9f08264b7428984ab0b9e06bc33e82c107b14b864c285e30b561004211923ca5bb104c2dc52758702) (q (ReplayFast.packedGroup 6 0x96c1b4544d8cd218b2a25c51506861bfaa24c2e50d714b8697084caa88f1b7c35e9264a88b18c43618738a887027c06b544184d650fe1369342a87b04c427b543b88be4ddaa1cc6f10cbe1d7aa1bc8c526da50d631c83930e75499693285310bfe181439c92f70e9d50ce0c384f8a8630eb43a9542f903a20f2a16d24f0a6218143a7542b880e1432a14c45f0fd9509e2e794258a2a1beaa11c4dd09e9508697b873aa83f0f84211541d834e143a709c13105ce384c27e541b81863c9aa0cc1df0b09505e0d39016a1bb439c86e849d1df95056087813ca8274c8c298541187de20a4036540f9ede12ea437c86f1145503644c88c48f57217c3d5540b813a033a294c6cd0a521c62a04d36d114949d635f85d10df922061cb837c9093115426a887b11024c8c93a88490a7212ac0dd8512a80f099c1bb5405a7fa14d2a01c2d706cd43b604e80d6a12b42542db90eca7934f248c854018fb60fba9ffc1af09554ff696c8740a7f711949bb53f9848208cc2dd53f78052033a9fac1390f721e129f9c45b0fd94fc604e878aa7df027406853ed88be14fa9f0c2d706d94f7e31b8738a5ab191496a53a78c8608929c5c6bd26ab18dc2a4933525b21ce299dc6470e914cd626a8549264f114c29853138cca15b43af52ed9dfa06c476852df8496083296ec4550a614b5e2298534a5ab1b5c2019290a53f097c1b65283835e437293fc6650ebd49ae07980d4a4cf0964436525387c2109a919c2f32465493602693e0a48700d4989508f8e424cea3c8c7270f213dbe02793de9c2b162496f44ffa62213fa461c65325a917f62fe929e916f1c8493348b18e46494a457c0eb25d922a637492dc914f015484748a18e5e490a44fc72724fd16ee2c485ba913b1cb47b748978e564e9a44ac72b264d224e397938a91231c9c935488f8b124d52444c0532669221e1288e14910b1c8c96b48798e4e4a0a43ac72124990da639383688b37161c2cd45b98b1216e20fec03903f907ee01c81fa87eb00ec1fa43f180760fc21f7c03b07dd0fce01d83f2815f00d405740ab806a02aa056c035015902c601a80b08273012409c4121806e0482062c0470189085e02582168433012c10c42158096085210ec04b0439048e01b812287ef00ec1fb421b8096086a08fc037023d105e02684168833013420c4415809a105220dc04d08351d4e39187528fbf22dc3ef4873916e21ca3cec8c30f3921be46188789087230c42147bf91861efa131c89304c51e0e4498782904b224c41247cd91261f323d2c8930f4920fe44988848fe3224c3f8482b912620fa3c0c8a10f01208e45088228fab22843ea47b191421ec240ec8a110551f9640e87e48f8b20743e2410990de0422424c86f10911f0e43787c290db2254447486b9152229a3fdc8a90ff5219645488749027204c4354829902620a242ac813111121064098854905b204c4204821902620b23fbc86d110d1fce43687f28faf21b43eb47cf90da1f3a3bec8b10ef91fd645888648fb722c4410479b915e1e6a3bcc8af0ef11f4645787d08d33227c34c47ab913a1a623cec8970d31183e448860e85c31fdc170479b8fea0b82131c7db04c504263d5810880db1e7403647958f3601b23c9c79500d91e163c9806c80271e1400947838f06004a3c0c78100251df63be80129023204440e88cd0ead4fae2af83b302ea0d9c34b872306d2183434886070eae4fa64628859916e216429c53538e464d4a1b2c72706c90db6393836c86cf1c9c1b3436b8e4e0daa39cc7210e711d0639087408e7f1c8439f52598e4249623abc7230ead14d639285348a731c9429c45318e4a14c2299c7250a6514de39285368b3b161c2ce459f8b0e167a2d0c5870b414f5602793d4a77b1cac9de53878e564e1a3c5c04f0f1546e62c891b8a7cf19049d453b18c824ec2460c05511814dee395937aa5970154965530d8ca24c32964c72f259112b602a84aca57b090c95e422b80a608aa213c055084d10ae02a842a884b0154212442380aa108a214c055085148ee02a923a8ec71cac3b147618e561d823afc72b0ebd1d963958764a4731cac91c42078082081a2a1c72d0a851506396854086ff1cbc1bf45478e5a151a29fc72d0a7d15163968544a6ef1cb49bb47478e521d1a0f9c59503e50fae2c983ea81a7013c06940d7809e035a2e6c5910b9904f6028813c81ab013c06a40cf809e033a068c04f01a102e601e80b88b5b163c2d645b18b1e16c22e5c5910b9517262c885c88b8f16442e3420580820812106c041041908260208208841701041054405808610121bbc72f06ed0de6397837886f71cbc1bd437d8e5e0df293cc72124f116be2c785ae8b67163c2d9474b8e521d2a3a4c7290e911d1639487448e871ca43a153cb8e424f2a402c72d100947a602091e88b5718f42d5487d8e5a21f2981c053260539a613c82751cd11de63bc8012a7c303b49f053e5907a13429f1d39105394f862189350a7bf033c04f80a10c590476036811d0f5e1e529eec4270b260f9c35c53db8d7204649ecc6250c46029c98753d7a18a46741e9917488db00b4012846ca48b06940cf8097017116ee32585ba90731c8c32884a70eae491441c53d5814203429e9c267076e0af29d5c59104524eaa9e8c5670aca307a9e7c6cb0bda1c529e6c63503f20a029e5c7250e46) (ReplayFast.packedGroup 6 0x55462ce86fd2a9f21cc452554d826213f2aa5d24f25f9552617481270629551e26e9464aa8b04c418855438d521c6a963c6ef06aa4b1aaa0d24f0e9d54fe362838b0e7554f60bf8804aa77100c27e55398bea4ed4045553785f607ea383c7130e0e0c9c2e455358226044435c5533aa4e1e12a98c15b0279125607f8120891b125430b848caa5f0bc4135837caa5b10bc1ef811f2a260fbaa95c5b7042d54a6075883d0992125ca77441b8b6e085c20d88210fb1549e3e882150516033aa92c6190c561242a91c16301e24baaa90c70f06bd168e22586410b45547e31e85f68db31b642d9551d809a012481147f38f2a1fcc166551b80220852a8cc4470851545e34d86a909f15456308861f0921544e41487b6aa230534a7a47638de61d8aa87c81507ad543637a86630452172219fc6d50e950cde19f86ab066d542e37c834eaa13078c03080630fae1dec3e78219069e17440fe550789ce13b435c5505805202e22d1c5a308093de60778f78aa07045435c550181fe047a3d3c5a704110196034806500d607ec3e787b50f4e53fe090800b015553f6194831f0d7153ee19686b8a9f31f3c3d354f7a966047a2f2c5e524a553d6080811ea9e7002c05647c78fa21f1aa78c7cf0f6953be04a80ef01a11d4692792970ea153b635a86a7067953ae39394e910da20344648750a9d31a3434a94e7a5fa53969388364a9834cdca6054df8db604c4a6dc315063253661268206a9ab1bbc19c52eb80864baaa63c43d1f1303ac9a84f838e5e2ac439787291f063e165b88385157d3e0e39787291f030e3c1c18ad09ef3025405c45bf90d61bf21fdc65b08b60fec25e8641097216fc33e8255298e124407792b102c615f2700c557288d37c6a6c94da9bdb17e497e47df8fbe0f5266bd3390b35330634883648b7f196c22d83fb29be12f21fdccd70c82196c1fd867d26ae196c22d84bb0c820fec45384cd864a0c848dc43fb88b6190432d83fb0976229c22d865b07f612ec12a870f0cee335c66084210b7e17042f184cc9b17037c06e90a29b0f057c185835e8fab03ac0708ee8899b116c32d84bb00aa0c8c3ad8641298e13341df872f063a18b41ba826d04d6122c01893430d7213cc08c44cd88b6196c25d805506461904a6382bb04d20994314803105de133427086b8899b190422d94c70cb612ec02a82bb04ca09a401880fd040e099c145846f092e1b4c961848b0db613cc1af839f027e1334263883d10761ec43ea87f5023e362c6c3821b045e3de26c5cf851f022ac42a844cd899a1ec43ea811f1f123e0c6c3c2310435133643384cd0aa22ac47959007035e42ea266cf4b21c206bc81344c7898e019426643fb8cb612cc1fd83211aaf1bd42e643fb8966013c12a870f064619dc3ad8cd70c82116ca63846f0cb6125c1fd4cd788b619042c8858f19ae190432d867d04a253246ab4d6f8ca6097c9204d578cb619042c8845b0976229c25e4d53887a381a679c22f25c13306320845b0cb616d4a6a84bb1982163c66b94df0cf9335e38782550bee112c2454cc188b6196ca6a84bb09721d6c02785b50c82531c237849726ae19f4387825506460feea72872f0c521abc35883bf0642032c06684910916112c04592c10bee04fc1a985a907f607cc01880fd023206446608df11c0235bc6ab8d8b046200e49264cc18e5e1ca46608dbf1b0e37b46798d531562141413a8afa998310f4263883d0f62213c08f851b19ae141466054e58c5a027c15880cf01de12429abc0f305524d5c7b754e38f9e1e52a70c25105a5537e12894c8a9bb536458a94db870e2b3aa6cc393070a2f92a6bc6e526624c6444754d58c8216d422d92530915534e12f8298a4a7110c92954d18dca4cc493a94cf90d6231aa66c1e303f5532e66f82fd1ab9532615480f305a52ac61c9838707222ac2a63c043007a123aa62c6ef0e5e0b94367837d0c4a1ae2a55c2eb2955530e07880d48f7704843d787baa983198431654bf8ca61d5aa5ec1bb1ddd1f7e3ef8816a9770d0c1eb54b984ce520aa5bc23b0efd52d635e873ca93b0bac1dc949d0ec152ce3d287b2a9630b5c1c18366a9570edc133837ea65b1dfca55451da65a1472a57c6df0ea552b60b5837ca957214428e548b8dde522aa54c2290681529e31b873ea94b0ea412c946aa947232c45e935d0ea617e43428738a94305d41d288b6a93f097c3c447618de60ee43b0549d8c420dfa45bc387116d526e17586b8a9171b3ca4554998dbe51eaa49c86110be49844659492a92f07e4363859ca92b18341b6549387664d743a986070d220db2a47c3b5291d52461c58890a91f194c9ae48958de6199c44a548d8dc2226a44fc3af04be227aa45c3550e3152260ba836aa90f07e418053678dd64d9aa42c66707761d92a41c397259151c61cb9470a90304c495d547f88aa1954255547da66e18b2307c78f0c1d51ee39c92f70ea551e606184aaa8ef1b6494854738d8a18e4a3953fd8c6e4ff2a3ac43f25c151ce1ca8740a8e30b941bc546fa68e1d4a933c65524cd51b636d813109f551ae0618655053151a622a80c30caa129aa33c0830809519636d813109f1518e27c84f70dae1012a30c60d0a71517e2829218a8bb0fe427a545b85ca0c52a2cc567075a4d4aa2bc7af0f2551560bf87fea8a705fc944545184b60b5c1b5544f870a)))) (q (q (ReplayFast.packedGroup 6 0x5764a0a8544ac871f0c46552238d7a1a0a90bcf552446127490b56418cae171ab1fc4130ba23852a80c1412a0158f63d0961cac7718f42d6563981fa047a20dc0d1019e125c145841aac6f108caf98426aa07045ca81563588f649ee04796348c8b191493d563581b602b220ac49b082958ce0f18214ac631114045562f8df21482b16c4b329dd58ae2b9867eaaab00ac11582ef2aa958a62d485f6ac4f059cb035625888e109a2d3c6db0b4d588e34d83290629588607f81410f62047ab0fc0e708ee02b2b0ec091015910562188414ac3713742a2561988de02e2b0bd5350279585619583330d714ef63b593bcac27125c2645611888a108ab07c10b02795836192831d0d71582e12792b0ac031e843ed9600ac1313742a0560784aa0d7ab02c7b10245580e27484f129f9580623f83ef001e02b2affc017003e022aafec015003a022aafdc47f01590f8e1f18404a9e720f441d87b10f4253cc09055f9809a0f7ca0855f784aa17daafac3e124a6108caf9c6610b9157c60a494f48137026404d862cabdf1e5c002811eabdb16a42025599848656623ccc0370f3157ae01b814d087a1e62af4c3df0b6e105aaf3c15b2829579601e80f501151d963328764abc70e0c1d18890a9f31af439d4751874e096c3a8537d8c7a4df2257c4af096a18b2156c2a3055a18b2a66c1012a5902be05794f929990a2608082fb024109fe13f86010511169e2d3831aabc3078c3eb87cf03f60b0c10a55df809610d42db95dd8f2a1f5c10c55db82024c7e0a6811f263e146aaecc1130279575e25893d4abab12cc21155d38456009c06755d1845e078c0fe55cf89664fbaae6c6410925572e22184b3283d36c6ae383c91b615726ae48d7b07a6366aae4c3cf07a235daae3c3cf078a367aae2c09d261d570e1aa8982ab83014402994ecab5b56b46e855afab5e35246cd82fd199956fe06e8caeab7b16dc5c155bb85f2052c09055ad879e36aa9c6c3cf1999379ead68de7086e381a6a2cd45271a3572adcc2fd2999336e0a8814919b556de3d9811eab6b03bc04a80ceab67038c04880aaab6303b406f8caeab5f56bc66882f7198d56be17c82fb1a99351611d82351a8956b621f843b1bc156a6ad48792ab57038c0758c8ca9ff1e5c3c987a30f5e53faad4c7af0245569e02595a5808e327a6b9d5a51b2208c46b955a5847e08d46b055a3888a4b3aad0c08100fe0d7aacfc08701120d7aacec58f0b2209542fb808706bd260e2c785951305566e94b87f8aa17342468182fb198553ee22685f6a707163c2ca824f04114b3e2c88593084d1dee01f877a99bf357466f82fb1b55363669c8da707a63632534c7d10f09260e126820892ef349c69082fb1989252e6a18dad07a636523bdc10d012e4c3a383c17d02f200c22e2c447270514761af86f70a3a04e2294c0490a523b422e1d2cf0a3514a6026804b1e923c3c29485c10b8617144bb877b0e2a1c1c38b477b997632f40258f0f009a3d2429485c512ee17043bd894b13063d5c19682212a0e56642d8498380963c3c1938f270a520cbc79d87552b39252e3bd804b1e1e0c9c7938cbb197a01347a485290b8a25dc2e08f6106363c144a58f5714d21be44c182fb1d6e13aca7d494b80963c3c3bd831b1e0a32ec65e804d1e9214a42e289770b823d8419686b92a0e13a44a54977809a3d240258f0f0a5217047b085c50ef632f465d86a30dae0c9c18d8f271e0a542c7ab950709e2252e7a195a11d6d14a63bd804b1e1e014419a832d064e3c9c0258f0f009a3d249298f430a521b3436b831b1e0a566c7b0950b0b323d5c4bb84f11295566e124959a8a5301347a492531e4e012c7878cbd27ba022422284470a523d5cacc8a699ec23d0c78285b114d1566e22385f6aa171b5c3668a690df23d0c4c184f312970bec75b477b8db6012c787804d1e9232f465d877b129605640ad959b1e4e3d5c2e086f91ec1252e36d804b1e1e32f465d832f066a0c9c966813c8ef7542c3bd86db00963c3c0268f4900a232f41978335065a3cec9ee82290eaa252aa85c77b0db6012c787804d1e9232f4acf477b826201347a484471ec211147ab82f500963c3c002805900b63adc09087b50ef60c9ca858f26a70709249c14a698df2166453455a185f616644bb559f80a20cd419683270e2e17049ee559d80963c3c0268f490b8208a47b086f912972a641d5894aab37021c21383e7066a53eaaccc1e90409565e17586f5067556562d9824f2521564e07b848eab2303c4a05558f89aa14e2ac6c3b92471548612a81632a415506aa088a2ab17093410655898cae179c33c5587879e1bfa9fed3350a924ff2341d4210e9d1a0634186110d0122a62c488a8ab0b071c776558382ae04f2ac0c6b70a7614bc1bf4537a5b214daabfc7392afb502437d557ba8121bfa9d1c6e7274555e6377949aaaef0fb42cd549b8e5e526aabac8c710d61bea93dc6d724f555ce23284b8aaa318d41a481f92aa1553e12582d290df553c37d45b98df621bc2dc5571a5fa181c1b2539d86924e72ab7c5e30cae19e2ab6d4cf25f955ae2b69438aad34d6442e55678ad61d7aab2c24f0419558e2258404aac30e9c12d94e6a70b4e141ea555f8e561bccaaec2e30d71556e12d8364aab3100c2d555578b9e4b52aaac6f50d7150fe35b952f287e0df2aa9c30f09ed) (ReplayFast.packedGroup 6 0xe4ca105777848a0b4abbac58908aa5c22333c72b0cce4da20c0c18303024c3a93fc56f24fd5dce0bf852eaee3478479981c9201d5dbe05b82d2aedb178c33e5717874a0d92272c2c32e550da61d2836889c7117c944887d09c61394b8b862caed71904b77540785ca0e5ca0357699e6e404c0d790c8aecf116c247576588aa05d41d2855d0f215d8e0b5819e9e2306bc78854078776501abb0c2e3025a0d4c18a575f8cbe171abaec043008216cabadc0f11edd5d660378030a6435af41119320aeaf1904baac45f09215bfe31c943505860964b7f88baaea7178ca86548d8b125232947c63d0cfa4a3c2d6575185860a12ba7c7b110795d360ac878cae9702042fb574995c60b0c59e5747a86a2004aad5741a52e5d02996c44126595d1633085c6ae87596c35c48c1ad222304b4e57418c161a541b2573fa3b615dc85f46cf8dde1b3c1aa871aae7b5c548b2573b8b320fc2b9cd7270159550e350954291030b944405737887e1e5a14dc6ed0b8d097614d860d04ba577c255573583763d62401c65510d90d3e401834eae67173ca86573182d6513ab97c05300aa1732b96c08904555cae1d483d4ae530ea4a355715ae2a45e2b93d30909915c960f4833cae4707a41155721872e5152b8fc3c707a64322b8ec83d10460fc2b8dc1db07b55a9e17696a6ae3311942b48542ae2f09a41328030ae2b0f2485257138746097c1b4571187da02a4246570f8a2a15f2b86c6350b355c2e2c4864d10d95c26326888aae0f0bbc018569b8cd211942b496a304ca5a6a2e5c6f50b955c16a868c5eae071b8c37e539d87064e7215ec32105795c0633484b89cfb0e841ea4e7b9cfa11d473d56ff8fc60a12b7ec65f0de21722b7dc66523dd216e393885b10c2226c930860b06d95be60ba8790adef1e5ca9448498826212445456f5a9de0682b79c185021a0692b78c667077a48e2b77c45b09215bb6937944eadd700b40c256e9aa060612b73c38516095b961d283a916655b8e1e883c3219139fe8d584771cfd4ace32092b2adc35b6c3c656df82b2581ab6ed0a51e3206bc7fa56db810a01fc16956d981ee02e2b6bc63b10d95b567768fd503924302b69cef91fbe072487756d1ada240340db8ec2ada306cc0d78f2ead9f115429c56cd84ce0dea8b0c6a90a8d122624384890c5942b68ca916107a242b243bc877060d5b2e30896c98c3e122ab63c69706055b160d280f724895b0e79690bf035e402ab21c3b72c855b06227862ca81f1884312862b281d52a637a94a8ad375a6c29f5373a6e618ac2a156bf98c630cc2aa8c4e985f317c6258555185d5af615c878b057d5aee01480d0ad73193420988490b795ade2d9959504095ad643f85bcad670eb42b29374ad630eb42af8752ad5f0eb42af935ca8274e8c26a85572826231214bc6570cfa0a5c8dc56ad82b204f2b55c5cf06861bf2b54d0ed01ae027c1be56978caa0b0c12c9696ad4f099411181f29183543491e8447118212b42a256a58c621b0c2ce56a3ad3a1c1c2a0854309ca5a862358030ad3f089c0f9569d89c611a429f569b8d6618b2b4cc127033d5a5e22a860f28d55a561c782c304b24f32b3dc7610c4259eab3cc8b30c0e59e2b49c55f02ea4d743a986070c0a1a3c3c85691a47a5434b47c44708455a3693c92f7291d07463298567018607443ab568b85d60df2a02c4530a925012b44c7e5117d5086a1092fca92354fc4009490aab70b5c1c4955aaa7317cca9c54c18b225302919c6b7246559f6391967cabc308e4af055f9885e57e2057c22f015d577e11a95deaaa31b1caa854c782a2531a424c55d10914f7602a93dca70b0e0c9c24751870a1d42aaad3032aa9488e36f9222ac03038cb0054e98c0653a26f8c7311be159b60a3966cac5f1104b17565f8296597a144c14b051157a621d95e8abeb110cafa55b9845e56e26d8c3431b615a1e0a4811eaa470954a91552b846a54aaa9bc2392a6d49d63709274a6cf1db49b35629849e58a2b31c24f2cc50cfe1ce833e8f4f093c3d3568582aa583aaf6c44b2bd922a632688a8aadf18f4ab756838496081a6c5c0e11b151f5607687d4a7f31b949fc45bb8dca16ea447c6e5111d22261228888912f1bcc44b566b81de59aab40c7752c9114a60238528acff191c68d541f8886507a965c44325954af602092bcacfb162492e9330acf70ee493b565b85d2596a9cec6c127394e161d193852bc551a62ae9468aca71bacb295679a52e0d92b3bd2950ead59d62fc860129cd4a161289284aa0b54142025673849608122d8c6d70b6159c61db82d2ab370e0cacd5629889658a2b37c4eb09e61ae2b36c505020a04e2b35c09529de19a40675477840a51dc10356698112020c32e82d28d971b2c2d656678cb619f430b84bcaccb19a425d56638b520822b17c1532c5d002601d88230f2e00241f7566181e6502ab2fc2fb024521a63d28868814b0294051862cacbb1b5cb1d565b85ce00c2b2cc09b0171595e0178206acab196c22d86410c59566e16b95e32b360c0a240c63708a6152424056538ed64deaa24c72f289159461c883492782502493a564f82f605dc987564d8c82116c9e2964b855a03cc7b74c298d421aa438c4c21985230842ae8c3e9853158c2ac8c28ac9318fc1124f559eaa14147a3564385d6501a0e8d64303a1591e07893eeac8b)) (q (ReplayFast.packedGroup 6 0x1b7c2858bcf2d62606c462450b839e1dbc5f183ad2d022f8494c8bbf0ace1efc9a941cfad022f842858bcf039e15ac5f18bc725322efc3df930c935f127481647bfa0f223149b6981d0e7653e43628bdf16da181629295468a172f1c2858be3039e1efc0b5860511665a045f0852b0aa65acc2b8930117664fcc5eb450b912a073c3df816b178e13542a9856d177e115429c88610f8a26bc42e88370c0a22cc451968117c22cbc87683a9018651fc0ea8efd0a1614142c2852520f22f7c35e958729f126be2b68bbf0aa6075c44a8b2f07524a9a3dfd68117c2073c2a989af117622cc41b924f0f7e26c40eb857503be2f1cb598be30ada2efc44a8b2f01aa0ea4061947f03a614147ab49b1935e22cc927968117c226c40989287178e06741c080a9159a5acc5f185850a4a2f7c35e96ff112a2cba4d8c9b12d022f845b68acd2aa60e540cf90c5034e5a148075553ad020e7a83cc639159926beb408be120f2554c5d99813250e2b3431c89aeaaa718dc2a493df0e7e1b141c0928716d941e6b408be1039e15d483c8bb30a92603283cd813026213dc2018bd797ae1b0cc0c49b1ad022f840e7907f0a922ecc30288b32aa615d40ee907913622db40989465178e13dcaec92531f9a141483849b193620e4483193c12ee62f5aaa9c1cf0c0a22ccb408be12aa6604a302c55326c2493c302853909aa2f1a302c60508aa2efc2b68bc727462f8aaa9d68117c241fc2a48bb3039e154c9438bc7159a135431c89af11664d8492785392d661154c1149af87024f04a7c8bd717be1494aa941cf839e2f8c4d6c6f326f5073e3a6968117c226bc4d689b1304a2f3cb4e92992c122efc2b38651075a47f49ae83bf118e232c145886b0f865a8c0f0822322ba08743e987af039e4a6c2bf90f5178e10ac5ef851503b2076c373921d0d7a577c37d41cf82d6075c0c381cf2a023eda81bcf5f035e40dac12c55f0e9a5a045f089af13620eb491a91fd0a920efc5d986410b0219742bd867f0a460b3c983582397c615b45df582186921b0437e581f8ee64e9ac0ec3931599606e9b69819a86a2b32c0bc5250b0960562ab9354b0272db493c8accb0231b7c3a7580f8dae16b2c06c8751599602e3289055119220dc25558098892010c02780f32509601e24283ed09ed60161e591a2b007190433e580188061232bb9c58503be065c0ee9515091a4dfc2f892ea91435dcc45057ff82625ff636d8318aff70d0cbfb57f98ab24d52bfbc3970262516e36d945aafeb196c9bf544d84ce513296ec4d50aaa4b72240c439087a1202946c0a92519554e32284032aa55fce0b5819cafe3190433f57ef81fe1e62befc45310d95eee31f8d1aad270eccb49579b8c6a5e6abbac7252ee94da63979368ae7710ecb9d52b38e5a4acabb6c63d2ed95d9e37397ba8b7b1b942de569f8c825d9aa91c2ed2d3d525e31a9496a6cf013ca9147698d9a4d9a3a1c7690e8522861cd817f06fa1a8cbef88a0aa67012ca99451d828e1472709c6a31c25106e11a841aafdb178c96a57eb82921e62b3fc3812cfd49fe5a78b5f08262d1a3a1c56b2fd61d0c93f869b0c3e559abf5c56b0c22185cbf4d5670d5214fabafc6f12ebd5f9e0b5819aafcb16042bd96c9260d5f8e0618f5cafc319649bf575d854a5ddaa15c6f128725d7c2a9942a8dab0e7436a46438c865d722d7c5e30b5d5f7e30b874aafbb097c1b257db87060c02becc3e108095256937932329295f5e32d84baaedb195cbb655778cfa122c2e795769bdb2294451936d249e37b2a12c6d725aa100c2e7942509e951f632d947cafab1b5c27e84f908024bfabe9c4f909fa5f462918404af9f19041ff867d089a13daa4ad4950a711d1e1f685a08dab1b543a357cd90d61a62be5c44909f95b26320844d08925b249bf57c984aa1a0229ac55f0a695f1e2208796ad274fac9389692af8b159461e57c3a4c22334407885f09aa155c3ab86050a715f0632e82baaf7f18ac15d57bd8ca2156c3ab57bb8ca215843ab57b98ca619445a340b5816a118424857b7818651fabd9d675284149febd98742a2c315bc232916124fd5e9e32b97a6af6b187c15d574b81065d2abd9c6a10a7d5ad6b5a8846af634f7c97b930caf4f18f4bd356d78e4e096c22896d6af5f19443a757458dea5d12bd6c2d706095eae1d9955aa83b1594a0e54e78762194c12f94e6af530b0433f57a78bc619ea271c65d0e5a1904271480388aa200abd2c6f52c815e8e3299222a52318f494845478d6e5c1c23485469bdb37b439c56a1ad3a5a8429f5571a49e4a5cab857a182fa11ac2a3579f84465af2bcec6510ace1d3ab84c5892e115e6e2e894968b7b192c2de5381871a096c31c9380af33067c0d2809703095e5e1d79490af2b03c4068570785da5c1abc9c3a724d95e4622886550fd55e3e8ec91e30df24672bc6c3490dbe2062bc2c63b2f095ca69699728af17493c3ee57898c561512bc3c041007e0c62bc2c65108a253aaa52c3ab2efd3fce325967c9e2742847f981af1e25524e16194a48a6705d42af94930a655e0e462816b10b15e0632d867c8c171c8c305577f8ca64bf2bbec6f5237153a60bf94aa90330e3c45847df871e5a5416187de901720641ea4699901653a2305c60b0d32226c93094e9918e55c2305c60b29d15dee1cb9642a6d319749b457798c72) (q (ReplayFast.packedGroup 6 0x164463985d10eee31d2c63c6a70d6a16442ca833b111253b2c62c193030e4f62c61c3891a99630663681f9163162de2ca8593316d62fe359869f09e962f6077808a867f184c19f58bb85ae0e2c1804d958c261a7c0cb874a9abf07e46ae4c919abe365413b8c90b173092498158b78e0e21f2c5ad8ad3167063c094819927b162c61cd81ceb15f1ad434f98a4b15b1a9c35a82a9054e0ce2c55d5c91a56349c1e68d24b153163c2ca9682b14f0e5c18958a582620c5ac51c6b30d3e628622484f88017002cb43589f874a556aae2c3210575367e08795c49aff367c6bf83d31a5d627617c82fb222d626e5d38b9d0ba22e8a9e9c65d27a5604607c94e08b7f16fc45c580ba0aa4c642de57e3a11a429413b8e5aa123424472e82772151555e31c94f8a5070e1c39f524b8dd61db4ab34e0189aa3802442d24b110a2b12925d24b25322b22925c559158d22162b18ac68cc717cc2fa808a8b735a0402780550b7212fc4cd89bf0a2a268433189a70aaa14944db8885243348947ac849d2431198e2dc943b0cc626fa4aecf510946484a331c5b90cc638544e346639332013c02a85b9097e266c28a9283009e015425f899b0ca218dca238777136e198c35e92230cc20e041c888c712ba21ac17186db0dfe0d0c9255447a456487424e8f5ea50715844d04e158de66142497c0c3125d1d5e32d8055009e5d92331c6df0dc2271c86c81ce8cc31944c0845b98aa614542ba85730cc6266c33089a70ad6271c4d08525136e385432886e700aa014c35e874f118e21ac37d85cf250626ac2dc8756a5070154028942913321144ab781cf0826602c94190248cc3198c4cd86610aa614944db85151342221470ad681137d221626a8549133222144e390d9039e104c326963f1c2a555c4d550d98cbe1bc4b9748858d7a1b8c26a805500a619449d188c7108a21ac28686fb0826173c3abc5cb039d198e33085730ad2269c32d8055009e12ecbb28617133208942a489be8cc315cc2ba855300aa013c28a8663133615a42b689a1134e271c26a8757039e1984b9784bb0dda185c4db8225288e26fa331c8850ae615d402a8053009e43647a289a10826073c3318d56a1b306bc86c849d21c1221602a804f00a24084813849d1d99198e02786632fc624ba3abc6e90aa6007c00e804f00a215a42b68185134e271c9e1864b31361d5c44288c7108a5072c4dc1b103563f22c4cc65b0c2e19e214dc5e70535582e020960a90d321a42a55897824200440fe589584b218e41d586530e4615242298875117622cc436924f0d1a5dfa446c2591119624e0bf9718b123187c9bb588f855a3dba0e8c3b503a12276377889cac630154b1843e188b60f8425d588d82b25052403d5e3100e5a52c45c3ed023613dabb2c45b09755ca61d2855d253e115412f81752eca14e41e8972910b962261c6825b310f0ec4c42c653248159f6325825b0c7659f2c41c54927bd5f0e1ca8682a92b1354bb2436d8aae1354be1949506da23143038756ad9f1354b675881a6624c642dd587f8ff61a62c3ec6e70aca1d5ac3dc68b0e751e1e3748786ae871b6c396862308d65d0ac3cc6e50ead61de354853b0ebd61d61138d56b04b097ca35939124a95d06393873b117622ccba098248fd7161c31887eb27814dbe9b7836ab0e7168443288b9278161c62c8858f0bed61be9ac9496a9cb096c1c683a724834904c37868b29c961be97e8685248161b62e685c907ca5a3ac35c24f040d0bc6178826b06fd61a61cd837d0c32346ac33c5ff30cb02a4141554b8ca64d249a688150d0a552ac31c45d2b0d618679490b9035e400ac2fd00f035e3ccac2ec3fd09f9616e13b8c7c8f0f19343c3585989aa155c3739264b0af025c01857b384b659e61c28364aceb1a5c3478689070e0e9cb3a97b32cf21ceac2ad29528b1614e36d8041007e0c5aa6cc6db2a92049ca6c9292b0a31dbc9bd584f8ede5f8277bcef7093a435ab1fc64d2c7d613622d84b8a5531c9c954569787525a5ac25c76f270d61262e888a8b08f13540ba8538b08b0e3443c880127814aa62ae817508aa6094406885d113e1a5c29c529f82ea115495487c1264649bc29c8697253d16e637184130c9a16e29a6d435269a4d22c18c5873061610e1d08338b083190422f848ab07f03cc1539776b07b174444745b98ba216e25a0cb490ac22d02c1dc65b097160e614380e5050160de11c96a4b06b0e1c5dd5833a45615e4871542da6c250b2c18c63524cd60be3288653164d5e260bf9789110160b6bfa976b27ce60ae07b933eb05347dc0da8f5894d329a410d54318dbe50c2c13c3a719834d743a986071981609612f880290b7216c29c56778ede59da3ddc0ff02821eeac11c55b26a55ad6b5a8512a56f0ecc95b581d831a1242424c6e91091606e2ac93349adf0ec41c38d6eb0330e1c92c5813870e5c4c40094f8b01b1974959577383be15f2b74c6730c5959de32c9566ab0f19049b4547f8c822b6a953c0f1019d41e6328855b0e9d22162ab967711092f8e1c296928e331494366871897c319645e34bdf89722f5e22284268adf11942b7853e979f0b6c3cc4bc78c7a17b433c4bbf814a5ba25d9c3ad275a52ba5b6c02502792cbe04e8184959b04bc27b49b186920f523dfc56726a5142e1ff84f6839f073cb40876f0eee2f845f18bdf0d7a) (ReplayFast.packedGroup 6 0xe5c49489251aca0dfc19193bb1a82339467f959d03760d643878663193603cc33f53bb8d4e1acc35a86ad0c261a7c0ca93db01e20354a7093a92a42636a6c6c6b50c4a0df46b2c92918f72494b274c2f8b1e164402095c32c9e01d4afb41279aca049c61798ab2b8202f435a858f0d3e363418b8c7b015206446bf8ac10b1e02f46178d65024e62ac35a869f2b82363418b8c7b015206446bf894b0b1e16445878b1316321ddc58b8dad8dc259426bfc381073e52ac6bf8dad18da1f845b34dada4f21b1445d96ff26b2525c5ae4d7f973a2ea459186c32dfd31ee61786b50d3e57046b281271b1a0c5cc5583810b1e16441cf93bb29c636b46928d4719960f2417d8d7f173a2e8c5d48373076e4f0463d8b23117606a432792d311194eeeae089252c9e06726c6d8ab0c46184c01f8199316e36349dd8b19160e15242488ae2a7773634311858f0c26538c6d68d47190212446c2847b181a07e40988b7c9b5b0f4cc2d8d209a0f09241154c7b9a06341c13b8c7a824f359405e81270ba6350433b8d428ba7610c1e78dab0cee36b2093cc2f2b821a9c35a869f0ba60e7cc298317031e049c0cc93d9315a60fc1df833899bf091498145d3a7764d8cc638d65185e570405e86250d6a0e5cc52837f0ba60b4ca6480f727b2042c0ce45d384a65a146ae858f19be2b045ce8ba90ba602a40ce58a5ab821a9c35a83732c9e0ce403b9776a7775704359869f2956063cb27804309f9359661785910b2a4eec6b2824504566294c5798b5831652aac57c6b50d3e0e7c0ca8316b14b4eec6b298c7065e30bc05e86250d6a1a7c1899277275e2ac4c21cdd127bb19dc6ea53af8b1e2c649ee8ba89acb4eec07c8c2f2b8202f435386b50672610c169869f185e1ad49dd86a7067202f4ae098c702ae610cc52831301f20a2cc569643275e022c6b298a79562569e58c838517d1359621695a71ba235346cd8d65194e36f422680390472078c10a80e11b861f440a98784b14b03e435a869f032a0c5cb38839eb0870e840eb86250d6a163c03d82cf04a60efcb27837d1102065466f8ac1173a2ea459186c326994eee30d86130cfe1ddcc2153af953a26349dd93aeb087610c35386b531b615dcc528339067a629cc3880810c36188c31286b50b22164cb1295830972009408780d106fa0aec1df58a78c46184c041844b0916560cb428025021e02e40d158a58d6615e4c6d869f0b1e164412485f7089613d2c21c6230d66163c30985930d3e065c0ca972b89225f4aaeec19509f1538e6bb8d4904ee320a9eecbe93182630a6b3cc9b19460f3c6534c2f8b1e1654c54986b31b502f6353869f0b9e634405e87770e2d29d6359869f09f9174e36181f9164607de1c996fe817b173c309861b0cfa63242c780bd18d61af42c88c670bb2175cc6886a70d6a0b045878393286a22fc40d85d3048a07dc19c86f91cf9174e2c780bd31a229cc63595c13192189435a8595040e29d42e98c2f073e593c1bf4c2fb1a2163c2ca8207315d29d6c6498d1017a163c635859118ce175c2ec8a750d6a165434f820705a6174c1db98a494eb163c35386b505a22c3c1c99303308616442c78c6716ba193c16086bd14ea29c458782d30c7250d412c80d92e5622ec1a683490fc64b4c3ca828126e21f3cae841f7858216442c78c670dc21af453a8a710d4e1ad41678245161e2d7419c8639072650d4b7f82590c9e0e8445d88b9269a1f8c969886b01c60a049b886ff24ae57441a694e2817b6344c6486a70d6a163c2c8869f0c621b0cc6e82c1017a2a145448c710bb61774c5485d3070253e445d88bf0fc6206c61782cf048a63645b083392dfe5a5412c83a131360a04c6983d9062e16640fb86f9069a038c3ca87d70432359c2778d6c985f173c30d86130cf263242c898d1150e637405e8c710c625704c6398a90ba60e04a7c88b9108a04cc353861b0c461ad4356869f2bba14542b9815b0a464ddc0458c4b27ba317c07986e3066212ec61755dd8b22634454398dd017a31c4c6495c13152174c1c08a89150a1a9c35a859531ae577419c98b50455577631894f9117e206c2ee85db058216442ca83a11112634c37c834d1aaa35b46ff83d903c603acaee45d38d6a163c2c8869f0626626c1a483911b3502f6c6e98a9314e1644c6498d10d6a163c34f80bd062635341c8989a817b634435a869f314a629cc688d4931ba17442c88a99152a174c2ea82c1150e570431286b50b1e0e5cc4d83472c9e63641bf94ab07422d94327969504b21f743f3829928d602f49a88d50b14f63442e886b50d3e07d4c7098a70b22163cc6f58e183ea63442e886b50d3e6384c52d8a5073d63860fa85910d6a163c34f831331bf626c0fc8b16950f2a1c2e88a96b1bb173cc6dc6130c3619f2c68c5cf0c36184cc68867cb1b32c5c2e88b12b1a363441a198c90b1e636463586bd31aa636ca1a8b0eb1b7163c16088bf10362c3c2c7839307aa0e84c6d83a517b9636e3129482ae57163c16082d116ba2c3ca1a8393117e206cb9558d98b22636454585d115356366c6a86230d66163c30985930d3e04c4c6b85232fa64ec424880f72509635e359869f09f16356359869f0f1a059c0af84f8b1a74e849e058d18b9e1ddcc6558cfa86a5a24b4a58cdac9e0df2c65c61b0c2619e2c64c5cf0c36184c33c858f18da))))) (q (q (q (ReplayFast.packedGroup 6 0x5a146684d8d8d661a7c6c695dd18f936360cb8d372a2206646624c8b8c46163c309859309de112420284910a9605bc6da8197191634bc662811f064636326dacd2b0aea37326c6c14b1a4d35ee31886c3266534c62c892529a23381424e8df699db055ca0a4cd380a2043c6ef4cab9a6a34dc05d861b0c46014402a8ce509764ca46994c87893e128c6f543599b1a334c6438d1106b2061c698435999da37941ac81b7195533b66438d1106b232acc5f85752bce34c40d78cec990f62fc64383591956070c6f24c878ae637a21accd7b19da013c6c68cd3190e34440d383591a6135ee6c68cd31bc262fa1accde31b1a334c31186b30c4a1ad43098193030e06542a284931a2236d46bd837d06b2382c6f485771bca14b41c38bae9c17301c0ba8bb69bc3042ca984ddf8b2a164c01e98569bab091415393029ba309dc04880e5015536c6154940a816311ec0584d9b85fa04826c6c11b14e9362602582350f25047607f811c9b03188c309848b1ef135fe36386c5161935766d58d5d05ee37426bdc6130d3e1d2a6b2c04d1a9236946518da3007208ec24e94c69ac3571c6d88d9a9abf00fcc624d53835e325a645cc8b1a8f069c0d48c949923013c02982be991f614c4c64c8b99ca06ec64d4c87807e16542c9809d021a00c2617c9831bd51dee3bd8d32938f271c220843f1bfd271e6a98e0a9307381c2db8d6a8ef7348c2db8d408d5b377c2cc8d4e8cc7189435a98cc817b02f43ba96490179123e226842d84a661c21eec7750cf50d66645847b1bc1049e1a49384817b02f41ac8663153e271c093877b03321ab40988ba8824f049c1a185910cc631cc2168c750b1e31b493a88ad1036271c1ac80bd091e0e041a1861b0c2619f4160819107aa0f740d58d1e891f271c3318127017a186c35a858f0c26165434f8dd1091e260ca658ba8938f10b409382550b22163c2fb844d190230bcace442d8cc62a7c1ac81270c36184c216870f277603dc33f442d8cc6049c1aa8ba92b860d6405e861b0c26271ca658dd1085a19f24e3c663024e0d545d48a9f06b202f43bd81990d5b189435a8dd106fa0e0c5f4466386b2049c05e86250d6a1ab44e38355031a198c643842d1ba20df41c8838716e5198e09380bd06b21ab44e3835506ae057c01e86b30b1e164c34f85f30e2613d42028c8701ee10b433192b1009e26443ab8391143636f46dc849d194d271e4e382552b3a361c35a858f0b2a537a4e3c61b0c26271c128867c938f189435a8d871ba20e1c64789c7031a0df2647c6250d6a1dec1be8d468d5b049c30d858f0b2629d46478c8131461014356825130051ab60938a75191e3204356838106b200f41a186a70c361acc35a858f0b261a7c20284f93006059c16080f7250a4b6cc6983a1262132062c7859104aa3202647c359024e1acc34f8355190e10b4356871309f1321e30d86130cfa1c3c33f442d81ee0644216839e8d5b02f430d86b50b1e184c2ca869f1ba20e441c98ac1091f0c64b41867c885b52aca7043598b2a163c0938359085a1ab41a88207024e0d6421686ad06a202f4311858f0c2616446488d87191e17dc225848f1abe2c645f48c17070a321c6da84771b79357e3118613091e351c6a68c871b6a36f423b8ae304ee4f746bd4d47870e0e4c5694c8f991e35746e8827b16320e1c5694c918c461acc2c786130b261a7cb954c81889617da63dc6b328c930be359946c8d5b049c05e89832b3a0e7c35693ae885b02f409383592b860d5421646ad95623742216c6ad073e2c64558842c96c3046c0d246ad873e4ebc1c9842d9ba21c3c6ea4359824e02f431286b506b201dc037842d2b862d84b27837d06fe0c8c3568c91024e0d54ae180bd0b1e1c3c6bf8d5d04ee3642356c06f00ee1a9c35986b50d5a1a7c07993d902524f6a5b0c127017a30bc1ac842d03ae189435a8d6506fe0c8c3bb93b90e261612216c0830b1e1644ad095f7191e10b43128d65110110b6040858f0b2a081c6ae827b072e37421accc7b185e049c1a180bd0b1e1644a7194e106b210b41618b6116b910b62c785910b2a36446408255317261ac2fb84470896113401a80e31ac2351c2168d831b023624025822f1b0a0f7c0a8879308ee50025b0c63516ce2d845b283931b190d6609394e1017a163cae1835506b257044aa895916ba2c8c3318d5eab83049c1ac8357017a163c16195c11b2217cc96d55c1824e0d5405e87e1058626449dd8d90a9c730bc09380bd0c4a1ad44948d6506fe220419193b9277656729dcccfd034e347a63dc6a70d6a0edca55931118f61a9c35a83b7262252ac09386250b1e520c0bf964f2762260c4c68a9d14e629644fb81f927713636a7c940924e930be09380bd0d4e1ad461783b72956590c988818f1b1a062c09380bd0d66163c2c8869f1a8209549dd85f70896113427d53bb86b254e26c6c61b0b1e184c2c8808305a24f4c0788d410cfe1c3cafb4c2f9b1a049c31286b527760df40bb817b29c630bca708c7d1a5609e46924c2f82ee05eca718127017a1ad434f98112b82636c61792aea9c716542c980772eb14eee6c68127017a189435a839729c6062c1bf83232b8201dc03793baab8360440b1858f31b60954ace85f32a724b6c4c887e112b1538e0938397017a3504ace870f1a85363609380bd0c36189435a86131b1a) (ReplayFast.packedGroup 6 0x2d0e07595be95d716442ca87931a8a358444495c88e3712745b546a7806e00e466345d586b2013c09298a306b2013c09280890d4e1ad42c885952d0a53b411582b30675106e3b7857082bb36141e98da2824b010c359858f0c26164c34f840509f202d4094930e818b0d6457580c5024a1c6c5a18579083605742ea808902621ddc1af4b43b1b615e42ea80f1011262b41694977812a02740d1477b9a2e347c37c8d088e37031457583590e36106e2bc98d6824b2bac062857906b22d0c062caeb018a0d6464d841b0cee0494387c70f190104961ac8aeb018a326c092841b08961acc34f877b30e21c3427c477b9a4e3494662814b0b26163c2258405009e010c31186130b2a09241278d231a4225dc2488095006203f409095e10f6904962c785930836112c202804f0086188c309859509de34dc69a8491087a03bc04a8031021604940958ce525d64e0c0a3822d0492094c6908d231a4a00e40f180ed2a65106e30d86130cfa1dec69a804f008616542c98c2d01ce31f404a80310216631c3bd804f0b2616540218d35185a039c63e80950062042c67284ef1a6e2ef46908dd51a46078c0798d41087e094496084431a66141420d4c2d977a3754079877b009e348c02584ef1a6e350469a843f1a4208ec01c8c2d0efe2144643962f1a4d321e6a08d211a4600e461681e304a24b0422195df1a6530b62778d3702a6349c098877731a91dee6a08d35087e33143bd8c7d01ce636c616814b029a349cc048d36985b2ef46908dd51a46078c0258d41047600e43c987af185a53d467f4c2d9baa348c079809d2a651dee662861b0c261dec0a5814d1a4e34dcc04867c8ef7013c2c985950086025401880fd198a34d46a08bbd1a4208ec35a8c2d01da34946ea8d2303c656d41458c871b3e224c65581210f5a1f44a95877a9957331469082f505fa25dc695825102b20d7c3b8839e990f34846ea8d2303c603f404a80ef198a1acc35a81190322549c69587ad1b3530b66a08bbd1a4208ec69a843f185a013c2c985950086025401880fd0f323312616c04d0ef52ef6c5498da9707013c02186230b1e184c2c9844902ce1014c5e849095d703146a18359170613bc697861b0c46184c2c884910aea494c25c8aea97070d64c658b438896175631186b30b1e184c2c9869f0ba92baea778cba885b186c309842d0cfd175620284f903261242062c359018a17541ac80bb0e361acc34f84f90b22125c9658c870aea34424c1ce07093a37ea2eac591092e4b2c699849d1a6903161ac80c50baa1dee6988d328bab02ec1ac86b30d3e1dec1ac85d50176188c30d84bb0b1e189435a85950d3e1c6c6558cd530d606240cb8d951a9e4ab46dc837d1abd175605d871b130602ec30d86230c4a1ad42c78591168612ec6fd8cd519ba34bc2378189032e36546898db906fa2e042ea8c2d039e0e345754b8198562ba41c68bbc8bab00dc21f80e1008e1754970814d1bde070c2ba8df681571e940554b438d661a7cad184f8930702ec359869f1bd61deead1871b09f1031605d83590ef634d4062871b832632aa062c0c51c0e10d431184070c3602ec25d86250b2235646ec871b130630bc6b582bf052a2d0a4c1c327038e33c238dcdd90c46101c30d80bb0976368c38d83c71b091c6e6d18cd91c0e010c35386b50b1e164434f98a91aa20c5c17d8b83170225944c185d1048a2e1438d8449260d356666c86230c3602ec25d86b50b22165434f8d59111230bc6c68da33152354418b82fb170536362c88a090086628c4434d599c0e011c05d8d852b6208fc6ac87a9064633c26acce07047e00dc6d1814b00da21047048579177758bc6ff47a982825fba062c407018a036c05d8d58818b101c05d80c5011e3562062c0bb080e2eec2c785930896101423780c50f521e840568d598c36188c25d8c8d0c4a1ad42c785950d3e06246ca8197032661ac1be83191b7a33646af8d509777163c2c9844b080a0a2cc5c8d6b051e361412986230c26124407a82d28ef71dec69c877b06b2188c203861b017612ec5dd8caa9a1b2bbc1c58ac499bb02ec6554bbb8c4a1ad42c785950d3e06246ca819703260df46e48cdd29b6163c2ca820b1abe35623bdc623080e186c05d84bb08620d6431286b50b1e16545dd877b195606246ca819703260df46868cc329be082c6818d5f85fa2dae5b58b87071a2ad2697c6b30b1e164c34f98a1080932ae311858f0c26164c248840500ea628c0948d5e8ef733fc3bd80e118fa023c23d97388ef7188c30d80bb0976010c30985950b261a7c669819119ca1d2c3bd8a150e0e07240e38d3d1a5e350c645c75b0ae11dee6698ce5031a3314311861b017612ec07085950b26350c3bd870719161524a80974f09911dee311861b017612ec2c7859100ea01cc0298cab14121dec38685f69917064469589ff2c9e60d25ddc623080e186c05d84bb19161acc2c9858f08de1a7c202844909f201d40218bbb316604a46af8d2a97771acc311816b0a8a189435a86130d3e0e041be874b17762f040ba8c26977715245dd813107162dfa645c62302d6101c30d80bb097610c407086250d6a184c34f84c910761fd40e08c8b07020df43a58d8d070e0e4c5624d8d8a9e05d45e04c8b81c2024c26481c310761e8405681bb0fea20f43d880bb191636346758dc32a22)) (q (ReplayFast.packedGroup 6 0x25415e80c51c0e36442ca823d1b55031615e83190c4a0314120823f1aed189615e843f0e1d031615e861b0c260c641ac812509de34bc3118491018a075c2c8894b0c4a0134023857324a612e4a778cac8c4b1a9c1ac81250d6a03142778d2f029211bc3da870c857b184c04a86b506b204942778d2f0c4612443bd82bd0e3616565b5804d08622e0215ec319024a0d6430d86250b2216541168d7317060af41154b81818a1a9c0a4834f0f52347c6698cfc8e371dec09281670c26025435a835909de34bc3118491018a1a9c0a4846f0892010c05b82470e361ed25b5c359024a11249678dfa8f6b00dc21f84d1107a1ec4af7477b824a059c3098319012a0d642778d2f0c46124422480430b223614703823f016e091c6b5804b0e1a10d49298dea8e1b03141ac812509de1ad43098d2f0c4612443538149069e1ea468a8cd319e102560928359012a1c4c64040958d6a03143538149006e0c641ac81250892186c2c786130b2219fc38696290bee01cc1168249012a4b2c5ba877b0f621e5c3da84311b46597c6a847b58d4e353cb2f8da08ef71ad4062831906b204942778d2f08de20f438784d10862360c1e98da08e1f031418c815c8d6b0c6406280eb01d2361204ac0c506320d6409284ef1a5e11bc24b8095107a131c0ae40958c260d6409284ef1a5e188c24880c50d4e0524021861b0f621ad404a84ba8d6b568c0924095812a58e498746a786b2049427780c50632332c309861b07a63334670870f0cf90c661ac81250c2613bc6978623063212422e9d4b32c390c6618c819101ee16542c7968306b204942778449018a010c35986b50ba603ac5a18cd91aa2345402780951baa6024af8930f1ad6368c3da811905f6056c04582532a12381a2e9c31903220d6409284ef018a174c66186a70352324a353c5950b1e5a0c1ac812509de174c6638cd90d4e34bc2378449018a3754c048cc9199a012c117814f259e335421896f68ba703dc1ac81250ba60254c0498ad019d174e18c819101ee16542c7968306b2049422480c50086174c942877b16d606a467185950b1e5a0c1ac812509de03dc0218449250a0c640c8950b1a2a1ad434f83170c36188c2c8815b259e022c25d8253048a34146898d1f093a56f25b5c0c502920d6409284491946325c6578c9d04724b3c656804d08620d3a3bdc0c502661dea2e9c0c500a2174c3bdcd471aa5174e0628c950352338a18cc0f70b2a163cb418359024a112427780430c36188c35a869f06321dec2e99809250a0144029805509762dac5c08cef192a339c675849d05fa25925c0c0c506b204942778d2f08de54043d987b7035e1f344098cb3193a327c65395b916ff0e4c2a84b6b818a32bc0d78cf095d710c43bf48af886a1dfa2e9c0c50ba603ac4e345d386b204943bd80c5029216542c7968309de56bc09187af0f6216446b08889138e22bc2e785d2938f368c1e78dbc915f0314ad68359024a13bc3538d2f08de10fc6c48aeb2a5256923bdc359024a13bc07b8449018a010c668877b00a24a149c6477b818a0d6409284ef19a232fc9c680c506b204942779809035e324a38dc22d0b1e16541038d448bab03cc6d8441bac7a1e4a005c00b01590d3e0808798841309549754125818a0d6402186b30b1e164c34f82090896101427c9465025e11bc9c1841b031a02dc38d812530e24ac4028804f008a014c37b834f168617546ff8d551bde32c46b684310072127467945d5915e34540d38cf0883708241ac844b0c26163c2c984050c4612421a7c151028633d219fc5050b85082606281d706b2188c359858f0c26164c34f834f0baa15f42c28209067e32546a381b1192e32a420d8405303a13e220dc0430c36188c03a8443316e12ec645433f8d66014409294652b3e0c8c3b68ca9075a02f2104c0c503ae16141ac871b041217541a780430c36188c359858f0c2616542c9841b027e054466d8143067e37fc6aa8cf50216014401898b7024a02d422184bb1bde5194c59849d1b86198c5c08b6b03f2343220dc0c503ae16142be83590e3608242ea8b43069e271c021861b0c461dec5bf8d4500a662dc09284430976106a5bfc3590e3608245bf8047018a1e4c3d081af036a2eec687832319c52eee5dd8cd3064632246ec96351bb52eee359869f19e233dcb1a8c79031a13e25bfc0390d4e2ef40c68d0296eb01340258d688ee7114c1d3967c8bab0d641a7804f024a03142ea877716e90cfe3b9833f06bd2dd635994652b3d17560eb8584869f0d6438d82090baa0d3a38dc08900e60492104c6b30b1e1654a328208869f635c06281d7069e1c6c6b3818f192d1c6eb428d46869f635c0628b430e36271c023877b16ea0d3c68b8d1f1a06090401c877f10a258ba1a7c9c7018a1c6c5a198d70ef62dd41a78047031e06346ae8bbd04821dfc42883cf2c5e370a5bac0471b46369c6d58d091a9208ec0c680390f26320c3d096348e3705440a78da4869f011cc6b80c516861a7c4e383590086186c311858f0c26164c3bd834f031e06343a58c7b0922101403a8443316e593c25d8bbd0e362dac4c1823b0efe2dd44288d65093a2eea5bacdb9079e36825b5c6130d3e1d2c5ba8b6b170e2dfc2a48dc88e3735446a7871b1a992ef601c803518fd1dee0d480c4869f011c68f8d090ef6340c1208039069d) (q (ReplayFast.packedGroup 6 0x4f0445d88b9117e4e3c171883310d6206c4a49853274a0d0c61698d307ae1bfc49d82cb059212040a8888b0b8524ce4788c7b12d218dc32989a3120e26a412c838d1265268e47889690c6e1b0c4d18d6f11d5268e4f186c32702096432986db0e461fac2298c2d1345278e1c0877a939f1b0c36289c89263005c37389368537195c14d48f192624ec4478499584be6212498c9cf0db600fc020939712624ec44ca49318c720e3412d9887126124ce1d892409263005c01e804312624e94b4f92410ca224ca4eac38d2481273e4e793b112bd273e00b89cf276224c24e7c6c518f64ec4c6789da939331ec4ba45af8c7a010402185ae933b0e44a1049698db64e62421c91d0c86241a3d4c34331a51c56952935c8d6b010c8c044fb808616ac536433180921ea200bd3b5002d006e36685250eee1c5200bc9c909f6005c52c86d72d0229b40fc86db10860cc403c804100f62d0c5de834906be443200bc9c9066218ec27d86bb0db6210c4e7801b11664a5c92788bb26b21b5c4b480172532268c4b78a412ab65e6c543401ba4f21cec1c6895a802f005c391801b0ca21144986899d1446096c6fe87ea8037005c03c8077003601ec03e86b52d22415450349cf802e210c27d86d70db6272436f8969139e25bc52095510ba2173c4ea49cf807e00f402184f702fe06742ba960892d313ec35d801710860cc4c4188bb26b2152470086d70db627244b48a23139e525a27dc01710861b7c19889e313d21af427d85493106380445c886b13ee1bf41a1834905d6614c4b449f7802e1af436f807900ee01ec03e86b513ed13ee42189e90d7a272427d943493ef15249aa92652cea26724f4cc2d13925a0400b8a5313d22f8c4dd49e9ad0230b4529833108a6210c51a84d5002e155c36f94ab02d614e442f88cb2d6113ee4f18c2d1392005c42186df007e010c45d88b926b221ac37d86fd0a2a0d0c27d86b730a625bca4b8c7b1481278e02180410b9e16c46168843139e29042e889d5aa1a291a4e7c0430082173c2d89681002e210c19889cf0aae4e2c4fb49cf808601042e785b11086288c2e8950d144d2726b4088430662005c4e4891d0a92380447d49c993921b5c616890093935a0442180170dbe247448889010d7a4a6461688f70db6194447d88e90ac20e44341488b8aae4ff2421c84318f6299a421c8432d022a3a421c3310c66165c516846f002e1b0c48b8843302a2932421ca2d0dce00fc00d84dd25325f4c50686db0ca21584be189808f3b114c2a4941286630cc49d889e886630cc49d88c7b13b50cc69d886bf0b0e005c36f8c7f0a2a0cc445188b30dfe0d0cb4088f113de49e44a5895e8663273c00b8723249e210c98689c92532275444584d506621d4c82a879d02660e844f182d5295131fe01f804309ed31f61a1894a98f301249fa4a878742005c5238a3b074e268a52cc6db0da6262251dd4ab05d608a437a84fe93ef29b42e8950d1501005e00b8a3b276227da51dc01714765a0454e4a3b802e31ec5398c7914b24ed454b86bf00f201dc03d807d0a922a1c4c686b50ef60e049fe8a3a950f005c9da8c7b14e62494a3988bb26b2525c2e7950d150d31ee02080430dae16ce31e85b298f3005c26e8925007e010402184fd0db626340fc8b43177a449423b912a977b0104021847f08f6448a5a1c03d0082010c7328e6108ea398a00bc03f00862d0c27b8bbd002e15acb784017807e00f400b8015273d30b601f804326d52ef62ba96f0977718dca024b83838606ec7f04b819df606fc75d4b6ba10a0bf48554b43807e010c27b8b43101215cca424b43807e010c53ac69b0d5213f250ed043297a3f5a38fc71f21e128664c682e3191d27764d486431375252e1719852922318c431c89069117273c2ab89d48e1b161c44587dd27991b46a0487028d6b1ad404585532de21b443868a190ac628ea386c5650ace27ea368d2990e19190e36886428f6b0e743bdc6db05c65e1a386c6b50116154cb78870d0abe159450e470d94b2156451d46b58aa65bc402780550e1a1ad450d84c108ca29742ac8a3c8d6b154cb78870d0d690afe029804f0c56187c15f470d8e1a1c6e2b2856713f91c3e2af856713fd1c3602a804f0aa6130423285650abe287a35ac56314790f9693d849d2e4d0ad615a8641056a547431e86b52052012c7f582b50c7a4af47f283e51c8611dc47989dd04ee16647fb867320690f960238ecf2b6a1c341f28e428e1b1c3c38680471d9e012c7f582b3202a0a9c7fb82771fca566418483c720010f9638680471d9e012c7f582b3202a0a9c7fb819707c91c360258feb008e3b3c1599015054e1c347fb470f80963fac11496f1009a249cc0589108e1b0f0c80646b5a03a1a9e22197d887cb0f2c7f042b5808e3b3c15a80f11fc203cc7fb804b1fd60f9419083d320010f960238ecf056a03c47f080f31fee0f2c80a42b5808e3b3c0258feb2a3a33ec67c82b507ca12d47b743e581a600a4013809f01424afcb968424856b011c767804b1fd6547467d8cf9055e0ad4257862d2a3a0f94b48923a851354dca7882888c4b0eb41d28b3489e313a427886b88b2b1bcc98943599096146a18cc09507da62fa15ec09507da29d2092d5ab168602541f68d80818b0aa4067400b8f421ebc005409586320d6409284ef1a5e188c30984910d6a) (ReplayFast.packedGroup 6 0x7ea20dc03508351b2e1ef842f07e51b261a4812286af0d5ca6a45b189ba50ccb0445af8dbe1b9462d44fba3ce3cdc24e91ec89031b3427c40af84f602ba1c4c0e32c390dae21b843f24090a46148828f229d0a3678c8f0b051a3cda1a7c2d511390c561c4825b05ae07e43638635117622e445993590fc61fec94b9269050260e4c5d830506d610ec11e814b069d0b1e12d83852e2d09f613e90cd078e42da13ec3d3300908ae06f80e51c4507ee01c94b6814f09a406680a682430dcc087834081a70edc32e82670571010e3bb868080834d8494b88b4807f42c4775849d215d00f631e85ed0d9500ce00a81310db60c54aa486b71c2500662f48678802f00ec23b84372821005601e801501a6005c019892d070e08ac00c82e3271e614c4a483430d7a31ec4a093c1117222cc435929724ea251427d83650d221bf42e7876f0d9100f6069801700660e9449640338066034c24088ea8067120400c8033271e245a019c03d0902233c019403d802a006402080430c5e1b644884033802a1af41d1838704be120400c82f5007e00f4019804129f2604c45c88b3117e09f4435929710360b1c162836505aa1a4416e82df30a60d0c1eb86fd0dfe11040a8877f0f2a1e4c3d987cf0f4204840fd95b31c5912061d48c7b058600541c980d3003212044d48c7d31a5120663d8259058600541c98639003209f4a7c93c1271e299a13ec019116622fc94b881b06ca0f5416a834330a508ae13e801712aa2494161822b18f629ca115c27d002e255406989c3074600541c3801905ea1ea450c40d392d2006203bc8bb0e7d005600c86db007e01049cb968113761c9cb40801513de247431d827d153a1bcc00b894f09021dbcb3b859514a65a5c5094015ad0209f454e876f2d0208ac01e80432d3e284c00a8077002e034c4a785af01863c6a2d7c01726c508aeb408017129e0b0c48e407d836a071c7e8407b8dd61db49894019803201ec9da898080f7006400b892b00f6256c1d1968113121af401f803d11d20e7c31c934d3026075cbf3407b803209f44c680798ede225a00cc07900f64ed41af801904fa2a5c1158a730b5e1ed403e422b84fa0d2400b89550e8a249203ec041008616c200cc04100861f842d893b500f601e41af877b00fa1f9c00c8017045625245338631100e5e5c4da48078de60ee49b247e7802e25241c885af14ce4f0445d87e32d2a245a3f0d3b5002e01ec03c835f0ef601f44a485cf18f6299c3f0891680fb0e44362807b00fa0d243f38597278222e443588070b9e17dc37e86e3002e01dc00a876f2ad624dc069941b13f5201e3f383490082010c3b7910e8fcf010402187e70b621f9c1a48659007a010c3b7937f23523a0c4ed847f23691f9e1a4801700ee005403d807d0ede31ec4a085f72ad6034ca0d8a008f6b01ec03e8c7b0bed1deeb40877b18f629b23bdd3b52d022a3c1a48017129e01ec03c835f0e8a24723b8c86b0d820d24b814745802e010416181f926c643fa394d3bf0bce1bbc3b593bd06421c5a386d1751cee09ec88346c98eaa5bf4190894a8d6b0bac1a046438d8e521a27dc01704be096c47344938cb615a4ab944818b0e162453685af150111ce23d917e88e30bf417d8e7887bb1b6c949439985ae539a13ec3dd11e2120427d827d0dbe0e644c4877b070231f4458439989f6190c1cc87b512e90e6631f83990702346a1ccc8f107560f7413e86df294a23242c3863524be18fc12c82c3119a206c3f184fb002e4d8c01f803d07b20a140eb81a5089e00f40218493073211cc23886b487330e744af427d89f61204386827d0f6a260213ec48111e213ec1d583dd0ca60b0c1cc94a511924b4c386888d002e4d8c01f803d0082010c36487710702441c7c691831cee364c458827d01b6023c0a5925f08e202b4b0287a2873313ec24083990e1b4e5454743998dca13ec31f83990ee256249c7897a873318fc321872909f623c41d583dd04b2194c00b80150032299c53d89810c6a164432b877b07320e044da826f2d8253aa27dc3dd002e4d8c47882c30756096432984810e4601041c7978d0e8a1b9427d87290c8618fc3f38a6714f618d440381f90b22195c38689b52202440c22783710c591f9e31f8643002e4d8c02087712b12441c0fc8a6089f72a3c54084fb277e5a5410787dd0fce4dc23a2c8f107ba5e341c783ab0902529446488c50fc649bcb4a889113ba1d1427d8a8e8e8b190c533839b0d910f7647b848111e21d1448e877b0c7e005c42188e9122e1afc36f936306925294463886b24ea1bf448785cf0cae0f723a2c8f709022474364c63f0d921d1247bc481123a0e74474863f070223c41d588fb122e1dc4ac4890f11ee4cc247dc8f107560e7447483810dbe529447bc8c524de22441cd88ea8e8b1dc43a248f18902005cb40894e91a30e1c445c3b11329120663d8481139e23c400b88d11256239c498839511ee24ec445893691ef005c473892b24f222e44358017007e010c61686cd09ee252428a925691a312044e788f111a2241c4748391278222cc92788fb11164c34480929911ed234624089cf11a2272493c88b3249e52943738a2291a30e4c12c865311e21c8c9e087eb1176114c22893592dfe11c4934896f2532258a240c8f1002e00cc36d8c7b12d224cc46888e7128224b449886c3071a)))) (q (q (ReplayFast.packedGroup 6 0xd3e292877709ba120494c8035069e270451c8a17145a104c0cc8e9a869f192c37283910d8a00ec04a8039006e0eb497e834f118d1d2e292874b090204bc3bb88dd0a4a1ed6a0c953912851d2e46e85250d521d2c4b687b5025e1ddc00d858503be54e23dac3910d8a149427b87b50806274c31b873b0d8a00e401b88b90ff60c1c1a185ed2a851ed65478a3e8e9714943a58a3f0c621b0c5758865117250d447f474b826213dc35b83550d9e16a418b45b18b624a6a1a7c7fb069e0c12331c3970cc51d06209856324390c3e2cf89150c7218fc1878a4b0e821b0c5328a2b0ab21ed43a589e68f6b4fcc96a8a0b0b9e21223a0c59f122a0e4c1878a4b0c72238431f93b7152a1d042a487b513cd1d0643a874111764d644198aeb090a299420189e6861f167c48a83930c7218fc94c84dd14160c3c37293b72f3a1a2c36288c512fe49bcbc482c713650c3e94c8a0b0b3e24541c987310c7e00e401b8a950ad628acb4e96090826158c215817f239a449c7d5830f073d21d601d88df238901de31b854900ee12122cfd681151a1494546859f123600e401b87770ece29ac31a86ef29161c644c383430d8e21d41c788768b3f167c4a1c6ef0035167e31f8a11007600e42e785ed14d628cc454887b10e6167c31a891a921b22a498c930c900f15acc48924a8ffb5efcb3247678bda4df23a5d33525ca121601a803b08a6152424246d3807200dc1c597ac8c7f201c53f86d30ece18fc3a54767900e29fc3b3839d12f11d9e4038a7f0ece1b043638a79303e297a3b3c381100e29fc01c80370ece0c1416b98b08ecf201c53f87fd0ff24d6494b894314be4e9c1cd890d039e5eac3b38a84928700ec934890c91bf00d401d80371d2206647d44875807200ec36385a0900f243431c8a87140a00d401c8875117622cc3f1924f11be291454b8287100e096c12c86850d8a073c4a1907912f2501c542480791be291443a88bb0fc6243431c8a87140a00d401c828704b609640e78943100e2a74a0393251509201e486863910ea22ec3f1803500720a1c12c894304b6073c46f8a451166493c45c87fb150e281401b8979060a0c1c348834320f22a14b2194ab100e06440c795991c59237e43a88bb0fc6243431c80350072237c143825b04b2073ca74894290eb243431c927912f221d4522954711be1cec35e852514f121d6486927912f204c431c8875039e0e34547873f0e76297c2a486bd13c229e420193b290eb243493c897910ea2a761cb8131121a00ec01b854913c20e4c5478f970806297a547c63127824ce45754a87806a00ec54b8a8f13c218dc94c8a87148901de4198076951f2a7422d8a97121a18e43f68a5f15d6219445c8a8e95d700e401d86c30b41237e1c088df071a28b40e74a9da532291254bc39312192a3e9e0873f14be15249f989e0950f1524229873f26161212540c391070e2da23e6d5b905fa1f343d9849494f7483c23b8e9694e7051c0a68f64802b0054b274a6d802a5d0a533c0152c61298600a9720914300544504a59802a5f92529c0152fa9293600a947c948f0054b834a43802a5a822a3c0150a8d138e00a84e294830054b624a3b802a5a6a51ac0152d4528b600a9454944f0054b2d4a23802a4a12383c0150e0d286600a958094270054a204a0d802a50fa503c0152981280600a8e1293f7005492243e9802a0fa2443c015110d14be00a852e93ef005491947ff802a1ffa4f7c015266d27a600a931c93c700549a14247802a091a4eec015256100c600a803081170054045447393ba11cc8c38477230111ce23f847293bb39d473984751ce1276e23b8e40939f2cdc1618ad6939322a4424887b148621ccb5249c39d0e09dc88d4663802a198c4a749bb8f0e4c64bb349b5a5da071c0da8fe2925b013449648b1836e22c2005c0e300151fae39087ea86db1b9c1b649a9875e60924d1c3af253d265601594d8928318a44a041fb809a07ea4c6c72f2899262636298ba9303187cc3648498c9a21224bdc6db255d12560a0849492eb0404add40a788ce029a4b7c3932aad031607980c492d30edc51d4963845e58ca4afc59330c5256e31e947e92ab1b6cbb0494f8db651224a5c6db2abd0c4e36d8312856b012415a47a78db61e9a4a4c6412aed2516373941c92831864a07493b8e4a5a5a49bc65b2c9924ce36d908e92630b5cbed48038e4a200a00bd71f2e29003e01d95f8801300542268253260d000e23b80090f4602b4001800f002d24b60758aea925743141e4919c924b4db493782d72a7e18041b2491d86820ce408996ac922f1b6c1aa83972ec2552409e92c690fb61bc4644183802a060c30f84652641060600a818110f9244623b8e48921f40cc7ae81af21e5241e81981bb1eb924060d48ecc91f7184430b84ba91ef015402780511d7612747ed48f1836a071c7ee48eb81fe0504a9648e99cb6438423b90d291cf05440a786fe894f114426280bf094d233e36f95752f3922d671d847b203122c602a8051035e210e811849d20511f9e0da81b11d9d1f8602a804f21c63bec24e90da8f6b00543b786592fe25f8412987a9091a03dc3bd96c925fd1dee3bd85848f53112c20185f68ef7064c27b4745afea4f9c129864108b65dac24580f707da02549b482d28dd712dc258862c862f1b6c18b46d982b25764a7e41fb886a) (q (ReplayFast.packedGroup 6 0x433c23f8e569143416c7b382fb20a11ce688e8e8904ee45da399c43d0a411c3e079808a8cbf16a4ab245318a62197c38782fb1f5e11ec7d9470fa36211ec8d6465fa25a11ec89845319c6a3a0417d8e6689af014c124808a899b07b410544938c3218446484297807600e401a8e6084c31c3c61041818296054c7d841719f9606bc7724015852e2bfc0b88b0d002a241456d401595ea0a5c57f84d704c22b2c0c0837502d61cbc1d0865f161e242c373855709aa1d4c46293230a72005422a965515d10a5e1308acb02fe06061308acb05d60604c348b0c8303228457f82611596135c32f8b0f12160a5c2a983b7154e523c462932326da2424300862f0926060458586ef0a4a1ddc38c801b28324eea249c5ff0d121ccc29842978926197c58788a115fe157c39c88c526da2424300862f0e66060458587770a4a15ea0c0c65f161e098456584d7076e2a9c32988c710d6232496983a10dbe060437a84cd052e5fdc2e79821157524261308acb05d6242432f8b0f09ae0edc55386530e62242c911873b161635fc29288d5157524261308acb07020e44a9794df1575124e32f8b0f11422bfc2af8739118a4db424992348e730984565865f124a2c3a249c73104c22b2c48584930e721cfc35e8d7f07022c2c4d98aba8927197c58788a115fe157c26b83a12946217c1308acb0bf217fcb5785310eee1a2458584930e7924161308acb0cbe2c3c2af9301124922861308acb0cbe2c3c4859299100a58243ff8ae915b6154c1c08af50ca21b9c4508b0d0c6e1a0c6bf8a611575228613088a08ec71b7cc1046998eee1bbc1aa87188cc744448ca82fb1f29135e26b8261159605c458686bd0d8a2c2c48b8aba89af1a64585890b04c22b2c175839d15fe05c4586865f161e2bd426a85570dce5acc1d688c9118e2314466818125a62114435881b0dea25a43b18aa70dfa194c2e784d704ae188450985c90b8e198c107840715760a742898391035e0f5a26bd36d26460bac93b837f070205ac26b46999216098456582eb073a2bfc0b88b0d0cbe2c3c57a84d50aae1cbc37789170d9a14944b68abb14260e44b59837f118a05ac991936d09af14e42ff873a873b05fc297837e84c305c4586865f161e098457f83872d250e661a1835306a21bfc04585150a150986130865f12ce2c3a130c65f161e0e9c0b88b0d070e49b40b58af526ea23144188abb0db61374b0d8805026211a4be941718cbe2c3c48289092f760e041cd839d15962aec1d382d72d262bfc57a86e70aca1a641cc8753108a4bd455388c9118a20dc93794b106ca05ac0b8816d0c0e1834130971911822ba45848787082622a411a821509561f4c0dd877d09ae144a242c46908d600c2173c2e7040d0d763bb8525090a5064a32953906ba30a232fc76f0cbd2286565890b11411d8e1a1834915760b8c0988339257a0c5a32fc9ad0b2a197a394c6cd0e51197e2b58af50cbe2bfa38bc6db06aa1c5a3b0c3b90ec5197e57489c1154e030c32a84d508aa15744e4885d106e12ac2098b090cbe5ca4565876f0ec1272626a8ae908aa157429c817500f22b2a4e0c6f3077a612a4d9ca0d298925fe16b838306c925e62348a6c92b70d54bfb44938d7a231c43586df09a60e4455d946528965fda0c0c8c526da232435e818115fe620c56d895b12fd0606462936d1192259c249818115b5124e4859259070228b20c0c90b03022bd4584864b10fe20dc96986df0d7a117cc2086410922561c9298aa72b6a124c1da8ae90826030c4bc8f471e9218342ff857728d650841e88ef292ff2bd44bf8ae908b65bbc32d92f307da494c04a97652b0e56d24bfc557161221fc41b8455082625e65848651095616f405d80c3041e4e24553496d8d7213d41f6809492cf157c2b38aff25322ba2492d48f20aa2a9c4b48b0891ab2354a32431383ea0d0c18949159f3e0bec88c48e591664a0a470c24f04aa0c5a46fc8fb0cfd236e21c83f291b35cbc53e48d5872e2832469c5e3252121debe584f890eb1bd4929486581ce5872418c38b1249060e13394ab076e0afc0c1482f848260da3dac3b1297d0d9e34b83668ecf192cc3c46cfa78a56d4bb5453788a6620c2a48536899b0d0c93184cc8b6304c418b459f84865c8a110c2210bd65df2122c253048a46e2242c5250d9d0d6e3549464869f116cac980f324a612ea187c7252fbd010e2cf830f00860d3a03bc6370909010e31f835b0086173c2f985f50eee01dc29585b111ae1c7629294190b0a077404545b18eee1494a0c80390b0a077404588db0eae272446c40438c7e0d6c01c87770e3a1904021937f0b625fd430f865d2a2a122c05b92cb2eee1d2e89c91290b6e43f238ec07713b218c45758871249e1da44fa89cd0da7192c9d145b18eee010c9bf951504961974bb7435b80ee1494aac88d70eee16ac01e85ed279e506438e84012a2e093496040778c6e1214418886515d620bc9b0854900ee0e443bb835b25ba4cd42a985570b610d6e2928777144250642d585ed279e100438e951711b6259c1ad92c08b63594c50b876714e10d3e18786cd0a4a167c31f874b2532508c96585252a8e1ddc26e8481025e0d3c46987b4869f1ddc2d8856b0aa61b141a786d305ae1fe4927929720aa0b1c49145b18d9a14942d8434f869e0e4436288d511ca54f49db863711ad) (ReplayFast.packedGroup 6 0xbec89b4d61a9ea11ec2e9c0e70ba5351636b953a898335149128ea108ee482a157c2af25690f8e1f186a7098133ae675916723420f2c85a4d5f8af20672612d6bf184a156c2ab8c1c984b30942b08c3a8bcb17943534905829e050c80048e9920a23a26aece7b08f611fc8d24d459a8a3a4c23a8e9c9a8b11ec23f92068573184430c82b8920b35144824d5981d603747a64d5584ea09e472542e784960b9a6a9cf9d1f260bdc7bf4485890a586a173c2e70419346e6a98d1b035a06cc7e44d53a0963f7c0df90ee8947128c9074a3f836e06cc768495d947e2574a234d4f81c203b478d4d4d8e26328a57fcfe315fe43d26a4c0e501ce4622251c4a31e95351e9c894d29a8b11ec23a8e549a873cac0d790069a6f617c8624a27944e5ff2698c6a707c612ea697ce3f035e3882695c1af2055349e7fc81b122f9348e15990ec998f03740718e28992332448734b83a326450c2db91848fab1f546634b0d9706348c0d48b0c9a473b840d38eca9a430e340e74d1f9ea241d40dd902c920f241c83f4d03855249aa651cbbd194506f6681904f1fc606f48664d039a0641a40d88fcc9a0706aca0b4cfb8962623a664c1a91e7532ce7788cc90352069c7634c95992a32cc77381af1f9933868958ce11f5932ce0d481a71da1245e48b8cb30352069c75f4cb39dd206ec7e84b839fba3bd40dd904892132e0c8c449019966415a148ccfb121224049e1428d85220a3468191789a3741ec0d390309a2f06c40da8ec299df0af46774d159fbe071c77c4d13a0e6069c8134d11a33245c41e990be9a1f025c05c4d0d80924082684d173213e06cc7f84d058c26188c2454311878e427a173d2bb05ce0c42681c295227933fe7288e4d079a393a67ed0a5217e0f348594b0980922c2267dc9091f9133e621d922699ef5cf400b83cb233d33d6129870e99e70f4c73c4ae99fbe43240de904a85230a441464a7995d229e2678c94b2b4133964f18ce499df541c246470388ea003a380c7010d0a1c0a050c0a101ad33ae67583c707a6432a675d17b0792429a673c6d730b9339636b985d00612baeaff8aea99c727bc25d4cdd87222aca1f5c03113c60faa21dc43b086a48025b5cb6b1ed23dac17b8f6c99b3337466c8f9905f64452670c2fb2355337666c82f905ee3df266dd259156533668858f9105fa465a666c0271999335e01b803b006a38c266ac1b1035e3cd2584c04d1611334e59780fa998700a4b75436b88620daa53dccc3047209048994a1d94f62872668c6a3273533360158184999706f48204cc99dba06bc7e14cc5836e3ae2574ccc5232e0f448b14a79a1462ba485848f19d9623c480847d581d21f5250eca1d14f23b4c0e38fb8998f1f545c0c0ed170133161e783d322dd330e886823b23652dae5b582f905f6421a65fcb0f04061a9a65dd41520ad32ce85481a71ff1028e0518184936b26d479d90cd035e405a658c23b046a43da657c0372b51322e0758c8a995b39b41e78e6e995710dc1f94ca985c65ff2387c04f0e1d329eafe80b894f729e453d81b503623ae2651d0a922ea0f3c8b54c9f912a1654a614c9d993a48b421a9212993b10fc218921e9937092c128831081b7326c64e80da9927324c77a4c9d81ce038470d40db9cae036c77a4c9b81c603ac06e8e20992f14b42a54c95a09e3bf40dd8fe28e2f1bbc38b4c9391e2431a648cf51035e40b2647c4e109ba5e62645c0dd1ea11f566c587d51e2d32261258251062d2c2e0988b0b290107ee09181fb0f65321e0ee81df0115320e8b590a9079245f2640cf1b215206bc7fc4c7f8166067263ec1bf232131ee05980fa985b1854313849098534f043618cd697c33dc47b181af1d5d2ef616093d707a20f3485b4b83a35e0f4c8734b8181be3bd25a1c2e3062d2c3e02a844301152c360d78fc696170934bfe4b09808e3b2257fc1c91df92bd607f813887cf507c21183e709f92baeafe8184915f01344574ae9879a42ea56dc073040d028e05182ba959719049794abb88ea5332553d0b5214e0f348604a9d953a2a9c11f8231228d2a9e54e913b046a45a254ec233048208f48a04a97a29208c48b54a9585f20bf48844a8faa261b2a543c2412e6d1b4635e839106921b44a7c4a8588a65be253fceed208206ec7ea4a7b9f82410c0d78eda94f329e40e081ab037a3aea53cca1d0352069c762492594da24940d381ad1d9d29c6158944294db29b44928b8094db3b4c7dc81c9209929ae71e849d1c31299623d84771e7d297e52f8a7b2405297e23d84751d1d292e0a58798948b29145258ea308ea3a52525c47708f64832522d2091d3e11fc9144a3fa88e127c24d8f48938708e411e9106800710dc001470d8e1a39a44e14365871a096c31c987b06c928e60ba9361252e518492a476b8ed62f82510c6db0b221bd4aae49d584b6275250bc3c72799284631c9888941718ac310856b2fd1000623a843701ce132441e883b10461e8400095fa940b07ac10249f58d461adc27a49e78c46186c25d49e1804a033a4ecc14b05f6625a4e9c03729fd27262d496572bd9270607895d509665aea4d9c5a925790ef6a9a95828243590ca5582eb077a1bcc19c834102425ab24b6c86b3041259e92383d702860544287492583522e0a48bced5207a06bc7dd490b849207ca484c1332786069c0d78ee2920b))) (q (ReplayFast.packedGroup 6 0x1a0275cc9e309f12a5e75c8a9687830f040da81ab1dcd028631686eb01413bae31e96b69bbf377c7e88eeb03763f4a7e8c1a9034e3b027e7c431082e50bc2674ccb9f9e3f446658fd499670a44659847516193b667df81af1db13f460d881ab1f7d3f3e85c9003034e41727e6c6812a3e19fa7e5c4dd28c53f1634086570bed3e7ea31844b09ed0af615e8f9e9f87281497c820c9f830ac43754fbd8dbe55b437f4fbb886e5c7426848af846a22ba323c6472ddd3ed67da91b505f644d214cc65305313a2e88f917904ee3a2a7cdc61927251c463888dee9f1f1704683471fafc61c7c00a4f459d364b52795c51b25ce133a06fc0df01da3caa24fc49f26a1128e7a284a29ed300dc01c8f689e8b126c24f8f449edb3e3c7b6814d21793c2602580471e113e3e0a881491f352a5654a8f7b05ee3e3a7dcc24f04093ec621e85c28a3f10f428f4fad8e224b8a7d4c4dd09f13e968eb850520193e7e24484f69f332f9c1d18b649bff0d2436f8dfe9f2f1b7c1a482d7074e55c4a874f63a4a23d8a7cac3ab1ec64944bbf4f938e46194c7c8c25925d138ce17d8e329eff1af4abe45018a0214248044b4188aa60c259fcb410aae156c59f4f7da67e19e27b9c3ab2efe4b449b8464f8b12193c1874f71805e109a638c6e90dc631c27b5c6bd0d8a2e326e1c6f52e8a57cc2108dc29ecf0b0c12c82809ecb19042484f6387564c5a79fc5250af93ce629c929526a53cd636689e32af13c6635e8ba70d8a31d278bc45508a62eaa789c259050936d62c48db4883f17a420f4f118d7a1bea77fc6df0dce2f2277dc23104293bd633092f729693bce36f977e885342642144ef1a39a472c28190049ddb140c28090209dd31b5c948412b8256046245ec85f117a529a772c6c517753b8626f945c9dbf5e2cb4a4edd88824bba76dd1d9201e140c8f0436d85ae0db276bd36d1dab4f0439d8639002939ee3968e7a826704cc2894e7b89ba288220fc41f2e89224613382d28b9b0ec42e68890922b24548cd492b9256470a553ce7b154d397e72f847722253b4e30b861f0cf13b2e30e862709790fae4f783ea9d8f6264beb4ebfa08206fc7ea4e7b9cf6466c1e9917292eb00dca2b89749d7308cc11e91429d4707ac3d34a1994321512750d0b31ee60bec8464e2f849a0812238ce2f08e2397a74fcfad23560be48e84e9dadc645e41e290a49d3717c42f7808a9d2f02440498e28848f091cb1b4e958c2e187c33e4e93a83e4ae4ae64db18c8236c2748c6ef1cc13a3e22584d69d13110421e92269d070b8c95d4e8183de0a7c1374e7b87a20f3c8b347098096011c78647058e121c1435c4e798c32188433e4cf3a076422cb368fce8783413c77e81c121990c461e090b9062242aa656ccad07a233ca73ac1a9034e3b0a6eccf39202a06bc8654d159bb23454bb44e738c621b0cc394e718d8a0b5c9b74e6fa46240cc282921a86771a94358833a9cdb05440a1902e9cd3425486b4e6781fe5faa731c6a909e9120626e84809cc31b6caae4e5b85da0cf272bc6a9067939560c684f6862b18e418a4e518d82392a727c6bd2931393630c82ba9c971b7caa086fc9c931afc37e4e438d9a508a720c64b1c6318e4a724e2d84ca60321e6d26f26da0d921e1d25328ed0f061e683c3078242721e6d0ad079a4282711c1f50079388622a93e92f79386e2d080149c330e4c5644e139f4a468417d91209c173bec0e38fe09c13185c30f867e9bff0eac9d694a499ef08fc11b823121f5005e00b8cf72165323604a847f08ea3232216c61b0c2610b433c4dfd8dbe0e9c16b97cd24ad37a61758de9067537be0b3878c9bd3059cad0959f048e1ad26f2d0312e6a41ea6f1d025207216dc7f64de1a43a48dc2db915c8837190405a841a9bbf3ef476b81af207d375631c825b26dd2ba66ea8ae89bb7376468a88569bb337640d881af1e6d376680981b51d9937566ea81b1034e41926eacfc90356404a67cc36b19f137362268680843f087c19b4dc9809e015425f4dc3844e00c26decf59035241ea6dcc1cd1df10b3e16782d1011536d639186e5281a41526d8d5150cf936ae32097809b4f4a5c3dac3a32fb9173693887b4862b18c400a42ad91760c54c3742aba7aa0ab2152c2ab054a17326d2c2a1055618b26b9d6d31ae640c40d78f589a3b1a8c19c4cc593de5c0265bca6d1de63f6c0dd904694db29b476f81af1f8929b60d481a71d9105c64928a6d02e206cc6624c9995fe34740db8c9895ff06a40d68cb68a8f5e842a34a3f95fe28fc81b4da3aa021eb43dc8af48007039c001491d8d6e24721f2c43107c9367eb6896d48163039c058492582d62492614c63118511cce0a887329b371574bdb4d9581f2553a6c9c6e92d7136461d5954a934715744d14995872e2652157c09f055d36362b696fa887710fc21d4af582822bd2673c4df19cd362e3899626970303a45c049c9849e2722500c65b3099106e35b8a0081c7038c20d43e581ce0f9251dc72d147536168be9057038a46426c1cf5d21e606a483f4d81836e06e479b4d7f9e223fba6bbd09b1fda06bc787407d9e2601f475f81b11dd135ce0d981b71d9935bec1490ee9adb06b40db8ee28c4b0ea43124d65a2ca0bec8824d0d809a3432641cfb71aca46da13ec27d190535ae47591829ad3394c13b90889acf3c8417d8efe9acb) (q (ReplayFast.packedGroup 6 0xe240938b76871330045ff86bd0b2e2eb41c383a304be0bd456b896f0c7207dc9a688bb116622fcc0983890fc64a5c40d87a305021ed41ea87cb04720b740fe4261966e1dac1308c0289b7201c3b68895166e01ec5f580c3139a2fe414e8bad293a0ee487683a91e750a762ae84550caa030ca4f825f075e05d44d489a3101a203c3c880e925a620dc3e184db053a366ca3481d5046210c40a18c78876319447188ad684c3194c1d8826115ad0c4e45f881b11761f8c140831307a92f8e26a855914712d6631c873a9697096c1c28788955315942b38ae4932b1b041a48fbc91cb353c07395b51ced181e303982c8c8f50dcb594607a7e65a043bb8607155a005456583f907da116c7b2864727e62a8c3ab865b0c821cbc680809b155609ac0188995016e2a841c88dad18522aa42e78dab04420b4a303d6810ede1ddc9f9860716b62d745a58b5917ae25ba303cacb07da116c7b280a90ede191c94c863511ca0e4c9e08c29117622cc2e787e3249e36ac160828504ae181c680872f16562cd49d18b2891cb2b2c1fc83ed0ede1ddc3ab845b1eca5a0432d86410c8e4fcc94c8b3316aa2d3c5b3872f0aae340404d826b00622f8c438924f11c92f8e93489951641191e3238e612532116cb408f651ce22d543b78be316cd191e7308e910c8e2ab2748ce61253256d46c68aa5155e2ab4b3f96929ce3190432d93a930564dfa730ce611ce24fcc22d8f652b6a4f142a98e9102ea126a748c36116ba05d45578625308939c6730929916ae196c22d8f652b6a47bc5a486e70aa60ecc3a988c524de4db41b28aa49cc3116c6c695b51ec938b635e957e9c1f3e6c15d4c218cb612f2376c5e70dda006a4eacc211c1e27522cfc59f0679383e2af8c208e2b194c1d587149c1b18f474d86789c0f0e441c98ab89c0b18e431b8ad8980b0e5ca2d45019de214047d246e98aca1ba257fcc0515fe34fa4eac56713a9380e0ba92aa812b02547e04dfd812a3f6a336c0950cd937ee04a8fc2814302540504df7812a5d6a6f9c0951e691c1604a87049bd702547484de7812a38b26d2c0953019368604a8e609ab702546d24d51812a585a67dc09519f533c604a8cf0877b02541de4d41812a596236cc0950db1122604a84888dd70254375498d812a263269ec0952b0d34e604a94fc89e302542784d35812a580a44ec09511392efe04a8bbe949b02545264d33812a4da2052c0950149199e04a86669a4b02549594d05812a59ba680c0952ca924de04a8936929f02544a7409b812a026a67fc0952a0512be04a84ae99bf0254b064cc5812a54d265cc0952935252e04a894a99330254a834c8d812a4d5a617c0951edd306604a92cc8c5b025431646b9812a1ae2605c6390c6e2b8a602cc991a012fce12f93e097e30eacbbc4bef8826366a5f6c6db040216ca5ebd2f72d6501061c380408977025432d86190c5612ea5bac6190c4219e250ccc6f082631324ecc3fd040d12ee7ed84ba938f271c4ec49e78dc20d2c2ec86fc93b331442ac8c6490471d4ca4794af104527562b28c1891cb50c45b1404180822392155d26b012a03cc15549c78abe5f124c1d50d039d247675f81ad03663efa411c6e716991ba62b38c1c8d931b7c37e46b38dbe16fa356c0952c290ade15b83be82bb10dc0ae43c187420f0234fc43f09a1188e1c18f968c370e2c73846138ca63dca214d23b0851164ebb58e928b2328649b945478d6e151a2c7cdc91989126e1c39792891f0e0c6fe442d8d52247220ac6e92d690c660a486c884c318e44ea40bd8472276204ac0950c36184c05e831882bb11dc073961f024b4c2426840bd8af219e469280950af2113421640959a4a02f47f58055009e02541f6861b0c461acc3098d0513ce19e43b783191a7215cc092853f02ba11d41308e0482bb34942c7859113d627942e889de824b013c02a89e7012a0fb46828d251fd6381c65c84751306272a05ec3190b22164c5eb815d1be602541f68d050632349430d86230b1e184c2c880bd1a8234d469984750cf215cc25c8d3d09362fc45f785d117e502f60ae8df3012a0fb468283190c361acc2c786130b261a7c09284150b025f4c29385230ede19f4c5482cf19be02f4646847501ee066451189c6817b188c30d84b9012a0fb46f38d050b1e164405e8e07091e354205ec0951fda20f441183ef017a0f7c6fd448f8b3230bc60540bd817a188c359853f012a0fb42c7848f1bee1ab49828c04891f188c359853f1a4a02541ef8fbb2e76356c612849b0ba23f3a20ac15d063215ccc65415d9be602541f68d050632349430d86230d66184c247867f19fe1dbc2b980bd0a7e057469a8d3d086e11d47f6883d103a568c25c8d3307be126c20a855717d9057618c85910b262f5c6928319089a61c4124822d0b22163c24795f719fe37cc04a803b1bd62dd40ae84751fda20f4411879707de053c1ef8da09be70c6469cc5910b2634e40928e0f0b022f5c70680951c0610dc6f983df09361dbc26780bd107a20742b284149c1f15cc7074fed88ea13426c3c2551b0d3e161288d869f0303dc6534deb812a10bc21b8dea9a4b149418c4cff824a34d40768d2495632ac47c08f848ffb19a43fe4cad995a33fa7f5c07500e661c27f2c6591f993f7e70497d69fb712c432d964b0cfd19b633696e89fa718f495e4fd18b46) (ReplayFast.packedGroup 6 0x17963dd8af48b83165c36543f785fa1252198c43d02a61e5210dc32b09e1057e2238f8f0b823dc2031c1512f8d002e0af8ff9001604fc031918b029a583c7c640638016018c854814f22d6057c7fc81491f1a365c69a40638aea086c0318d848437002c0af8ff92d0a0c8c7c6814b22d5018e0af8ff9021e002c09f813c8017002c031918b0aea46448c4815f1ff2463c0288d9719da415c296821b1f1a00dcac1802b004a044c51a8d8503861ab419783231e361b6c8a18a9722d6327cbca804b092e0ae417c82fb22ea441c0cb87a71cee464c23d8d4928e90ae65c58565172d086e0af96851ff1018e0af8ff9139e002c28a857b02be3fe41fb80371b2e1b648c4843d0bca415ca8881010f5a1ebc19887d11cee0c8cac1802b064e450c02580630f32362411791930f4e441a031d1431b2e018c4728d4f05160ae4a77962d12c6086c37591071d462e0a2f2c15f1ff262341fbd16b07ee544482b800b02460be40c5917487ef002c1fb815f1ff245ac1988e770f6e2104b1791930f6620ac01b85151b2e46242bd843d19da560c82b802d0bca14a43bf8a9713860cbc2d38335183117968c794ef2c5a065c24b918522ea13240268abb12ea11bc8c195ed13850fde8b583311cee03d40af8ff902ae463c3db88412c5e464c3d687d1023614546769057231215ec6a7962d2b6a4614ac1819705162aec0158e832306598c747910712c6450a198c7b30f4a14548c7815f1ff246242c2847b02ae219465d415f82be002a092c0910249057e0af918f0bca462c1988f8d231210f482b81931cee3524048847b024b0494056433182be415c8c78141020a462408f87b30f4a17948c5857b087a4c7c28291851472460c23a88651cee03d4b168d4f07ee0cc251cd5cb03763c6a2f2c15f20ae15d463e415f82be061c7c6415fa31e46242f28f1b028203fc0af45e5a3120624b238e77092e061c6a48f8d028203fc2f291850862463c480c47b09925d3c08f45e581e2061c7c680ff0282062473b964715ae24048c18049096628e46a491890af60594533811f045a17943d9877f087e464a51cce77231211bc8c7811f0f661edc0c587a5102645d45bf80b09203061c7c680ff0282462448081891cee00048c74901892e591c78d918f02bf057c428d4f72c69057e0c48e768017002c85440e3805e598a005cb771cee2cdc0eb80e31202320456b8ff9036646448c48a4b175a01246938a390016063c0af918f22ea11ec5fe822d17f2464c5fd885102620d7c6c586f70e66462a5fec7972486219c5bf400b8016463a5fdc82b09a12fe611a83212285002e0718ff91f1a2ddc73b81d7190206cc8c8918914962eb423d800b17d720ec2684b7781c63fe40d9919103ae320469389011b2e03bcb3595b5031a573c1588f8d230a343c23784891ad52cde0eb80e31202328c59b81911ced2cde0718ff9036646440eb8c811202328c693818f1f1a03fc8c7916b2312292c5d68049147211ecbf58a97068a348ca79961295af00dc01a8f8d031a39da525c431086e4614ae5918286331dfc3d9831925dd038e0eb858514722b5c59b8b7722fa45acaf3953120ae00b407e810b065e06a47c69143152e3c6c0258bad149653bcb088e77230a462421880e308f6463a525c4b3231246142188a4a975b03ac8c44b7782b646440d68cba966f2b5c191917c95af06acaf390569473050c0a48ff9139f5a147c645dd9a8218f4a8243f780e202140438c868663050407f8331023e08b43d987b713ba2c3c41288412326460c1fb85dd2635273612a89dc9087210c76749a98cba0b3c33f49a385220dccb6141278ab2049a38ec65528f11c6672f91148e270dfc0c5927680371c4c00d85f30bea1ddc38e47139346006c3bb806f0eae1c643898f650af65d5c7048571112a538238cc6ef0eee1c624d1c777302e14943bb81931352268cbf8865927ce15ec24085709353006c2f985f50eee22540c48c870eae14942bd88050ae1268e07a801b0bea0b4a473c0f72a9d006e33287771da63d9400d85250326545a332c777302d0f967d58e351f5e0f94759456f8cca4584c3b856e90b351ac22a88590fd1222e2b685808f6b424c78381af1fcd0d36473834d07ad1db620585d729ad0e561ca86428ed718e45ac968905011ca67bf896e8b571964ac644db8746351c3da4367a52e05d41d2836714710ec62f191b92b3258ea1c4d74500aa370a1aec1272d023002093c389175a0e1c1ae8bff09b60ec41c48bad04c2300c3988127074a53e4459894b2de2134c2a9856b14722fe226dc63915ad0d761d889d106b90ec65bb826118061dbc56b83b10b2a2faa1d8c26118061bcc1c48bad04b618e41308c030ede0e2c39093872cee0e845fc955b08aa2034930970b117e2ff4a7c872917fd0e261308079180509861308bad070e09845d683b32d262fe41c4926d02d65c641d88bea8713159c94c8bea84c309845fd8389075a35ec9e08bfd116625a49278b3728b2523c5f5855f31262fe2130c26107130e4c56b42618e5e0bac1308bff15ae0eb436f86bd0c725de49db865317fa25a459b42618dde1ddc2d58c99279d049e5d68b3718020e1c0938bfb0c6209845ff888b09b6300a130c631070e0e8c12f94f9111652444598c0316ee4a5c4a5878909ba2fe2093cc01166e2eb41308bff139e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac0bf849b0b711d260278055097e286c50a874913fe582438d816b02fe126c4cd4749809e015425f8a1b0eee283c35e86df2d6223149b6943511f10f9602a9211009e3d1c0a38197032a0f9474c80ff10a11d061a48dde8e17015402987058cae355a381d24f295d1b5602a804f00a232da333c6511c6116a63b798510afe061ca8b44a3894648622b7c5670aba31922a1ca0124a62b2a29dc1f50b6110d621a8e488a3b174493a8435868624ca215c56b0a86150430f86a92acd10a60eb94ba8737196469242258ca661f2109c6f32ced060e5408b7a8243169c35c4041886a01045d28213044901060c18ba7265e0e6c0208b9302422dbc2b485a8873701045c9812116de126c0b59608830701045c984350ad615bcb4e9439171a10ac5c28741173d01060c18b790a9218dc090804116dd060e0908b6f070e05d499e8367116652849e0880f1732217c9f98b8d2d9e2e12090c213086a0e6c5d28abd02422e9c2148b9302fe624c5c68b852d66232496994932c36060c58f4429842610d41cd8ba502422e9c21483810a76157c462930126da2de49e08b9925aa4fcc5c685cf170a2124bf68b9e885326145168b93042610d41cd8ba502422e9c2af851d118a4c049b68b79157a0e4c8f093c117324fcc2b8439b87361d22090c43502422e4c2b58760824310d4b3d8435293a0e0421a821303220dcc3aa8b8d173e17945bc81212dde2e14214841323d51796c0d8549117910d69af92f1086a2de436a8b6f0bca2e4c2af93010a3910d621a935e8243084c4c283a9163e0484a558667044605dc4f446f7901a232466046d5a5e20e1c2f28b932d264d7a2f2d35f0bca1b549458b6e8dab1dd45d286d516f218dc4c2821311a22c7c51d85a98b522e1236ad43b0bcb15ac5d38569170a2e3498688c925a61dd45d285a916de05fc55e949329562c7a2d4c6511c622af221ac775174a16a421a8b928b531dd45d28abd072616a49e08b9930020e4c2d493c11732261405b8f45080617062938acc8b530e4c459924f0a77157cb49851d16dd10d65c6856509ba10d228ed48f20aa2c7c4b48b9e886b514c9448abd16de05ac95b421b8666086a217c3ad074a2ee21f8cc9319aa23c21f7d0cd199241a2053c09b014d0f7e80681a721810c9626e8dea863b04c449942f78dae00c41fe8eea84f70b0c117c2590ed5078e34d8e62815f01440578f33045e078c75b818f1929078e11781e3015e3ccc02a8f4900a23b4407f8c95136a0dcc2dc8f570a0a10cc98f422f80aa3d240578f3303163b9c0288ed1032a08bc75b41e3815e3ccc02a8f4900a23b440f1819503163adc773822f837e3d7c2ba8f511eae10c428295da83c701447688efd02860d840578f3300e201bc0398075192a28fc4da81db15d6063c29d8eb7006e0bdc79380551e92014c78780511da201c40398cbd0a520c9418e8cdf1b420d7c37b87050e163d847ab82350a0a4cb2057c27b070e09ec1c981e3045e3bf4057818900de01cc1ef88ec84f708bc77e80af03c61b540c4806f00e609ec4df83df910222447cd427b870a078c36a892083c708bc77e80af03263adc0298f0f00a23b44010807303c61f343d341e3845e3bf405781931d6e0e0417b8f2700e201bc010807300ea38bc6538f0526760bf41c9898a815f08bc77e80551e92014c78780511da2008403985291c5200d413d81871dce3d7474b810507e23d0c21783df08fe02bc1f7881f0ef2078c3d340af9c5208bc77e827b1eba0fc47a1847f030e3b9c74b82f71e4e014c78782f5061a02bc78243f184f604c40288ed1045e3bf413d81871dce041417b8f2700aa3d24038807310ca13bc7ab85050a3909ee714838100aa3d240298f0f00a23b440108eb704f63c141f8843523d2598c9518f610b6e172c4be8391150510d60288ed100a63c3c75b827b1e0a008403982071d6e014476882f5092a1ecc41f80531e1e09ec78280551e92165c2d48f61046a16dc21a85de87e3014476880531e1e38a413d8f0500aa3d2401080731e8610bc1ef85c105ea12543d98825040e165c3dd83f08b83014476880531e1e09ec78285c123d109ee13d87cc8b833d0c0288ed1028203fc02a8f4907ef165c547811e845f008403985c1045e1e9a19fc3d1001508be0288ed1028601547a480531e1e00e4117833f0e063adc1fb85e50f651c0e0288ed1031a1e9219fc7031e86014c787822f00720144768814300aa3d242948e29198e09ec3e68eb710ca13bc19f8f568e07014c787822f00a23b440a180551e9214a421787031c52331c13d92430f7711fc7ae470383ae01443818eb7031a3252381c0511da201547a4807100de01cc03a8ca708de23aa2e0cc8b05ea014476881311d6e12543d988250f5e00dc0a180551e92014c78780210a5222bc7b087031e0a1eec3c98231001623947a185c100422b6a472c5a92d051eee02a8f4908623d42381c2f500a23b440988eb7092a1ecc01b814300aa3d240298f0f045e17964968f5085ef0144768870305ee1eec2f28eb690cb10bc2198f4309de3d5a3ddc13105ee1c0c4b542f7804201cc17a82f70f4f081478242f780a23b4417d82f71d6e3ccc0ca818f1dfa1e960d38ee68e07014476880551e9214247af85051eae014c7878233028a14a47a884310aea3d7477e8c8b1cce3adc27787031e85) (ReplayFast.packedGroup 6 0x17b45019649142a511436186310b3611d400d89ca807f006c02a829b07420044011804f00ea00fc76397d70bda113c3158465080a592403e85250ef6291203ec9f313ca275c4ef835d0dca192c82a86c30c62135446294211b6a3fcc991838105aa0d8cac794ad133100fe3a680110ae2008c03a85250902390c2c281872c36101430f8bc6803f41549a98a08803b348448940138e1629f2008c77707ca00443ba8a9280230f9400e826105c21ddc2a99055118a4c8c2bb807100aa013c0288073002215a43ba8a57146e5f5c227862b2b1e05ac0ba89bf11020d7c3a0898a80230f94009801f003a15cc008834300a60144171835b0679004e3ba8a148023098400e855305c24154463886b24ea0bd41f284a3119a206c464887f11961b942bb803f111e16ec45486fd0e02102c20786890d1600440a8851b10a621343e787af0fb6574409183f302a2146c420804503b6170c1188211002601f402780511e4a19dc6bf4013835e06a40608109002501f636d804f00a209d433b807d1e2a328475684eb19bd09d675a830d1e05004613a81470a36214c42587d70f7204e4b3683ad0022074477d83da84eb014413a403f8b9e098400e855305c24154466881b0aee15cc02783ad082200fc5c0971a88230154029805103b239a40a3827591ee3f7201fc2e1075a00742b9857704c20f9425185d90bae00fc2e782f50aa64154466881b119220dc325805500a6011402780510f2e1e543bf87ef107a1f5c3d987bd0822125423c80c3035e39a45d983db1d4e0b341868d5504ea0634679447988f212a4255845109a111e6029804f0b6e04c4755441180a6013c02884110b6e3fa424e8ebc882321fc32587230b12015402780510b7a407c764902109a212640618479042a0794436403f80aa014c0278051007e1ed420885b71ff5128e3ba88e2803f0f9400e826105c21ddc2a99055118e21ac372857700e2015402780730eea28544c5835f0692608400f803f08230154029804f00a21ed40d785b71e3d0f9600e826105c21ddc2a99055118a4db41f28411098a154c2b48a1f0eae4c044e8441187ca007413082e10eee154c82a88c526da192c2b984110f3a131c2b484a3149d131e50789ff24b2551c1c8896488230f9400e826105c21ddc2a99055118a4db42088569098910461f2801d04c20b843bb864b0aa610442ff844f098e283c911839311f1131e02a804f2fad10461f2801d04c20b843bb855320aa231499188c70e9a1c8c2bb8055009e15c43ab89eb2fae1af431589d711ae0114027805109aa563c0b586d502e605d40b78b0d0822131c41e8999291a1e0416c888112c1131650784c392de23e21f2c261003a0b843a6849707ca14ac2b843e58eee154c82a88c526da15dc2b983e5146225bc47e44a3918a4db425143e58aa64154462936d24de104c1f28a4f0daa0eb40b5817f116e26da1f2c90d0b9e104c2a99055118a4db4464887f30920f94251c96f12050f962a987310daa05ac0bf849b13564b54aa3899906cb2ac492c42e184c200742bb857300e2015402780730eea1dbc3bb8a9f1536098c50d8a3d082615c4aa3835f1322007c1a4803f035e3c7a131c55304c5098600e855304c21dd43b7877705c2286c54d8a9f04c715a43ab826314790b863bb87750e16282453e8a830ad21d5c35e8a49145260544f24261803a1c2c3b782610eee29f2130ca8b04c21dd454142618aa609820f3c6bd03cd098e4fc938b14b9098633086bd118a4db40f3d4351225007e0388055009e014403982f506920d7c7fe8ffb093a3b0200ec76f0eea0d942618749003a28f42ad932b04c2007c3f0857d1e7e145451886bd0dbe198446388c510d64db437f86fb0b9e4b5451283cf2781007e02a804f147a156c32881d72d5e0eb446288cd1fb249bc9b6881b294226841db8a3d075a24e49a488fc803b1dd41b284c30e921154392805500a6013c028855509aa210c2518549003a194498686e7118a4c8cac78105003e15e490b85051e8e37d48a983e50126140439a8737070e0e4c1c8889924b6079c170829304c5007e027805500a2210c0d387e0803b1dd43a483650aaa14ac00e801f08261c2c545401f8aaa1f8402a804f11623d1a00ec04f00aa0144421801f003a15e490b85051e8e071c0dd80c31fb241bc4ac83b70309130e027805500a21d2454f855b108628dc2ad845500aa013c028930d09aa23149918539124a06ec2bc8f5486cb1dd43a4805500a6013c0288365153e295c9bb87a70c3e15e42b387e1146e210c0d78f471aae104c54143658eea1d24390805500a6013c02884c314ba237450f930d0dce158446388c5108649bc9b6813506ca269c262857d0fc214542928d59035e293c65a8f0d1e8e1af446785072bbe079c44d44c5809e01540288561108615e490b83ad0a0a3f647a383b7018624fa1b2c3b306ca240a261c0550eea1d2402784a3287658240bf87a70af214942dc8761117222cc435924f0a2a0154022804f00a21eec4fc8a3d15361b8c2b187a50d7a1bfc78888430fc2130c23d84c5048206bc7338e25031a41123ddc3b30f7d1d86b04817f0f4e16e4292943b0ec227e4c0c8a9a8ec358243d38055009e12fc38d87608f4f1374b04943b004601d42be818728c51e96027805500a2210c7a6921111621414c1992168ec3)) (q (ReplayFast.packedGroup 6 0x4d545928607305e392c34185cf0c624b54596459b8ad20d244a58b1a8ad32cc4b40859b166a15a4c1786251666006c5948b250dce130c34c8b1a8ad3166c1df8b350c4a2ca42b285690eee47f22b4c5690b362cd459485651656181c592968116664c04b59459b8b3601ec593459b900e2cac59485978ed2173c2f38849039d16460eb83da8a8f5bcc0d0452f874a0f5a283c2e30db65a14b118d508a030ea43ef40198cae0062271c38d04b61daa26dc4510186195412f8727058618eca4984db0fd21a5492d44cb85ae0e9c1c1987f1261131e3458685070a5582262d6f10aee2252261c6c50c6e2672254c81300d90bde29380448023004417b44a3802226a2250c0111c1912660088ce28927004475c448580223d12240c0111be50fae00883ea88f3004474d446580221642167c011059d106e008841a882300442a3440f80221212205c011144d0fa60088ce487cb0044643439d80220e721ddc01111a90e660088398841300441044033802200ca004c01100110d8e008953886b700444bc430d80222982170c01114b10afe0088a5285370044526428f8022291a13ac011148509c600884e284c7004451a4261802228b2108c0111445079e00895e48273004438341098022284a060c011141902be00892ea81170044503407d80220fa203ac011110d01ce008852e80e300444fb406f80221ffa02ac01113dd014e00889e8809f00444f14031802200c2022c011011500fe00888970b561d6c3ac894f1426520a011c1b31ddd004e1df89b4802300440098023008a014402a804f007e286c1d58935057e124c69983a7133501463799386808b004c00891f1004601147d3805523d610c402780af01c2014441e84ce80a30144b109016808b004c00891f100aa47ac218804f015e038402890170046014c02291e509de47d428281471e55014e07084cb10761e840dd927b20d20634746404588ea47ea01fd7d7057e23ec32d867f00de01cc16940238026004402a804f00a202bc01181c7135e4092011d1f1093a47aa010c5491c05007e2aa84d50a19007612c864e802700440098055009e154c4ae84bf13fa1c6c50d8559042627fa009c011003e008400996491429004e00980210046004402780af00aa25743ae801d0186014c404895280470044b248a9e8043007c0098011009e02bc038806f004601cc03a8021007e286c06189590cba006c5e3810913f100fe010801f0022594c022803f06c2014e02780af00e201bc02a805100e601d42b58aeb1a3e127481281bb20e100fe32c8bc70742014c027807d0776383c4d588ed058200fc361839316b2075c9a7407d809e02bc44b892e808b00440228897133501160088659178e280c1c393c111660d9c40389fe8043004c00f802114362a6c008804f015e0e8402980c3007e25640eb865d1c1e24a4160896f07264d3a01fc04f00aa43740578051192206bc24e902480430044039807521b23f94039806f112a0b4a00fc0130022372400f80210ada098c54d40218022004c00f804f00aa5f5c2328ec70eae17b401089f914ba29dc3619355147900862b68dc8803f3724b24856d153d004e008804f074201bc02a8073003e004c32d97d711be113c232964900422a4c52b94af118a4c8c51b958f02ea59c44df402187421d5c02780552fae119432d8021009e0154beb84650eae0e84a5786bd1d8e173c36f88c710d61bf401f88c526da25bc47a403f868623149b6930124b20d241c389732fee269a010ca4f13d64c0482a87530dba2362009c0112c92004a00ec0112c91004e00f8011009e02bc1d0807300ea00fc9a988c9118a21fc03e801301820074537870b0bee079c541401da6da4d6400883a100e601d4010801d0e1617da00ed36d0ca21c8c02780af00aa014c64e85cb0c7e298c2c393c10c6220bc022921322b2128492d8293128e0edc00e4045809e02bc02a8053008a0144070849d093240948aa925b028a0a4c53440218d7a21fc3918011009e02bc02a805300e601d42da85f703ce04e4108921309323b5402a8053004201cc18a8207002a5c2c138874a842312742db9158827304e4a6b41e78ba260f409cc49d24590306008801f00fa004c0608a92821310146538a4480270e849a988cd103623149b688c710d619440848013009e02bc1d0805500a6014403980750b6a17dc3408de3058206bc1ed4109809e02bc1d0805500a6014436f81090d7a392c2e786810b960b041ed896f122606bc6f1410980aa014c5378e4924ea173c2e58a8280fb004403e956f150618f4084890d146d01f6008956f07424d4c462936d003e01f40f38a7c80fb007c008804f015e01f409c80c3129904e648c83b70cce26da060c3a126a623149b6801f068624643339279136e5fdc020407d8c7a0e849a988c710d6232443f801f0022013c057806f00e61af409c80c1051601f416985cf00160a3cc4041398ca2392c084c5cf00f9030600893f907421b9431e956f0b2e013c057805100fa173c48694d71e22620424e8153205a6084060912f2c524824084881f0d9504263dc87d12a3604e2060d5d10f8e258a03ec06f00aa014c03986811aea3b4c6ad82d2807f0e845078a15295e23149b684c2803f0e84008805500a6013c14d803f097e257490e915d2456007c50485b7119223146f0935926da) (q (ReplayFast.packedGroup 6 0xec090c06119d2012402f81a7035e06c46858ca51b5e17546bc80e900da08f41188d990642358a05ec8290f6e018467480bd2a02333a05ec81f0076025e0308ce9009216342c58193030e32146858091020a1de2049c05f0a35019e2778cce80c3024c6b1809702b20c8c6d780671b66018411682350462373c6bc80af01f203cc69481b5194901860308dc1017a10f46dd40bd8b1a16240498d630432161c04b80bd0fb221543eb8ccf006e019c6d981590096017c3ca80d90412177c6e740bd80ce36cc04b8329063e31dc6824067812e0564033960f199d019e0308dc10872025c1918daf0126358c02f858d0b12019c41388290fae1edc10c821d04620a2c14a8d79194a03cca05814c812f024c6b180611b8216342c48d99046608643e987db017a025c6d940bd9b32024c6b182330b1a162410c87d30f92048466781fd1a963a0c0308dc10fb2215405e865f1b9d07f62c6858705f607f2090c0611b8236642c685890126358c11982190fb2215405e8dcf0fa61e8463b8155024236cc22584eb09e61ab46d783c91a52061c0c98d0b190a00d418d8253049e35e46e88d4a863716342c480931ac608cc10c87d7009601846e0804501b20cc46dd414784a602ba090c58d0b12024c6b182190fa61f6c0308dc1012f162c2c388da812701846e08c770b16161c193832d066a366404981551a0a36cc21c83f3104e1fdc05e8dcf012e169c6a84097864e3664196833518ee024c6828db3065e36bc6a58239012e0f24694409780be064c64280031b75024e1978daf064e366419a832d00c2370474180931106025c6d980bd1b9e092422583c7079235e4694815701f2011205ec5890b0e1be412084410bc1025e03083271d06333c6cc8dc10b16161c21c83f3104e20a43e787b7017a56646a54093999e366463b85870f5e1f2405e8d4b03d20c6c36b86b9009e333c6e095111a1633b404b81a480cf162c2c383f280c331dc0338d2900c213b42738d390d5a024c6cc406180ce34a40308ccf0b1a16246d983f502420c9c6b184f104321f4c3d7968701fa54c2090c74300ce34a40308ccf0b1a16246cc8121028e358c10c87d30f5e57c4af38d0a824331dc11982410472358c6e78d4b065a0cd40904743822654c2278c2311af21c446e943f580c2333c02f858d0b1616242c382f51d060c9c6b181230f5a1ecc3e88825043201ac1f9406798ee0fd46e780091af213c441480671b6613b42738d390d5a36641e38dae89e301843a18cce87eb0fd40308ccf09e236cc03388290e871edc3a18ced1a151d0e02f94f489e331dc2c6858909da139c69c8d99048208646b1832d066a1ae21fac061199e017c3e987af19da0536a7a8d0a80cf162c2c38cab1b75018663b858d0b1616242c3806100ce34a46e3814d032613bc6b18c851b66086423f87d30fb60fd2030c0611b3231dc1198d63029b0cb419a84f0828f0cbc049c3c91b5d019e0308d9918ee0f2410d8dae80c331dc69a405f98ee017c694814902a2053c0a18ccf1b82366469a8ce880bf0184033858d0b12017c6e0814d028e054c6678ce91b32061c18f83270652342c6b182190fa61e8463b81931b8e321404895fb1a0a36ca02fc09319d20504667806100be01642c6858b030e064c6e38d0b190a041404887790f3e57ec2778db28e83064c6424247830e342a049c05f00b2019c2c6858b0b12091c652958301fa043c0858d0b199e024c0a5877d1b321f4c19384178432358a123c0f12b0601a4033813f0b1a162c2c4802d004a278408580d10516333c24b814b1b320c9c1948d63042e1f6441084171b6e11144e682468e6346fc80181c91e511c9615396608e4700b4aea471b8b9e58ea2b4c56912dd02aea2c92d129250196075843f150e4f92006c04904720bec4e9849500ca1ecc00680aa8e17391c71481af1cb91c1e1d3825b070a5e122aec3af08aa15740ba92a90d261a1c346869510b51b560c9848c8d970e44c108667a812496231fc65b0c823df49f345d980363f14bf84461878e0a0222ccd3d12be099ca55865d076e11840bb979f0061115e22b84590ef1172e3c195b68b871564c2342bbad4e088c96f82ba8b7b505419b459788b6263215cc55f057101ee03d8bc10cb22f2c925859717a516e626e8cde8b571b14bfc45a9adea0a422cfd79919fe067a2cdc6bd2af650d22b5c523008915a697b943086cb5a0459985690d7a2a8ca1a88b910d615ac59a86590ede0d9459486e3026216a4592859b2a8e5fe4595459b90d621142b58b350ede1cac2b4968116661af41b286db16521b8c28a85270dfe3c441a1859b0b9e134c35b86a928560c5c6a8859e8b535fc49bf82530b9e0b4c37d8515283115ae2b4968116661af45948565286223149b69435154515862a491b486cb15a458d83490ac22cac1b28b350ede5a0459983910cb22ca437185e5164a5fc49bf982d0582173c5939821109222b40e7881b1cfa1d522b0c56906ca2cd43a18b33156215ac58d8b290dc65824a1d8b2524b222e443592570a2a16a21b2c56916360d243608b290b562cac94c8365164e60bc59285610cc2392ca1488c90b9e2cb443f9849039e1bd4c2085b7a83e59021b2c5ab165615a45949299164e158433088c526da5a041b28b328b5716acb408b328b572ca42ab856916360d2436086e30722) (ReplayFast.packedGroup 6 0x222a090cddb1439044697d82bc820b03cc67d41018c82122a07fcb7b176e173459d40fd880211e494840f5801215ea05ed1a323ea1be48ff4097952a198a049c1c3237d023e34d8d1c80d7072c0e68ec280c30a9c935400d889a135a001c1ef1f1d000600680d900024764001900f00c23b6c28291cf011e3cccae7962d00d5023e090800c80d7016c0d1400d801a0186001900f00b6368c7d0400d80024764001900f00b63e8407f8049001a57ac8e9400d8006403c02d8fa101fe050408f87b710821ecc415800123b214148e78edb1bae01ac290800d218a01848ce978f047a08cc2239175229a12b40af829f0cd90186035822d02c601848f1823f22ea03e458791c923a63fb48ef406182c6000c807805b1f4203fc0a0844723a627040f38f331d0e21448ef400d83ae00048ec8003201e14148e78edb1a6e069c0d884b320c6470c03090ec8003000486280bd0006403c02d8fa1009234dc0d381b120c6470c2ea800b011e399c00090c50006403c8e981b323c234dc2188437239e572c8e440018006403c02d8fa1028200dc02481650aea474c8f091df2ee206fc0e580f120c6470cac881892c8e17541598e87092e002c8a680e708f6000411892e1239210c421f91cf23c64d9cb05919d22361c34006408f846208f48a683212339016e8e9808f00b615d4001900f0126418c0df91e0811f476421e809320c6477c0478e8708f6039c09240619a060acc030800a8127061c02d408f8326016e86280bd23be016c743858509de472452291d3086e58045f5405b80b6431400181a7201d016e0c690628007023c02d90c5000647840d695e720c5023e02d80030afd016e001805b0af50186118914c80b7477c00191e119da418c8e98dd72b0603f4088805b2392326419981c52385016eb428fa10006478429684750a96071443391c30f620c8c08f814b2339000e001857500c2016c74380e723a5016e030808f00b6473a047d62d02423cca02dc08f2392000c02d919d020a064c8318fa123b2477c0a98abb23a5023e001805b233a0414030819320c63e848ec808f22ea54443db884102ae474c070962f1e66478c2258cf4811f03b48e94061a3b2000c0308e87032604148318fa10202016c8ce8153011e473c02684330f3208f411c809322ea446c8e483f705cd023e08290630202000c07a805b233a054c0ab962d012e14a43cc822d048227748f1406180b646748ec8153020a418c0018157012e04f4b4280fd1f42474c03084772392023c049879880b70c8c8e1805b1e6604140e09062824303848e9410599da000a02dc00301e2375c36c86db19da418cac19685005627847d08327051645342ba91d92a221eb43e889631c5e446a001d0c5029a04848e790c5017a46740a7816123b2025c0fe84b32b9653bcb4291c923a63a1c082805b000507f60b091d9012e431405e85292d0a04120b0c121239e579c8318445218a06a4a9887231e65048686281612bce418c090919d035206aca988f332386009406283d3001504860b095e720c604848624161ad0a476421990c5009a02f4082814db11a418c090c1ab0646470a082cfa1020a4762049d19d0472024a082d0c5006e46740a88319233a08cc8a6832f1255024e049911a817b03ac8e94097887a474a049d19d046609048a689b323c5023e02685292b96473a033c5a530d501862e994f480bf21d4afa403b805e276201ac08f1b8200ec6d9805f00ce00d45b0405f80be024c04e8dbb006a34a4075806119d201240c680ef199e06c40d980cf1b5e372c15982a92b9e358c6bc8db7046210c4733409380c233a401a814d1a51017e01a8d2900c233a40d38d0a806b00ec6d9808f1b8211240308ce90092017c2c6858b02ca024c6858105012e321401a80910ef21eb40908ca501e2011405e94f5199d048603081bb19d102f62c5858d00c233a40498d0b020a025c6428035009202443be87d31b76039c01d8db3011e3704224805f010208b43c980bd087e373a04bc0970326333a04bc08f1b82371c07a806119d2024c68581050092017c2c6858b006e047c2e587b7011a204c2ba8dcb2c32325a049c1fd011e370401d8db31b8e01846748187199e03fc0b284491b76012402f858d0b12039c428811f194a1eb407895910fa20114145822d042e1e646b1843f1d1e373a047c06119d20484694808f01fe04141238cce811f048469482191b7610f40308ce9009216342c58161043a342c04b8ca50126212c3bc808f03f9025e6dd81211a52058410e8d0b012e333c02f81892c8e321424b8dc701ce10f4480421d812e333c21e95da812f086421e805f012e0d6210cc037006a1d046674161824234a46dd806119d2058465281bb1a16371c02f8187199e21440fec189190905860308ce90a0605846e541219b7610f40308ce90242333c0fe81b31b9507f60308ce901fe06bc6528161263d04866dd806119d2069c0d781b31a1632946e58dc7031a32140908161807636cc0308ce90a0a572c6db412180c233a40d88daf034e342c0d78ca50baa35e40d980eb087a017c34686030c121a1c01a847b02420f4c41688211082132434f81610a3e12ac37e886b106905862c585890a0a106201dcdbb0076162c2c38caa807700ec21b8dba829b06bc65240bd8b1a16240b084d7082d00ee05e8d291052)))) (q (q (ReplayFast.packedGroup 6 0x2f9241fd681179520d6b408b70905f5a044de482bad0226e2414d68118c1209eb408bd2904b5a0461e4821ad02317240fd68118dd204eb408b6290235a0463a480fad022d1a404d68116cd201eb408c488fff5a0462847f7ad022fa23f7d68118e51f86b408c348fbf5a0460b47dbad022c623ebd681123d1f4eb40891a8f9f5a0461347cdad0231923e4d68117511f1eb408b8e8f7b5a045ca47bbad022afa3dcd68117411edeb408b3a8f6b5a0460347a7ad022dea3d2d681176d1e7eb408c0e8f3b5a044f64795ad022b823c9d68115591e0eb408b048f035a0457d477dad022bba3bdd68115a11dd6b408b108ed35a0462b4761ad022d6a3add68117351d66b408c4288cb5a045ed42f381ca4c52039c07305e211941bf846908d60bcc018475786465a147414755ad025b9a3a5d68129b91d2617697248e8703d49bb42fd85fa354a3a0c659043a094cc27439b94160e6a39fc76f2ad51c8e4d18d148e2341cc488906a8db3194426146ad8db604c402784fc842f5a0410b469f891a19043bd96c90a4e128a346c2231cb51a1e6629530869f190432d93e7069e18fa1e7d2810ea50e163298384803b18ec00e43c5809a0124289431186220f141e783c907a645b2336c3ad074a2dca245c2f109160dfa334c3ad074a2f9a333d61b2c12185cb154663a17e0f4c8cc465f913a0bbc176840e88430bb4147826f084248f2187c5890c960c3a304c5cf0ba2260a301c22300a9112627c81a509ee137c224452f870614ba300c6c110de525a2fed70516ad17d60ad85a481eb160470480f51da517ce7198e648bc3357473f91a68bbf0e9c40894b08bb355bc0e7434783b20d1c1eb427f83f249a4b88827e8ba715942af829e870b0e1436f92fd118a49bca2788c925a60b0ca6985cd83523e522e5c3491ca1169e4c183648b4b50542c6d685033905769528752812302440ae456f8ade309c2af8c34897b1cbc175837d0c3218843158c2f09790db61d9817506d909d694e9488822b1adc176811504e9162e1078d928ad7013c15f812f02521b5c018804f07fa13d4aca856a8aff0e1c35e87270bfa4a84a7c452d82ea0e1c2ac8be3116653e4300852c8abb507cab185c68a5b17fc3c843cf86860e041e783108a530d245ca45219b0235ba28fc3f900610f1618890ad078a0f2c8af4503837e070c76644f38cba19f47e983f089e356d41518437886e53ba275c57d0e22160226dc32719d510de6808f7885f73c8c75982fb1e01029e33480a686ef0e1c010433f86fe06441bb42318cd619c43164141840603f4022411d8b0a04c417284db0d0223846e692bb02ce011406c8f9b25920c8c27582f50e5e59ec0fe832109ce137c26e85810ae2196c7e68d572baa047419f8000823b002c6488d7721aa3ddc7f18231086e050408e44eb89b61a046a6948a89b704c417297fd09b60df413388e70335136e17292bb0b0a059cbfe817b034a239cb6c96c9059d1326264803089af061c4bd824d2575132601d9476896f2c5c1618b64895b1cbc14d848b84da00c223bc24b29910fbe1a8835300890476024803702390f061e083ee8893519c687444790ba563a222c1310c82100c6a28bed016a013a21cc55b1c9510ce0bf807288635f242ec40e381c657b220fc3491711106e5b380c3186910660e681cb1d99105e70883be87ef50ec7e543f59dc607247e443f395522bf21f8c6111c990f1e8fb81c91e6d0bf6c4e910d05fa46621cfc3f909f908f68ed8fb305f246c2119c23d046644fa093c31b024e30221accb6516ae2cf45a8938b16cd0cc6313861d09710cb61ae856317ed0c6e2b2835c85cf1994173894286330dcc64a42e78be617d41f242b987e211ec70f8e39035e394a14fc9d50aa60a7c2c082b9057a30e215cd681138e275432d829f0aa616040ef81dd094230dc3618c3f075a192c37282b8857b107c11083e4853f1dd44e38c3f075a1ddc61d86bd0dbe0af461c829f1692194c15c42bd8eea271c61f83ad0eee30ec35e86df0c960ae6bbc8294853f5d4c14f8775138e30fc3bb9733186e30ec36f835d0d960594098896905c62f1421a83870ccd0a7e4ea85530eea271c500845b0d9e2b2c69e83ed24a62f141c3950d2ea6173c6148c36852b0a542af856515e50a56583855915f901c6038837c848f1b9c26a942d11661cfc2fc85ff282508e60b581d0846b0d0c380421d8ede5fc2104ce8f04120cf210cc25328320b4a03dc8950de615b410e8453112e612c1d0807b169e0d942e1817510c24984a278aac80f708d4379984b074219642a9856d112e22540618239179601ec26a8be5048e2dc41a482191a065b6c1cf8ab10f1a3c72123c5530ada225c11a86f330960e8411c8bcb09aa196444a82e3043204c45e584d50aa60b046448ad105a6096407b81df2fe6216210cc67f15a218bc31e893b0b0e086211cc659047228cc14e97290706134c4a58b8e84731574317825f02ea1354bd48858846b1bccc2583a10aa615b444b821d112a307c5a38bc109aa097c542838515dd087644a835d09aa225c5fa8b3b2e522eda10ccbdb16b65ca46154217873e2ac400041fd8db6337c74141ef832232520f3c0d50cb630ba010c63708a600820d6c38509b505963a682b882c30e1cc13414d85d2106a082c4b7020903f636b80fc814f029405341258ede) (ReplayFast.packedGroup 6 0x2f247188125109631049e088b3252e13345e48021189e2be4517864b188e0ab49f580411cf630ea010c76f004104962668bc9070e212a010c895169a00842668bc910960e1c000818b145604941098c3b053a3072010c76f099a2f24425838714561bcc44a937b169a154c2158c3b053a008439f8c1c80432d342668bc9074a212c1c38a2b00420a741ae834f1839133603c8c4f099a5dec1d6884b1ed625a4623864b0dca5de457c44cd80f2313c2668b4d09ca2be403c8c4f10965fdc1a1839305861c52272cb4d00f2313c266884b00825a3457c44cd8ba6624c37443b18dae0ec2254c6d509ed01463b78050890342947fa81b122f111867cd933f16e902e61be81a304da02e2221c05b0af5102e29382ce86d333c4651411d872e04721aac90321da0dfa192c3a906490d361c98391156d0c96a1a839305864e8218ec7a5063a2ee4192835485d30c745dc842f064a1e94174852b1326265c5b48a8106ba1b9c2b296b3118e2314466886b26da206c39e82e7176a0d2492b9821069a2ecc0ae84410a9608fc0ed84a886ab0d741aa96b2864b0ba439687a50d7a1b145da832516d10d56462936d286a2b0a174c31d17721e945d782e7176a157c2b48ac282570ba4095431d8de60d545d8876f05ce2ed43d293132cee2eac5d7831d06ba22ec41b8369112a0d921b4cbef0bb10d563b787a50e42161c31886f3262659dc5d58baf1e2e0d5445d889506ca499c56143558f4a0b9c5da831d92de2b0a140c131081508d63e68281172e058c5ea8387046a0c7463182e3026230fc371835518b24f0445c88b310d64a5c28e843518be173c32b82210dea5434b2085c90bfa089cb89816b06d21a9c22198030b2603dcbbb4369826250f435685790a4e31fc5334355863a318c1408b97187e1b8c09887cd0d7a2c1c4b788b910d60d5c1aa8ee9284e50f21abc6db16865aacb1d4355863a100463187cd05022e5c583896f11664a5c45d87e302c62f5412d8445181604c41c381f504060a1c1f280a9033a05ac1b4431d8eee08d6583835705820b0c5ab865d063a318c1aa867b0bfa18f462c85d104690d561408b970f9a058c5ea838700022c1c18e8c6312de22e443586bd06ae0b0c5ab82c105c6173c11a8c592ea6317c37086fb0dfa14541a183d306aa58a418b8199032a42421aac281287a2e5a11ac281172e1f340b18bd5070e2c1c18e8c6312de22e443588bb26b21af431c82e3185216741f681f5026250f418b851504690c761408b970f9a2c1c1ab82c316ae197417183550e2e2f1c2e7831c86af0d5c62f8281172e0b8c3e6846118c60d5438b85cf0bda0c7618e8c5888c3058c5ea8281172e1b6c3e686bd12de1b8427188b903ea21ac230834324ea1bf438d8c5888c31f3435e816317aa138c0fa82810b622e5a1abc281172e0b8c0b18bd50f9a0d5c631896f001622fc40d84610d7a14ec27144618b6a1f340b18bd5070e0a045cb834306a60f541d18b570bfa17a416743578bce1c5a0b1cb0702c62d5c12c82c30f9a0e4c31c8281172e0e5c1d482e5062625bc4ad8c6285032c1c01ec4cd11664a5c01e989f17a909ee12d8639072211844c4403d899a22e43fd88bb0fc6058c5ab9695007a31620b1d643072e2e5c58384cd11761f8cb218397172e2c1c26688b90ff625a462f803d0f9a31646d6827b18c500f658387cd0c7a00f4631896f117221ac0b18c3f0dc660842e7965c82c72c1c3e68c6312de22e443583490c720e4436282f503ea5664180830705aa1a4408d92570a2a058c7b38b57076e545c19c416385ea566458387cd18c625bc45f881b06920e4412695a106be058c14084e516ad0a0669980d32712575c275403d960e0bd4266803d05020d5cacc8b570dde0bac27f94aa84f72c1c26688b90ff622cc94b88bb0fc61f3462c870d04f612045ea470d83f20e4412d955b142e2622266d2790f99120645d87e305022d5cb5394ab02f612021abc8bb0fc60a041db8b5684f72c1c62c81f90f9a0e4436282f5041a5664266835707421c345ea83b704f62d5a386c7cd0d8a5d1a140c7cd0c720e44161969504b2316471182808b2f165c22c45099cde15dc284902f1dda40c2284c70d245e142490a470d9dda517a0c9d02713b6406a02dc193026206540c384ef00b6236c29183e5123612342bc891d049e29143868912923b15e4340491b8af200245ba968a80b715e402d491984c2236a489ccdd0f2924460988216824f049c46e41c98d9a1b5c2e240238392008a481c267288523f694c95d727de586a47cd5311aa200b43138bde91ef11340b3804491eb346469d81ab1bb923c61c38e188817080420548ed888650f21efc91d07be4182475ca1d03226182294d6810a5115beb40856e83075a040c14359ad020d6220dd681083501eeb40807a81ff5a0407f48e5ad023c62471d68127a1237eb408a1891bb5a044e348dbad022ac246cd6812b4d235eb4098a691ab5a0493f48d1ad025ee2467d6812dc922f6b4093c6916f5a049e548b1ad022a32457d681152122b6b40898691335a0452a4897ad022942447d68118d9222eb408950910f5a044f84883ad022d52437d68116bd21b6b408b2090cb5a045a74861ad022f0242fd681183d216eb408b8690b35a046344855ad022c52429d68118252146b408c3090975a046264843ad02)) (q (ReplayFast.packedGroup 6 0x3d042038abb03324112083c019075a157c09b81070036081c00a93c11166493ca5796b315f1081e201848d0b8202dc24241378abe18dc2a485e52602393c01093310dda2bda083c55f075a0064b498721158623cc1ae86e72d66091c26a88c7118a233417387fb108a21ac991936d10362b7c4b393c10d7a53e400a85fb0bfe226c29c810702d607f414e8397026d07f6c1092570692173c22083d707aa59740ed823f03ea1e6418341e1917e2334939403b80f20b9c0f0805107421dbc10b803b00321bcc4a5937b09a6154c0fe83770bca2b1a0fec31d06ba14b456f41e18ede1964bf881d1002a1dbc32c937f0b9e5fc43a0801918520fb434f976f0919074632284030d3e239c246403b842600ea0a6c16b0cbd00ee01d803f85ce2c0a01dc76f112a2a9402883b91592097c379931315ce0e8400c8721042e0b8c4a584d315e61b8c2bf869500762b64702979124b100ee32c876f0e561d0410e97e105a6086407b84e919dd006600c8079029a00ec7038381003200fc09bc88103fa51c201fc14d003200ec0b1839305ce2c0c70383812c860eb45528ef3118e21ac36f86bd03a21bf409b803e83a3053400c803b2ff6381a09bc2e5161500fe0a6839305ce00ec58186bd0032058c70383812c860eb455286531f7a14542e7817702f605ac77988c9106e4b4c01f86df0db623fc09b867505a603640e88ae707122c04a6880152c760804264413787020e4c0a6803b1c0e0064172816305ce2c0c36f803f2c86173c09b816b075a2a9477988c9106e4b4c36d88ff03c203640e88ae71b56196c33e863d026211220e8c65303a107861c08393029a00ec703801905ca058c1738b030dbe00fcb2185cf026e05ac1d68aa51de6232441b92d30ca6255447f940b008a1f540f08ae703a3159c0e880c307a2076412e829883c33a5447697d6826f05ac55281d703be15dcac884d703a20b4cb338ae6807f05341c982e700762c0c00c81630dbe1af470382e5070204740ef964308c20eb455288811de6061c26b88c728b60b4c435834324c61a0201dc393007600fc0f082070d52006401d8391072600fc56086db026e2bc4397838102625fdc088946515c615e466f854914823a72103c03b07260b9c01f8b170d7a04dc5788391158200641c0894f09a60304088816b0a6e2b8a0f0cafd00760e4c173803f162e1af409b8af100321d14bfc8ae2807f04dc00c839107261bcc3b79313007e2ad209bc03b026e15541224137807600641c88393026e01e4560413780320b9424b803b029a0e4c09b94b900a20d54557857107524d2a09bc03b05ce00641c9813707722c5a09bc01905ca00ec24b824509aa11540a6839107260e1c1c087210d7a1b8c9c5964307721d5c55796a90ae22b8c0618cb51d9e04dc0988b0b03fa11141ee8eb3040e220424a81e102d61eb4ac7879b0f55091600c839300f22bf201dc0190e5e0e04390824502d600ec2ad865108aa0b8483c88c5268e4c8c39b958f0a72134c1a78257069a1b6c9648cdf2fed0b8622a855b0d1e615429c403b85ce006401d86e70dbe133201dc2e12d620064122817702f60b9c3978391072623149b6803b00821af4c418ab31a022b2c135851e80770064122816b02f60b9c0a68393075a0b94463886b11924d643a6838102625fdc58583dd06860a54980946f0e6e1cd401d85150a461bfc1f783e515be02dc0d2403b83ea04c436d943d09260fb401d82811c350b8600c874d05ce05341c88393156a2bb435e855f28624c044638ad510d604c4bfb83430ae21bfc28a977307310916122801907220e4c1c0964305d60df41d6837904ae18ac1cd8ab515424cacc118ab311921fb418a80150b0e200a122c019070254bc175837d06f20e0400c964305d60b8435e862b0c4218641c983ad07220e6c5508ef30abe2324980935915664fcc56596ef016e0c5400a83f907fe25044a4842710ea0914448439b80320e040fec72f026204240fe42e187260b9c1c8838100822aac2af948f26022b7c9f994de853b2ae42a48ab283d705dcb4c414d80320e04130401980320e1c1c98ad311b60e041cd87370e6a053456495470a2a04c41739299159e2b141d6865105c23ef20a6c1310a920c741738acf1dfe2b1c0a6855729025ff41a181f502222b1432886611c96232446385cf26b221ac96a86ff002a145414e411182620534bfe8b0b0c82196c9f9976b25e6537c05b83ff03d601142938110873700641c3839315a6236c34c8acf1dfe2b1c35e8e0115924a6426e8885158a0eb4bd8947b1bda0c74a12831485c30d0c74140198ede014439588db0db60e4c1c383810cb22b1c2d8831d0c821d041cd937f043a2b242e794c905c236343ae8ac5177e21240e7801907ca4a1a2d8c393070e084c564838707262b1c2ac88db27161a646f8459587520d92179c27705e5019e34080670cfd08be35e822e8a0704f4016963685132db406841c584ee0a220e1c1c31dc6071479b41c3839a070c83243f59bca140c1fa453b8a3a412c77c81c321dd14766b68dbc89cb3d8ca47442b8ede165213dd279117622e445987e30ff64a5c13d955a871720c4462838b19822004939434f8d261a3c974429d8e8e13da092d27900810086092884b15f2008462784cd179228445a68e310c965d4c623412590962be40108c4f099a) (q (ReplayFast.packedGroup 6 0x4c41708269018e2d0c1a886d70b66597422583e52d4e339c0108207182a204400c819d0272179463140c78262081c31e865d0402080c0a0828105a219f44e480c70d590a0615f856b0d5e026c052819c828307740ef814084f709a4170834f102200641408be705ea1b1416b953f11721fec14382d503ea09ec58b42d58dae59742d9844b0be20f9401d95532ec60a4a143c6d7023604bc094830503ea5a9cb2e85b30cee11e41fe81df0062031e0638c7a84d3204400c828117ce2a6463593c104d201041568b1684d3204463582e1069e0a045f3803b074a1b0c12d813100324f0445f881b11664a5c45c884511761f8c9ac98452cf205ac34b82d50d2209a418b81f50b420a1c1f680a91abe50f2134c13102d60d5432e834306120f541eb96a70582075c0d3819d04d2190405a8949090e1ab2134c65d1ef20d6c13495c524910d6e01081310db6197402784930d5a21dc28a85730cce0f8c612850e86ab067c2148e82869f204431b8631182a081c63542e185023e645b2881100322f9c01d84b70c720f34a48881700820f54098834305c20d360fa8b4285c318e400c84e31ece1a2c6d387dc85032044397828102c600649458397006a318c01d80210c72590c5b284b70ab2179449d9173182a24dc61942818ae620440b180192fee51941dd83970686137c084817b2c86520c02784b707420a04c698c6a82c7204400c88e5069a2d94b21803b16b222cc9b088bb26b218e4a55817f02c6063c0bd8177076e01041a7881111ca0b8463585a107da29d427b95311bd10d3e0fa81f92d4e0fa4635434d9022239400c834d046a624c619803b29264d045ac434d8516010440888e5003200ec25b825916b21dac45981f926c231ac170c811040e3054c0d8020857718acbda42b9aa8e15d43a141218bea0ae40904075ab3e4ea403a829d9bde161214cc96f00750a4e1c68dd4851f0064000425d84a6112c1f24247a9f61ea42548584848b5e9c2f88fcc844338243f68430842b0d1418141ed84324dfa0f2c259062504de16b834928060f5caf88302820329fc73a8ed8807f0f1c809403b807614ac00c803f075a04dc0ed821503da4a640f288c7118a2334435936d10364f0408083d5002a1b7c92c942915aa23bc479822083cb0eb43df96b315c9040601d801927820054a1481010e7618dc1738ade820300ec362810115f2181455b41018d0a1a2401f83ad003200ec9e0801528524a6408082e703c9040601d8137003200fc10a83ad24e6231c422830d2a8e1454292894524da0402110c6510d7a3ef437e8ef524b208fc03188670a9507b601d803f026e08540ec81db075a14ac00c81ed0d7a0d2c1a494af118a4db492c94b51daa152c433929928522b5455988ef11e639ec3cb876d15b907b601d803f042a0eb400c81ed0d521b743a988c526da4f0400a92992852088457c8ae506ba149432884c328ca2ada110c019007e0eb401d8137042a07b436e8753118a4db49e0801528524a64463884506861bbc56f81e50c6e5fdcaa3873b020214543448945093507b601d803f042a13740f642158aa64fec55441ed83da00ec01f83ad0e5a49f410a826128a605fc039836f0d721b3457c86e703c9085601f83ad042e1ddc567838b008107b601d803f075a00644a7835b24fa1514554816b24da1814567413f82724a2209bc03b09ba00fc01d927d15520b9c09b83ad0426006409f81ed02d649b40808acf0e0622ca0f6c72d251215142a0862b0c3e11ac234835b051e554c10b86b90aee1b5c85c819f03420efc0948f790576103a09fc03f007649f455482e7026e0eb400c817f00e60edc65c88230d761b5c76b88c4826f00fc1d6803b00321aa436e927d15521d4c1e788cd0582206c1eb81372512151430f86ef0ea623149b68019027e040418681e50692336a0f2caed15be1b64020413f8716079409f804083cb006492c8ab3027f199caa34101a78200540809259159d04de36e8753118a4db49e0801502d605fc936810124b21bbc5674101a8522b0a01fc03b042600fc1738b16807f040401d821325322bc401f8ae308a2302c57e856309ba1cb400c872124b222ec45c883710fe21ac09b8b1308266124326970b11521e1c00a84ab0b9e0a4c36b965d01762abc35c81ed09e63684b3941378dc6158c73d8ac13042173cb20950d080e1c7455741018076084c01f8ae318164a6457880190e421bbc58b86bd24b222ec45c886b0dea21fc41b8b170d36114457e85631246249c589841330921934b8588a90f0e279c2558015094e173c2eb829303ca02ecb2e9291155e085420084f30fa20b3c09f8784807f006401d8213285200549e088bb10fe2bf494c8af10036610458b83ed283e61246148b130b9e5e9201dc03b020208d457996b3118a4db400c93c1002a081c70294f9007d041ea5583b72c86063c0bd842d0446124a080c03b020e2bf400c81010bca2b8a080c03b052a041c00c801b0c82081c58b831529f222cc1b38ad302020ea42cb8aae820300ec0838019052a081c18a801b162e53e4459836715a622fc40d93611172211445d883715fa1b8c00a84d512ce04041f683ff1852173c2e88b130cae600c37a89690442171c16980b70b25040632080b515fa0a54979848d02022bc42b8845901ae113c96e8aaf2b1e030c6cd94691e5e) (ReplayFast.packedGroup 6 0x1a0217bc44d06d203dc12982f686d306443b786592fe20da468743cf8ede244202bcf7900ad008e01183ce85f7554c52042a5aaa627ea123d6d9033908760d294ef1b3d07c630b81051c1107467a78d2b21c906e607e86a681f3056c36d83331aa1014e3a0984f043a1dbc028872b003653246c681b905a603dc07c858503a253ec7b2848d0de2139c2768c99130207c402941b9843a1d0402894c91b1a613c3b7872b0c82006c6ad845d2d1e06e40e8824683731bc415241b79142384c0e082fa804706e40118ec5036e3f5a1e8c2c119fa0f44b61440b995a29e423d8cfd07a2198a1e7c3cf1bb1100e53d935119c11006b59802081633244385890f08f621a405843ff8ae61374b0d928908d65b6470443fd9cf64b8a1fbcf9b07ee195c0bf841687ef14942918fcd0cba0f8e0bf83be800f001c48290b4879f1f9c70543c98d7a1b0441a43c7aaa60f0e46d8d9e8437114c24141c7b0c2345c1e14007829e0514003814b1a7e3f8410d8f74807f00fc20c8f59038e40c2035c73100d640340e38f2e878756147ea41cd877e0cbcbe041b9804606e40e68eba805b00b4ac143bd9aca3e2a1dccbc317ee2e243f0825b0c76186a143cd2f050e06bc79e847f1e950a1e1439026873f554c2a341678b0a362c0b3868107370b9c3c64393866e0a9c4da430186921fec43583010d22495a1c8d36d05310e36018841d097e163c06740fd81fa18f423c8045301e092c33e438b8c82165a1c3ca052b324de21bcc38112310dde35e86c500810dbe3a28216828f07740ef865b0942051c3538fde828f196c25081470d4e3b1a1b3cd3127ee10121add4190cba16140ee84a125f615ec6fe84f704063de4a8b935b080a3f4404494c9054e13fc0d188932aa610b4a3241ed83da5fc21aac6c10d7a21b21a8cdab251a5bba1a7cb5d03f22c8a092c96f02490cd6b8786d0865b157c2ac8b50861301fca0a42f3871e21b2166ce070f790ad62ad8e2085570bac2104265ad3a0fda0abc26502ad072e00c93b68047072c01141eb872e07aa144c4df073d045608a841084eb1d342e9421d8cb2087207ec08701f908961da822484871b9c6384205803253e20f4c25511ed0016002870883370bac3894157804e5e7a09bc6290975042eaf183a506924e7409b852f07aa08dc3d981db0fe20b32029c62700a655544c040c58e4e135413a40618dbe1b9c010405d846e0bca02cc7f72956202202bd5530341013617a8216800f053c0a990ea800b013415a8327009a001403082b5000e530c1978cea800f01340028061056a0acc0038cea809b001402694c30096425c002804d24d644fc1e5804b056a01648a8404d800a0ad4003804b009a45446b88005212e0f2c8ae913f0cea0aaa026c04b009a425c154805d227d013600282b5000f03c40ab8288800b012c24b832d000e03148299157009a015c8a882a9227e001402ec04b056a01661e983232289001602580c5009a125c9fd8007065a414c8ab8057009202ec84b81d30f821f1493788cd000a22644d281612de2296a002c04b02ea0014417405780960e9441781ab212e0016002801922950016002805700b201740258195032e3e1c8ad89011cd50136026804b018a454c25a832d20a6001c9fd810b22a2066c1d781751279066e1b283b524722712085c00708560efa062c2b5065e001c19693fb056a0c9c19a87652d0a042c5a1819b04520714062419b856a5a140cd8a5b131e07a44e2419b8092012c026819b039e267c4d2864b09aa10520cdc3b320ce384c0ba8970818b0ad4b42832702162d0c003832d018a56d4aa9819a818b0ad419380c483d305d4450410b856a0cd419381e90486042c10280cb0452566436d8ceb056a01340ab83bd0c2a37e4b0583c2840b0ad4085832719d6071607889e12b05042e12180f3054e0b4a062c2a719d5001e19694ab018a125c15a800500ae016402e804b069e56d41978e6b000e455c0ca8f871202456a003c2b5069e56d406283710e5e0cb4025804d22a639ac2578309010201fc079913f0646012c82982b5000e451409e802b02163e1c10281c521f1081660282048613012c84b82b5019e00941919531228a0c2433a8582869f0cb40258351069e454484b83cb079244fc8a280f329c10d4607880cf00520094175848a869f0d3c26d82b4869f03ccbbb40c5865a031407894ab09790316196804b069e0334b6682b3018a425c8a583d1227d0d3e15a832d268a12f419180f3154d0cb615a810f19da54c42be430987a644fa082c10505550c164da95e70781064e143819285d31594196421185d203e4291821085d315e4be482e18a460f9216ad64311b50a1e45a847f08ea38fa140c755104d060e0c1838305d109ee37a85c684d30c340b1425d859e148c2c242038cba1a7cbf8937f04ba197434f97f10b0a0ffc205412b90220064059812b0d761b0c4728c6b0c7a031c10380210b66305420085e5094608d42939546825719741a783610cd2204400c873b11664a5c09582d7008200ec43c8b4b02d608d4aa385270a460b3c333412b902200641a7873b11664a5c1638b16816709a436b820705c21974ba9827b008204c417180c72d4e2d0cb2e85b32ffa0d441a98677089611e41f282031ef2064405983e90926013c09585730cce34e419488f9184a2bfa101c27b0082))))) (q (q (q (ReplayFast.packedGroup 6 0x211446488370ca215cc2bb85532532214c45788b108a2129c1d680a101e21294255843d01f2551c020837907ae054c1a292ee81f310f445888af000e008442287fb0aa6054439981af25de213428995470f5e1a2434b84d900820de408f821481e34a6400380130eee15dc2b980612f3a232441b88c7108a214c0508021080e237c282865701e248f407d40f1800e0eb4228979d11961f0c2a992990a5620e40e981d50e6605ac426961b0fea11a4235854d2d22035c6ab8291065e3cda050c3ad08a2008432880610aa61cb407890e9244247cc07c840711be127432b923d04f63d4c3388a71014103c632884a708a20084030852b00f207642a6886701e203e69ff851081e30eb445888af0042018420388df0812195c91e8d570f2e204c07d820f058a230a03cd0df08f611d472c90d129de507c77b406f89ba01bcb0d84691da606547cf4073800e03c447e4013800e01cc08a807900e6048c07c8179061a4a6401695470a4e54c434093f104ba004a091c0070aee0ae207cc073000e03e408ac5732a8d03e618680070e5a00b407c8c95037a3de40f883bf034206742a282b305c60c2c72b40f9a5321cb4b42819d29de0f0407c858481b343cc6c1907f034e3de42c6903280e70b9c06c817f2c3600b408a80d900f23b4c235861702fe01cc1d0806f000e4a64396802d0aee3a5412382c11f0a0414b428ddf076e107c09183491645048e016812b04b251ac3f4936d05320d243e440d980f2001c10b95530aee0364b0d81a108d65b6474a40d9aaa6236c016812b253205ac09180d90516030c1df862521da3ca2095c03b0fb5048e016929902d6036403c81230fbe1f243fb88090c761144393825b313e5434406970b0fdd048e016929902d60364003853d042e1ddc05988db00f2302c35e873b11664a5c0959451063a048c5e6412b8cda513c5b9412388a21b8c94b87210e5a00b4a2883650d9619742d386092e122f7412b863d0c5903661dc8af080f30b9c06c9547005a048c4088c1504d2010431b866917ce04ac03c412381b2551c2e7802d02460d743ff8afd17221b2c06d86dd0dc231141d88c4a8247173c94c802d0dc6048c14c803b117622e445992d310fe21ac94b98211712524c4548b2317462304a74816b0cda21e45b941238dc6173c3f087db0f926084aa888ab111e21fc2f188a90fdd036626e85cf0e5a00b428a8525022a03641ae87ff15fa18dc39486d10dba36845c840d9805a149408a85150b9e1b8c06c87db0246203445592570e021bec3e483430d165fdc16387f6824700b400387db25321f8422685250a4e15d42b985cf25a621fca4988a910121fbc167865d0bd6002c33383fd177a05fc73d955281b3302c06c4115a53230cc60a8b1704d22f9c09581ad16c903663718f1128120812043c90f282a360a035c24f1215008eb3484a0800f1d0c00382630056560c2bc928b0426008c003929904c6009cbca95472c12236c0c5818700d6545c13283bf2b3e1a32011c1151139003e64488e10d01001e94c85810ede001c13180270246035c0b883e30045001e043929904c6009c2c0876f0afa1e2cb4e812326ee50ec74a80072bda5a9a003c4dd000e1b6caa64007a8764a2cb4e802701a2020c21180d901021e2c46d8fad2aa653bc684840b026a466c8e391cd000e10bc8df40078566001c119800e826b0ba41ae412d91d213040d98192810f021c0918134810f048c011872d0db616e4091857d010e098cb5382230e921aa429f82bb0a460b3a043c263004e4a64043807f01a204b40a1852707de05a20a1d29904c6009c03f80d1026b05c40bf83c6825b05c40bf818f025a0f0a091d68504c600ac09e9531010e099208bc6712e9630ba07dc8510186204a06dc96f11721fec45d93590d7a00641a481f9072a525c180830705b6176c98f407b874a165203ccb6529222f9a034c6c10d7e1d6a033c3770e7900b603c802c80a70e3c3c1402d80a600b403381dd03be04c4173819502361dbc1098659135a1314250876f051e1dbc03d88270ed220a444185290f7a1b1cacd4051a016417c0dd8f2c805b019c3b780510cb21cac0168e150aea1d7426281ed03be6044bae8d9505a62d0c044955326b613dc19e85dd19da068a016c06703be07743b7865900d2545c3af92c30d024d6c27b85a3005a0822056c5eb0bd20112034c76f0aea26b2033c72b00a21dbc70a806700d215b40ce94ef033e1d74aa986db011b16143438c9480d3019c70a856d00d253bc0d081312aa501a63b79685192a019e3b785850426014470a875d0cb21cac0348067198613b42d18bbe80cf01a41e78e15022e06941098ccd00a21d743b786590e56023403395530db633fc59780fb03d2334418b408daaa619cc36d8bbe80d30f3c70a81170426330c2b696112bce3334028875d0ede1964395937f0d0219e4baf82fb0baa18f444482f50db6036cbe8968319fe0614046814306ba048c03481350292134441e883b103a1e840568a6b1c76391471e95e91c6d05265f081491fb9048e06d8b0902462f840e8843b196232ba091ccd716120dac268883d10761ec43cb87a10246420c0568e17035e38aa0a1c0db11d2064c0a18287035e297c5328e1d1c2e07ec713411785ce0f3c70a80510eba1dbc10986590e560644bcc859f022e1b6c17b937f05f6) (ReplayFast.packedGroup 6 0x30545718349064a2cf4a55896918221b846d6859b181a145436b810709f2063cb21414d828e5dec18e414785ce00b407f8ae3005a03fc60a86bd0032096c5ac88b3252e1e240098c08826b0ddc0a340ff86ba054409a80ff05ce5dec5eb814c82a30c6c1d680ff007615a40a882e71671054600c81e10f1e1f9431c8653291e0b0c12c968d1ece4dc444688c5050a49ec9b687a327821f2cae8414d81fe0ddc07f8019028f2d6401d413586360c7407f83b3003207849309827118a0f3401d40ff828e0d742b281350dce1ddc0a6879f2756179c38b818301fd05360a38135063a0d742b286e70c961a643d3836d0bbe05343da414786ba159409a831d10a650c403788c50f6a49bc5a5879482873b7c112413586ba15941d681350f4e1e541c7814306ba1b9c173815d0692214a0a1c795026a0eb4175835d110e1e7416082cb05860b243db82672c8625a41db94ab01a60cfc0c5879f041e56644dd8d6903b26204a3a8738826b5dec3db879505860d74bbd87b7044a233440d88c52646232496987e30ca60eb42b28795111a5dec3db8259061a1ed426a839705d604c4bfb97ff068607d41ed81d703520694c338538824f0e3c27281a91119014e00c80530599022e0bd826d2d15020616a88db1f06049c0bd817721da5984a058081026a050c0a883a1028e0e24bb68671041a548c045415185aa049ca0595a12cc2236c0918310828f0b54ada812721da5daca0595a12cc205ac46d802d02460de405d801914f232b40a488bd028e21bc40f87752f1a1ee20a3c0192662232496981510f061e54229847b08fa051a0a8c019111a0bca0a4c0190f920e3c3ed4147a6623fcc4628273264614d43c1414385aa049ca0595a12cc2236c0918ca2826f196c7e6413585aa049ca0595a12cc2236c09183750621049e16a95b511b60684091d591254e027cb45411f8cfe1a0431e95648237082c7dc863d0cf9041633a8104822b42cc8cf81b11ffd042e25f865b037103eeaf3858481f300dc01c8f691ef606d475440f580c25eba05fcda500f102c6bab8078810f2374a184073810e077c037802d016215d403980bf0ae2051cb2184f708c2061cb4540bf8aea1cbc0f880bf1206591ca61979506f60df41548d3300523f444fa40bf89660bacb2181372b220df2039c0b10aea021c39781dd03be065427b80bf0cb6051c07e8dfd01ea4a9c1b38029011201ca07ac18b2956021a05fc0b100de02e601685708163021c05881dd03be01bc016857b01ea08442928443017e0bac05c40bf832e062c05f92351f6e48ac8db8ea52102052c6b040bf93aa049c32d983b0372291205cc0010172062405f801911b902fe91a8fb7245646dc75282f908f601045be87a70ad22aca058c2e50161021e0378217010e0b8c058c1310af6003c17040878262077c01685750ae25194a1e92fb26b6137c0a3800f1bfa0d6c039c2d31fa101be03c806f00e60ae410b407380e601e405f80f90bea32540b580bf00e601bc03c8013000e154c2958585302e149c18295e700c2021c1d0870b016232443a9847b118a5bb418e40bf80e601e405f961b192a11acb4282471c1102fe0be807300f200b468796d90b0a02041fb830480e7001c94c872d00f207c4b0d90ed0cba23f4041808101e601ccc0b8fcd09ba01bc510821680df01e403782610a4e001c2ba872d02fe0ffcb0d85a503e202fa037c0f900f205fc03740f980f2161205fc319060902861bb873a80f3001c2a980130eee01841d68753118a4db403c85730076551c0924079800e15cc3bb8013253201e442880bf101e1df4bc680a0817f4a6403c8013000e154c3bb885128622314937857329d221843be97ab0143551c42d4079802602fc055807908a21e5203cc013000e02fc055807901421ddc030979d118e21ac46488370ca215cc2a984ab080e1e0420987750cae03c4aa387ba81e31d8c2e7827a817f001c00983ad00f202843bb80612f3a233440d88c524de231c3fd88c9106e19442a99299017e03c425580f901f60d9446a87071cf6236c1aa810b10d903ee0038777017e004c328855300c25e74464883700f2231493783ad01e212ac07c80fb107e1c1c3c040fb800e1ddc05f80130ca2154c030979d119220dc03c88c524de0eb407884ab01f2101c91e8413039e1c1c3ba40f9880e0d743db8413247a1e7a078c44f08a2586c18e816b289e1e5205fc0070ae6551c03c80a1000e004c3bb80612f3a231c43588c9106e19442a9929929d21edc43684510ec612ac2e784072f4a235203cc0070ae6004c3bb80612f3a231c03c85770ff6211405080bb018606bc05f80f12d0a13dc1f68fa90dae1b6c9ad88c926b203e41ce83b70f2621b4934876081f35a14aa982a50612067a078c007035e02ec2b9954706f203c40bf95531a86127480240f1835e06a405d8a6d093a3f1a05fc4dd2532101ca0f84f509ee1aec36d80072d0a046c2a98379017e0d743d3851306925b1a05fc193031a32ca03cc0a1000e004c3bb80612f3a231c43584dd0ae615dc94c872d017e43a486f8079093a435c92b941f0f4e078c6d040bf800e030c05f804701760284009877700c25e74466881b0ae6154c1d6954706f20f645d982c102a60d2c1a487c710da1e9c45693d30a2e1fcc38388348143001c009877700c25e74466881b118e)) (q (ReplayFast.packedGroup 6 0x162431d84530aae1b4c7c988c910fe0c3c2dd825b041e21841b280cb0ff907fe412883f0ee6201a0fdc01301661af492c88b910d60d5c37181d18dc20c220a8c15100260bdc12786bd24b21b8c2df415182a201f40108c55035b13542ab820480fb1af43599258806b1ddc12a86770cd619c422281312f9e0f94afb83ef016e06742c98491185a61d403e8a20805b173c3bb802d006a0e041cb813116860d0c0ab801300c2066472488a3249e0d6c3a94199802620a4b49884282af0eb4009410780261d4ca5786e7109500d617197fe805b041c3bb82e3005a0e5cbff402d816619dc2e781ad18524f041f688b910d6055c1a180350059055e38085152879041e36187770b9e04c41718b432ffe0d0c1c093c1117222cc435924f0d921002062c6510c96308a01ad54503322d0a016c2e3068655144998195091a074407f401f8dea0ec2009c02d058a0acc12d801f063a0a1c17382e10d820b343718013051e0b5caa980350189004e00992990571004e24b82e705c2041c15d81572c3605ac0fd8705283e610400941fb892e007c143802d058a083c11482db0696097c32a83af27c62fca0abc45f0025041e00f8287059a041c188984910f621ccbcd82b2820f50a4009401f859a00b4162815705721a6417081fb0576162432682b3003e1a5c163880d10fe5b5cc2480ff040e0c4200fc01f0566041c0ab82b9059a07ec15d84130c9a16240ff85150d320b84371802d058a58fc2868311108e50a4b6b80fe803f055c15c82cd03f60aec209864d0b1207fc28a869905c21b8c01682c5051e0d7426a801f2c7e211c18882b32dae080610380fe83f704c40ab86db03fe148c1f382b9005a0b1439386f503f639ec91e870506220a3c16d88cf041e161c22a825f0caa0acc31a860f26e107fe0ff815702621b6ca8b943d28ca507c26f82bf0576195c91e81ed04010afe0ab82b90db604c47d4828f03fe1a6417082cd005a0b1415f887f309222a418885cf0b0a18f40a085ac857f115442e85c283ff0b340ab82b9005a0b1415981ad04b607fc0099495051d080632b81fb0ab907fe0ff823509ba551c2b993ec83ff00b416282b304b6055c15c81ad292a0b320abc02d035a00b41629299051e05d416684d50d320b8408383a50cb62f8c43887dd02ae0acc12d8a850f2203fc2ff844f0c82081c1a883110cee1afc4a44157859a4a6414784d5020e00b416283a5029203fc542825b02550526101982c80b308041f4402d85ce052415c839d056600b418886350b0e0a3c166836112760b6c02c865d12d20edc133817b2d7a162c15d414985c200b418886bf073a0acc31a828f059a0bac3978149050e04c41cb977b29be0f741ad82db04d654bc0fa92bd04b234040b580ff08a6563c42e93590c9e167415d85cf2ef90526016831105c20e7415982cd051e0d841ad814905b601641c5896902d603fc15d84532f3655a4ac7414986921402016c2e102ae0e740ff802d05b60a3c9f980ff08a61b5c15982cd0e5e0d6c0a481312fee0e5c1ee808b0402013c5108cdf057651c400e816b088d05261d493f301fe196c36b82b3050e05241a4880b04b218ec3f1864f072a4a3a0ffc63d0e5e0edca5582672c865dec0bb818f05365a9c11181ff070e10b416882be82af18f41ce82070766197469983b729565dec236815702f600421d9c3b302620e5c67383dd0116050410081eb00610ece1ce802d05b60acc10380ff0c760d7415c82e1051e0a1c1a480b9127636a4b708d8e873b54f400943958bc60aea051cb2f01450e26119822f2f2e09720e3d4ef0322071a0eac049008e07521bdc5530abe001c413436b8c0e203a1a3c0ff0d4e12cc65941ad80320d1a016c02d0359041e0168106829300b40a44087805a021a095c02d02550cb6016832c869f00b41a741cd805a073202cc02d00b102ce01680b282c700b40b14235805a08d201ec02d00790da6016866c86bb00b42b7435b805a237214ac02d05290d660168358853f00b414f4355805a0fca1a5c02d08350ade01682b6848700b41214347805a23621a2c02d31350c7601688d6863700b44ea4319805a22da18bc02d15110c46016888e861b00b44ab430b805a2f32184c02d18950c160168b5085ff00b45c842fb805a0efa17bc02d18d50bce0168b2285d300b461f42e1805a204216dc02d10110b3601687fe858b00b43fb42bb805a1fba15cc02d0fc10ace01687da851f00b43e64287805a1f2213dc02d171109ce0168ba284d300b45b94265805a2b02131c02d162509760168bdc849f00b46224233805a2d72117c02d173908960168c66842b0c84be0421396060f345e8420b9ae6062c1fa41fd868e07f2104c18b0a42215a102c549294e4b6499341fb8bc616dc46941f1a1863cc40da91c083d30634277848d03d106e60ce84ef037107a60de80fe83a717840e8c8e907a611ca0dec5f5025906e624681b88377185430e86788373291407f41b389623de469e95b4835f00ec3ba41ad8fb60b0c404418380aa190491f84ac82fb20d4b4987bc82f31d34083416985fe1a2c18341518ed25a4c232414d90861d8c41a414780761dea083c553000e237207fc10701fe00b43ef4107828e0c74016801901fe041c1cb82e5029a1a64bff8b3d2e92305457181f5045d041e01680ff16fa1b140a3831d05ce) (q (ReplayFast.packedGroup 6 0x17a061c0130dbe495c28a87630b9e0d241d68bb302ba075c160857d00db36ac05c4039806e00e40b4405d802600b43bb80c3104e20d4421882b105e0f2436f8349018e0eb41bd96b11766057446381d903b60b04435876324ae173c220823f0f2e20f402e80ff09a236ac73c8db12aa653bc8dd81cd1a8501761a480130dbe0574b5888c710d61d8c11f882f10562ecc0ed81d924ae11043bf87b300da21043c288cd1036231499188450ff6232441984530a361354ac7817302de069ca8881fd0a260c0c0b4846505b2166402e86330ef2086c20694c6818f00b446d40c3805a236c009802d02fa004c1d3838305ae030c36f86c10c46123c1a495710c16132c3fc881511460c0c1ea8763020603a411b84412fd65a4c44c40c38eee20a400983832d250306103885880b3194422a925d01e900b60b6805900261ddc030802d075a030406185570ea6231493780c701fa0e0408581d709ca2d2c1b2410b81fa0e0406380c300261ddc03085570ea62314937932311921f8c098810b01fe114c31d958f02d60674054812305863c4a091c1470025042e009877700c2030c2ab875301fa0e0406388c524de4c8c46492d30fc604c4085819d0152048c0a08147a7d60d920a0c6530b9a2232091d44f2b1e0d9430685ff2ea1042e0b581912b1e113c7b240fd818e004c3bb80610186155c3a988c524de4c8c26a80fd250e05aca27958f056a114c430811101fd03f609886db0af213e49ad82fb2ffe10b40a092bc818f004c3bb80610186155c3a988cd1036231499188c90fc604c417283972fee0f744aa8b0b0686031c0eb857903be05042bb80fd02460f5c1ed943d07764af468782790586272465f810b1d325df446a40c7872e04c41ee81f50026155c26a9287034a05ac054958f056a18342ff8453050603fc161836a8187004c3bb8061026200844328653294a0b0c12c81cf1192233441f87e325a6206c1cb97f707ba22341a181f501860f6c42f81d70222069407f80a90c760a0a060c0590f0205b426a805900261ddc0308557005a0eb43a988c7108a0f14462926f26461b6c063872f05ca0e5cbfb808b12aa2c2c283814701fe114cac7816b0182337ca38414780b2004c01683ad02da04c408880fd01ae1df405c89250359031e26a8013028e1f4c3c981e5113d00b60b6805900261ddc03083192ef6078406387810ef61f5c42a87d309aa155ca5788c7118a00b499180150b0e1afc44d81e585be0b742e1853308a6115c431855083c301640ab40c7aef605b402c80130eee031c421874b2d25031e016977b02da0164009877700c204c404388c9118e23149ac886b24de2d2c23286350d7e1824724859d06860d32016c1310c7a031cc07802d168505b6098805900261b6c3bb8829104a079441382810f060e9c0e7888302da1f3c1ae87070dee03fc43f844505121da4b489849104105b602c80130eee20a40f28783104e073c44183a70502226444b80610262125c04388c9118e2314466935910d649bc40d944f2f6605b434581e106862d0c0fa80c70ed218d42ce85cf0ba2543441041e182d607841ea83d70dfe1bf416082c903ae06a428a8441298e173c73c97eb033a4bec21b8eae83cb01643bb88290262004c1cb977b2fee0f743c18883075a0d0c0fa80870586096405588c9119a1f3c3f1881b02220f6c07f81d70c7661940d241e183b60b2c1ec41cf874e0e120d6c55b08aa3ce20a8c2910aee0fd207ec5790a160f9202cc05902a2157c07e895505c61ddc00c83ad03c2206c098948100c20d0cb5883d72602075c07f819f0222505405c821c82a30b8c02c80fd02a21ddc05986bd290204ac14c8343117222cc192886b0359054609586390eee02cc17180fd00320a640a882c3075207920a8c77701660a6445c886b02565dec07e86bd00b204c4bfb832d060a0d0c1ac86e30b3604441cc851501725dca02cc2e3046a1ddc0e583ad003203f401d863902a25dec0458b530586364412c831303ae4f0462a81312ffe07ac02c4151846a1ddc1d6821302a1072e01d823504ea15a20ccc03b046a1af44788b5902c322cc9278275286103f60cc812b07020e5c07e81610eee02cc35e8b59117221ac45981ada6c206b494b8b4a835b0d943bb80b306161b8c09882e3303603fc222825d0c1210d20ccc0fd072e0e0401d819903960eb40d641cb8eee0e9c1e688c50042155c9ba41ad8eee00840d6855726ea03fc462844526da4f045ec41998dbe03f401d896f1166493cb58416181fa0e0417a877702c202cc329803b312a0eac31c81991176232439d86852949066607f82590c720b0c3f192d31ece0a149b8888d015249ec7b287a3089e1f2c3f595d082c30e0435e8161025618e45ac88bb0fc63d9c0fa813116860d0c19241618d7a1b7c3298bf1007503f601d8235072e1ddc07e8bd1074e0f340a8c8c5080103f601d8235072e0e0435e8b591166493c94b96b3178a0a7c0b0407d8396073a01acbd1160628445a9402d86a60d0c171802d0db61ddc33b866b0b9e00d407f81312ffe0e041cb81510b6603f4bb6925303f606640ff807d0f065a4c3bd41ff90aa00840d68b0283331ddc33b976d03fe00840cc81ad18b639045e841ff8eee018433b976d0b9e01f40ff8205039e5a4c41042058c9608144138751098e228c3644205921a) (ReplayFast.packedGroup 6 0x161464a85152d0a067c1c080110a920ba4bd18b488023008400987810eb20184300400d85ce000c17a865b023e00349d4863d2fe23de401780112956085a017c07f2832077c0648581033a16941a3812909de0faa008c0032752196cbf88f7901fe033c01485a3148900367cd93a9005e0bb403596a72a4607cc09b96250106574c47d4003a5320bd4338800311b6554c00680270056061401e801103ba077c2bb84792aca5a9c03d82fb254e41740498f2880234a64013802b030a0b9c0cf857d025e581c09e8ccb02020bec04a86a50d190036001867125320054173865b0b9e0bd4008808f049200c404c80a500aa013c28a8527001a031c07f80b72ed5013e02792990cb6330c0c2839f021a39542498f9f0392116c24482af2fad01562bc80548133026c97d81870131026e2b98527001a0cc476580cb02bd0266357869d25324bec27a8129025e06346698e8e80630044047824905ea000caa988db05ce125c01e80310d3a1abc97d8dc51b7e35f427a812f01da10f4267844b2c0e20f41f28d9d109e34b40a7851a806300f41248671006201540cf812905365a14157810080ab07740ef857707ca02bc1c6812909ed00c632d80a70136341c15e81a080230bd4001955311b619c435882ef05360154051803d0022027c04c8c210aee0682008d35b025e27d422582ef0d460b9c32d826f006200441558ee11a6257dc2fb813d0562087a051c6b10d561a8c94c865b177d023e04780032532005417385cf05ea028c28a85731b16579c063833d01fe1bd42a140a38ce24a6432d80e301461a94a8b80a5031a0e7a051d2991986196c27f82fb01461384086810f1f3e0fec19e40e3aa42061c67695170679023e17a80032aa6236c33882e7007a023c2bb819f025e5a14b03833702020cf417d86a50129023e338865b0afa077c15e95210a86023c97d8d410345023e32d81292d0a015419e84b910ea078a01ec5730af20f7cb42819e80070bac39782e705ea000c01e802b04d601ac0f98d01041a038c07f85ef0b820f94b03813d067a078c53a8573037a07a421b8170807b000c397867105ce0bd401e817b02ee0a6c02a837501d2023c09796070b7903a617586b52dbe0ce2047c04f0d3603d201ec0030ce203a43979299002a0b9c2e782f5007a3404118829b01fe118c27081290c6e3e7c0788020807b0b9c315826d021200f4b6f808f06e25a140d1819f2b6a15dc610408f85d6023c19c968501eb124c27e88750ae660ea01ec2eb05ce00f41b883370682361c6c59516807b00f40ef8577097900f6136862b0cb606840cf95b50252308424c801103060d1a001c67101d20b9c17a803d0c5609ac0018d0730765f5c4a082bd036601fcad085a52b2e0dc41ba81a0807b0bac39786710462119c01e829b009e05dc0948119065e0dfa01ec72f1a0203fc12482f50ce203a494c801505ce089c01e952f05e20e041d0832f026a22cc92780fd0bde00841f280f50aa61bac41181510a9208d207ec23108c6340407f82e70cb653ec08b956309ee0654659403d8e5e08c42318d0101fe092417a82e702d600f42fb94fb2ac6567c27b8e55030e074a01ec72f1a0203fc1249299002a0b9c2f7802107ca03d42a9801900763b942b4803c81eb4a6400a80ff0c6e173c19a40f18a2a1b42074c72f04ce034ca55822302ee0a6a063c0210c6e1b42061c2f91f45030645983152eea098c1398317055a089205dcde705f5017e320825b06a101766e6943d08961a0200fc0150eee00b40b08124802b00b402e805f017600543de80ff08a6004c36f83ad0abe5ac446488c52646007443694ab02d6563c3e3401d8f7618ec229801324be00742c387b9003e1d6a00ac0bb00be03fc02e801301821e0c22987810aae135400a94ab2f06021a00ac0bb0026017c02e80c10f0600b41d6879301fe114c3c080130aae52bc46293232b1e05ac1a486c10ca6392c2e789950a2a233440d88c710d621143fd88c9106e13543eb86df05d605bc061877d0cb6031c0d794d1002a18f4c0781fd0cfa092c1c08a0506f9031e32d86df0dea0af41d880f10afa101c09983468187004c6cd8bef080e1dd432b80f08183004c02e80bb075a0e3c1a486df00be03fc016808702f2231c46288cb119a05745d987fb10d64c8c3e1881b05820b240eb803924ae1454060964329560edc069816b032256640ea87390afa531c24b80b88183004c3b186df24ae11041c7834900722ecc0ec83ad02ba0b24074978d0d822194441888b09aa114c3bf85390f6605bcaf881fd02d207e43b040bb80be03fc02e802d0eee20a4020885508a6004c3bb83ad0abe041c46488c525a64c8c010958f02d652ac4098653024d017e02e8013005a1ddc02f804110aa01843bb838b10260b0c1c78013294a23249ac87e304fe030202fc05d0716004c01686df00be1ef43c188830a52206202fc0130dbe01741c583ad0c821cbc01696b111924b4c06187bb10da194c309888d058602ac10780bb10b6196c367976b25e63404bb28577016e0f8413588a700be12b433b80ad02ee04ec48b40c380261b7cb5888cd1036231c435855f00ba0e2c1d682eb005a1ddc1a4876324ae173c28a80c307020e3c0408793018e0f6c1608dab1cf21df411c837c818f173c0eb857d01725dac05b86410cb64bcc6d597652eee)))) (q (q (ReplayFast.packedGroup 6 0x648ed4039842a4922011c02100060bd417386811d2a39e4ad0802327de196c6d5867d01fe3de430a80390ae615e401e812c8073008417a82e7004656849f7940b000636ac07f86812532005436293df11721fec32d867d0c7a562c7bc8497068600e4b2183b70316120401d8e8b07965f8a01cc00305ea554c46d8b2f222e475401c91712016477474291d1021a08ec7448a73009203949a8402380420bd400180230cb619f431e958b1b563de4173959f2b4201541b38297019e009401480ff0d024a6400a86c527be22fc40d8497032611cc027955305d6122c1d0832119ee015c68d871f034e15cc2598d131cda49348364057870210a2027c081009d015600180230cb619f430a8dab1ef24a6473c8e950d020bd4a5580cd2aa6236c2a3804f0aee00f2027d1c51d0a417c04891d08047000c34082f500420b9cacf95a129de0354068865d2a1a52ac0148027300619f4aa988db1c5e109407f863d0b5210140eb82110a1211cc38c973f1d0a09dc1aa4021800600843408023009e03cc010800316ea06ec76984f11eca60fc07f977d066e0aa4a648d0305f611dc0678089045a125c32d937d2d1600a41b384270bc2064c67c82971a1a051402a819511d23e246894055800633842f980e7080500860118021009e19d43378c8d066e2ba419d82a71bed008601180031d2a39e402a805b0cb636ac33e80ff00ae3de430a80210aee00f40c984c1037e1c42010d299002a1b149ef88b3249e1ddc68d8ae90aa60e840108823069202ca02dc0550046000ca7780b11b62015ca6180b91a35015e01182f52956554c46d80572016417c0eb81bf2e7d0156011809d00aa5e54a7790ed016201aa02ac0031cf23a5401182f50cb64a646d5867d01fe3de430a805500d615dc0c5818705aa00f4b21805b22e101ae011809d05ea0e7cb2180d3076e063cacc811509020f4c7504055800636ac0118f792532027417a92a7073e01541b9801680ab0bd402a8d1080b70bd4666811b122a11c438c8277052901563328080809f175439283368047008c17a804f00a3554c46d96c2809f0a44391817f0062243a011c04f05ea008c2bb8151000e082c0c382fd2b3259cc6ca93891999008e027802300062dd4028818b120d014617a82fd030e0144b4588da80470bd40ee81df0496011401192de809f000c02780550aee1a0202ac003009e001c10583f5030e08f4b33831a809f0a4468a96dd05ea0f441b99552809b3de4b33403d9a02196c25c862d0c7a1a9a018c019002900867ff90b3034e4162008c0b71ec90036009872124ce0d3a001c0110b9e0bd4001806f000e0de400d98410aa600841f6800d00260a6461488b9049e21ac2f1805a8007004400185cf0062004c1ae885f0ca2172c02640318022173c01880550042013c2f1803d00b71d8c0e89820809f0044018805500420d2400c86c50006173c027805b0e7622e43fd886b0ec6608412786911852622c181405b8bf218c41278c1b087230da027c5cf0a2a1b440278631049d01560ef866480630044018804d85ce0082018c011009e0134018404f8b9e00f43b1404d803200442e7804d049e30a41f685c0809b173c2f183090dc21b2c100403188f202b41278dad061100460018011006201bc05c8581000600c4037831b017203fc00882f503ba077c1b19607015a46dca8c82430692487402688df10a10136362863726aa006411a80c50d0500c6008800305ea085c026802f1b1600c2026c72f0c825d54130817f28a653bc0cb86a10d520232018c00305ea02e418d8581040e016cab28c82805f02e42bd401180221ddc17a80ff00de0054362802f00de005407f87770b9e02cc37186ca805f18dcc0a802e802319ac3bb80030b9e0bd40088013002a238c3738d2504ae10cc1d68753118e2314435926f12fe0532008c7770b9e0044018403d87222292008c6c50099000e00880ff00064a642e782f506de0054362803d009b191c01d403d803600c6059812b0dc649e44b688b88023000c2e780110d8a0b9c018803d0a92620cc2c88b90ee202ca01ec2f5000600441738637253200ba018c00300220b9c31b92990cb6173c018858503ba077c25080ad048600f411a82750d8a0bd4703803b01421a0c45d864b26b2525c629403d800616ac008403185ea1454001801105ce18dc36292990b9e0134017854930b2058c3718e2c805f08d47038bd7014100461738003002600442ab9299002a196c2e783ad001a00bc2c2885503ba077c15e84a1103e216443e8766805f000c00880130b9e1b9c2ab836d001a210c1d684532532005418c844d0a4e215431d803110b2525c0a188711026493c4b4802e8063004c31e85e30946207c45e88130b123e42006c00d286100be3b3881e8023000c2e782e72532004c37388293042533c04340038b9e000c33b867325320bd40a482e701fe01d40108011005e08d41a48560805f052407f929905ce008400880610d9500460098087001b533c3b14003a532196c2e782e700065fc49d4862f0c7a0084006816b0022004c3c08759292e21c4927808680230b9c01086c101fe4a6403985850a2a004434786df0a6e0ba2008c6c10df638b4455854926b230dca4b8af2801b0b9c0018021275218f4317865b2fe203fc70492990b9e00346108fdf0aa617141f8807301b2) (q (ReplayFast.packedGroup 6 0x3e478481f11eda008c5b58cd9012e01940da8f1c800b005c037800325aa005c037984107da001c2a9929905ce008400988d100c21d3c4649359000a49a442c978d0ec100160098017253223440038553000a0b9c030874f119a206c463886b0a5601bc237854f10ce1e4c3eb87d310aa0ed43b192571bfe26c411f81db00c5008600b86c5062a3b5445d88bf26b21f8c40d803b0d8a01bcc2083ed2eae001c2a982e7004e49a46928649004201843414021804e0bd40158388802f0014173800305ea005436280172aa600942a480ff0716081c18a8ed5117622fc9ac87e3103600ec01080b3004e00ac2468db107da0b0493489b1075208ca015c2e701660e2c17586c5000602a419f83a113620b04c0196cb07da49a40fb8232804f000c12b9525251a39e2012c2e7007649e4459924f0396100411a4017802a0b9c00b96430116009411a803b03962d4c13a968c804b0014173854901fe00ec01080b324f222e43fd88bb0fc64d6436282f506920c9418682070c0e08cc1a780d701b6525c13f8643060e0c0406f8519047e176c5e74021a4f222cc92780050a9203fc173855f2d1a0084a2c8607168900862af8568802f0054012803b002a0b9c01080b3005649e445f881b00f6009c00b8364805749e445d87e326b200142a480ff00061974c0182c104fe009c103825c804f1b1416b81750525008693c88b3249e000c013828b0042169c2af9054804f49e4459929727d6157cb468364804b00541738235007600940cc8034804b49e445992970c7208d4001950d2f5608d4362807c804349e445992972f55005e16189b0800b00940028021063e0c9c191800305ea1a0473c82e726f2568400b8db1016203fc013819b24ee0dfc1c0816b281600ac2a98d811b720822015c0150d8a000c01083272efa00f45dd83ad0469009e002802505ea00840018e7906460c9c9bc955311b6009a00bc005004a0bd4010815905ce0d7c126959f06460c9c0018e7926f20c7c194833f2b6a01ec146917923f247b48a7911f087e03b44b187d9105a133c28184fa800b0084b428025000a005c0158025000a005c0018e79070249dc03d80c3233d005e0018e7905ea4de4acc82fd2aa6010c00b402b800600940028e79004e0124175837f0316005a013d277007d001600180250d0239e4010832f153a011c01381cd000a3a7c1308015005600648b8919923ba3e747848f2d01be10fc01b814b093d00ae010832b0006009473c8681008e009c0e6800506fa05ac130832f0eee5df41d0823d007a01b407f4005800600943408e790042011c01381cd065e5df41d0838106e600140ce853b0152154c2b9802b01fe36aca9e80b880571ddc17a846f00f2005436280670c6e22ec41980390c6e114cc0340058702000c01286810eee00840238027065e2a74bbe83a11d2a0bd42bb8579032e001c6108db1002a03fc36280670c6e22ec419802b0c92012c03b85e5063646c48c69225245e0604002822b1f61012e00a8777046a16bca10402b804a008417a811b0056560a013c32f0656000c17a804b03be33b402680490e5e034c0f392a70c22009c08d404d8d0215dc73c837d12ee068c15b979530060132025c00305ea012c0d280ef2b6a59ac06998030549012e0018e7900921cbc1b984370339012617a9552808f009401082f505fa0124aa98ea105fa00941de8021065e034c1b9819d2b6a011c0d483d320b10126001832f0d023a5417a8577032e36c407f95530a62034c0e2800718420c6a012c02105ea008c01281df00920654aa9804305a6092c7da804b004a077c010802305ea0124aa9872f00860654169824b1f6a19d40f385770316070c0db404b804a0bd402483a1032e0b9c1c081d7058202c400a934f00cd012601080250046077417a804905fa59cc015813c80935a1401040479ace3ac2021d8b52c8500fe03d82fb237900f600a86c50c6e4f7c459936125ae00e611a85af28f5009601280030042008c01c803d007e42cc87890e920963be412081530df2070402390c9065e5df40218edd01c2438201fc0250042000c01c803d004600fc7908f5b1dc63d4c96282410df206ac79b832f2efa3c2c021804b1dba03ac7a5403f8042000c02381b50352037482c907d20ca41dc12081530df21104197977d00864bba01ec0250afa008401182f5007a03ec337803f010a0554024872d00f2117caa98dfb05f9012601080250afa00f401f8155021e0bd4aa99798807f5054010403d82fe008401c80b9021e03eca0a86752db634cc301938880730094010803927e20274087929901f615f40c2872f020900e6010803905520bd4a5588f52aa613c40d0403981e656d4a05858c804b0084a988113004a00ac0ad94152d0a008c17a819f0b4a091cb399553016e4a2475094ab13c214742b9863f0171008e17a82e72e99008617a8021004600e401e858505ce37ba01cc0390046008417a87770f1a56840ee8d15064253849c480508073008c01082f50072554c46d8251299246f480581b1217e00f60ee839a807303cca7082a3307e0944a6482f50e5e066c35a84eb0dde041414e40238046000c340815100061a0401180391a2a15dc01f40398042008c0018e7900721a0417d817f007a15dc0188722807b000c3408021004639e401c82fb02fe00541b996670636) (ReplayFast.packedGroup 5 0xc17383770002000c003823526aa0bfa004c0730b09000e003800d005a04c4001941926b6002464480450b0a142c0394009800604c49ad8007005a5064006805d001e0112001c131000e00b436d85230012000c00b8021042204740d280111952272464784fc8043001c01685230012000c00b80731945005e32080b5044200ca001c0090a4604c400380170222000a004c007005a00240a48002801303fc1cb8523000e00b400680090d020b3c008802307ca1c3c0104023800e00b409882e3001d00460068007005a1a0416781310db65b647c088e70052003cb2e86b72fa5002607f83970a46003400882cf04a633d40048f81004301ec17d812080230e5c29181310d32001c01686db00e6160405c865b048a004427e97d31a62330c7bc8022802301cc07f800d09ce57645228f7903dd001e03780210db6137409888772eae001c05b80108043000401084dd253200341bc836900de5d5c22f984125120fe4a779645031204e405d88ea804354f4037400d8a4e07742c2800100420b9c0208025001a01bc0ee857d0aa600ac000800d00de03fc012802105ce010411a938b05fd0036000802105ce00941bb804103ba15f42a98027001a5dac22d80a9053200ec45981f7003e4a5c17982351a7a2d2c134400d800200841738041004a0ddc0ee857d0aa6009c006802b803e00ea006c00100420b9c020802506ee07742be8553004e006411a827b0b82081c22a83ed045e161c31893c1185239cc45d85cf068a54340068264804f0004bab9841007602a42b481f705e613741fc8de7027d0096000802105ce010400986df004a005494c806f10b60eb4bce87bb118a02ac937886d29d209c4b988834804b07742c2402183ba551c0168584803715a401d401799360f94520401187de3a0a003d75703222012001c2e3005a006c098802f001e149c2918045002202dc3138ed3091a33bc37a87a88003000417a83790062000400c82e705ea00041c088db2c86055c00983790006014c1c7855f10aa1e4ca5786c10692194c4668fbd10361454340858505821642002c07b05f602f2000c2f5000a085c0028003000205fc769961a8003001c00b96db05d61cbc00280030002008407b819703225ddc169808916ea16041bf843701723b1c64a83330a05008600280010042005c0038f6500e600942c280232bce59844da40259eca01cc1b9802383721612010c00500063b4a00bc00500061a02003c00500060bd410b83b72956010c34080fb02ce0e4a002c00305ea005c94c800700de15dc2b9846f0c8202d4bab94ef000a197405f838b04e2379cc0182a11d02554c0c681c72ce6))) (q (ReplayFast.packedGroup 4 0x6a002c0050002004400c800901fe000c0038235002f179417f40058002004400c8003000a1494020800901fe4964459924f001a148c1678007075a3bcc00d832d16390046000800901fe000c00285250082003429182cf000e004c3de886d0dbe0eb4a52801d119100260008003000a14940068523059e001c18c82070012004c00a87bd0f761d6c43687c70292161c31a82590aae016442d40098002081c00180050a4a01040068523059e001c14c803b117622cc92780090292003c1d6801b1de62cfa007c0010006001c18c8235045e0bcc5a0827a80130004002803b000614941bb8041001a148c16780070cee007c0078010800b0004001800705ce01040048207000a005433b801906ee003c18a8299007622ec00f87e3046a09a4008805f04b609eca8680c08023000400c82070006001c11a822f04d20bcc31893c107465d0445d827b0fc6017c01d400f8002001c00a8019040e19040018315053200ec45d801f0fc608d4117858707160bcc12c8351100609ea002c0010012190405a8003001a0b9c3c68041040616140f682190c4254540028197031201c2004c00101fe000c17380410582001c00480150032496445f881b001e075c1ec83a906d20eb402182f2801f000400c800305ce010492c88b3249e15f42a994310aa6) (q (ReplayFast.packedGroup 3 0x1400480150016003410187bb058621b2006c001000600243e38001000e000c00487bd0026155c26a801505ce01cc07f80410dbe0014006800f0b9e581c13e83a10ea62324462935926464c9c00893a9121218f43dd847500d25c343ad40118002000c173800700121ef40098557002a0014039800d001e581c05c93c8801f001c0048005002a1a02004c001000e0b9c00482350032000c0078269002203fc103822f278222cc94b8b4b04c9003e007801101fd003e1c58001040e000c1738041053222ec01d800906ee0bcc00781f701525daa008c001000e0b9c00482350006006400b40098002000c003804102ca) (ReplayFast.packedGroup 0 0x80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36505 : (runProg 6 (evenMask 217) (s36505,get4 s36505 0) p36505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h86 h91 h96 h104 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,Z7245,(R u1 Z4 1)⟩,⟨Z899,Z4530,(R Z7797 u104 104),Z899⟩,⟨(R u106 Z1752 106),(R Z5678 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2725 53),(R Z6656 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3791,(R Z7396 u64 64),(R u68 Z169 68)⟩,⟨Z1098,Z4702,Z1098,Z1098⟩,⟨Z1945,Z5982,Z1945,Z1945⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6836,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4158 u86 86),Z7502,(R u1 Z392 1)⟩,⟨Z1310,(R Z5167 u86 86),Z1310,Z1310⟩,⟨Z2194,Z6236,Z2194,Z2194⟩,⟨(R Z3077 u64 64),Z6956,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z644,Z4302,(R Z7663 u110 110),Z644⟩,⟨Z1500,Z5367,Z1500,Z1500⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z6462,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,⟨Z3321,Z7097,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7274 u110 110),(R u65 Z26 65)⟩,⟨(R u91 Z952 91),(R Z4597 u107 107),(R (R Z7833 u104 104) u110 110),(R u91 Z952 91)⟩,⟨Z1803,(R Z5724 u107 107),Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R Z6725 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,Z7425,(R u65 Z214 65)⟩,⟨Z1157,(R Z5057 u86 86),Z1157,Z1157⟩,⟨Z1990,Z6056,Z1990,Z1990⟩,⟨(R u121 Z2933 121),(R Z6878 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4184 u86 86),Z7536,(R Z464 u42 42)⟩,⟨(R u91 Z1372 91),Z5206,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6294,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6988 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4388 u107 107),Z7702,(R (R u78 Z702 78) u110 110)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨Z2585,Z6506,Z2585,Z2585⟩,⟨Z3373,(R Z7136 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,Z7297,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z4626,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),(R Z5804 u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6760 u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u15 Z296 15),Z3880,Z7450,(R u15 Z296 15)⟩,⟨Z1182,(R Z5087 u86 86),Z1182,Z1182⟩,⟨Z2029,Z6104,Z2029,Z2029⟩,⟨(R u57 Z2950 57),Z6906,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4230,Z7576,(R u4 Z548 4)⟩,⟨(R u91 Z1393 91),Z5260,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2344 u110 110),Z6342,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3183,Z7013,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z719 15),Z4417,Z7739,(R u15 Z719 15)⟩,⟨(R u32 Z1607 32),Z5540,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2649,Z6549,Z2649,Z2649⟩,⟨Z3462,Z7179,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,Z7359,(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z4674,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),Z5835,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),Z6798,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3962,(R (R Z7475 u104 104) u110 110),(R u4 Z341 4)⟩,⟨(R Z1256 u27 27),(R Z5136 u86 86),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6166 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),(R Z6926 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4268,Z7634,(R u68 Z587 68)⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨Z2418,Z6402,Z2418,Z2418⟩,⟨Z3259,(R Z7036 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z811,Z4493,(R Z7767 u64 64),Z811⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2690,(R Z6606 u104 104),Z2690,Z2690⟩,⟨Z3530,Z7199,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,Z7252,(R u1 Z11 1)⟩,⟨Z914,Z4536,(R (R Z7807 u64 64) u104 104),Z914⟩,⟨Z1770,Z5686,Z1770,Z1770⟩,⟨(R u53 Z2731 53),(R (R Z6670 u64 64) u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3800,Z7402,(R u68 Z173 68)⟩,⟨Z1102,Z4707,Z1102,Z1102⟩,⟨Z1969,Z5994,Z1969,Z1969⟩,⟨(R u57 Z2917 57),(R Z6850 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z410,(R Z4167 u86 86),Z7513,Z410⟩,⟨Z1325,(R Z5178 u86 86),Z1325,Z1325⟩,⟨Z2207,Z6250,Z2207,Z2207⟩,⟨Z3093,Z6961,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z680 78),Z4306,(R (R Z7677 u64 64) u104 104),(R u78 Z680 78)⟩,⟨Z1505,Z5372,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6474,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3333,(R Z7112 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7280 u104 104),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),(R Z4604 u107 107),(R (R (R Z7839 u64 64) u104 104) u110 110),(R u91 Z961 91)⟩,⟨(R Z1816 u107 107),Z5731,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2750 117),(R Z6730 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,Z3861,(R Z7433 u64 64),Z228⟩,⟨Z1163,(R Z5068 u86 86),Z1163,Z1163⟩,⟨Z2002,Z6066,Z2002,Z2002⟩,⟨(R u121 Z2937 121),Z6887,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4188 u86 86),(R Z7551 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1377 91),(R Z5226 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2282 106),Z6309,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6992,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4398,(R Z7711 u64 64),(R u15 Z707 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5417,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2602,Z6521,Z2602,Z2602⟩,⟨Z3384,(R Z7148 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R Z7301 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4632,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z5809 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z6775 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z311,Z3884,(R Z7457 u110 110),Z311⟩,⟨(R u32 Z1193 32),(R Z5107 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2052 u48 48),Z6118,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2973 121),Z6910,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4242,(R Z7587 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1407 32),(R Z5277 u107 107),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2356,Z6358,Z2356,Z2356⟩,⟨(R Z3208 u110 110),(R Z7021 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 Z723 15),Z4470,(R Z7747 u64 64),(R u15 Z723 15)⟩,⟨(R u32 Z1612 32),(R Z5556 u107 107),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,(R Z6554 u110 110),Z2661,Z2661⟩,⟨Z3489,(R Z7184 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3746,(R Z7369 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z4683,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),Z5860,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2848 117),(R Z6805 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4126 u86 86),(R Z7479 u110 110),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R Z5142 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2166 106),Z6193,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3013 57),Z6934,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,(R Z4278 u107 107),Z7641,Z595⟩,⟨Z1471,Z5328,Z1471,Z1471⟩,⟨(R u112 Z2429 112),Z6422,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 Z3293 112),Z7068,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z840 65),Z4502,Z7779,(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5586,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2698 120),(R Z6626 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3538,(R Z7221 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R Z7259 u104 104),(R u1 Z15 1)⟩,⟨Z921,Z4545,(R Z7820 u104 104),Z921⟩,⟨Z1779,Z5701,Z1779,Z1779⟩,⟨(R u117 Z2737 117),(R Z6705 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3809,(R Z7410 u64 64),(R u1 Z180 1)⟩,⟨Z1137,Z4723,Z1137,Z1137⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6026 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2922 57),(R Z6859 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4171 u86 86),Z7522,(R u65 Z427 65)⟩,⟨Z1335,(R Z5185 u86 86),Z1335,Z1335⟩,⟨Z2214,Z6262,Z2214,Z2214⟩,⟨Z3097,Z6971,Z3097,Z3097⟩⟩,⟨⟨(R u78 Z686 78),Z4312,(R Z7686 u64 64),(R u78 Z686 78)⟩,⟨(R u32 Z1513 32),(R Z5389 u107 107),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R Z7122 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R Z7287 u110 110),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z4612 u107 107),(R (R Z7845 u64 64) u110 110),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z5750,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z6740,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3868,(R Z7438 u104 104),(R Z254 u14 14)⟩,⟨Z1169,(R Z5074 u86 86),Z1169,Z1169⟩,⟨Z2018,Z6082,Z2018,Z2018⟩,⟨(R u121 Z2941 121),(R Z6897 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4206,(R Z7561 u110 110),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1385 91),Z5232,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2316,Z6318,Z2316,Z2316⟩,⟨Z3158,Z6999,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z711 15),Z4404,(R Z7727 u110 110),(R u15 Z711 15)⟩,⟨Z1568,Z5526,Z1568,Z1568⟩,⟨Z2610,Z6534,Z2610,Z2610⟩,⟨Z3415,Z7164,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,Z7317,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4641,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z5816 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z6783,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3907,Z7463,(R Z329 u79 79)⟩,⟨(R u120 Z1218 120),(R Z5113 u86 86),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6130,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2977 121),(R Z6916 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4247,Z7602,(R u4 Z564 4)⟩,⟨(R u91 Z1422 91),(R Z5284 u107 107),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6378 u104 104),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3233 u64 64),(R (R Z7026 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4480 u107 107),(R (R Z7755 u104 104) u110 110),(R u15 Z729 15)⟩,⟨(R u32 Z1620 32),Z5563,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2668,Z6562,Z2668,Z2668⟩,⟨Z3498,Z7190,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,(R Z7382 u64 64),(R u68 Z161 68)⟩,⟨Z1081,Z4689,Z1081,Z1081⟩,⟨Z1931,Z5867,Z1931,Z1931⟩,⟨(R u120 Z2896 120),Z6821,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4142 u86 86),(R Z7484 u110 110),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z5147 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2178 106),(R Z6210 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3036 121),Z6938,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4283,(R Z7648 u110 110),(R u15 Z613 15)⟩,⟨Z1475,Z5338,Z1475,Z1475⟩,⟨(R (R Z2453 u79 79) u107 107),Z6440,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨(R u120 Z3301 120),(R Z7076 u104 104),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u65 Z851 65),Z4507,(R (R Z7786 u64 64) u104 104),(R u65 Z851 65)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u120 Z2705 120),Z6636,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3548,Z7228,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R Z7266 u104 104),(R u65 Z22 65)⟩,⟨(R Z941 u27 27),Z4550,(R Z7827 u110 110),(R Z941 u27 27)⟩,⟨Z1789,(R Z5717 u107 107),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6714,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3835,Z7421,(R u65 Z207 65)⟩,⟨Z1153,Z4727,Z1153,Z1153⟩,⟨Z1981,Z6040,Z1981,Z1981⟩,⟨(R u57 Z2929 57),Z6866,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R Z4180 u86 86),Z7528,Z436⟩,⟨Z1339,(R Z5192 u86 86),Z1339,Z1339⟩,⟨Z2252,(R Z6280 u110 110),Z2252,Z2252⟩,⟨Z3101,(R Z6978 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z695 78),Z4376,(R Z7693 u110 110),(R u78 Z695 78)⟩,⟨Z1533,Z5405,Z1533,Z1533⟩,⟨Z2576,Z6493,Z2576,Z2576⟩,⟨Z3355,(R Z7131 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,(R Z7292 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z4617 u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z5791 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),Z6755,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3876,Z7444,(R Z277 u86 86)⟩,⟨Z1177,(R Z5080 u86 86),Z1177,Z1177⟩,⟨(R Z2024 u104 104),Z6094,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2945 121),Z6901,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4220 u107 107),(R Z7566 u64 64),(R Z517 u27 27)⟩,⟨(R u91 Z1389 91),Z5255,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,(R Z6334 u110 110),Z2321,Z2321⟩,⟨(R Z3179 u64 64),Z7006,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4413,(R Z7732 u64 64),(R u15 Z715 15)⟩,⟨(R u91 Z1592 91),Z5531,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2634,Z6542,Z2634,Z2634⟩,⟨Z3422,Z7173,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,(R Z7349 u110 110),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),Z4646,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),Z5827,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6788,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z334,Z3930,(R Z7470 u110 110),Z334⟩,⟨(R u57 Z1244 57),(R Z5130 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),(R Z6146 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2981 121),Z6922,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4252,(R (R Z7622 u64 64) u104 104),(R u68 Z580 68)⟩,⟨(R u91 Z1430 91),Z5300,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u15 Z2414 15),(R Z6386 u110 110),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3243,(R Z7031 u110 110),Z3243,Z3243⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4489,(R Z7762 u64 64),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5574,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2675,(R Z6578 u104 104),Z2675,Z2675⟩,⟨Z3506,Z7194,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R Z7391 u64 64),(R u68 Z165 68)⟩,⟨Z1090,Z4697,Z1090,Z1090⟩,⟨Z1938,Z5962,Z1938,Z1938⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6829,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4148 u86 86),Z7498,(R u68 Z377 68)⟩,⟨Z1300,(R (R Z5162 u86 86) u107 107),Z1300,Z1300⟩,⟨(R (R u106 Z2185 106) u110 110),Z6222,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3072,(R Z6942 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z632 78),Z4293,(R Z7656 u110 110),(R u78 Z632 78)⟩,⟨Z1496,Z5360,Z1496,Z1496⟩,⟨(R u112 Z2499 112),Z6453,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3317,Z7083,Z3317,Z3317⟩⟩,⟨⟨Z882,Z4512,(R Z7792 u110 110),Z882⟩,⟨(R u106 Z1743 106),(R Z5672 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2721 53),Z6644,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3563,(R Z7237 u64 64),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,Z7248,(R u1 Z8 1)⟩,⟨Z905,Z4532,(R Z7799 u110 110),Z905⟩,⟨(R u106 Z1755 106),(R Z5679 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2726 53),(R (R Z6658 u104 104) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3794,Z7398,(R u68 Z170 68)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨Z1947,Z5986,Z1947,Z1947⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z6838 u64 64),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4160 u86 86),Z7503,(R u1 Z396 1)⟩,⟨Z1311,(R Z5169 u86 86),Z1311,Z1311⟩,⟨Z2196,Z6238,Z2196,Z2196⟩,⟨(R Z3078 u64 64),Z6957,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z645,Z4303,(R Z7666 u64 64),Z645⟩,⟨(R u32 Z1501 32),Z5368,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R Z2505 u104 104) 112),Z6466,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3323,(R Z7101 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7275,(R u65 Z27 65)⟩,⟨(R u91 Z954 91),(R Z4598 u107 107),(R Z7834 u104 104),(R u91 Z954 91)⟩,⟨(R Z1813 u107 107),Z5727,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2747 117),(R Z6727 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3858,(R Z7428 u104 104),(R u65 Z218 65)⟩,⟨Z1158,(R Z5059 u86 86),Z1158,Z1158⟩,⟨Z1995,Z6058,Z1995,Z1995⟩,⟨(R u121 Z2934 121),(R (R Z6880 u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4185 u86 86),(R Z7540 u104 104),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1373 91),Z5207,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6298,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6989,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4390,(R Z7704 u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1555 32),Z5411,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2598,(R Z6510 u104 104),Z2598,Z2598⟩,⟨Z3375,(R Z7141 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,Z7298,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z4628,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5805 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),Z6761,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3881,Z7451,(R u15 Z301 15)⟩,⟨(R u32 Z1184 32),(R Z5103 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2031,Z6106,Z2031,Z2031⟩,⟨(R u57 Z2951 57),Z6907,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4233,(R Z7577 u64 64),(R u4 Z551 4)⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R Z6346 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3205 u110 110),(R Z7015 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z720 15),Z4418,(R Z7740 u64 64),(R u15 Z720 15)⟩,⟨(R u32 Z1608 32),Z5541,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2658,Z6550,Z2658,Z2658⟩,⟨Z3465,Z7180,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3742,(R Z7361 u64 64),(R u4 Z153 4)⟩,⟨Z1044,Z4676,Z1044,Z1044⟩,⟨(R u117 Z1909 117),Z5836,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),(R Z6800 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3966,(R Z7476 u104 104),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5137 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2126 121),Z6170,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),(R Z6928 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4270,(R Z7637 u104 104),(R u68 Z589 68)⟩,⟨Z1452,Z5310,Z1452,Z1452⟩,⟨(R u15 Z2419 15),Z6409,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3260,(R Z7047 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z814 1),Z4494,(R Z7768 u64 64),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2693 120),(R Z6614 u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3531,(R Z7201 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z7253 u110 110),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z4541,(R Z7812 u110 110),(R Z915 u86 86)⟩,⟨Z1771,Z5693,Z1771,Z1771⟩,⟨(R u53 Z2732 53),Z6682,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3801,Z7404,(R u68 Z174 68)⟩,⟨Z1129,Z4708,Z1129,Z1129⟩,⟨(R (R Z1971 u104 104) u110 110),Z5998,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2918 57),(R Z6852 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4168 u86 86),(R Z7516 u104 104),(R u65 Z415 65)⟩,⟨Z1326,(R Z5180 u86 86),Z1326,Z1326⟩,⟨Z2209,Z6253,Z2209,Z2209⟩,⟨Z3094,(R Z6967 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z681 78),Z4308,(R Z7681 u64 64),(R u78 Z681 78)⟩,⟨Z1507,(R Z5382 u107 107),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6476,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3335,(R Z7114 u110 110),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R Z7281 u104 104),(R u65 Z31 65)⟩,⟨Z966,(R Z4609 u107 107),(R (R Z7841 u64 64) u104 104),Z966⟩,⟨(R Z1817 u107 107),Z5741,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2751 117),Z6731,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3862,Z7434,(R Z249 u14 14)⟩,⟨Z1164,(R Z5070 u86 86),Z1164,Z1164⟩,⟨Z2003,Z6070,Z2003,Z2003⟩,⟨(R u121 Z2938 121),Z6888,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4190,(R (R Z7553 u104 104) u110 110),(R u106 Z476 106)⟩,⟨(R u91 Z1379 91),Z5227,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6995 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4400,(R (R Z7719 u104 104) u110 110),(R u15 Z708 15)⟩,⟨(R u32 Z1562 32),Z5521,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2607,Z6526,Z2607,Z2607⟩,⟨Z3408,Z7155,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,(R Z7303 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4637,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z5810 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),Z6779,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z317,Z3885,Z7458,Z317⟩,⟨(R u32 Z1196 32),(R Z5109 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2053 u56 56),Z6122,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2974 121),(R Z6911 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4243,Z7594,(R u4 Z560 4)⟩,⟨(R u32 Z1412 32),(R Z5279 u107 107),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6361,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3209 u110 110),(R (R Z7023 u104 104) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z724 15),Z4472,Z7749,(R u15 Z724 15)⟩,⟨(R u32 Z1614 32),(R Z5557 u107 107),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2663,Z6557,Z2663,Z2663⟩,⟨Z3491,Z7185,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3749,(R Z7373 u110 110),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z4685,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z5861,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2890 120),Z6815,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4134 u86 86),Z7480,(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5143 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2171 106),Z6194,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3026 121),Z6935,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,(R Z4280 u107 107),(R Z7642 u64 64),Z599⟩,⟨Z1472,Z5329,Z1472,Z1472⟩,⟨(R u112 Z2430 112),(R Z6426 u104 104),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u120 Z3295 120),Z7071,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u65 Z843 65),Z4504,(R Z7781 u64 64),(R u65 Z843 65)⟩,⟨Z1706,(R Z5654 u107 107),Z1706,Z1706⟩,⟨(R u120 Z2699 120),(R Z6630 u104 104),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3540,Z7224,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7261 u110 110),(R u1 Z18 1)⟩,⟨Z930,Z4546,(R (R Z7822 u64 64) u104 104),Z930⟩,⟨Z1782,Z5705,Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z6706 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3823,Z7412,(R u1 Z186 1)⟩,⟨Z1141,Z4724,Z1141,Z1141⟩,⟨(R Z1975 u110 110),Z6030,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2926 57),Z6860,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4172 u86 86),Z7523,(R u65 Z428 65)⟩,⟨Z1336,(R Z5186 u86 86),Z1336,Z1336⟩,⟨Z2215,Z6266,Z2215,Z2215⟩,⟨Z3098,Z6973,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z689 78),Z4373,(R Z7687 u64 64),(R u78 Z689 78)⟩,⟨(R u32 Z1515 32),Z5394,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R Z7124 u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R (R Z7289 u64 64) u110 110),Z35⟩,⟨(R u4 Z978 4),(R Z4613 u107 107),(R Z7847 u64 64),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z5751,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z6744 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3873,(R Z7440 u110 110),(R u78 Z256 78)⟩,⟨Z1172,(R Z5076 u86 86),Z1172,Z1172⟩,⟨Z2021,(R Z6086 u110 110),Z2021,Z2021⟩,⟨(R u121 Z2942 121),Z6898,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4210,(R Z7562 u110 110),Z493⟩,⟨(R u91 Z1386 91),Z5233,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2318,Z6322,Z2318,Z2318⟩,⟨Z3175,(R Z7000 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z712 15),Z4409,(R Z7728 u110 110),(R u15 Z712 15)⟩,⟨(R u15 Z1569 15),Z5527,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2611,Z6537,Z2611,Z2611⟩,⟨Z3417,(R Z7167 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3730,Z7329,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4642,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z5823,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z6784,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,Z3910,(R Z7464 u110 110),Z330⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5114 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6917,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4248,Z7615,(R u4 Z566 4)⟩,⟨(R u91 Z1423 91),Z5289,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,(R Z6380 u104 104),Z2401,Z2401⟩,⟨(R Z3234 u64 64),(R Z7027 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z730 15),Z4481,(R (R Z7758 u64 64) u104 104),(R u15 Z730 15)⟩,⟨(R u32 Z1623 32),Z5564,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2669,(R Z6565 u64 64),Z2669,Z2669⟩,⟨Z3500,Z7191,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3776,(R (R Z7384 u104 104) u110 110),(R u68 Z162 68)⟩,⟨Z1084,Z4690,Z1084,Z1084⟩,⟨Z1933,Z5868,Z1933,Z1933⟩,⟨(R u120 Z2898 120),(R Z6823 u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4143 u86 86),(R (R Z7485 u64 64) u110 110),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R Z5157 u86 86) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),(R Z6212 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6939,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4284,Z7649,(R u15 Z614 15)⟩,⟨Z1476,Z5339,Z1476,Z1476⟩,⟨(R u112 Z2486 112),Z6442,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R u112 Z3302 112),(R Z7078 u110 110),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z859,Z4508,(R Z7787 u110 110),Z859⟩,⟨(R Z1736 u42 42),Z5660,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2709 120),(R Z6638 u110 110),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3550,Z7229,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7268 u110 110),(R u65 Z23 65)⟩,⟨(R Z942 u27 27),Z4552,(R (R Z7829 u64 64) u110 110),(R Z942 u27 27)⟩,⟨Z1790,(R Z5719 u107 107),Z1790,Z1790⟩,⟨(R u117 Z2742 117),Z6716,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R Z7422 u64 64),(R u65 Z208 65)⟩,⟨Z1154,Z4728,Z1154,Z1154⟩,⟨Z1982,Z6042,Z1982,Z1982⟩,⟨(R u121 Z2930 121),(R Z6868 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R Z4181 u86 86),(R Z7530 u64 64),Z440⟩,⟨Z1340,Z5194,Z1340,Z1340⟩,⟨(R (R Z2264 u42 42) u48 48),Z6282,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3102,(R Z6981 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z699 78),Z4380,Z7694,(R u78 Z699 78)⟩,⟨(R u78 Z1536 78),Z5406,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2581,Z6494,Z2581,Z2581⟩,⟨Z3357,Z7132,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3690,Z7293,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z4618 u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z5793 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),Z6756,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,Z3877,(R Z7447 u104 104),Z281⟩,⟨Z1178,(R Z5082 u86 86),Z1178,Z1178⟩,⟨(R Z2026 u104 104),(R Z6098 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2946,Z6902,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z522 91),Z4222,Z7567,(R u91 Z522 91)⟩,⟨(R u91 Z1390 91),Z5256,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2334,(R Z6336 u110 110),Z2334,Z2334⟩,⟨(R Z3180 u64 64),(R Z7008 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4414,(R Z7735 u104 104),(R u15 Z716 15)⟩,⟨Z1594,Z5534,Z1594,Z1594⟩,⟨Z2635,(R Z6545 u104 104),Z2635,Z2635⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,Z7350,(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),Z4647,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z5829,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6789 u110 110),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3938 u107 107),Z7471,(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),(R Z5132 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2102 57),Z6150,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6923,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4258,(R Z7627 u110 110),(R u68 Z581 68)⟩,⟨Z1435,Z5301,Z1435,Z1435⟩,⟨Z2415,Z6390,Z2415,Z2415⟩,⟨Z3247,(R Z7032 u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4490,(R Z7763 u110 110),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5575,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2680,(R Z6586 u110 110),Z2680,Z2680⟩,⟨Z3522,Z7195,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R Z7392 u110 110),(R u68 Z166 68)⟩,⟨Z1093,Z4698,Z1093,Z1093⟩,⟨Z1939,Z5966,Z1939,Z1939⟩,⟨(R u120 Z2907 120),Z6831,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4154 u86 86) u107 107),Z7499,(R Z384 u104 104)⟩,⟨Z1302,(R (R Z5163 u86 86) u107 107),Z1302,Z1302⟩,⟨(R u106 Z2186 106),Z6224,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3073 u64 64),Z6943,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4294,Z7657,(R u78 Z633 78)⟩,⟨Z1497,Z5361,Z1497,Z1497⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z6454,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,⟨Z3318,Z7086,Z3318,Z3318⟩⟩,⟨⟨Z885,(R Z4518 u107 107),(R (R Z7793 u64 64) u110 110),Z885⟩,⟨Z1744,(R Z5674 u107 107),Z1744,Z1744⟩,⟨(R u53 Z2722 53),Z6646,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,Z7241,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,Z7250,(R u1 Z9 1)⟩,⟨(R Z911 u86 86),Z4533,Z7801,(R Z911 u86 86)⟩,⟨Z1761,Z5681,Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R Z6662 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3797,Z7400,(R u68 Z171 68)⟩,⟨Z1100,Z4705,Z1100,Z1100⟩,⟨Z1949,Z5989,Z1949,Z1949⟩,⟨(R u57 Z2914 57),(R Z6844 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4165 u86 86),(R Z7508 u110 110),(R u1 Z398 1)⟩,⟨Z1313,(R Z5170 u86 86),Z1313,Z1313⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨Z3087,(R Z6958 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z651 u79 79),Z4304,(R Z7672 u64 64),(R Z651 u79 79)⟩,⟨(R u32 Z1502 32),Z5370,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),(R Z6470 u104 104),(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,⟨Z3327,(R Z7103 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7277 u64 64),(R u65 Z28 65)⟩,⟨Z956,(R Z4600 u107 107),(R (R Z7837 u104 104) u110 110),Z956⟩,⟨Z1814,Z5729,Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6728,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R Z7430 u110 110),(R u65 Z219 65)⟩,⟨Z1160,(R Z5065 u86 86),Z1160,Z1160⟩,⟨Z1998,Z6061,Z1998,Z1998⟩,⟨(R u121 Z2935 121),(R Z6882 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4186 u86 86),(R Z7542 u110 110),(R u106 Z470 106)⟩,⟨(R u91 Z1374 91),Z5223,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6302,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6990,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4391,(R Z7706 u104 104),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5415,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2599,Z6514,Z2599,Z2599⟩,⟨Z3376,Z7142,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7299,Z88⟩,⟨(R u68 Z1002 68),Z4629,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R Z5806 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),Z6762,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z304,Z3882,(R Z7452 u64 64),Z304⟩,⟨(R u32 Z1187 32),(R Z5104 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2034,Z6110,Z2034,Z2034⟩,⟨(R u57 Z2953 57),Z6908,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4234,Z7585,(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),Z5265,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2346 u110 110),Z6350,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3206,(R Z7018 u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u15 Z721 15),Z4419,(R Z7744 u110 110),(R u15 Z721 15)⟩,⟨(R u32 Z1609 32),(R Z5551 u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2659,Z6552,Z2659,Z2659⟩,⟨Z3467,Z7181,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3743,(R Z7366 u110 110),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z4681,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),Z5837,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2846 117),(R Z6802 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3970,(R Z7477 u104 104),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z5139 u86 86) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6174,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z6929,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4272,(R Z7639 u110 110),(R u68 Z590 68)⟩,⟨Z1469,Z5311,Z1469,Z1469⟩,⟨(R u15 Z2420 15),Z6410,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3263,(R Z7049 u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z823 1),Z4496,(R Z7775 u64 64),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5584,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2696,Z6618,Z2696,Z2696⟩,⟨Z3534,Z7212,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,Z7254,(R u1 Z13 1)⟩,⟨(R Z916 u86 86),Z4542,(R (R Z7814 u64 64) u110 110),(R Z916 u86 86)⟩,⟨Z1776,Z5697,Z1776,Z1776⟩,⟨(R u53 Z2735 53),(R Z6690 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,Z3803,(R Z7407 u110 110),Z175⟩,⟨Z1134,Z4721,Z1134,Z1134⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6006 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2920 57),(R Z6855 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4169 u86 86),(R Z7518 u110 110),(R u65 Z418 65)⟩,⟨Z1328,(R Z5181 u86 86),Z1328,Z1328⟩,⟨Z2210,Z6254,Z2210,Z2210⟩,⟨Z3095,Z6968,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z683 78),Z4310,(R Z7682 u110 110),(R u78 Z683 78)⟩,⟨Z1509,(R Z5387 u107 107),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6478 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,(R Z7117 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7282 u64 64) u104 104),(R u65 Z32 65)⟩,⟨Z970,(R Z4610 u107 107),(R (R Z7842 u64 64) u104 104),Z970⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z6734,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3864,Z7435,(R Z250 u14 14)⟩,⟨Z1165,(R Z5071 u86 86),Z1165,Z1165⟩,⟨Z2014,Z6074,Z2014,Z2014⟩,⟨(R u121 Z2939 121),Z6889,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4198,(R Z7554 u104 104),(R u78 Z478 78)⟩,⟨(R u91 Z1381 91),Z5229,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2299,Z6312,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6997 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4401,(R Z7720 u104 104),(R u15 Z709 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5523 u107 107),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2608,(R Z6530 u64 64),Z2608,Z2608⟩,⟨Z3412,(R (R Z7159 u104 104) u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,Z7304,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4638,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z5814 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),Z6781,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z323,Z3886,(R Z7460 u64 64),Z323⟩,⟨(R Z1205 u56 56),(R Z5110 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6126,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6913 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4244,(R Z7596 u64 64),(R u4 Z561 4)⟩,⟨(R u32 Z1413 32),(R Z5282 u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6362,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3211,(R Z7024 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z725 15),(R Z4477 u107 107),Z7751,(R u15 Z725 15)⟩,⟨(R u32 Z1617 32),(R Z5558 u107 107),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2665,Z6558,Z2665,Z2665⟩,⟨Z3493,(R Z7187 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R Z7379 u110 110),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z4686,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1919,Z5862,Z1919,Z1919⟩,⟨(R u120 Z2892 120),Z6818,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4136 u86 86),Z7481,(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5145 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2176 106),Z6202,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3027 121),Z6936,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4281,Z7643,(R u15 Z611 15)⟩,⟨Z1473,Z5335,Z1473,Z1473⟩,⟨(R u112 Z2435 112),Z6430,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 Z3296 112),Z7072,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u65 Z845 65),Z4505,(R (R Z7783 u104 104) u110 110),(R u65 Z845 65)⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨(R u120 Z2703 120),(R Z6632 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3543,(R Z7226 u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7262,(R u65 Z20 65)⟩,⟨(R Z938 u27 27),Z4548,(R Z7823 u110 110),(R Z938 u27 27)⟩,⟨Z1787,Z5706,Z1787,Z1787⟩,⟨(R u117 Z2739 117),(R Z6712 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3830,Z7418,(R u65 Z202 65)⟩,⟨Z1146,Z4725,Z1146,Z1146⟩,⟨(R (R Z1976 u104 104) u110 110),Z6034,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2927 57),(R Z6862 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4177 u86 86),(R Z7525 u104 104),(R u65 Z430 65)⟩,⟨Z1337,(R Z5190 u86 86),Z1337,Z1337⟩,⟨Z2242,(R Z6270 u104 104),Z2242,Z2242⟩,⟨Z3099,Z6974,Z3099,Z3099⟩⟩,⟨⟨(R u78 Z690 78),Z4374,Z7688,(R u78 Z690 78)⟩,⟨Z1518,Z5395,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z7290,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4614 u107 107),(R (R Z7850 u64 64) u110 110),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z5752,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z6745,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3874,Z7441,(R u78 Z263 78)⟩,⟨Z1174,(R Z5077 u86 86),Z1174,Z1174⟩,⟨Z2022,Z6089,Z2022,Z2022⟩,⟨(R u121 Z2943 121),Z6899,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4212,(R (R Z7563 u64 64) u110 110),(R u15 Z500 15)⟩,⟨(R u91 Z1387 91),Z5234,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2319,(R Z6326 u104 104),Z2319,Z2319⟩,⟨Z3177,(R Z7003 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z713 15),Z4410,(R (R Z7729 u64 64) u110 110),(R u15 Z713 15)⟩,⟨(R u15 Z1573 15),Z5529,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2613,Z6538,Z2613,Z2613⟩,⟨Z3418,(R (R Z7169 u64 64) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,Z7340,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z4643,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),Z5825,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),Z6785,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3918,(R Z7467 u64 64),(R Z332 u79 79)⟩,⟨Z1235,(R Z5127 u86 86),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6142,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2979 121),Z6920,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4250,(R Z7617 u64 64),(R u68 Z574 68)⟩,⟨(R u91 Z1424 91),Z5290,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,Z6382,Z2412,Z2412⟩,⟨(R Z3235 u64 64),Z7028,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z731 15),Z4482,(R Z7759 u110 110),(R u15 Z731 15)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5565,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2670,(R Z6566 u64 64),Z2670,Z2670⟩,⟨Z3501,Z7192,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3778,(R (R Z7387 u64 64) u104 104),(R u68 Z163 68)⟩,⟨Z1087,Z4691,Z1087,Z1087⟩,⟨Z1935,Z5872,Z1935,Z1935⟩,⟨(R u120 Z2900 120),(R Z6825 u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4144 u86 86),(R Z7487 u64 64),(R u68 Z371 68)⟩,⟨Z1288,(R (R Z5159 u86 86) u107 107),Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u110 110),Z6214,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6940 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4290,(R Z7651 u64 64),(R u15 Z615 15)⟩,⟨Z1487,Z5352,Z1487,Z1487⟩,⟨(R u112 Z2487 112),(R Z6448 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u120 (R u112 Z3304 112) 120),Z7079,(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z864,Z4509,(R Z7790 u64 64),Z864⟩,⟨(R Z1737 u42 42),Z5661,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u120 Z2710 120),Z6641,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3553,(R Z7234 u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7269,(R u65 Z24 65)⟩,⟨(R Z943 u27 27),(R Z4590 u107 107),(R Z7831 u64 64),(R Z943 u27 27)⟩,⟨Z1792,(R Z5722 u107 107),Z1792,Z1792⟩,⟨(R u117 Z2743 117),Z6717,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,Z7423,(R u65 Z212 65)⟩,⟨Z1155,Z4730,Z1155,Z1155⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R Z6871 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4182 u86 86),(R Z7533 u104 104),(R Z461 u14 14)⟩,⟨(R u91 Z1368 91),Z5200,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2266 u42 42),Z6284,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3103,Z6982,Z3103,Z3103⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4386 u107 107),(R Z7696 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R u78 Z1545 78),Z5407,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,Z6496,Z2582,Z2582⟩,⟨Z3359,(R Z7133 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,Z7295,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z4620 u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),(R Z5794 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6757,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u15 Z289 15),Z3878,Z7448,(R u15 Z289 15)⟩,⟨Z1179,(R Z5085 u86 86),Z1179,Z1179⟩,⟨(R Z2027 u104 104),(R Z6100 u64 64),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2947 57),Z6904,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4223,(R Z7574 u110 110),(R (R Z541 u79 79) u107 107)⟩,⟨(R u91 Z1391 91),Z5257,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨(R Z3181 u64 64),(R Z7010 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4415,(R Z7737 u110 110),(R u15 Z717 15)⟩,⟨(R u91 Z1597 91),Z5536,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R Z6546 u104 104),Z2639,Z2639⟩,⟨Z3427,Z7177,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3738,Z7353,(R u4 Z147 4)⟩,⟨(R u53 Z1036 53),Z4648,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),Z5830,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6792 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3942,(R Z7473 u64 64),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R Z5133 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6154 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2999,Z6924,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),Z4260,(R Z7631 u64 64),(R u68 Z583 68)⟩,⟨Z1436,Z5302,Z1436,Z1436⟩,⟨(R u15 Z2416 15),Z6394,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3256,(R (R Z7033 u64 64) u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4491,(R Z7764 u110 110),(R u112 (R u78 Z797 78) 112)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5576,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2681,(R Z6588 u110 110),Z2681,Z2681⟩,⟨Z3527,(R Z7196 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R Z7393 u110 110),(R u68 Z167 68)⟩,⟨Z1095,Z4700,Z1095,Z1095⟩,⟨Z1940,Z5970,Z1940,Z1940⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6833 u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z387,(R (R Z4156 u86 86) u107 107),(R Z7500 u64 64),Z387⟩,⟨Z1305,(R (R Z5164 u86 86) u107 107),Z1305,Z1305⟩,⟨(R (R u106 Z2187 106) u110 110),Z6226,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3074 u64 64),(R Z6945 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4296,(R Z7659 u64 64),(R u78 Z634 78)⟩,⟨Z1498,Z5362,Z1498,Z1498⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6456,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,⟨Z3319,(R Z7089 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z888,(R Z4520 u107 107),(R Z7795 u64 64),Z888⟩,⟨(R u106 Z1746 106),(R Z5675 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2723 53),(R Z6652 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3568,(R Z7242 u104 104),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R Z7251 u104 104),(R u1 Z10 1)⟩,⟨(R Z913 u86 86),Z4534,(R Z7805 u104 104),(R Z913 u86 86)⟩,⟨Z1765,Z5685,Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z6666 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3799,Z7401,(R u68 Z172 68)⟩,⟨Z1101,Z4706,Z1101,Z1101⟩,⟨Z1957,Z5990,Z1957,Z1957⟩,⟨(R u57 Z2916 57),(R Z6847 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4166 u86 86),(R Z7511 u64 64),(R u1 Z404 1)⟩,⟨Z1314,(R Z5171 u86 86),Z1314,Z1314⟩,⟨Z2204,Z6246,Z2204,Z2204⟩,⟨Z3088,Z6960,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z679 78),Z4305,(R (R Z7674 u104 104) u110 110),(R u78 Z679 78)⟩,⟨(R u32 Z1504 32),Z5371,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6472 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,Z7104,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R (R Z7279 u104 104) u110 110),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),(R Z4602 u107 107),(R (R Z7838 u104 104) u110 110),(R u91 Z958 91)⟩,⟨(R Z1815 u107 107),Z5730,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2749 117),Z6729,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z3860,Z7431,Z225⟩,⟨Z1161,(R Z5067 u86 86),Z1161,Z1161⟩,⟨Z2001,Z6062,Z2001,Z2001⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4187 u86 86),Z7549,(R u78 Z472 78)⟩,⟨(R u91 Z1375 91),Z5224,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6306,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4392,(R Z7708 u110 110),(R u15 Z706 15)⟩,⟨(R u32 Z1557 32),Z5416,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2601,(R Z6518 u110 110),Z2601,Z2601⟩,⟨Z3378,(R Z7144 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,Z7300,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4630,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5808 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),(R Z6763 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z310,Z3883,(R Z7455 u104 104),Z310⟩,⟨(R u32 Z1190 32),(R (R Z5106 u86 86) u107 107),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6114,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2955 57),Z6909,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4236,Z7586,(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),Z5266,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2347,Z6354,Z2347,Z2347⟩,⟨(R Z3207 u110 110),Z7019,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u15 Z722 15),Z4420,Z7745,(R u15 Z722 15)⟩,⟨(R u32 Z1611 32),(R Z5554 u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,(R Z6553 u110 110),Z2660,Z2660⟩,⟨Z3488,(R Z7182 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3745,Z7367,(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),Z4682,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),Z5856,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),Z6803,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4122 u86 86),(R (R Z7478 u64 64) u104 104),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R Z5140 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2164 106),Z6178,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),(R Z6931 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4277 u107 107),Z7640,(R u68 Z592 68)⟩,⟨Z1470,Z5312,Z1470,Z1470⟩,⟨(R u15 Z2421 15),Z6418,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u120 Z3292 120),Z7065,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u1 Z825 1),Z4501,(R Z7778 u110 110),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5585,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2697 120),Z6622,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3536,Z7216,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R Z7256 u64 64),(R u1 Z14 1)⟩,⟨Z917,Z4544,(R (R Z7819 u104 104) u110 110),Z917⟩,⟨Z1777,Z5700,Z1777,Z1777⟩,⟨(R u53 Z2736 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3806,Z7409,(R u1 Z176 1)⟩,⟨Z1135,Z4722,Z1135,Z1135⟩,⟨(R Z1973 u104 104),Z6022,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2921 57),Z6856,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u86 86),(R Z7521 u64 64),(R u65 Z424 65)⟩,⟨Z1331,(R Z5182 u86 86),Z1331,Z1331⟩,⟨Z2212,Z6258,Z2212,Z2212⟩,⟨Z3096,(R Z6970 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z684 78),Z4311,(R (R Z7684 u64 64) u110 110),(R u78 Z684 78)⟩,⟨(R u32 Z1511 32),(R Z5388 u107 107),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6481,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,Z7119,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,(R Z7283 u110 110),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4611 u107 107),(R Z7843 u110 110),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5746,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z6738,Z2753,Z2753⟩⟩,⟨⟨(R Z253 u14 14),Z3866,Z7437,(R Z253 u14 14)⟩,⟨Z1167,(R Z5072 u86 86),Z1167,Z1167⟩,⟨Z2016,(R Z6078 u104 104),Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R Z6895 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4200,(R (R Z7556 u64 64) u104 104),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1384 91),Z5230,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2304,Z6314,Z2304,Z2304⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6998,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4402,(R (R Z7722 u64 64) u104 104),(R u15 Z710 15)⟩,⟨(R u15 Z1567 15),Z5524,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2609,Z6533,Z2609,Z2609⟩,⟨Z3413,(R Z7160 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,(R Z7306 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z4640,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R Z5815 u107 107),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z6782,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3903 u86 86),(R Z7462 u104 104),(R Z328 u79 79)⟩,⟨(R u120 Z1215 120),(R Z5112 u86 86),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6129,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2976 121),Z6914,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4246,(R Z7601 u110 110),(R u4 Z563 4)⟩,⟨(R Z1418 u27 27),(R Z5283 u107 107),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6374,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R Z3232 u64 64),(R Z7025 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4478 u107 107),(R Z7753 u64 64),(R u15 Z728 15)⟩,⟨(R u32 Z1618 32),Z5561,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2666,Z6561,Z2666,Z2666⟩,⟨Z3495,Z7188,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,Z7380,(R u68 Z160 68)⟩,⟨(R Z1070 u86 86),Z4688,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,⟨(R u120 Z2894 120),Z6819,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4141 u86 86),(R Z7483 u110 110),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5146 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2177 106),Z6206,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6937,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4282,(R Z7646 u104 104),(R u15 Z612 15)⟩,⟨Z1474,Z5337,Z1474,Z1474⟩,⟨Z2441,Z6432,Z2441,Z2441⟩,⟨(R u120 (R u112 Z3298 112) 120),Z7075,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u65 Z849 65),Z4506,(R Z7784 u104 104),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z5657,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2704 120),Z6634,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7264 u64 64),(R u65 Z21 65)⟩,⟨Z940,Z4549,Z7824,Z940⟩,⟨Z1788,Z5707,Z1788,Z1788⟩,⟨(R u117 Z2740 117),Z6713,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3833,Z7420,(R u65 Z206 65)⟩,⟨Z1151,Z4726,Z1151,Z1151⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R Z6865 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4178 u86 86),(R Z7527 u110 110),(R u65 Z431 65)⟩,⟨Z1338,(R Z5191 u86 86),Z1338,Z1338⟩,⟨Z2250,Z6274,Z2250,Z2250⟩,⟨Z3100,(R Z6976 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z692 78),Z4375,(R Z7691 u104 104),(R u78 Z692 78)⟩,⟨(R u78 Z1532 78),Z5396,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2560,(R Z6492 u64 64),Z2560,Z2560⟩,⟨Z3353,Z7129,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,(R Z7291 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z4616 u107 107),(R Z7852 u64 64),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5790 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z6751,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3875,(R Z7443 u64 64),(R u78 Z269 78)⟩,⟨Z1175,(R (R Z5079 u86 86) u107 107),Z1175,Z1175⟩,⟨Z2023,Z6092,Z2023,Z2023⟩,⟨(R u121 Z2944 121),(R Z6900 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4218 u107 107),(R Z7565 u64 64),(R u15 Z506 15)⟩,⟨(R u91 Z1388 91),(R Z5249 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2320,Z6330,Z2320,Z2320⟩,⟨Z3178,(R Z7005 u110 110),Z3178,Z3178⟩⟩,⟨⟨(R u15 Z714 15),Z4412,(R Z7731 u64 64),(R u15 Z714 15)⟩,⟨(R u91 Z1590 91),Z5530,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,Z6541,Z2623,Z2623⟩,⟨Z3420,(R Z7171 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R Z7342 u64 64),(R u4 Z144 4)⟩,⟨Z1023,Z4644,Z1023,Z1023⟩,⟨(R u53 Z1888 53),Z5826,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6787 u104 104),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z333 u79 79),Z3926,Z7469,(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5129 u86 86) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),Z6144,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6921,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4251,(R Z7620 u104 104),(R u68 Z577 68)⟩,⟨(R u91 Z1429 91),Z5291,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2413,Z6384,Z2413,Z2413⟩,⟨Z3237,(R Z7030 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z758,Z4484,Z7760,Z758⟩,⟨(R (R u32 Z1629 32) u64 64),Z5572,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2674,(R Z6568 u64 64),Z2674,Z2674⟩,⟨Z3505,Z7193,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3780,(R Z7388 u110 110),(R u68 Z164 68)⟩,⟨Z1088,Z4692,Z1088,Z1088⟩,⟨Z1937,Z5914,Z1937,Z1937⟩,⟨(R u120 Z2903 120),(R Z6828 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4146 u86 86),(R Z7495 u104 104),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z5160 u86 86) u107 107),Z1299,Z1299⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6218 u110 110),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3052,Z6941,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z631 78),Z4291,(R Z7654 u104 104),(R u78 Z631 78)⟩,⟨Z1495,(R Z5354 u107 107),Z1495,Z1495⟩,⟨(R u112 Z2490 112),Z6450,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u120 (R u112 Z3307 112) 120),(R Z7081 u64 64),(R u120 (R u112 Z3307 112) 120),(R u120 (R u112 Z3307 112) 120)⟩⟩,⟨⟨Z871,Z4510,(R Z7791 u110 110),Z871⟩,⟨(R Z1738 u42 42),Z5662,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2716,Z6642,Z2716,Z2716⟩,⟨Z3559,Z7235,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7272 u104 104),(R u65 Z25 65)⟩,⟨(R u91 Z948 91),(R Z4592 u107 107),(R Z7832 u64 64),(R u91 Z948 91)⟩,⟨Z1797,(R Z5723 u107 107),Z1797,Z1797⟩,⟨(R u117 Z2744 117),Z6722,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3841,Z7424,(R u65 Z213 65)⟩,⟨Z1156,Z4732,Z1156,Z1156⟩,⟨Z1986,Z6050,Z1986,Z1986⟩,⟨(R u121 Z2932 121),(R (R Z6873 u64 64) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4183 u86 86),(R Z7535 u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1370 91),Z5205,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2267 u48 48),Z6286,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3104,Z6985,Z3104,Z3104⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4387 u107 107),(R Z7701 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5409,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2583,Z6498,Z2583,Z2583⟩,⟨Z3372,Z7134,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3692,Z7296,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z4625,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z5795 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6758 u104 104),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u15 Z290 15),Z3879,(R Z7449 u110 110),(R u15 Z290 15)⟩,⟨Z1181,(R Z5086 u86 86),Z1181,Z1181⟩,⟨(R Z2028 u104 104),Z6102,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2948 57),Z6905,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4224,Z7575,Z546⟩,⟨(R u91 Z1392 91),(R Z5259 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2342 u110 110),Z6340,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3182 u64 64),(R Z7012 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4416,Z7738,(R u15 Z718 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5537,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2647,(R Z6548 u104 104),Z2647,Z2647⟩,⟨Z3460,Z7178,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,(R Z7358 u110 110),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),Z4673,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z5831,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),Z6796,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3954,(R Z7474 u104 104),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R Z5135 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6162,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),Z6925,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4266,Z7633,(R u68 Z586 68)⟩,⟨(R Z1446 u96 96),Z5305,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u15 Z2417 15),(R Z6398 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3258,(R Z7035 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4492,(R (R Z7765 u64 64) u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u1 Z1663 1),Z5578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2689 u56 56),Z6602,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3528,(R Z7198 u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R (R Z7394 u64 64) u110 110),(R u68 Z168 68)⟩,⟨Z1097,Z4701,Z1097,Z1097⟩,⟨Z1942,Z5974,Z1942,Z1942⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z6835 u110 110),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4157 u86 86),Z7501,(R u1 Z389 1)⟩,⟨Z1309,(R Z5166 u86 86),Z1309,Z1309⟩,⟨(R (R u106 Z2188 106) u110 110),Z6234,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3075 u64 64),(R Z6955 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4301,(R Z7661 u104 104),(R u78 Z635 78)⟩,⟨Z1499,Z5365,Z1499,Z1499⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6458,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3320,(R Z7091 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z894,Z4524,(R Z7796 u64 64),Z894⟩,⟨(R u106 Z1749 106),(R Z5677 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2724 53),(R Z6654 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3581,(R Z7244 u110 110),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36505 ok36505)
