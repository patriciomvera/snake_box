import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s31906 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 990895282853200012) (lf 9371729702649489375262) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228309023) (lf 9298122896727891165262) (lf 4228309023) (lf 4228309023)) (node (lf 8523571231) (lf 8117243010447808053262) (lf 8523571231) (lf 8523571231))) (node (node (lf 1646725) (lf 3391859) (lf 1646725) (lf 1646725)) (node (lf 15369412773) (lf 6862999539014284247086) (lf 15369412773) (lf 15369412773)) (node (lf 127007486173379) (lf 1022405085873045518) (lf 127007486173379) (lf 127007486173379)) (node (lf 1049465172316979368) (lf 8560009908611962896406) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288604689) (lf 95666572296238) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 9371783757939645825076) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1022424878290599968) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1153029267484344352) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 1144016568860000314) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 125352379449398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401671) (lf 1022438074443595838) (lf 5973401671) (lf 5973401671)) (node (lf 1153060609606975676) (lf 1153029269363392572) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 2080595991) (lf 981871586225602590) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196232862) (lf 9298140915524447191126) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 827491) (lf 1153012773601722382) (lf 827491) (lf 827491))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 1035923583082487942) (lf 7527109347266800336942) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973352521) (lf 1022405086275698708) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 8560136009401529499670) (lf 1859787) (lf 1859787))) (node (node (lf 5570207763) (lf 1026919677798285319) (lf 5570207763) (lf 5570207763)) (node (lf 105015105904783) (lf 9298122882434240004148) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416623758) (lf 1022438072698765348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131109) (lf 1153025969217847332) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 1144027564110495822) (lf 14564139161) (lf 14564139161)) (node (lf 3825655849) (lf 7896134307331279798330) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1022438075651555408) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 1153042463637340222) (lf 3293443) (lf 3293443)))) (node (node (node (lf 565253) (lf 3227973) (lf 565253) (lf 565253)) (node (lf 105014032031887) (lf 8043699237328807100446) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 1135026961187274842) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 1153040261392826382) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1187981) (lf 837756401169678366) (lf 1187981) (lf 1187981)) (node (lf 15637749927) (lf 927837188803641390) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022401787874983958) (lf 6107553867) (lf 6107553867)) (node (lf 1958119) (lf 8117396139432208695322) (lf 1958119) (lf 1958119))) (node (node (lf 10182836929063844724740) (lf 112159246352438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1450129) (lf 981886979388424246) (lf 1450129) (lf 1450129)) (node (lf 5839151123) (lf 1022420481317765168) (lf 5839151123) (lf 5839151123)) (node (lf 8523800679) (lf 1153022671488221232) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 1135026961925505114) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 9298140900131284402234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820241050) (lf 6936642381429482881036) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3293453))) (node (node (node (lf 335879) (lf 3490145) (lf 335879) (lf 335879)) (node (lf 2886000675) (lf 963857189729648670) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1022408384273760268) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 7674692292762348781588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113810124955787) (lf 810743599364210734) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550758563) (lf 918833285130797108) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 1022407285701640218) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753462165712) (lf 6936804522011184791584) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 47832447049751) (lf 918836587625283642) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 1035941170838618166) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836805) (lf 140749837197368) (lf 14832836805) (lf 14832836805)) (node (lf 1024123) (lf 7969849224932702535736) (lf 1024123) (lf 1024123))) (node (node (lf 12684845197) (lf 138547525812344) (lf 12684845197) (lf 12684845197)) (node (lf 8389107771) (lf 963882478497087564) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 7231952416195958210572) (lf 16980353229) (lf 16980353229)) (lf 3227927)))) (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (node (lf 18144022454295) (lf 7600869293167915466782) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341855) (lf 981897976518230094) (lf 8523341855) (lf 8523341855)) (node (lf 8523472927) (lf 7010456380421731205134) (lf 8523472927) (lf 8523472927))) (node (node (lf 1384601) (lf 3252619) (lf 1384601) (lf 1384601)) (node (lf 56628540153895) (lf 9297969756748374245422) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1022418280012775438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 1153012774138593302) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 1144009971924451374) (lf 10805715087) (lf 10805715087)) (node (lf 61026184060967) (lf 918833288083767348) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 1022438072430329888) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 7969930276531855818784) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 1026932874152804428) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 1144040757645852726) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 1022425980218163268) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 8117504244514963456060) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 34636696838159) (lf 1144001175226859550) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228325425) (lf 9371972927815693402198) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 7010591488410552565774) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 3288670247) (lf 8412553062806469427246) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1022418280415428628) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1153025968278323222) (lf 1663147) (lf 1663147))) (node (node (lf 5570256915) (lf 98964099989511) (lf 5570256915) (lf 5570256915)) (node (lf 8781442908838841073806) (lf 9298140896832749518900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448841) (lf 1022418281623388198) (lf 5436448841) (lf 5436448841)) (node (lf 7852564533) (lf 1153018272770555942) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707987) (lf 1035945571099918422) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639541) (lf 927843785873408058) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 140754334384208) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 1153042464174211142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 855771900802187406) (lf 9298077834343338311710) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624713411) (lf 9371981942711529554020) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1153009475469443092) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 25840603766799) (lf 981871586225405959) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416589993) (lf 9298122879135705120814) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 1022413882503069718) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 7969849208440028119066) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243022086067363844) (lf 119852807667719) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3557187603) (lf 1135009369000722486) (lf 3557187603) (lf 3557187603)) (node (lf 1728707) (lf 1022438073504071728) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 1153029268558086192) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194820755) (lf 125353252028516) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124557991190806554) (lf 9298185936127558189114) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 1153006176397639692) (lf 1810525) (lf 1810525)) (lf 3244303))) (node (node (node (lf 598033) (lf 3408231) (lf 598033) (lf 598033)) (node (lf 12013854883) (lf 981871588239163422) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 1022421578413490188) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 1153025968144105492) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600770206283894702214) (lf 837765197262700590) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879669901) (lf 1026919677798301748) (lf 11879669901) (lf 11879669901)) (node (lf 100344827939109294114897932) (lf 1022424877887946778) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753059315888) (lf 7969822190140798730272) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 84023517546408279848181766) (lf 981886982274367546) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568007182266614972436) (lf 981902372551442486) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564237461) (lf 1022424880169648188) (lf 14564237461) (lf 14564237461)) (node (lf 2072827) (lf 1153029269094957112) (lf 2072827) (lf 2072827))) (node (node (lf 12684894357) (lf 1144052852273938437) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 981896877006602316) (lf 12685107381) (lf 12685107381)) (node (lf 745503) (lf 1153024868095590412) (lf 745503) (lf 745503)) (lf 3162395)))) (node (node (node (node (lf 548875) (lf 3375413) (lf 548875) (lf 548875)) (node (lf 18144022421519) (lf 8486313008707584557086) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672815) (lf 9298185947122674466894) (lf 69823216672815) (lf 69823216672815)) (node (lf 729169) (lf 6936696425724523053070) (lf 729169) (lf 729169))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 927837185984872494) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1022425976594284558) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 7010591492808599076886) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 837768495797583924) (lf 14026940557) (lf 14026940557)) (node (lf 91277957943850287122169894) (lf 8043708256622689763380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1022408385884373028) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 1153040262600785952) (lf 2056403) (lf 2056403))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 7600977394952135344186) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1044959921273897028) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118619838) (lf 1153042463503122492) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 88521357615255) (lf 8043618172535514284062) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094107681) (lf 1144031961552978006) (lf 4094107681) (lf 4094107681)) (node (lf 1876069) (lf 7010609502809062080526) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825541157) (lf 9371783754641110941742) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1130511268542185492) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 1153042460952985622) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 1144013269854748677) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 9298194940028278063156) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1022425978204897318) (lf 14027448521) (lf 14027448521)) (node (lf 2007269) (lf 7010609516003201613862) (lf 2007269) (lf 2007269))) (node (node (lf 10404369013426501148690) (lf 1144031962022789206) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 101716906541208) (lf 8412679170193105797178) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311374549144) (lf 140754334449752) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227913) (lf 1153042465382170712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 2214846481) (lf 8412643126002923978782) (lf 2214846481) (lf 2214846481)) (node (lf 8338874188302428700867) (lf 1144052852273938552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 6936768486617095995412) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81604190059559036492267526) (lf 1026907583170199559) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959808043) (lf 9371927869829187059758) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1022425977131155478) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 1153042461221421082) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 9060679734) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 981896874993221686) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1022420481854636088) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 1153042462697816112) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618172539877081226) (lf 1144039658738401380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 9371981919621785370682) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369933) (lf 7674566187574735667212) (lf 8389369933) (lf 8389369933)) (lf 3178773))) (node (node (node (lf 79791760605869320014184452) (lf 3260777) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 10773132748219717271556) (lf 1026907584512950302) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630151012419) (lf 1022435872064864268) (lf 56630151012419) (lf 56630151012419)) (node (lf 108807751456828358694338600) (lf 5903651740395191353366) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 963865983540641797) (lf 1187857) (lf 1187857)) (node (lf 11879620749) (lf 1144013269854765108) (lf 11879620749) (lf 11879620749)) (node (lf 114912724033677) (lf 1022438072027676698) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 7674692299359418548256) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 1035930177802911802) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 1135024762163740726) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 1044959920737026108) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072701) (lf 8117504242315940200504) (lf 2072701) (lf 2072701))) (node (node (lf 14832607393) (lf 6641611579735509680158) (lf 14832607393) (lf 14832607393)) (node (lf 16980091061) (lf 9298185946023162839116) (lf 16980091061) (lf 16980091061)) (node (lf 1040463) (lf 1153042460281896972) (lf 1040463) (lf 1040463)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846479) (lf 837756396002263070) (lf 2214846479) (lf 2214846479)) (node (lf 140200551768223) (lf 9372081009808703979598) (lf 140200551768223) (lf 140200551768223)) (node (lf 6241853473) (lf 1153009475066789902) (lf 6241853473) (lf 6241853473))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 127005338427555) (lf 1035923578652377134) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 1022438071222370318) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 1153022669743390742) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 963869285364187188) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 8043744285419708792884) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656582) (lf 1022421580024102948) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1728691) (lf 1153018272636338212) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 113258624122958) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 8486421110491804434490) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270019068054) (lf 1022435875957178438) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249059068) (lf 7969930293024530235454) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 105014166282391) (lf 9297996769550045495326) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441185969646010400) (lf 9298185953719744233562) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076771388835266596) (lf 1153029266276384782) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1207006482650996740) (lf 810734803405406238) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7046897705) (lf 9298077843139431333934) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 1022438071625023508) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 1153009475872096282) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 102263507337270) (lf 12013756563) (lf 12013756563)) (node (lf 1450159) (lf 9372080995515052818484) (lf 1450159) (lf 1450159)) (node (lf 941365585509941392) (lf 1022438072832983078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 1153030367398641702) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550660251) (lf 1026940570868416602) (lf 12550660251) (lf 12550660251)) (node (lf 12416516248) (lf 9371909862027747311674) (lf 12416516248) (lf 12416516248)) (node (lf 6107586587) (lf 140753059471464) (lf 6107586587) (lf 6107586587)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (node (lf 10805829785) (lf 9371873817837565493278) (lf 10805829785) (lf 10805829785)) (node (lf 97926681079912863791333380) (lf 1022399588180606988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 8560117993903508357140) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044522893318) (lf 1134993975837704197) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1532075) (lf 1135002771931463726) (lf 1532075) (lf 1532075)) (node (lf 51132727140421) (lf 1022438071759241238) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248886993) (lf 1153012774809681952) (lf 17248886993) (lf 17248886993))) (node (node (lf 1482901) (lf 139646903238710) (lf 1482901) (lf 1482901)) (node (lf 837768498751226002) (lf 1144026463994478646) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564352197) (lf 1022431476971077688) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466164280) (lf 8117414170323392626744) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832378011) (lf 1135033558995271782) (lf 14832378011) (lf 14832378011)) (node (lf 9224218816401005428890) (lf 8043708269816829296716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 6936768482219049484300) (lf 14832853197) (lf 14832853197)) (lf 3293461))) (node (node (node (lf 1646727) (lf 3457387) (lf 1646727) (lf 1646727)) (node (lf 15369281699) (lf 1134993975838441502) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 140754333827084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 6936696430122569564182) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957263) (lf 981880385338818606) (lf 5435957263) (lf 5435957263)) (node (lf 96768433094796) (lf 8043618184630142189620) (lf 96768433094796) (lf 96768433094796)) (node (lf 936861435992506508) (lf 1022413883174158368) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 8117423164328507850784) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 102262634921991) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 119854821228598) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269451923604) (lf 1022425979815510078) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14020088513050138345532) (lf 1153040264211398712) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14832607373) (lf 7895990176750040891422) (lf 14832607373) (lf 14832607373)) (node (lf 4228341807) (lf 9372081008709192351820) (lf 4228341807) (lf 4228341807)) (node (lf 8523571287) (lf 6789077437138304417806) (lf 8523571287) (lf 8523571287)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 990895282450497676) (lf 810734797969588254) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8523341879) (lf 9371909873022863589454) (lf 8523341879) (lf 8523341879)) (node (lf 8523538511) (lf 8559964868217642598414) (lf 8523538511) (lf 8523538511))) (node (node (lf 1253521) (lf 3424627) (lf 1253521) (lf 1253521)) (node (lf 8412526037914533249156) (lf 7896017207143898185774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 1022407284896333838) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 1153009475603660822) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 1135002772535476270) (lf 5436088337) (lf 5436088337)) (node (lf 26941189349391) (lf 7896125296833490157620) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465223) (lf 1022425977802244128) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8117459193125526880288) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 1144016568994218042) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 1135032458745249846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401623) (lf 1044959920871243838) (lf 5973401623) (lf 5973401623)) (node (lf 1153060609606779068) (lf 7969885255928744820796) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1138823) (lf 3178809) (lf 1138823) (lf 1138823)) (node (lf 34636696870927) (lf 1026907583170396190) (lf 34636696870927) (lf 34636696870927)) (node (lf 139650795946142) (lf 9371927891819419615318) (lf 139650795946142) (lf 139650795946142)) (node (lf 843875) (lf 6936768483318561112078) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 1035923583015338118) (lf 7600896323561772761134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 1022407285298987028) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 1153024868766679062) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 1035926879268028468) (lf 1812127763) (lf 1812127763)) (node (lf 105015105872015) (lf 9371909858729212428340) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071970524325265550) (lf 1044959919126413348) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131061) (lf 6789194543922755797030) (lf 8121131061) (lf 8121131061))) (node (node (lf 7969822190145161576596) (lf 981902375571374166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655833) (lf 8043708259921224646714) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 1130524466708447312) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 1153042464039993412) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 105014031999119) (lf 8412634118803669221406) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 1144034160576233562) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1153042460416114702) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758505101) (lf 927828393717252126) (lf 13758505101) (lf 13758505101)) (node (lf 11879653541) (lf 9298086850338686091310) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 1022405086409916438) (lf 13893214411) (lf 13893214411)) (node (lf 2089199) (lf 1153022670011826202) (lf 2089199) (lf 2089199))) (node (node (lf 1243006692703223812) (lf 113258757996598) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1466419) (lf 1026922976333217846) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1022424879364341808) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 7010609521500759752752) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 1144034161046044762) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 9371927876426256826426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820175514) (lf 1153002877862707212) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3326221))) (node (node (node (lf 598023) (lf 3424613) (lf 598023) (lf 598023)) (node (lf 11208532131) (lf 9298122870339612098590) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 1022413881831981068) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 8560136008302017871892) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 95661135872007) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550758539) (lf 927840484519755828) (lf 12550758539) (lf 12550758539)) (node (lf 100344237589254090412032012) (lf 1022408385213284378) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753462165680) (lf 7010591498306157215776) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 84022336846697872777953286) (lf 927843786880041018) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 113257751363638) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482329) (lf 140752723574840) (lf 16443482329) (lf 16443482329)) (node (lf 1040507) (lf 8117423177522647384120) (lf 1040507) (lf 1040507))) (node (node (lf 14832328845) (lf 139646903238776) (lf 14832328845) (lf 14832328845)) (node (lf 68723570860085) (lf 9298122895628379537484) (lf 68723570860085) (lf 68723570860085)) (node (lf 745559) (lf 7674674273965792755724) (lf 745559) (lf 745559)) (lf 3277079)))) (node (node (node (node (lf 548871) (lf 3244337) (lf 548871) (lf 548871)) (node (lf 18144022454287) (lf 7896017198347805163550) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576148527) (lf 9298140911126400680014) (lf 34638576148527) (lf 34638576148527)) (node (lf 761945) (lf 1153006176531857422) (lf 761945) (lf 761945))) (node (node (lf 1646745) (lf 3375481) (lf 1646745) (lf 1646745)) (node (lf 30239724199971) (lf 9371756733043346669614) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 1022420479036063758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 6936768487716607623190) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 98964972421172) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994319) (lf 9298077846437966217268) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364581849158054887438) (lf 1044959918857977888) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023635) (lf 8117504229121800667168) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 112159112495180) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 138546787582006) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 1022431477776384068) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953151) (lf 1153035866433257532) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 2080563215) (lf 7527109338470707314718) (lf 2080563215) (lf 2080563215)) (node (lf 4228325409) (lf 1035945570093285462) (lf 4228325409) (lf 4228325409)) (node (lf 1892579) (lf 7231952417295469838350) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 3825541159) (lf 8486340039101441851438) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1022420479438716948) (lf 14564270279) (lf 14564270279)) (node (lf 1126030763894587562) (lf 1153030366324899862) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 10134659219) (lf 98965107179572) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 9371927873127721943092) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448785) (lf 1022420480646676518) (lf 5436448785) (lf 5436448785)) (node (lf 16980549861) (lf 7969822193439333613606) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738707979) (lf 117656804851798) (lf 50031738707979) (lf 50031738707979)) (node (lf 8120639529) (lf 9298086856935755857978) (lf 8120639529) (lf 8120639529)) (node (lf 12691900403601495359512) (lf 1022438076188426328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3383707) (lf 8117540284307098763344) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 855771900802154638) (lf 9371864810638310735902) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624729795) (lf 9372081021903331885156) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 6789140490831622602772) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43432789811215) (lf 981871589245796382) (lf 43432789811215) (lf 43432789811215)) (node (lf 15637815465) (lf 9371909855430677545006) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 1022418280549646358) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 8117423161029972967450) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876947) (lf 119855827861558) (lf 10268876947) (lf 10268876947)) (node (lf 3959873587) (lf 1144016568389681206) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1044959919931719728) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 1153030368069730352) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008776331) (lf 125352379449351) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559987) (lf 9371972912422530613306) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241869901) (lf 6051252709085342334988) (lf 6241869901) (lf 6241869901)) (lf 3260687))) (node (node (node (lf 335897) (lf 3424615) (lf 335897) (lf 335897)) (node (lf 8338730055520019054755) (lf 9298140884738121613342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1022424876948422668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 1153029266679037972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842263877932630150) (lf 918829990421299246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11476967565) (lf 1035926877187260468) (lf 11476967565) (lf 11476967565)) (node (lf 114912724082885) (lf 1022425977399590938) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 8117396142730743578656) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 981886979388424199) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025196665124454420) (lf 1026938369496236086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443449493) (lf 1022425979681292348) (lf 16443449493) (lf 16443449493)) (node (lf 2089211) (lf 7969885253729721565240) (lf 2089211) (lf 2089211))) (node (node (lf 14832378005) (lf 1144052852743716988) (lf 14832378005) (lf 14832378005)) (node (lf 1548475) (lf 9298140910026889052236) (lf 1548475) (lf 1548475)) (node (lf 712783) (lf 8117423153333391573004) (lf 712783) (lf 712783)) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 34636831121431) (lf 810734802398773278) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911243935) (lf 9298194954321929224270) (lf 105015911243935) (lf 105015911243935)) (node (lf 729121) (lf 7969714093854136991758) (lf 729121) (lf 729121))) (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 88859811084653856798556166) (lf 963865983540707374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 7305739397988488773654) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 918833288956182580) (lf 11879587985) (lf 11879587985)) (node (lf 97318524510351) (lf 8486430114392524308532) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 1022413883442593828) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056371) (lf 1153042461624074272) (lf 2056371) (lf 2056371))) (node (node (lf 12416393367) (lf 981897977524863054) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 7896125300132025040954) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 140752723673156) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118554302) (lf 1153049060572987452) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 88521357615247) (lf 8412553054010376405022) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094042145) (lf 9372081014206750490710) (lf 4094042145) (lf 4094042145)) (node (lf 57731139018789) (lf 1153024868229808142) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 138547525812229) (lf 1155085) (lf 1155085)) (node (lf 7046766629) (lf 7896125293534955274286) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1022425976996937748) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 1153049058022850582) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1144013270325116980) (lf 10403111059) (lf 10403111059)) (node (lf 3288719401) (lf 9371981916323250487348) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 1022431475763118118) (lf 14027448465) (lf 14027448465)) (node (lf 16443547829) (lf 8117414160427787976742) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501148682) (lf 1144031961552699399) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416614568) (lf 8486466146488078221370) (lf 12416614568) (lf 12416614568)) (node (lf 1794139) (lf 1044959922884509788) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1153049062720471132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3457359) (lf 581639) (lf 581639)) (node (lf 270367) (lf 8486430102297896402974) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 124805308178464) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1153018271562596372) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370651179753903570950) (lf 1026907585519583262) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959775243) (lf 8486529190285791756334) (lf 3959775243) (lf 3959775243)) (node (lf 14698504331) (lf 1022431474689376278) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 6789140497428692369440) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957909) (lf 138547391594550) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 1026932871938015286) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1022421581366280248) (lf 14698569923) (lf 14698569923)) (node (lf 66528440164409) (lf 1153049059767681072) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10805797013) (lf 126451891093511) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150620029098) (lf 1135009369001230394) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 1153009474932572172) (lf 14832853197) (lf 14832853197)) (lf 3195157))) (node (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 10773348921001831055364) (lf 9298185920734395400222) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687948871) (lf 1022438071088152588) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757367775272) (lf 7010456384819777716246) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1140973581) (lf 963865983540641799) (lf 1140973581) (lf 1140973581)) (node (lf 12685025421) (lf 7527109350565335220276) (lf 12685025421) (lf 12685025421)) (node (lf 121510062301325) (lf 140754333941786) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 7969840204539308245024) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 1035930177937129530) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 99517816152213) (lf 1144031961552699446) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679371776148) (lf 140752723607612) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 14020088513050675347548) (lf 1153035866164822072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684796045) (lf 783713200205316126) (lf 12684796045) (lf 12684796045)) (node (lf 2072765) (lf 9298194953222417596492) (lf 2072765) (lf 2072765)) (node (lf 647199) (lf 1153002877996924942) (lf 647199) (lf 647199)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 4228128799) (lf 918821190502891550) (lf 4228128799) (lf 4228128799)) (node (lf 105015844126878) (lf 8412697199984778100822) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241787937) (lf 6789140487533087719438) (lf 6241787937) (lf 6241787937))) (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (node (lf 783718705347707014) (lf 95665565122606) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 1044959917650018318) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 7231970436092025864214) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 981883683739484212) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155279) (lf 8412679166894570913844) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 1022424878559035428) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9224480056518695862450) (lf 8560118002699601379364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877013) (lf 113257751363591) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 918836586618650682) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1022438074980466758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 1153035866567475262) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3522881) (lf 106501) (lf 106501)) (node (lf 105014166282383) (lf 9371783745845017919518) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969645944864) (lf 9371972930014716657754) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108474179749) (lf 1153030365788028942) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155211) (lf 86865042718725) (lf 1155211) (lf 1155211)) (node (lf 11342766245) (lf 7896134300734210031662) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 1153018271965249562) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161240211) (lf 102258474139655) (lf 14161240211) (lf 14161240211)) (node (lf 11879702697) (lf 918836583665713206) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1153042462026727462) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698143899) (lf 1035947770123173978) (lf 14698143899) (lf 14698143899)) (node (lf 101716906541208) (lf 8412697184591615311930) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584816600607743361050) (lf 6051171644292049518604) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195149))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 10805829777) (lf 8043744273325080887326) (lf 10805829777) (lf 10805829777)) (node (lf 11953940559313576148996) (lf 1022401787203895308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 1153022669609173012) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113810124972175) (lf 1134993976576671774) (lf 113810124972175) (lf 113810124972175)) (node (lf 1400971) (lf 1144009971320422446) (lf 1400971) (lf 1400971)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248886961) (lf 6789194540624220913696) (lf 17248886961) (lf 17248886961))) (node (node (lf 1237015) (lf 139646432886791) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 963883575726948406) (lf 1482805) (lf 1482805)) (node (lf 14832787653) (lf 1130517868027969592) (lf 14832787653) (lf 14832787653)) (node (lf 13872496543863466033208) (lf 1153024871048380472) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403094669) (lf 1144040758115811430) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 9298086866831360507980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 7674638245168773726220) (lf 16980353243) (lf 16980353243)) (lf 3326229))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 125906229436579) (lf 1144001175227400222) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1022398488803180558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257833) (lf 7010483406417541988374) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214731789) (lf 1026916381478387758) (lf 2214731789) (lf 2214731789)) (node (lf 103365905563788) (lf 8486340042399976734772) (lf 103365905563788) (lf 103365905563788)) (node (lf 990906280989769868) (lf 1022418281220735008) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 679987) (lf 1153025968949411872) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 102263642062906) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 1135026961187029046) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854576788) (lf 1022431477373730878) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 114852565098911132447113276) (lf 1153042463234687032) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 846764701211852940) (lf 8486285987109820284958) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228341791) (lf 8043744299713359953998) (lf 4228341791) (lf 4228341791)) (node (lf 6107619359) (lf 6936651389728249266190) (lf 6107619359) (lf 6107619359)) (lf 3162407))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 990895282853150860) (lf 6862999530218191224862) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228243487) (lf 8412697195586731589710) (lf 4228243487) (lf 4228243487)) (node (lf 5839118367) (lf 1153003977508569102) (lf 5839118367) (lf 5839118367))) (node (node (lf 1384593) (lf 3506547) (lf 1384593) (lf 1384593)) (node (lf 1368103) (lf 8043591159733843034158) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1022408384407977998) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 6936714444521079078934) (lf 893027) (lf 893027))) (node (node (lf 5436219409) (lf 1135002772669693998) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994343) (lf 8043699249423435006004) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1022431475360464928) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 8560181050895361425440) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 963882479503720524) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 1144039658134208566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 140752723623998) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548161054572732) (lf 1153030368875036732) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1204359) (lf 3277113) (lf 1204359) (lf 1204359)) (node (lf 2080595983) (lf 86869472100382) (lf 2080595983) (lf 2080595983)) (node (lf 4228358201) (lf 1026938370838528086) (lf 4228358201) (lf 4228358201)) (node (lf 811075) (lf 1153018271159943182) (lf 811075) (lf 811075))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 1384489) (lf 7896044228741662457902) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1022408384810631188) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 7969849206241004863510) (lf 2056395) (lf 2056395))) (node (node (lf 3422740499) (lf 1035926879402246196) (lf 3422740499) (lf 3422740499)) (node (lf 7010555477762724118670) (lf 8486484157588052852788) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 140752723410980) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 6936768496512700645414) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 1026938371710943318) (lf 1269787) (lf 1269787)) (node (lf 8120639543) (lf 8412643141396086767674) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882121) (lf 1044959922079203408) (lf 66526426882121) (lf 66526426882121)) (node (lf 3416479) (lf 1153035867104346182) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 720663361889681550) (lf 8486421095098641645598) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5570601027) (lf 9372081016405773746266) (lf 5570601027) (lf 5570601027)) (node (lf 1099004218327990436) (lf 1153049057485979662) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1679501) (lf 963857190736281630) (lf 1679501) (lf 1679501)) (node (lf 12416524453) (lf 8043744282121173909550) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 1022407285433204758) (lf 13758980291) (lf 13758980291)) (node (lf 1958095) (lf 1153024869035114522) (lf 1958095) (lf 1958095))) (node (node (lf 10182836929063844724740) (lf 117656804573238) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 1035930175722176566) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 1022431476434206768) (lf 1761491) (lf 1761491)) (node (lf 8523800631) (lf 1153024870511509552) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 1144034161180262490) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 8486529196882861523002) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224362949183415074970) (lf 1153003977374351372) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383))) (node (node (node (lf 204817) (lf 3457381) (lf 204817) (lf 204817)) (node (lf 12013838499) (lf 9371909846634584522782) (lf 12013838499) (lf 12013838499)) (node (lf 13758963909) (lf 1022418279878557708) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755045) (lf 1153024868632461332) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113811198828687) (lf 95666571755566) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879669925) (lf 963869282075590708) (lf 11879669925) (lf 11879669925)) (node (lf 100344827939109294114947084) (lf 1022420479841370138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857454665904) (lf 7231952427191074488352) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 84023517438318590189256710) (lf 963872583899070522) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 1135020364117164086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836757) (lf 140754334187576) (lf 14832836757) (lf 14832836757)) (node (lf 1007707) (lf 1153025970560024632) (lf 1007707) (lf 1007707))) (node (node (lf 14832607387) (lf 139646433427463) (lf 14832607387) (lf 14832607387)) (node (lf 8389107765) (lf 9371909871923351961676) (lf 8389107765) (lf 8389107765)) (node (lf 745551) (lf 8560117989505461846028) (lf 745551) (lf 745551)) (lf 3293463)))) (node (node (node (node (lf 155659) (lf 3260721) (lf 155659) (lf 155659)) (node (lf 34636831121435) (lf 8043591150937750011934) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705591) (lf 9371927887421373104206) (lf 69823216705591) (lf 69823216705591)) (node (lf 761937) (lf 6051252710184853962766) (lf 761937) (lf 761937))) (node (node (lf 1646761) (lf 3408249) (lf 1646761) (lf 1646761)) (node (lf 56628540137507) (lf 837765192095285294) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 1022421578547707918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 1153018271696814102) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 98965106638900) (lf 14026940559) (lf 14026940559)) (node (lf 34637770743823) (lf 9371864822732938641460) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300615) (lf 140752723378208) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023603) (lf 1153035864554209312) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 1135019265344110668) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 139646433427510) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1022435875822960708) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887615) (lf 8117540273311982485564) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 4228112407) (lf 7600896314765679738910) (lf 4228112407) (lf 4228112407)) (node (lf 4228259873) (lf 9298194958719975735382) (lf 4228259873) (lf 4228259873)) (node (lf 1859779) (lf 8560117990604973473806) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 7046766631) (lf 837765196256067630) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 882786897469407252) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 8117504223624242528278) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 1135006071070359604) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 1026919679140855860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 1022421580158320678) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2072821) (lf 8560118003799113007142) (lf 2072821) (lf 2072821))) (node (node (lf 10404224882845061103626) (lf 1135024762902249558) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120639513) (lf 9371873833230728282170) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 1044959922616074328) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 1153040265822011472) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 855771350710796430) (lf 7896134291938117009438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161600707) (lf 1135033558257041510) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 6936714443421567451156) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43432789794827) (lf 1026907583170199557) (lf 43432789794827) (lf 43432789794827)) (node (lf 15637881001) (lf 981880384332185646) (lf 15637881001) (lf 15637881001)) (node (lf 14698537163) (lf 1022420479572934678) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 1153025968546758682) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 125353251864630) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 927853678659469366) (lf 3691405347) (lf 3691405347)) (node (lf 14698602707) (lf 140752723509296) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 1153035865627951152) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820747) (lf 1135032459349426276) (lf 120407194820747) (lf 120407194820747)) (node (lf 105016045559979) (lf 1035930176930496570) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369947) (lf 6493974566855176880140) (lf 8389369947) (lf 8389369947)) (lf 3293455))) (node (node (node (lf 598041) (lf 3457383) (lf 598041) (lf 598041)) (node (lf 1351717) (lf 9371927861033094037534) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1022425976460066828) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1153040261795479572) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7600842271574581174406) (lf 918829990555516974) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12684976269) (lf 98964100005940) (lf 12684976269) (lf 12684976269)) (node (lf 112713566560397) (lf 1022431474957811738) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 8560118000500578123808) (lf 958563) (lf 958563))) (node (node (lf 118208171532435) (lf 981886982408585274) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447603) (lf 1035945568885194806) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832672917) (lf 1022431477239513148) (lf 14832672917) (lf 14832672917)) (node (lf 2056411) (lf 1153030368606601272) (lf 2056411) (lf 2056411))) (node (node (lf 12684894349) (lf 1144052852273938439) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 9371927886321861476428) (lf 16980091067) (lf 16980091067)) (node (lf 1040471) (lf 1153025967607234572) (lf 1040471) (lf 1040471)) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 2214846487) (lf 9297969747952281223198) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 1135020364117508174) (lf 140200551866543) (lf 140200551866543)) (node (lf 663585) (lf 8117288046444081840142) (lf 663585) (lf 663585))) (node (node (lf 1812045835) (lf 3539321) (lf 1812045835) (lf 1812045835)) (node (lf 88859811120682653817520134) (lf 981880382318624814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1130517865209397262) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 7969822184643240591382) (lf 614443) (lf 614443))) (node (node (lf 14027071633) (lf 918833289090400308) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155303) (lf 927840487338524724) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 1022418281489170468) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 6789194542823244169252) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 1026933973664432206) (lf 14563877015) (lf 14563877015)) (node (lf 93696104703966975552176150) (lf 8043699252721969889338) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068102) (lf 140754334285892) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1148555360443678910) (lf 8117459209618201296958) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 105014166282395) (lf 8486340030305348829214) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825606689) (lf 8486529214475047567450) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280644) (lf 8117423154432903200782) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1206973497100812292) (lf 139647037456389) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825606697) (lf 8043699246124900122670) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1022431474555158548) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 6789122479731647971354) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 1144013269854748679) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842846736) (lf 1135006070466347060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027432137) (lf 1130517866820010022) (lf 14027432137) (lf 14027432137)) (node (lf 2007221) (lf 1153024869840420902) (lf 2007221) (lf 2007221))) (node (node (lf 10671579283) (lf 1144031962157006934) (lf 10671579283) (lf 10671579283)) (node (lf 12416614552) (lf 963872582892437562) (lf 12416614552) (lf 12416614552)) (node (lf 6241869851) (lf 140752723869788) (lf 6241869851) (lf 6241869851)) (lf 3293449))) (node (node (node (lf 1171591) (lf 3211601) (lf 1171591) (lf 1171591)) (node (lf 270361) (lf 927828392710619166) (lf 270361) (lf 270361)) (node (lf 55530505183301) (lf 1022395190134030348) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 7010591491709087449108) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 1035914784774340638) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1433771) (lf 9298185929530488422446) (lf 1433771) (lf 1433771)) (node (lf 8043708269824413548682) (lf 1130517865746268182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248936145) (lf 6789149504627947126816) (lf 17248936145) (lf 17248936145))) (node (node (lf 1253525) (lf 138547525812278) (lf 1253525) (lf 1253525)) (node (lf 12550824099) (lf 112158239719478) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1022424879901212728) (lf 14698569875) (lf 14698569875)) (node (lf 66527500640313) (lf 7010609525898806263864) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797005) (lf 126452897874022) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 1144016568390189114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 1153011673955860492) (lf 16980353243) (lf 16980353243)) (lf 3227925))) (node (node (node (lf 1253511) (lf 3359083) (lf 1253511) (lf 1253511)) (node (lf 88255274414891845003001860) (lf 9371972897029367824414) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 1044959917515800588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 1153006177068728342) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731791) (lf 963865986829303854) (lf 2214731791) (lf 2214731791)) (node (lf 12684927117) (lf 7600896326860307644468) (lf 12684927117) (lf 12684927117)) (node (lf 121509793800333) (lf 1022407286104293408) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 8117414157129253093408) (lf 974931) (lf 974931))) (node (node (lf 963857191877664902) (lf 102262634921989) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916265447589) (lf 1026940568519524406) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691476) (lf 140754334220348) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 14020088513050675347516) (lf 8117540271112959230008) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832279693) (lf 6862972508620426952734) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 1135019264605880396) (lf 1564735) (lf 1564735)) (node (lf 1040415) (lf 5682272792713718054926) (lf 1040415) (lf 1040415)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 17044242358287) (lf 927828389891850270) (lf 17044242358287) (lf 17044242358287)) (node (lf 139650796044462) (lf 8486484176279750525014) (lf 139650796044462) (lf 139650796044462)) (node (lf 5973352481) (lf 1153011674090078222) (lf 5973352481) (lf 5973352481))) (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (node (lf 8486285992611741450374) (lf 1135002771930923054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 140752723230734) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 7305757412386998288406) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 981883683873701940) (lf 1812111379) (lf 1812111379)) (node (lf 131404458762415) (lf 8486466143189543338036) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781587041621250719886) (lf 1022425978070679588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 8117414159328276348964) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 113258758340686) (lf 12416458905) (lf 12416458905)) (node (lf 3825655861) (lf 9298077849736501100602) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270018969750) (lf 1044959921408114758) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195139) (lf 8117540274411494113342) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 87421577519247) (lf 7600977379558972555294) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441185969377509408) (lf 1035947769116541018) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1099005867797004484) (lf 8117504219226196017166) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 13758472331) (lf 86865042718727) (lf 13758472331) (lf 13758472331)) (node (lf 11879653543) (lf 8043708253324154880046) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 140752723279892) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 6936804518712649908250) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 102263641554998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 927843783054671926) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 140752723427366) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1153049059096592422) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 119855693889626) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8486484160886587736122) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 6936615359831718608908) (lf 121510733373595) (lf 121510733373595)) (lf 3244301))) (node (node (node (lf 139271) (lf 3490139) (lf 139271) (lf 139271)) (node (lf 88521290481808) (lf 8412679154799943008286) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940561512800755716) (lf 1022405085738827788) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8781695141208057757862) (lf 7010609506107596963860) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113811198713999) (lf 1144001175697211422) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550791339) (lf 9372080992216517935150) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 140754333909014) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638077617) (lf 7674638256163890004000) (lf 15638077617) (lf 15638077617))) (node (node (lf 30238650343447) (lf 139647037456438) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538930286629) (lf 981897974504865846) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787605) (lf 1022438074040942648) (lf 14832787605) (lf 14832787605)) (node (lf 13872496543862660726840) (lf 7305766438277950718008) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12684845205) (lf 1144040758250029158) (lf 12684845205) (lf 12684845205)) (node (lf 1548349) (lf 8043744298613848326220) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 1153018271025725452) (lf 1810637) (lf 1810637)) (lf 3162391))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 12148088997) (lf 9372080983420424912926) (lf 12148088997) (lf 12148088997)) (node (lf 127008023060679) (lf 1022399588314824718) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 7969714098252183502870) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 1035923580733145134) (lf 3288473613) (lf 3288473613)) (node (lf 103365502861452) (lf 837768494790950964) (lf 103365502861452) (lf 103365502861452)) (node (lf 990904631520952460) (lf 1022420480244023328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111830139851395718072385586) (lf 7305793446681575456800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 1135009369605242938) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 1144034160575987766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1130517868430622782) (lf 1761367) (lf 1761367)) (node (lf 141304224522429) (lf 8117423179721670639676) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990879889287708812) (lf 783713204634501150) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341883) (lf 8412679181188222074958) (lf 8523341883) (lf 8523341883)) (node (lf 8523571279) (lf 7010438366023221690382) (lf 8523571279) (lf 8523571279)) (lf 3211559))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 1302559) (lf 7527082316872943042590) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 8486484171881704013902) (lf 8523341871) (lf 8523341871)) (node (lf 8523538463) (lf 5903651735997144842254) (lf 8523538463) (lf 8523538463))) (node (node (lf 1646737) (lf 3539315) (lf 1646737) (lf 1646737)) (node (lf 30239724216359) (lf 810743598491795502) (lf 30239724216359) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 1022413881966198798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007725) (lf 6936723451720333836310) (lf 1007725) (lf 1007725))) (node (node (lf 9731956877) (lf 1144009971790233646) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 8412634130898297126964) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 1022435873407041568) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 1153030366995988512) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 981896878013235276) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 1135033558256894006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839052823) (lf 140754334236734) (lf 5839052823) (lf 5839052823)) (node (lf 2089087) (lf 7969930291925018607676) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 4228112411) (lf 1134993975837900830) (lf 4228112411) (lf 4228112411)) (node (lf 4228358177) (lf 9298185951520720978006) (lf 4228358177) (lf 4228358177)) (node (lf 811043) (lf 6936804512115580141582) (lf 811043) (lf 811043))) (node (node (lf 10403045515) (lf 3539325) (lf 10403045515) (lf 10403045515)) (node (lf 2751782949) (lf 8043618181331607306286) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1022413882368851988) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 8117423158830949711894) (lf 2056363) (lf 2056363))) (node (node (lf 5570224147) (lf 98964972961844) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 981883682867068980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 1022413883576811558) (lf 5436465229) (lf 5436465229)) (node (lf 8389566517) (lf 8560081975002093977638) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738740763) (lf 1026938371845161046) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639449) (lf 8486430117691059191866) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 140752723771472) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 855771900802187414) (lf 918821193455861790) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277955) (lf 9298194966416557129828) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 6789122476433113088020) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 981871586225405957) (lf 1171471) (lf 1171471)) (node (lf 15637749925) (lf 963865985822670894) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 1022408384944848918) (lf 14698520779) (lf 14698520779)) (node (lf 1958063) (lf 7305766421785276301338) (lf 1958063) (lf 1958063))) (node (node (lf 1243022085866012676) (lf 119852807667717) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3959857203) (lf 102262634922038) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 1022435874480783408) (lf 1794259) (lf 1794259)) (node (lf 7986798679) (lf 1153025970023153712) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776339) (lf 1035953267547095140) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178115550791936065562) (lf 1026922977675739194) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 6493947545257412608012) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211535))) (node (node (node (lf 335889) (lf 3359079) (lf 335889) (lf 335889)) (node (lf 11476983971) (lf 8412697169198452523038) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 1022420478901846028) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755017) (lf 8117423157731438084116) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6420178585566483398790) (lf 837765197128482862) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685025451) (lf 981883680853508148) (lf 12685025451) (lf 12685025451)) (node (lf 100344827939107644646129676) (lf 1022421579353014298) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753461969072) (lf 7674674284960909033504) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 84023517546404981246148614) (lf 981886979388424197) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 1144027563506122806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449541) (lf 1022421581634715708) (lf 16443449541) (lf 16443449541)) (node (lf 1007675) (lf 8560172056890246201400) (lf 1007675) (lf 1007675))) (node (node (lf 10805747853) (lf 139647037456504) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 8412697194487219961932) (lf 12685107381) (lf 12685107381)) (node (lf 1040475) (lf 1153022669072302092) (lf 1040475) (lf 1040475)) (lf 3326231)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 2214846491) (lf 8412526032412612132894) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705583) (lf 8486529207877977800782) (lf 69823216705583) (lf 69823216705583)) (node (lf 761889) (lf 6789122473134578204686) (lf 761889) (lf 761889))) (node (node (lf 7379454317793767374980) (lf 3424633) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 56628540203047) (lf 918829986595913774) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1022424877082640398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 6936804516513626652694) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 34637770711055) (lf 7896134304032744914996) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 140754333990944) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056419) (lf 8117540257918819696672) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 1144026464598868044) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 1144052852273938486) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 1022438074846249028) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619886) (lf 1153040264479834172) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 4228112399) (lf 7896044219945569435678) (lf 4228112399) (lf 4228112399)) (node (lf 4094107697) (lf 1135024762164019286) (lf 4094107697) (lf 4094107697)) (node (lf 1859747) (lf 1153022669206519822) (lf 1859747) (lf 1859747))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 3288670245) (lf 9297996778346138517550) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1022424877485293588) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 1153040261929697302) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 1135006071204577332) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 9298185932829023305780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448525) (lf 1022424878693253158) (lf 14027448525) (lf 14027448525)) (node (lf 16980549813) (lf 1153022670817132582) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368998033136959498) (lf 1144031961552699397) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94300641405253634983526424) (lf 8043744288718243676218) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384921) (lf 140752723837016) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 1153042464845299792) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 1318945) (lf 8043708244528061857822) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9372081023002843512934) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 6936723450620822208532) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43433863667727) (lf 1026907585385365534) (lf 43433863667727) (lf 43433863667727)) (node (lf 1400875) (lf 9298140893534214635566) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 1022424877619511318) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 1153040262198132762) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220755) (lf 8053506055) (lf 1220755) (lf 1220755)) (node (lf 12550840499) (lf 963882476215304246) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 140754334122032) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 1153040263674527792) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073901723) (lf 1144039658604183652) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 9298194943326812946490) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 6789122472035066576908) (lf 68725718605901) (lf 68725718605901)) (lf 3326223))) (node (node (node (lf 598057) (lf 3211625) (lf 598057) (lf 598057)) (node (lf 55528894308389) (lf 8486529181489698734110) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630151028807) (lf 1022431474018287628) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282128667113555558440) (lf 1153042460818767892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842271574514024582) (lf 927837189676056622) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685025445) (lf 1135006070465806388) (lf 12685025445) (lf 12685025445)) (node (lf 121510062301381) (lf 1130517866014703642) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 1153022670414479392) (lf 958547) (lf 958547))) (node (node (lf 711652314142883974) (lf 1026922978548154426) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740197) (lf 117655797940278) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 1130517868296405052) (lf 16443285653) (lf 16443285653)) (node (lf 2056379) (lf 7969930289725995352120) (lf 2056379) (lf 2056379))) (node (node (lf 14832377997) (lf 1144052852877934716) (lf 14832377997) (lf 14832377997)) (node (lf 1548469) (lf 1026932873280389196) (lf 1548469) (lf 1548469)) (node (lf 712735) (lf 1153040261258608652) (lf 712735) (lf 712735)) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 34636831121423) (lf 9371756724247253647390) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551866527) (lf 1144027563506466894) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241853521) (lf 8560009904213916385294) (lf 6241853521) (lf 6241853521))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 88859811120685952419553286) (lf 1026916379263418414) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 1022435872199081998) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 8117396137233185439766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027202705) (lf 927840488210939956) (lf 14027202705) (lf 14027202705)) (node (lf 97318524477583) (lf 9298086853637220974644) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 1022420480512458788) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 8560081973902582349860) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 1035941173053407310) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407757334) (lf 8412634134196832010298) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 972895731106496662) (lf 1022431477910601798) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067261) (lf 1153030369009254462) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 837756400163045406) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441185969646010416) (lf 1026940569861783642) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076773038304280612) (lf 1153025967741452302) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797105876965343236) (lf 783713205641134110) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7046832169) (lf 918829989548884014) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 972858890016981012) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 7010483408616565243930) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 1144013270459334708) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 1144013269855305780) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1022435873809694758) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 1153025969352065062) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 1026940570734198874) (lf 10671579275) (lf 10671579275)) (node (lf 101716906541208) (lf 9298122885732774887482) (lf 101716906541208) (lf 101716906541208)) (node (lf 51133398278171) (lf 140754334482524) (lf 51133398278171) (lf 51133398278171)) (lf 3326217))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 270353) (lf 9298086841542593069086) (lf 270353) (lf 270353)) (node (lf 11953832472922519257092) (lf 1022398488668962828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 7231952420594004721684) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590043142) (lf 86870479274014) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1400995) (lf 9371981913024715604014) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 1022435872735952918) (lf 1679437) (lf 1679437)) (node (lf 16040730801) (lf 7010510433512864399392) (lf 16040730801) (lf 16040730801))) (node (node (lf 12147957909) (lf 139646432886789) (lf 12147957909) (lf 12147957909)) (node (lf 12550824083) (lf 1135019264605519926) (lf 12550824083) (lf 12550824083)) (node (lf 14832836819) (lf 1022425979412856888) (lf 14832836819) (lf 14832836819)) (node (lf 13872496543863466164312) (lf 7674692312553558081592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12684894363) (lf 1135033558861054054) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 9372080998813587701818) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810651) (lf 1153012773467504652) (lf 1810651) (lf 1810651)) (lf 3277077))) (node (node (node (lf 1384583) (lf 3441003) (lf 1384583) (lf 1384583)) (node (lf 12148056227) (lf 9298194927933650157598) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 140752723214348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659625) (lf 6789122477532624715798) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473615) (lf 981880385204600878) (lf 3288473615) (lf 3288473615)) (node (lf 103365905563812) (lf 7896044232040197341236) (lf 103365905563812) (lf 103365905563812)) (node (lf 990906280989769924) (lf 1022408385615937568) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974899) (lf 1153024869437767712) (lf 974899) (lf 974899))) (node (node (lf 963857191810515078) (lf 102263507845178) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447573) (lf 1035947767908483126) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070428668052) (lf 1022424880303865918) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 14020088513050675216444) (lf 8560262128882793775160) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14832607381) (lf 7527055295275178770462) (lf 14832607381) (lf 14832607381)) (node (lf 4228341815) (lf 1144026463994839116) (lf 4228341815) (lf 4228341815)) (node (lf 6107619407) (lf 5903633721598635327502) (lf 6107619407) (lf 6107619407)) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 34636696870935) (lf 963857187447685150) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796044446) (lf 981902374564741206) (lf 139650796044446) (lf 139650796044446)) (node (lf 1585317652275527712) (lf 6936723447322287325198) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 1035920284480454790) (lf 1144009971319881774) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 140754333843470) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 7969840199041750106134) (lf 1958059) (lf 1958059))) (node (node (lf 3422724115) (lf 1026919680013271092) (lf 3422724115) (lf 3422724115)) (node (lf 131403519221903) (lf 963869284357554228) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 1022431475628900388) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389599349) (lf 1153024869706203172) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 1135020364855738446) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136309) (lf 9371864826031473524794) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108003719927611542) (lf 1022435876628267088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 1153040264614051902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 303109) (lf 3195205) (lf 303109) (lf 303109)) (node (lf 105014032031895) (lf 7896125284738862252062) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441184869865881632) (lf 9298194960918998990938) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1099005867797004452) (lf 1153035863346249742) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 13758472331) (lf 86870478733342) (lf 13758472331) (lf 13758472331)) (node (lf 12416524455) (lf 8486430111093989425198) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 140754333892628) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 7010591495007622332442) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 112159112134710) (lf 1220629) (lf 1220629)) (node (lf 1450153) (lf 963872580610506806) (lf 1450153) (lf 1450153)) (node (lf 5839151171) (lf 1022418282294476848) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 8560118009296671146032) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1135026961791287386) (lf 14698111123) (lf 14698111123)) (node (lf 34638710399003) (lf 981886981401952314) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020867820241098) (lf 1152999579327774732) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260685))) (node (node (node (lf 204807) (lf 3318163) (lf 204807) (lf 204807)) (node (lf 2617548835) (lf 8486466131094915432478) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 1022407284762116108) (lf 13758931139) (lf 13758931139)) (node (lf 9076843046387410583718) (lf 7231970434992514236436) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96217938911371) (lf 1144001175831429150) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452171) (lf 837768490630168628) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 1022405086678351898) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248690353) (lf 1153018272367902752) (lf 17248690353) (lf 17248690353))) (node (node (lf 30238650327059) (lf 918836587491065914) (lf 30238650327059) (lf 30238650327059)) (node (lf 33538930286613) (lf 1026933971449659446) (lf 33538930286613) (lf 33538930286613)) (node (lf 14161584277) (lf 1044959920468590648) (lf 14161584277) (lf 14161584277)) (node (lf 13872496542763149099064) (lf 7674701319752812838968) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14832328853) (lf 138547391594616) (lf 14832328853) (lf 14832328853)) (node (lf 4094124085) (lf 8412679180088710447180) (lf 4094124085) (lf 4094124085)) (node (lf 2072797) (lf 6936804511016068513804) (lf 2072797) (lf 2072797)) (lf 3211543))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 15369314469) (lf 810743594062610478) (lf 15369314469) (lf 15369314469)) (node (lf 118211393151171) (lf 1022401787338113038) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241449) (lf 8117288050842128351254) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957261) (lf 95666438078510) (lf 5435957261) (lf 5435957261)) (node (lf 103365905514636) (lf 9297996781644673400884) (lf 103365905514636) (lf 103365905514636)) (node (lf 990906280989720716) (lf 1022421579755667488) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 8560172043696106668064) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 1135009369739460666) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 1035953265466703926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1022435875420307518) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606975708) (lf 1153025970828460092) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990895282853200020) (lf 9297942726354516951070) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228309039) (lf 963883578008715342) (lf 4228309039) (lf 4228309039)) (node (lf 6107553823) (lf 7969669057857863204878) (lf 6107553823) (lf 6107553823)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p31906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d42f38a6aa2231d943b18c44a21f016c2cb510d8c5e1a8c14182f8a21718843118c46a1e70d0487951099c6e0c1c79b51078be217b4600510585b20fac0ea82faa20715142bb51018be2179c60550ff8c1e3e4287ec4cf01c202c287dc6c521f3130c28f50f780ee009c14150f58d8a14bc37350f38d8a14cc37347ab8ec21eaa878c6230d721d24147864e91531d8445450ef8e4a1ab43bac7610ee92076448881d072543b678f8e6506c23d6a875c045008e32ac68b83611aa143a636286e2a1cf1fa40d650e58806413a871c2d121091dde3b087769fb30b447ec50198d821b8a454c775203222a2429c87d10a5209e20383fd11cd1eae3d58826a1c3229c3d48436a09f1d8482787748b13162438d50df868e0d926e5c043008e372a86ec34f07d20e1286dc043008e436619c82d505f1435e1a2839d0721435634f86e6a1a71c642bb50d1854e34ea862d0c500e1433e189831b07b5432e03890c5017138361f5897c9b970b648654dbb9b96010c0238dbb01f638326e5c043008e03d40798dca9ddb1b0432d4ed3808e01247698eed0c663b92866cff31069432e1f582fc90cb21f443247b191121ec403850a780e2429c13850c98e4a1ab43108383070209b41ee86370eea218e4318891114142be0c9808e862b0c5414e47dd912e1f7244fc19d215d220644f88810df91ece3d980708fa722643e950c780e202d4862c7bb0f5d430e08d8164a183178c2f285e7180542fe85e8c230bd6303285ec5ed0be22fea85dc19502dd42e61a3834b15dd42de1c990b5915e42ce448881c9107224444186fc9027227c40947c5912e1f1242ac8550f7722643dd50b1833e42be089808ea15b045404750ab81820bea854c7bb11321f7a4dbc9b9136e023a5fec5f90bfa2ff2853c7f30f5d4296414881a8f671ecc0a1887b0fad1fd644487f4a147273c4e8808ea14304340474fc59f8a10da84fc1a1011d427619c909b8d8e0caa2bdc7690bbe3efa2b9c5730e0615ea84cc76d0d9e13343ca870b0b7d421e3b685c30b821a748435097889a111c2b8509583723f3e1f58fcea1270d5c1aa84c4a0431db42ea90209faf1da43968fd6a123044c12e4fb58a8e3ed2847c117011d20c641e8830a11b207c436c87d10d940963b3840d204922a645488270f131d8c3c486f70781422e7f9889aa1130cc419350878e161e52842c76707ee4092814c6232051420e08580e8a1031a8438a85c4a0ff117c01b507d85920eea83dc52f0a3941e6259808e9f7b131c2a385d30b893eee3b78fbb07b23ef41aa835720811fa644b87e8a02f405c0384fbb8ede1aa417082e31f7521e643c8696a0ef1b0c3c75075899a4152839c6c7064d41c63a7878e913b1dbc2e0871907b51e963d2889c8f571eac44d8774a0df0b74355506d81ca147a835c7050e3215d2834c2d907d6419e06282fa90b322ac42c50658d861e4a831c89d113e20da430c6c520151e9e3d38860a0c315142cc505f826605da82ec5490a9600da82dc76f082e1e5282cc5e9142516762f28b268b2f16743858596a0af1af43b1874508221e2282ac6c50d55414e26784cb006d41463b18773209f40ac826c7630e821ad43c446518c461942825c62b0d9612143a88660a093130c805504785820aec31f50458c5618bc14e48758f5621d434b50439dfe0bdc19c829c90bb1e9c42e485b913e216a820c4d309a200da262c4c9098a00da81fc71b207b02bc227813b006d40ee316862f006d40e6451885190fa214281bc1c7039600da81ac5450b3540ce3b18788a03b1dbc80e503184d20a8a817c629201540b606282f8a0574064454486b912221aa814c4730ca1409e06282fca04b0d2c1e0502385a20d2c1e450218e5a1dfa80fc1a1077540760dc83daa037216480cc8ab1135201e43e8806a02f21ec3d94653888e122218cc0590ca60c6414e4387808e0aec131828286fb0df438283868367016415e8315053506c62a685c0826306cc00681b0825f04c4097871aa02b0d3c1e950138e1a1c642ca5011808a0664047500f8e6a0e02782c05b0896130c2434eff857a0aec17b4efd9dfa3c142498efe9dfb126424f8efca01b129c25484f6a0171dbc16c86aaa0030164800500980b20afc047500788361b4420f500585aa400e26386aaa0030a7c01a848a9fff016c256808e901320243f9c8990fe53fee15d8ffa8003003c00082709ffb067412e4ffb80b2098c14f4ff980b20af41504845912e2112395c7690e561e027fbc6850ef63fd644d87ab104e21fc1e086930df91a16342868b0dfa0f044418891105507360e481cd006d3fce45588269fe31d8c1a5874507923f6c3c44fef8a4e12f42724fb99f72171a7f6c47f006d3fae1ce84389fd30d3c1c24fe78e5a3f927eac7691fa93f963b483f31fa918f6314863c90771f8444487c88f531ea441d4fe38ef21a2c1e04fe18eda153426685be9f9b1db47e64fdf85023f7631484690c893f461e186f11fa13f6e4568829913e20a27ecc34707813f5e2ef877e9fab177c3c24fd384a60ea421c4fd1878a1a2c3ba4fcf85b20f5a7e6c4cd076b15342e343b3876a02241d94fcb8e3e1ac43ba4fc98b461cf47e3c72307521d6a7e2c8351f8722ac4544fc182b20e027dfc72d0f093ef62e2871907b13eee2e28fb98aa6155401b4fb78896123a7dac5d50b7d) (ReplayFast.packedGroup 6 0xe748f0c3450725477e16c83eb07a5477622985a1235d476e39a871aa3b31b2c3a884850cb1475e1a28882a3ab0f8c43d51d38e76220a8e8c68b0ef5473e16a82faa39b0b5419551cb81f602e28e4c6d1082a1e528e3c281070947161f49014a3630fa48d851c382b2403a7f5c3e51fd547061d2875aa37f414c35551bd8cc643c28ddc28f072146e6140863ea36f1d248dac28f21e242368468390a367188c3a48882a3630d3c1ea51af8e6a05642bb4fdf8e623f7a8d6c7b5113546ae3d887c8a3531c7c88c51a78d520bea8d2c34b0785468e0ca8174a3430afc150503f87e23efa3c6c78d0f1640fc805519f838a107a8cec08704b9466e39a81590ae946662ba8573232f1cc423551958a8a16528c9c5450ae946460ce83b8a31f117c2b8518d869e0e028a5c3eb2295462e0c8816ea3130a043225187838a3eea8c2c4c722e1460e421882aa30315e40cf84b10b6145fe16c83d2a2fb0d3c38d517b85ba108a8acc15522b145e635687250ee545de16c901485c70b8c82e517584ee0bda898c4c7226145ce3a686c90f1d45c606284faa2df151c2b8502ba0561dd28b6c447090d408e2e985472276408c23484b90b62066c2bc507f82b20d4483f8578a2d71dd48b4d08b0785459e2a28570a2cb0b0414d516388ae20cc03851618eae457e433888aa2bb177427b47b790ba1eda8adc0a701cd4566095816ea2af1e944465155858a0ee28a9c13322a3064c0b7514f834216c28a6c7210cca1d628a5c2d907b145261f483d8a28f1ebc4018290a28b0b741e940ef814e03ba8a1c83f08ad4506266913f8a8e44f62eb85bea277151c2e984690ae144e60b391378fba1e8a89ac0a7210544ce05380e8a263174c897c5470b7d44b63689070a2570b5435551198ba244363588772a1971cb486550cf8d9e41c2865c5e10efd432670c82131c09430e099816ea0871cc4811c4690c793fde35885d120a13fc6356877a9fc71b3c3c74fd9821603b228dc69d0a353cae795864b1ed53f46223848a9f7319943ab48ab8f361e8a44fc03b219522663b090c8912f0b141db48918ec23fda447c7611fc502ae02a80aa866f0cdc88c48898c524432443c05920851a1e3b68fb88d0b1a1c34248858ec23f4243fc40d1fe121f63b790ce90f71d9c7ec4879809e430a18ac059062921de164889e90e3102c81143c58ece0f1231ac6210c691936311864c84e700fc1394275807e09d2138c03f04e11166020845888af010422b445b8082116a05ac03b016902de01d80b6817300ec05c4167809e059a0b2c04f02c905a6027816882c7013c0b14145807a0512068c04d01a1035602680d481a7013406940d9809a036206bc04d01ad0a4e0288292852b014414a429180a20a420a4c03d02911176020845c852f014414b4147807a051a0a1c03d028511de029847688f3014c23c447580a611d223dc05308f5193e311864e8f6b22ac3da48679156219a40cc8ab10311e7e43d879e900321ec40047f790f61fda3dfc87b0f7d212e43d8870901b21ec40647cb90f61f2a424c87b1095210644488408fff22243ff47e191121f823eac8890fa920f64448848904320f44104817907a205a439c87d10f1210e448888e902b224440a48339066210a427c833109d217e42f8872901f217c407480390be200a3fcc85f0ff11e7644c879c907f226441f47eb91321faa3cdc8970f351fee44b87fa8dfb221c37e47b7910a1bf23dac87f0df91a5e43b869680e31edc03847af8f6a01c23d6c7af00e11e8e3d6807080331e8c00c479f8f3e00623d0c7a100311e763ce801887831d9c1e043c98ece0f221e1c76707850f1e3b383c68ee71d843b9477b8ec21dea3bcc7610ef13f2e3b08fca8b771d942dd46378c4218da31cc6210c71445e02a9116a177015c85d508380aa420a776c62b1dd943ee29790fa9f9f1dbc7e750958ede425284ec2d5213941963b59064a0ef1dac83b50718ed641c2818c05920610c6615e83189f7f1da47df50478c52411a329c05b0ca5417e02b905e876b1db41da41b18eda06c280ac76f20290a6e02c829a853b016414e429f80b20a7a151c0590545122e02d848a891f016c247448980b61222243c05b090d123602d848c9f6f016c7db47918ed61e423c9c76b0f251e3e3b5878e8f2b1dac3ca42a180b20a822e1c76d0b8517063b685c087b71dbc1ed45c78eda171a2dfc76d0b7d17163b685c49f6b1db47da426b8c5e09aa228c62d08a103ae02a80ea81df015407746618c5619820b8c05702e105ce02b817282ef015c0bb417580ae05d2076c05501d9039e02a80e681d30154074416f80ae05ba31fc6290c7d190e31486428cbf18ac32f465d8c56197232dc62b0cb5196631586588507011c141446b809211aa1e9c76f07a50f563b783d487af1dbc1eb43d98ede0f62320c6290c81191631486448f0b1da43c247838ed21e0a3c0c7690f011dfe3b4877ea237015488d51118ec244427dec76d1f7943de02390f6a1031db4840504580b24112894c5a30ead1e6e3cd80188157039c05480ab0d55050603881410fa61eba893c48b0c5a113438d51258e3604f488f51238d460b8c170871b2243153c2a88036a23f1a8c35080b12075447677b8f5b086a3d1288dc10d0a1e445a88cc2d5021a04441948ffb05f1445e05580e8a22b015402c8328a227)) (q (ReplayFast.packedGroup 6 0xe1c70e89211c82190c3aa892906c20d746f98e330abe0fac38d835984d20d62490c0511c42327464f80531c76164432b856f026e266a2b7c0531c76014471085910caa391432b8593193e3274382873125460e1c7178e1d0ade39042ac856b1c7224846f9494f8c7a0e1a321ce451c72387432189ca8b23014471080531c76327c64e894f053e00c413489d30b2240040b949d380a638ec0288e21129e0a7c018899b1c823fec70e85930e624a8c717856f1c8a12b4340456f8e62272c3aa8e39125215bc1b08df29337065492f494f80a638ec0468089129e39042c6848b006605ca4a7c0511c420afc71782c11c8a164c3aa8929073a253a2c9c0511c42014c71d815b193e327439a93130b1a1644720834304d20d3c2c9829f05460b0415f912d1c8a38bc3aa894f12f227944e98745081a0e6485a904c8b27014c71d931300a238842c68e410caa12148b98e450b260afc7178755133617c44f2459380a638ec0288e210caa39149899173262a327464f87350b22163472093110772386471785930eaa38dc4a7840313c94c5664e8c9f00a638ec39a93130b2206449888e18a62716ac98a873500a238840298e3b193e327498945ab8322065470c86131c81017e0298e3b00be018c2be858d0b56390298ac15900a638ec25584a701161cd42bb85450a9605ca4e5c7550c66272a490c3610c662482989c173006604dc32b848a8b27064411c817502de04d42c8c5910b261c6a988c0511c424c441349313241e38ba989c435085638940d98e36a6230af415f930f9c4a10d4717500181160224800530d857e0a7a792c30f1e490f4e15e82cb0cbd0b861aa82e107a54c2e33091650cb111862308644a613043c27d5307838a17647dd53058212456a981c6d70d554c0602b805504994bfe2bb84f50ae94bf63e587eea3b715148ed52fb91161d6a97cd01b0b754bde3b992f5a2ae1d5a979c64d0eae11b42d08594a5e312148ec92e90b3e198485d82c100620a6a977c19302e9219e433889aa5db16842cc52eb8a9a1652974c4850ea21652973c7a50ee917562ea8fbea5cb114c31a524785ae0b6c92352e3906222c48194fdd8e623f72970c7970f014b7e2019032a2bf1d5c8af864c825f0d4c0978384a5bb40cc34883c0a1bf0ea486f52db8d8641c296cd20520654b5e1a287b4a5ab12cc23550cda19a10da969c26305354b4616683b885c71c6495582e307b14b3e26384d108d54b3614082f6a597067c964c11504b94b1e1a9814d07014b1617f82fb04ee0b6c01b52c38a8e175c8cd52c18e4e0f8c3ba52bf838a3ef27d9c64b1f650f260d283c8a57b11a42bc52bb843a490a95cc30f05214ade1b08270a56b05cc09bc137026a1c6a959c4c30da644aa958c4750f9f213c3e752afa5421e8a956c11b02894aae1aa82e107b11f6e249844302861f6c22b52a98c960a4a953c2790c7d4a9600280b6a547064c1dbc2bf076d2016325829308f6213c40252a18fba1fec0b18291040e0c04073529f81f600ec027811b0f6501be35484fa80d720fc3e9806f00d6050c0a4801504de116a290c84f0fcd146e28d8520a53b1b243ca529b8f5e203e4078334a533101c1fc83ff16954a5e41987c2a52b023490352938c263b7a948c0830b614a3e04680890b614a362f29244a517151c2eb9289837617028c2c5d9230943e636790f8a50f1bfc3858574a50b1b4420c8792a507178c56647db90661f6a940c19f0b6149fe0c39258a4fb3d440f58e52957b49f42f185eb157949f656285e5157549ee7f98835087149e60d083b895831794560527785860bf293ac133217549ce30a8f4ca4e312643d8526f8d520bda397c72f0f09159e0c3811b0b0a059a2acc5590ace1c6a936c51101d504e609c871aa4d7046c0a152698faa202a933c265050549962c685b08f8301b4034806f04e21fe43ec87c124c7051400680b4a4c34934138525f8b1a05ca92ed1ed0285496e12f8272a4b304740a1525790f249563ef92538fa6050a928c5b52489493e3fd87f0a49b1fe43ec52438126490a925c7bb0f8d49260a291f702c9491e1a98036a487034c92187c6a48b048c0d781650fc21fb2921c7bb016d490604a80b5247f06bc3f487b8a47b027c08380e88f133f0c7f987888de71bcc37c923ba0663f6e7ed83c0a41713342e34feda242482c2ca816d1fd948e616c914b07d60d3c1aa923785f60bf491ac2c3050548ce1a2839d06c948c60898ffca45f08440be9217024648b63e487e102c941e60249078996300f40208cb0a4571074072841ea4532ecc1f08c2ca44f210c3ac52258bce2b127c3cf870c2a3bca911c73520ba15da910c6832065487e3da888a91230d2c448521d90c618d290dc7690ed61e6290cc19906ee0eea90bc09b01a5485635e82d11151484e0cc8384a423021404183baa41f064c1dc520da2ae1dda905d1210b31482609e8036a40f022c1dc4fd1894e3f423a0c741209a4534902c843115d480e12f8270a0a31c9482852018bba15d28bdc049008613e21eac3d922f60f528ffc2d907ad47f61988328a3f706440ba51f9828a47de3e987dea3eb20541b351e38802478a8e2c2dd238947ce1599016a3e31c7c3bb51ef816a47b63df87d6a3d70d1c1ef83c2a3d30cc421e51e382c21d2c8f1485590aa02da8f3c6b10ef147960998170a3c7) (ReplayFast.packedGroup 6 0xaf418a48718ece21c2969c2bb25a5017e026805ea5c7041c991529d8e9a4a728c4c733231145b6253916c8ca7129c3295025881a4b8c812541f8e9a4c2a9fdc35327f5424e2629093037a0f62a0ec3a50eb1437e39190dea19b0fe48668fc4a39f0ce48e7478387e61e5c3c1541b9062229c3bb541984b6096404754179fe60f02230c7330502409c23082db05ae00dc1a9814d070910fe198843ea7e71a0c345923aa13f0b2484f53bf87be4fca437c83f10dd4a5e25993be88bb117494b80b8a82b161409181668cbf1d4432f5413809e06043d85411855a18cc92d540f8d8a1b92a06c63b0505210615c8457831a1ec2005c04110821ec40058456a8171a7c3548522a8130d840a4540786421aaaa02c69f05ed500e024811109e2023c014846aa8031f5492c53ff815e02b435553fd8e6218fa9fdc351006d4fe608b8538a7ef043429c53f58d8a130c35553f3868e3f149898366a7e31ac425f85cf09c142b60c890aca2fb1dbc8be53ef87ca0ea4877915722994fb61a8835320a51cbe2f0872ea7d7452c80593e9838206f481d53e78626042c05553e5897a1382601c62d0c561c5438485950c0b12a424445ff8bfe299452c85f714d917fe3028c030bfe308a302c6050bf63032948c7c50fba034c0068162865b021c9484325865a1a7c19253e384f209aa9f0c8a310ca18e29efc10922654f762a685be90ff0b4443f53db8d8219629ecc1af27af1fa43e8534182364d029c9c49b0886140c9c9526b82f649aa9eac7bb275d4f4e044808504b94f469298474a79f1fdc1385253a4a6211a09dc0e901ce14041808804827304ec09c53cd81264f326ecc0f31bb14f3607980b685d70bac355528d84be0a42917c09b01ea05f4104928d245d4f2e012801d033612d404753c98956023a9e3c09b26e14f163d687bb26694da604a80ff218a4da29e1c04d0f6549960ca9264a44700ac012801d0062488a9e0c52108f121560cf8854a77f18ec34053bd895a122a9ddc4b90b614ee631e8282a76f0d6c0a253b5823605ec2be9256a76713c429c536981fe4da29d8c23102dd4ebe04a80b6a75b1d3c9b053ab892a11d29d4c2cd011d4e9e2eb85c2a74b042412e53a3833e09729a0c17b24aa4d028f2c23123c94e860cf9386a73f024c07980d2a73b067c08a939b840e09729ccc1950b614e5e2558486a72b110c9c9c58708e94e46095824302e14e3e91e841326454e362a385c0a717237c46e808ea7131b3c3c95387896a16c2938c05324e14e1600e8025011d0dee00d8023011d0dbe1bd836f0e35498e3dd9262a707137c05b5381896a045429c537f889211aa9bec0530886458a9bdc2cd0d014de610a925ea6ef060c92c40a38146029435553758c7611aa9b9c30f01a14dc628280d2a6df087490b47b3807a1eca9b6c03d030e12843d9536b8886192c23b515b8482456a9b4c4db016d4d9e0ca91e4a6cb15142cf48558086043c047452d893603e426d809310aa14b2287c50f0a261aaa9b1c493088611d422b883f108d4d8636787949f8b0f7c1fc887a8a2f1c7c3ba45158e8a100c1ce8fc520650c7e28a85170d550c4e189831f0d551f6e08e87daa6bf16140b2535d823a0d840a2535b84be1fe413851f3807e060402784a523e546760cf919d25014d66153825f04e91ede0bd811b0442495a092c123024a1edc2dd535789fa14e29aac09b01a135069aa8d41086a35429aac431086634fa9a9c6131b594d46053903aa6971a8c9a5534f80ae04cc81d81b702dd328e6518d151aa20d8c654534d81ea324a9a5c2fd19560bea7f2c7011fc94d2626d80ff01714d1e0f181ef19bd4d161af818502894d0e0bd93418236058a99fc43119514cce09e903aa65f4cbc6c8849b1b49434699990d11a454cf61b19202a6773bfc14f5339820e027c0735337808e010c17e533581f648d604a80b4995718a4317923499474cd4655835d19454cd61af83611a2d484e1d9921307714cce15982ad1a214cc6020803f1a354cbe251849f1b154cb612f90a6a40b48148265329a6521eb2995c0fb020631ba931c7d324c54ca63e98148a64f00f40208caea64b0de43385323813e03aa990d31f1a0e1844682531f8c2a184c6cf531d8fc6059298dc08b011a0eea98cc5b519b14c5e24a87aca62b18a431582cd0d02022c1dd46718c5218bc33853139fe62042988c51109114a8e3198d00a4bf05f40b251b980a6013c668512d8e121c542cc50b587522c1a6d5d0b50c3a186c6d550b59b4218646cf50018c5218bc1638282911301ec0428111022e222242fc85f0f5d3536183929a993f36bc6d3861d1a19279627789d3895e11aa4e5c33f059a1b8a2c8c0450b2124a66918cbb06c2357a490cd5f086a352a42bcd091aba10d46a4484b8342023c16482c505f11ca608885388ce30b14141465783060ab494f46558e5218cc1b2464399f633d41b08ca08b5734346b184351a99164e19c86e28b2304b4050903a8adf1e5c83b455f838606fc01b40638e6646e2030c5ed175d017e0278e05193a327c0288e2100a638ec2c886570ade04dc02f899b1c81017e2af86310b26014471092a31c5e327464f80531c76164432b856f026e1954722864700c601843aa86711096215c02f85ab02e5157e2c980511c424a8c7178c9d193e014c71d85910cae15bc09b86551c8a))) (q (q (ReplayFast.packedGroup 6 0x197232cd16d0cb911f633c87510d8211f432c487f8d7a21fa313ca2d23b228d21a6c627069a1ed2264c0bd099213eaa98c2d905f554be0c78172a3c30e7c8f0552da7e640aaa95c13502ed52663609498a9730a04a5c55298d3a0ca2a36c6c90e9a51b28bdc0490086538c8bd51ad8c4246b48bc552788fe11428fad1f51141549620886fcaa470b14a0289caaa430a3c41590b30721547e09b8176a3a320a43d291d10781547625b8538aa2f06eca8b551b85a221d2a8cc2d52599545e3a8848525d249d42cf523b881e1af4168923aaa2b53fc34e93dca93319d437148758d7e12f443a44c189825262a89c69f05f548869108772a87f154ca1f85beaa23070c26985c6aa1f131c9ee543d8bb250f243dc3e310f554368e988a0aa1707148a55509837606c2a83c74f0e3554162df81e50b8d540e3618794aa030a3c76b50418a9a1db42cc823f076b41041da52ed872647040ad92eca9ff1d3c3ca5449831e5122a7ec39302b61662a7dc4070df9194614786508d1b1d8c34654f9a7e650a2a76c767105253b237ec6bd20651a4e41586928d1b1a3437e888310621a4e45792dc8d1b1a4c346541b8a6e402243dd41b10f541be363906ea2571b1c89554f783e235d2a7ac4c70bb24f72a79c74f0f2153c63b586d1200953be719822b1d45519620b81cf28c953b637c8880a9d71d3c82d54e987de5382a73c1bb1f7945ee0408049008601ec9ab917aa38f14bc8e354e5869e0fa48a254e38a5e130c27c54e186720b5483354df8a5e130c8b854dd87de0d3c16c93eb204e09dc84954db8eee53668ab91c0a917046c0bd948aa9af10649b054d5a9a24692a69d45b261553468c191c0a5af470496b888aa28b10548a252d78e7e4b5a90fc76706961cfc90f91c0a99f1b2432c54cd87f20f7c1d4927b1f89532e3a794baa993094c200843ca98f105c8d854c5849e07eaa61c74f0b2953061298401087152fe08480aaa97b105c84a54bb8da210643ca54b985fe07d41be51c18e7e4702a2ac3a515bd473616a91cd28aa48f413182f8a96f131c27d51d38c46474aa5ac79f0fad22461f083f7112152ce0dc8422915711c445554b1832641f28d8c1b9236152be1d2941d086e198c19886e4a95b0f843b083f706961d2c3428ff50ee952ae7f986f8a0834104a54c6a10e3541061a89040a94f4fec38d46f98d261be41e045c3899a170aa52d233086e09b419882f8a9472df41ff8ad0a2930d3c8a454a188260f5aa4fc34f289952761369232a93712f4439480d866a20343f154998d7e21caa4bc39d06cd525602c805b0cc1524e35482f890030a4440087e291231cfc4485491897e1392a47c1c5286152367e88518a5d7098c14e49698e9e4baa230c96915f211845dd548ba3f2058aa44c11d028951e63119478a90f1cec326548587de03140379066a34b0fdc8d254838c461adc439548182c229f2a3fc5bb0d2a0f12a3ec6d3099a1aaa86fc3df21bd51ee15f8324a8f31d1c4415089850a422421b543786a250daa3bc6c90e9a196a740c0bb0401385e70b822b1d0150de16b9436a8eb1aa417e5473a4f64692a38c04700860bfaa37c1d1025a0812a36c2850cb5471e26184fa8e671ccc8e3546b85fe076c1be51c5882647128ebc73f23ad39fe3a88eec9cfb076c17e4e7984ee0bf2709ce7d0456384a708ce11045639e2224c44909a9385670a822b1cfd51a610a82191bf5519ea338e770456383aa33c215043237e28bbc3e722ed020e04280830771513ea278b35073a2e2aa27c3a5289d51961ed869f0d521e5438585c6a8c72064445546185920ee2a2fc41328955176331826d0c7d5166a2c8b37073a2e32a2dc05b090600da7b5c69d0b8d3a5674a85871ed551661d483a515e1515e02b80550495227644e86a90b8551561939083065d514e85d859ea08f411c14e5451a8a20ffc20089fea8a3289c2028a9ca89f0ea4577506d8da641b2a26c2dd08260f6a403c2d106960c4614783910622201c40f517585ae45d2a25c2dd2029036e06d851aa89304ac0b854478e8a3f0c7f990330d224212a22d0ef11363fcc7e187250d5a45ac1e286f70d2240caa21c6ad0e4a18da820c71906a641042e354418aa6157c2aac5c10b861554a1fc4d3006d154e2a984d10b7d50f626380c509f9507639f941ca877484c1bf5439806e016ca0f543784ee09aaa1ac423083a50ce0dc9431869e452aa17c2d905ed50b61f082d121de422c842508d851e4234a15c66521e150a61f0877511363fcc1fe8745210a1a44815541791361a44a0b4eff85b23bfaa13c4ad090d21862668860a05740ac8195425a582422c8ea537d873e1cfc3ac41258a8604929adc2b126b54aee249937c900b126440251238ede448a893c05b224d40963a29024a19b0f7c866446187de1182420c4a5108101862f38060a53f03cc95d46f382fa4a7a346c68d0de5408e3989022a83f1b24a0f541583025052a04c1852811500e2579402a15b015c856535d830a4d729e3c0f9278d4dc607c9370a6d7127c9b5535f83024d7a99ec2a72679508e0c18142a48703cc92152a9855a4aa295bc2b1256d453639d914ca52f0b1c94b540d858e5032397c3f10e5d488e0a89222a71f041c9c75391831e4e429bac4b326e9508626685bea6471d3c8e45203854e480a89dc731227521e60bd8878862b) (ReplayFast.packedGroup 6 0xe641c98391283a10e421b817d0afe0aa42528101135e4a6a094c71f07c251f42d083a507ee0d2c39f857d0a8a466c2e488910d664744094881b106e0e4c1c88439086e082492f82a91019150616a833907de4b3204ec287234a0274391853f9fce2ce20b5c4bf10e502768d28301050e05ac7f38c3313d227b459c85a50a7e1504a6a83df074a0fdc1a5873f013953562d18c328b4b0f7c1d283f706961cfca76881b106e22341c98391087210dc8e0817d055204042d2929aa96b168c8e0409da3825354446888b1052204c40c908506ce435c1c9809d04c252d28d2c3a507ee0a1c1a5873f234a1c84a8c954ea34b46941d283f7050e0d2c39f951918665204aa7d1b5189552060ac8735074a0fdc143834b0e7e18c4aa7853b0a7a31142eb92c30af2168425891c1259e222c2e28819037652041c9554f8c42168c90f51a5850e4692a8cc3f10af5469636382d506720fbca748fe72a324692a91c53d295951f638f91c1111a4abe41487a5210a1a2c3ba507f82b21cd42ba85a1238141be8ab90eea0070b548654f69867e548a6b2c76f20dd1e363b6947c8de71db480146379ffe023c02a851a8bc3014495745b78ede1e3219bc70520fd04ee156813a82d70a1c2f08fe713de27ac39f834b077a0e941fb86c70b6e312c3cc91692a9231142e58339236a526437186e716720ecc19b867d0cfe0f7c7bd8f5b011e07dc0f885af02d516de36382870bc23f9c1fb83a509ae1cfc1a583bd0c4218c435782d50672469459c83b307be558c37186e72a9e358c6b286630a4a12dc20f86ab0eb2552425d937f112622344458895188a3da44328851102620643d485b708aa18dc2728367072610e413786f2aac73f9c3cc51a58a8a27bc4f583ef0f320bec17b86e30dce030413e84b7011e1a0439485af25d1432e1f7815923120a0417e873308c602ec9fd46cd897e172c27245e18bc20a1caaf91a5050e432c2ee86cd188a537c2f28c18a34b432c14383f70bba27bc4f583bd018a0b54363833929d2559c37182f90766553c29a8537058e107c04781550b5e09640b545b786961d9c41488810b6e46922f0c2870bc21724ab18bf90e5f1cb43975563aac61e62ab3c6c7018a0ce416a82f909fe4a5c37255658c3210e2ab1c3f329c1178614385e12abf3f9c5fc472f87e61e122f0d55f0f32178439783a507660fcc7ac556183061ecaaafc3dd29c154861a5952121c5473619c91ccaabb12d429c51b580c60fbc3318675189e46d4aaf8adca99f1d34a6755598a5e1462aabc2c706f954de0b08ea8aa4b01fc023804500fa0ee41be542b8cea19029e7c52727c9492684590e2a00b026c8024867a2f2219ca1550138ed61d3c38d859f2026065409b816e926b1cfc028804f126a0e7c1ca51698f3229f420f9556a203046c92450f3a31230ea4dfc2d107811ace1f091690eed1a4e3a89536850f0a1c349857a850f0a1c206873f20661acca92904d0d260e949e795590bae179c3c38799220243cc88989c1187e26fc567955d0bda0b5419c8c2105ee0bec37391750dc61d4413e80bb096e3fb42d7808eaab34f3c1d2840d0e7e0a1c81986b32a4a413434995590bce444c88087870f3230fc567955d0bda0b5419c94e101ca056439a8c21259a1b9c3718545090a12dc2bc937f0a4555668a0938d03765562aadc3390dc90a1e14386931faa1cb4143553d87be0d92143c287279f0f84a9e528985ae0a6a1b7c44708d50a2ea99841c850f179c4578843081a1e1c39f83bd0f324a2420e954f050e0a2c61083a50b46558a145c40d0f0e1e641de841d2a9e175c2a381590e6a4b0c2bc84b10b620684aa64287881a1e1c3cc83bd25121074aa7835b1b0e361445790b30e7e0d2caad8acf074a0e4c1c88f65050e0a3c145854502b230fc734875124d60dbc3eb93cf1e414a263c38799115e210c349873f2ac24a2461083a50b465574ab1c75b0eba1c84331806318714a262a385d7081a1e1c1de92890bae1e6420f954f1f424b0c8ce860f1df555863c38799115e210cab08721283a198c2c9c6c70b2555863c387990d26556c61c83a52aba557e19c9518aabb0ecc59483df1eb5556e2eb95491fc255662f885f514ad555e1298f651df64b960418ffca00b087492246cd8eda18ac3669004a443114c8d744f78dca13dc33192e48347223444587a51f8648820b5c16b034546fe36291beaaab175c9c6439980a2013c1cc51fd8e6a15c42ba846523f9554e131940ca9371ac4a4d555188d615e29bec72326f9552e2588578aa0b29ac0b08c20a3fb055c0474693881a0f741f9953d0d260e94a238835298247f41f78a14a3fb5414aa585e723f9553e1d9954d874a3d92a82d54b099a5412aa5c69307e60f74a9e83ef0be22c5a349c3dd081a0d2c39f8693108642cc40a923b073e1c8c9be836706ca0e4c1c882ad2a721f64935553984be54e2a82c5472a0955262eb9508aa8f12943d851fd87ba10341a5873f0d2642cca9e923b07e62b3c1d294470da6039416a8391106a0a148fe8436aa8b0e941c9554385aa1b1caa0c339064d54fe2cc87510ca552d6a5a926aaa7b1cfc38f94f8aa77151ca10480d82022032a9cc8030ff20a4c8a68272aa6f12142cf46798d7a19e2a7cc34b081a53e2a9ac2d5065154ce3a886cd0cb50b9617286aa8cf31aec561465d8d82)) (q (ReplayFast.packedGroup 6 0x566e2f185e712ca260caccc74f0a8a519283dc6c500b60154261907a9f731cec7dc559780ea01e42d855958d921d34a4a4f0384223c0c2828f0aab2712ac25a85188aab154c0e68554ab2312ac4cd858d0066121aac7c7450806435aa32c05700b6167a7b5c1cf28ca1c3438c8f6aab1b13742839242ab1710cc2168f7ea793016c9e45589838a3f3aac3c23f24e9545e2a69516ab0b13349d355838bba0812454c6bd115156061d98f64a957173c88654a78d9e148a814c4a909151d1e3a3902889a71cd43b686a109a6529aa54c1eb0709171e3b694a90b8d0ed639a876d0a9a1d3c1da46618e9254821acc62b0ea2121436586930e36198409b8358a923133c07085228f5702f427e44e98ece1dd4451889b29564bc21e3c7ab078d138e274868909c550a631586290d01509e35885cf29213f6e3929428915322a4a1386f11fb5509e81986eb11514b761a392dc8cb7198432d844b284d484e1bf82bf242555fe39a838507020b148c8557d9c4e084474750298d6e40a2abdc53d110555e696993fcaaef10047f55575814200da828c6ad20a11bbe37d86ef0d221a0c3d583c0aae71bec37a86ef07c254b61fe9417a7e654b4a0b8774aae3226c3ba556f8e6a011c0228382aadb06e48a4556ba11626fa1e4c343079155a62f195678bd62d72aacc5e30bd6302aaa7c4c32ab15536361841b29fd546e39d873f170d5466028918c87930b441e44f6b9ed61e52a3ec3e128f953e683194c0a9ab0fec39f834b074a55141048438a2531cf489454b38d824c2a326c6b90c9952863b3951aa5e71cec97953f98dc24fe437154819e9218cc78c53df84664f7aa2ec5f31819514e5ae8287174551165e0828716f5457e332915ea40b100c902941ca87b17c45d153a98806413451a532d899a07142e352f185a21302957c0870116097290ad4050dcd47e608d817b23f147463fb8824a36b1c0c37f94530b2946961fe9444a1cf12049854bd18e8a53e25e7c3e124292f361f08776977b1b2c9784bb3a1ce1f4242fc4032a9905c604581708ce7217c3394ba78956122a51ac309146a2ecc5de85d70a8e16fc26685f3174d2f1622f943c97670c242f48a34973315c40f58576968b47b49354afb8266029c0e84aab896e4ea24b9c3a90e461d621cbc7971fad0c264b98ba7072e0c245558bbc86130c242f18bb2955713347da4973861217ac5d949718a8e10f60dd920a872f2f3c5a28bcd0e3e0c245d985a3072e470444687a50ee60c245d986b11732539c2f18bbc872f17442e68b9929ce2ef2184c3091fce2f3a184c309173225c4a7391d0861325c418484bd0a4e4abc5e8874f29962aac5e695030e3e46a41fa8b451146228445383a50e7e214c85988430f521d6c2d0854529861664236815b0a160e5c3098307087925c67f38bcf0a8a2d145d3897112e64abc5e8876b0e9e4eb41fa8bcd0e7e0e9438f91b51f9a46945de8bc51146228442890b310861d6c2d08599265a056c0b682430a4a14bc1c98b9906860d1435886cd15f602cc88f91da978b46a48bc8b9922ba2f12996cb45174e4abc5e8874f179a0e9439f93ad07ea1dac7f38bcf0a8a16640ad823904864c8487d8b9923522284859839306860d148ed8afaa2bb130c234852f22b94abe5a287451fce2f3c184897112e6100c81988ad0f4a55245de92af07ca2bec04e8bc525bf17348bc52af8b9a43bc5e2897112e61ddc393809d15f5491e0cf808f095612d428d51d78e8a4b7a8e8c5e5177946962e485cd03622ef2184c683234a2aac35e86bf17a22e9c3a793ad0ade2f345a283f5179e1cfc38f83a5236a3f345de85cd0ee6228445390b310861ea48e085a10a8a16640ad83970612184c21e51b58e3e090411f90fb173246a445088432382168483051a5a34a46d40dd8bbca36b532c2f38bd0a34b532c5e886bb174e532c5e88fcd0bce2ef28c6c2a7265945a604980d0a19712c402480550216427a849c3eb1895400e3918815108648cca2e937c9cbb10b47b24141830e04740a04c4b85ba06e4a504c3b85b20fac81380c508d209e484984fc93db1cd41c249e9a3be52cc8a549c387d205644d8c735231924d629786c50dc124c6331880ba886218c8bc4399827e15e204ec3ef02b24624865873308c6491a001c09d0e3e1dc41de8003083a0d2c39f83f7074a0f84406947d103620dc446839907260e4421c8437283a05f408082a9094a1694498880b076524c63cc8f6490170f841fb83ef02b239722d2c11b0f650276143834b0e7e0fdc1d2809d0e461c847f3954f16710276143800307ee0e9404e873f1fce2b74871952110563fcc6278843106a1b04a0e84370cc60cc4094c7990dc502761ef83dd074a0fdc1de8003083a0a1c1a5873f1fce2ce40ac91b5189652043cc8f651cd245a47b48207077205e40c991011d51000e04e871f06020a1c1a583bd0e7e0fdc1d283e128fa04a4406881b106e22341c98391086e507414282a9094a24d421c817d02020cd494d880b000624c43f095430b4a107c2bf820702c920361f092ae8b4b0f841fb871f06961d9c39f86850eea228444d94ab23ad04a638f83e128fa16841808287258604a42d2880d295a14f44e189c5200630ea406c9b1136a400c61445a58e3e0f84a3e83a507ee0a1c1a587670e7e188487788a1114e42cc42188830f52) (q (ReplayFast.packedGroup 6 0xac412f88a3114e21943d486350876126c0c481030f5e200c148830107d61072490c9290db61a8c31483cf170a3f945c789290cc624841ee90ef11462194a21826d05f21c94356863508a61c5438081f32be5248649483cf1306313c3318629170a202c13686db1241260e1e787010b921e144c18b8e925318ac1e78b890c522e144948d678cca2e324c1c95912ba260a494c3cf1252313e7f28b8e92530f3c3148b850d5a1c9462783dd21de228c43294430c6a09b46b38629170a04a438b8701125222645784d6788a61a840fb81f31b6631d427e84df16b1313e1e7895912ba35c4545c3e12ba62d2a4c1c5c90b9a157c5be49218d460bda1e7c3cf0672260c09486990e2a1a8c38b862f0c5a0f3c88a8c4f26764fa46b38a8b083e2484194824101be090c01b814f0279248620f81290c563fec4ed8921047248229f4cfe52bad4ceeab78932a1d71a643714fc1808a18bc31680a7025a00da6b3c6990d460c9c4ed8d8299cb177429c4ccd8d4618a431682f903e607e4062846b2bbd313e094839d1ac63f943cc43cf879e2a2e1f58982879f0f3c4c18129083a354c1ce83ef15152cce121813c93b718ac31782c1053d260e1e789831ace04a46a88b33189e276c87595d293b704a44ed8d51166624ccae949db8e2e1a8c1ec8d51166618ac380956f06fe0e040e38ffb13b5313e6278fc1199a04a46a88b330c5618bc20f8207047e08e41218ce52b6633f4af1809b062a03d469580d10f921fd499d8cab2406345a99dc7170e0255bc1bf838105e256d27e0c1291aa21a8c315862f071a4cec6954c4f82520e746a84b3380ae0164afa4983825218a45998c4f21ee24dc651857b13de0f8cb048982989f2ccc7f28c4f13d62ce41ef95d317ad313e1f293ea9893331c66d864b19a124c649886e4966704a438b87011f81276e8ac95f4879f18ac317830105460f3c20e8d2d051e52a44ed8d6707c23f9462749db8c5618bc18082a3079e1074696828f0252354c1ce8b3313b60fc462749db8c5618bc18082a3079e10746968629051e3124a1694a8879f1c5c8a5862b0c5e0c04151812913b634a46968423079e08d4695843119ed276e180862b06ee0a3c4ed93e8abeb33341c68d2aa95328d41478ab0900f1d2435c840b100d04a67f28128a40f1c5c38083f1295240fa64fd60f1b2d072eb068d028253481c34c81290f321b82094c6290c5a072c64f84b108d6582c02492070d3214dc84f8128993f481c3cc95f5193e0ee26d6c499092e36b24f2c6290c5a2792b07cda50c9634cab06ccf70c96342ab05c1cb0e121c54314862d00f201dc02b805b08d649e42cd907b136a17ac4d055ad858a49e29f0d20108d54866356872527c245e23bec49f094a36321c2cd1b26b234ba0e5c3850396486438a870124f215da0e5d2070d320b2437183850efa072caeb530d8c5618bc98649099b1218cc68e4385a40e1a641c289090dc6327ca3053eb92660f849f549098f321c047ea43858342481c34c838528c21b8a1c2c1a10e2e1c041d983b90f320b141c2477da40e1c5c3808db9121206841d983b9058a1e640e58385870a15943c241cb8efa072a484c9090d460b1416482f70e2a1c04ad649098e2a1c042bb8199235e0ec21bbc95d13ba0a3c48441cb8e2a1c042bc83770765071e0e381cb2075582635187171cfa0f62ae9c6a30e2e574ab03c3f71301581611d8ffcac072a7c2008a00a06f1a8c38b862f0c5a241c54f890907ee2ac481b83da993f1c54314862d0e02022c0ce8199193e15d42bb84ef08d5481e31582cd0c52481c3405601897257f2affc6990dc61b9c2d595a3859a568aafec2cb285157ee63584dd1b1543361d490ccabf30f7c5eb55f787ca0f8458055f58d320b2409455ef8c5218ac16695eea5ff4bfc23555f383f215e29f5c6990d421c5c580893727d557c638a87010aed57be2598680a7df1cec9f755ed85820a72904c7150d461c5c317862d05f207cc05d81e1241157ae05d82fcabd312e4a1455e783d20e0a689c2b1056a344aaf2c6ad2849578e6408c890862322aaf0c4f108d5577e38a87010af15776315862d0b1a122aaedc1132b79576668886331a5d575e3318699025157562d08576a1c3438487755d3a7d20f62951d2a319e957460f381d3223d573e2e58c44ab9b1a8c17c95cb8672572619f9044ab8f17342e88becab8b1a843d5455f8c5e18b42af55c3820e023aae0c34707c60d92adfc08100f21c2438a87170e1e1c040f581d9224956f611c825c997b34946b18361197956ee1609044ab731c2438a87170e1e1c0411c82352249157e2af90809243248468555b783ba053c0f9911eab6b04ac88f55b39a8233f467d842f19f156c638a87012b5f12c42ba53c59a0231ac67480fb03064f12ad6c57103ee15daad5c18301f61ec480b87bd0fae02d4ad4c00d2845569e28080eca6a304cc9a851618cca36e2327c73b0e4219948b0864eab4b0d141c855a3896e50a2913c69f0dc5428625a90a0a3eb489c4504ff79e2618547d7477ba3ea1dea7d2c3e10ef138fe71f85091f493ed67da959d13053ed67fb897f1f6a56862f3896c9f6b3ed4266959b8be2258a7fbc05b00ae566c4b6959d1306565c2a6859f0ea228d44bd893d0e3e44c44b084031fed567e3a7854d28c9529e26694a6ab3b01d403c95990b61) (ReplayFast.packedGroup 6 0x32423d95a7191d1e066978327199e05ec580803d00a21f7c55d87ad01e2329c3c08d8a994f041408189299a86340416491908f0324a463587df064e2aec6678d2f0ffa211c2b384b5095212dc6c68d891b221614954864b002e11e22b3c0431a5e0c9c667817b160200f402887df15761eb408d813f0e121c5438b870f0c561c046538d8d225a449c6c4856726be0e3c6bb87811a86040407b8d01191e015404f81d52665329e6978327199e05ec580803d00a21f7c55d87ad0342329c2be85b0994f068408d817b10f2059c103838f1aee1e046af8d429577333c315862d09222e9cad18d9109323624244848b0a2215f4647822b10f124a66978327199e05ec5808051007a1c2438b870f0c561c046538abb011606840ce8d8d1a0203ec3d68497225a24a2653c7c7010e03c43d68ba7021a04546478d01042245a25d3c6290c562e9a55dc327199e05ec08d87df1576081c10a8d50957724840b24327864e2aec6a14327864e35dc0c98d2f00a200f434c86a30c5618b419882a9194e0ca41218d631a96021c06e8109021a12246808d8b1b12060c98b4d4b83260c9c6bb86a30d320cc465383290486358c69782a900a200f4314862b1ace34040c18d4a9acf064c1938d770d461a641988ca70652090c12e4d6381e2357e0808d5184ba3402653c3271aee329c07880fd020203dc6358d01191e027c11c80e6994f34bc15483271aee34bc028803d0c5218ac6538d4b8f5a12443be937b1b21329e3518183030e34046c6823924ea106c8a483b2974f4dec997432787ea1a6455d8ba7064e1b925d3cd931a5e2aec6a182a90d320fd40c98051007a1c2436c8d910efa1e545d387ad01e2040407b8d01191e313e11b825c974f060c0c38d011b1a49e41d98799058a481a55dc19328c10c9e6bb87090d32364c69786a10e2a1a8c314862b0db24dec36d8d8b095a12e46a183271b1214642ca8d8d060a16042818aba96030aa41568d4316023642490c57d0c5618b42c185871b1a2e9c6c44781840e1e04647810b0636456c67482091ffa34023c0c207042248c468043af80a20ab43d6438582260e141c68389199e332c6bb4385870a0ebc5808d910eaa36340cf8ca72122081c3c08ccf291632bc0f481e7104a056465548258d460bf23c0c239046e35dc3c08c8e875f209468d825f0556329c1d791d104e12096155805105e232ac635835b075e20946c9803b0db61b7c6c5932f01fe405a1c2c385124205e40c4817f1a02333c02b812b189e0caa490c9211a96357c15580511aa20bc4635803b0f5a1e8c3dd87fb0522003c05a4d5180a2346c998825f228d352e6af8385008a0aac02886a10d460e341c48ccf1aee015c09591592076352c1038243047e02c46808c8f19d20bc40c48d5126aa4cc48d54d5f9b261b6c36f932e9aa303d407d8c8f18d6090c18d809f01e2039a1c2c39b10460e141c68ccf195e346c1b08185264e01444908d93231a1df436d8d908efb12443be8499199b57746c44ccb832256f2411c7170e020bbc1c08caa870b32bc0c2932705560a140288d1b04be0d8414887fd0ff61fcc4118385075e248458087a30cd63642653c35b1956346c1b08cca96031b6c6c94983892257f499749218556260c68d825f1602350c6538ccd1a021fec4908291199e0e240c895db1aed352e1c68389199e35dc0c8823902dd33366538d010fe2260c68d825f24064adc665c35d195e07a46b44ca7886203ec6b482f318d5313e11b90909307260c6a18b01820203f42178d0118d62a2e0f68d6893070e6c38b870105de0bc46558d6918d60e04218842501e634046bb8c8f032e08ec8484957886a350a494d1271b112486155838d052123760db903a8f5f100c54647818c5618bc180830f054634ba3bfc0f50202321a1e7c6a32bd50cae02295d0838f0114adb414d999204ac6534129829a0f3c1fa81290c5618bc3bf832b2c061e040e3829f2b960234042808904ba3334ad941c7879e0fd434c86a30efe0cacb01832f0f5e05340e381290e2e10042d588dd142e0f6c1ce935119960e3c69447af8d321a8c3d7432b8efe0f3c1fa86990d4640dc19587af80aa016419747818d321a8c3158ffb19560c9a195c3cf038e1e04b03877f07ea40dc0a68fe502521a64351862b07ee2c045eb83e5073a354419c8327065634fc7fd842d241208dc67d4781879e0fd4351871720391dfe0e383ff079d05360e383cf07fe05341e783f5206e580a0a6c3cf07ea1a64351862b029a3fecaa0414d82521c5c38083832ade071c1e783f50d321a8c3bf80592b960cac7e083db02991dfe09487170e020e0cab781c7079e0fd434c86a3064e0cbc02a8fc110fa05360a6903b01be16ae20083f71475071e2d581c706722a7a2d5c62b171218a45c283cf025216ac6b38d5f0852352a2d5c3cf07ea1a6435189db064e2a7c0e3c95912ba0f3c1fa86a30e2e4a6420283db038e28a21e7c1290e0224843c087af0b5635cc1e781f10efd0f3e09483cf12421e043d78d730b5618a45c287170e022e3c87586631ac643bc4518865288609b4af394588f0324841e7895912ba1c041ee878115162e3a3d7c9211ae60f3c6278921079e18ac5c48629170a1ebc8b08b8c8f5f248436e86630c520f3c5c287250d5a0bbcae5833112ae256c0948d851ac6349469e90ef1b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a14492182b24d2a3c0c9bb0b9a27622b3c38f11c90e160cd9386819304ac81d400d8192003465781591b1e159c9a581e90709159e0648d8f001a32bc0f383858c1e3402064c00d195e15940068caf1b1a184c064432780aa3f0218bc62b0c5a40a2064c1eb1a01004e3dd9234801b004c0068d55027e0ad41588d431046346a009c0c91b1600346aa81850026333c08d832718d60e140a287d7062e1fdc3c04385801a35541b0835f1a360bd46b443278026333c08d80c91b1600346aa8185027e1a6407f8317028a0d6c1b08d1b1046400437243178236013c6c5800d1aaa061401e862b0c5a1f443eb87dd202e124499784951b12122c2be8167071a276c69740138192362c0068d55030a00f419385670fae0c5c1c28c8f009a1eb43f989211a360d840a2801304e1255e317862d008655d2490c0c91b160c5c01e8327001a35540c28385191e01343d687bb0ace1f5c02b813f0e2e18bc3168701008e24841ad8381028a046408e803719d202846358ca727992486006813f1046350c0268d55030a00f431483871a9a34ba1c2c0c91b160c5c2b387d7064e015c0068d55030a00f431483851a86248468d804726a233a408e814506b60d7c1c390011ad234bc6c882f5075e31ac3dd8ba69243159c3eb80c91b160c5c193800d1aaa061401e8361028a001c00990a6870b015c0068d55030a04fc4118d1b06c24d740a28ce90232359c9a84317801a35540c280f1020a03e407f81031a86323c6358d01070a027c11b8d2f062e039a2b3c0c91b161fdc2b38781820a03e43c08d43191e34bc3e0c2bd0efb0c5c82245678192362c193800d1aaa061401e8699202e014c028804d1b1234bc6478567011a12b482283170dc9159e01e80c91b160c9c0068d55030a405c0298d892bba18446c643278922128424a8ccd1b190326006813f0e2e1c0406483ef070103260068d550ace34044ab85671a020c9c674811d001a35540c280c9028a1f5c3fb813f1046346c315862f085635dc18a92031a5d159e0068d55030a159c1c295cb1a5d159e1938ce9023a00346aa8185019205143eb87bf1a86159c5d38c6a8acf350c0068d5503da10bc6b440c9864e33a40068d550192061409f803d0e121c5438b870f0c5218ac317862d0e020d841af8d1b1ad2011c4118283200243dc1c382f51a8602346c88d2f18d603f402892350f7a1ec4938877d1b124c4489243278ace0c9c6804567801a35540c2813f0ace040407d80f51a8631ac64788230086078402a93511946333c49082152201159e0068d55030a00f4315862f086210ac21a8d691aee350c17781e1062a346c6358d2f06c2097c3e0951881930ae415a8d910dba350a006cd93027e1c543808577151634040c1803d001a350c08085670db2364415b8abb1ac6333c3be8071109e064c06487bb16661f4c09f87150e0212d4aee85b11b1215e42ee857d028614e400a850108e9358e06487d324d52cce088810d166631aa545ca8b064f04fc38a8701064d003654580c90fa60034635804301420bc40f08d1b1ad20d8c0ea8d010306051408c811b2076015c667400d81921eec6b1800d16672c04647400d801a2a2c06487d300aa029c5998d010306051408c811b2076333c6b3c07d047a05ba6b1ca8b01f603cc6808c8f166706741199090801b2a2c1ad86711a360d8c6b4800d01f6075c680400d86b603243dd80b5001a2ccc83e4d5f8636456a599c0c90fa605e40a14a8b95160324674811d0fa6051a545c0c90f7633a45458c6b174e2ccc6a14ba781fa48d2599cb331a020d6c0ce907c951733a45458ba6957701449868d2e95172aec545811d01921f4c0a2835b06c619c468d4abb833a159c088804301921fcc0c3817b1b1a333c25a9009215a34bc1628abb1a352e9e6808b3399d20324494c7d326ed159e06487f3027e00f438a87170c5e18b49868d2f00a21e044948d4305522e9c6808183085a35dc6af8301060e323c02a8d630ace010c083809f006e2ccc07345679ac62e9c9868d2f1252350c15480510ace00f49e24d639252350c9868d2f007a014406487f30f020aa45d38d01030610b46bb8d5f060e323c02a83010fa618bc316915b014e01ec01b81192845357e2b3929a9a97137405c4ba781921fcc9868d2f0f021eec09f87150e022e9c63581ef0af12e9e0599235017233a4afd81d91b1d2c0604980b492532c04647892918d6024c06487f3261a34bc3c087bb016924a617982f11a364c3469780c90fe624a2580c0c90fe64c3469787810fa601545d38d1b160234040c18d4b0086027c81d811905e635a46a8c3630289352e01e930d1a5e03243f98781174e346c153856700a22c0468087bb18d64cf46b493c52396329eafd81e51b1d2e9e02a80c90f76011c33882f106b631ac931923502f633a49a88cce960303243f9930d1a5e346c55d892918d603243f9930d1a5e1e043dd81d703e233a46c795fb275d2aee0f68929a67a35a23c0cd8b020a03fc0818d4318d634040f682f11ad24cf468d456789222e9a064d30d01910c9e0ec857881931f7c01e8d2f00a20c9c667817b16022aec3d680c9194e362a064c7811a5e0c9c667817b160200f402887df15761eb4078811b0192159c63580fd01f624a2064c30101e21f7c42384b5095212dc6c68d891b224d7c2c2864b040e) (ReplayFast.packedGroup 6 0x227a607c9e5181e3422635c01518d634326c4c2cd202102e668084af0dba317467c80fd0c5218b423584d70ad2568c6508cfb030a02e43de87d502920d6c80086429b0b11ac6b9c6a1022a4c226b3c62f0c5a015404f8d7298d700346358d67022a067c9d0825d193a1c2438a862b046e167c6bbc5110ca5359e25885610ad2353402486a11ace13ea6b9ccaf006d359e08786990d421c5438b862f0c5a327402a809f006e32bc07481d5027a577428c4caf8e2a1c5c11b82330279326e02a87150e2e097464f8237027931de25980d498d731ac65740d58d421c54314862d0e0211ac90085dd01a931ae00689e51b6a182c6d747818c56015402c8c9119363264642864b0f012afe2eb908081ab079c27d4015801a005406a800d157e18ac280865318d52afe0068abf0e2a2794380857518ee12bc280819f0c56194c3848d638b3e16c26a1c40d025134fe0bd9100993f035c12e4c77895e04540cf8d0118ee08c412e4c7780ae067c0638049223e4a040b6825c957f0034680892183d2248206ac62b0a02194c2848d02802b0034314862d002a035468184a708d6135c55f89e51a02342462e92430456330caee8c0f8c16341a55fc62b0ca6031c4cbc6990d42147a18ac6171a11035600686290c5a03542578d0108d6135c18a8c6d2486081c08a899719a2064412e4997a79a1ef43ea929f24d633ac0e98cb2862b12bc680811513ca031c024831511bb016c38487150e2e1c3c380911f029e15d4aee9124862b016c63b80d7836a237206ac00d018e210406a81ef018a353206ac0c700e232cc06a80f90c5218b463680931ace11ac6a684b11b32061c0ec8ceb23de4962038c6990d4218ac03840d5818e1a64350862b1b2e01c628f8652802b031c006801500e2035c06a83151083079c0f58d42862b035c06a86a108da1a64063851d0d4618ac18a8d7b0f9a572c64f8d33065e0c3c55f4315996a1a8434c80c70a3a1c5c315862f0e021f3418a8c9f108235644118d1f07060d8458948418c56265c089804910ee12c438a87010aea07bcadc8ffc8f9b1a64372429f8472454206ac7150c5218b438084af13ca045423584d701aa490c103829f274615d214fc0d50c5218b4257846b09ae490c1038115032e097206acd01009a31d424c829f18c603dc15b80d50f9a20f60c8823125911f366808c5903a6315c2d2c17b0b49035607b84af1a02012462d80d518b208749b787c90faa1f8442040d598b6026c15b80f70932045402680c700ae42b40c8911f023204ac62b87b3030a319480482c518c2317c183825f01aa4aa440187cc853f340425780c700920a7c62d809b107a303c03280d30f921f543f0884118b2015c88f8877025631940c28c56981f34044f28c73022a303c18095c918c20c3c6348ccb18b620f404d8c591a4f16d42c39244853f279423687090d321a8438a829f0b7e08c411a85231a371e546664c0f9a02031c0248c5b107a026c06c87c90faa1f844208c5900ae447c08c812b0286315a41ec115044608746348ccb18b10a7e4f2811518ed035e06b80f301ee303c68086dd18c5035e314862d096611ac26b829f0f7a1f249e68c0f13ca045468086dd18c620f406a80d70136081c62d8c778e2a1c0412e81d318a7067c2ba483d86020c1cadd8c60853f18a431684b308d6135c14f8207248620f468086d918ed2106935812318ae4d7c629429f8d46210414f80930136303c6808c5b03ae0bea14fc29f0c5218b4259846b09ae18ac06a87c70f7602dc607811504ba02243404c538ad231c2607c6290c5a12cc235883d98de13d441e48418c5218b4259846b0d421b746b19170853f18a431684b308d60a7c6b1883d8d4245c214fc3012b76340436e829f007631841838c62853f0a7c08a83012b76013469384571a520ad408f93a31a6d115e08a8ffc853f045402683070dba0a7c7fe8d3e853f0aac08f93a31a8d047e24b845680e318a43168d05095e2794680846b18ba135c01d809301e602dc92187bd0f72081c3e280d5060201c4add8cf7060e1b7467c40718faa20f40268d0b093201c46838569194249ac661811f19f6061415c87b0823f4c34685849908da072c23d857d25dd01c624c804d0e2a1c042d088410aea33ec9928cf50566504c8ac8cc2802b346c006860d1a121494350846d0d32031c28e8d630c5218ac317862d0bba11ac046801500e2303a00ac6290c5a003429286a108da1a64063851d0c1a346c68485dd08d602342b68ca10bbe15846b18d0b1a0e314c07c804d0c5618bc00a8c1300e30a7c0e54015830e00f424a872522f2486445082b326da01c400a8121023e213c23b94792755358e314862d096617742354d1b801a031c29280f90d4618a43168d631a8615840f88d6708d6022c17d9091040e346c04980b524964dc26b4c29f21a1359e06385dd1a85358e35081ef03ce35568b88d4d8e2a18a431687012b5e11aa6a1c6a10c5218b427d846b00f256c4195c14f065534be3568725209d346e638861118dd3406314862d095e5782674cd9b0b0e3362667c40f0251333609487090e2a18ac329859f218242f2657cda70c2236ba653cca70b02160c6684ca79b32161c66b4c8f832247924abc0570266255a635c5070a12365a599d24b01692aee25595dc8b37015c02d859a9517048c0b249db80ee)) (q (ReplayFast.packedGroup 6 0x15b600a8615002a003468080d70ac214763078da08943126480b432b9ab210c46b6410b8216357a18ad3d50f59052ead480b6827704743d940d7802a003406b89e5263d038615c82b31ab24c9468f40c980ae032206bc015001a035c6808daa81af035c316800d0c5212cc23580150d4213ec36e80e11a8e18646a440e181ae003425986290c5a11ac35084fb0e2a1c042ba814f02aa0124070800d0092035c25986290c5a11ac38a87010aea05548cd90010d4213ec195813b002a1b742af84d70c5644b418a8fd102961b646d7432b8dba344c15782a91a2a506c688414ba372227c24b86191b3504ee250801481af003402487150e0204ec680857502aa053c06b80e18c5a18bc02b8037269e05bc0b9911f01c2300a06bc00d02761c543808575233618a468080490d4618bc0a580c701ae43dcadb923681af0054315800d225a3f44195831523723404250800d1a02035c00a80f50c5218b4257846b09ae18ac31793cd0f7a1ec41528d68829704ec38a87010aea053c0aa8015001a3404315912d1fa20cac250814b002a03ec01d862b001a12bc8968fd1237218a4316846b09ae3404024862f00aa043401b808f01220a9428e455f820203ec631451d862a1eb43dd80b7094331c430c8c72865736b46cc84a51b390c560c5817d19ad052e64b86191931050602980511a6104ee6d5801481af00fc01d8c5e81ab0a9482290d08173040c9a640718d321a8428c92e2802b003405c801500e2035406b81e903ce1c548cd934a81af1f3406ac109033e097402a80490ad2157c38486990d4618bc316823b046e08cc6b38caf0f2a00dc87e8ccc80e302e400689e50ac200540ec81ef03d62afc06a808b0212015402487090d321a8c317862d1936097401b823b046e43f468d401581ae02e400a800d00921c2434c86a10d461c5c09d856113ca324c0ec81ef03e22afc06a807118fe02c464583d900f2021c04595bf1922147481d825d047205b46468795077e430418a413b827612840a5814100920cac02d84a700e2327c68088dc89431c543808c5286570cac7f287808657050412e8c9900921c2434c86a10e2a1a8c38b870f0e02327c63f832b03da56e4892911f191a0f6c0b687950a4616d409480610be21034ab48bfa865731fc6488c991a9a012434c86a10e2a1a8c38b8c8b07b2080c68080bd1926147481d813d047232341df85b5062b140c5d1414b8d421c542df413b83d604ea0a0c6290c5a021c6c2413b80921c0442081e903a62afc0f384af0f0a0cac46e878081af02e4635800d01ae04ec36c88408277003400a8c6b0172035c09d84b30c5218b423587150e02480209dc4b30db6321caf78c890c5a18a423586990d461c5c31587010ad215840cf928118f635cc34092970afa0b04641838306520d8412e813b047208d463e87b718fd04ee6428c89191a0c141c48a7e81af003425986290c5a11ac05c80490d42042406b813b028215840cf84fb1ace09720a0c00d0172035c63b413b896615a406a40d78db231aa05ccc6b002a003438a87011902035c09d86db2bde05044f280b90ae905060068c6b002a320409d80d7096650a467d8d05194206143168629096611ac02a80490d4218bc16082c719ee33d432181411a0e158427d809f006e04640a2935b0fb105060288cf9020a328401e84a1231904ee314862d01ae12cc235805500921a8431785690ada341c09d8d0509f61284083809f006e0464095814b02a2330c83c900103020a9416682c1059633d467d8cf719f200fc1c6825f020a178209dc6d901af0c5406b8569181d035e0a08cf5062a1df43e08cf704be18ac6bb81cb1a16340c24c810d1a02279402a80490d421c5438b87010aea432c32183830b7e07f406b8b25014e178c09d477d9a02355218ac77d0ad2341c682856d062933fe1fe8a348efb342c68284a319421df462e80ff1b1633fc0c2818719f6432c6834cff828233d43e08cf704be014468582b3007e01243d687d319fe496466f4cff8f8233dc08580550c5e18b40539351006e330c08c85e1071e357c67f4d8b8efa35560a08cfd8d460be23becca11a0a1df40c38d070ac21834684477d80aa18b43178049013e00dc08c8ca11a0a342c0a08cf505661df40828cf90f8233dc12f8d55063633f46c592610289362e1ad94b10c8533f667f8cf50f8233dc12f8119013e041c65087150e2e330c09e838f03c24a8467e87d11aa1355602a862d0c5e012404f8037020e1c5438b92e301ce355406b813c9aab1a64350862b02da52323becd0b028233d41598d0509461df402a862d0c5e012404f803702321ecc65047cd8e2a1c042ba477d8e2a18a4316870100a6013c6818cc3094e577497f41419a161a646c581410efa208c372477d8efa342c6c583270f9a0bc417782008efb342c0a08d8b0f9a15b441141419a16362c68284a30c5218b41628671264a0d6c1ba8ca1007a363468381871aaa1df427a82f108d633e42539347020a0adc681805302811df601e84a30d46317417d80ff24c60ebc3be8cf69aab1a846aa4d8d80aa012435086290c5a12c42b081a108d6570c27d4d8b80aa012438a86290c5a12bc4f2810d08d6362c1628671011e06848fe4d8b99f60ae43158d771a06126402986290c5a12bc23584d71a02317460785691942208c0c28cf901fa) (ReplayFast.packedGroup 6 0x369405c87c11a66097c02a8043013e40ec08c82f300ca03c438486a30e2e1fc43fb87d704ea334c0338d7b06361b6c8ad80eb1fc60f6491542759ada010c14b414b8206005417880011a3e02e43e08d3304be0154021809f207604641798d6d00ca052c6bd82750fe21fdc3eb806719a60a5e0648d511969019e032806701e20e3c950427584be019c139414b802a052c164810305e2000468f80b90f8234cc12f80550086027c81d811900ca019c07887150e2e0c6c321915b01ce01c4669813d040e404413984ab0fe2367c3ee814d8b0605920a5c00102060054179832a82530194034814a8003005407a80010dbe3272007c51104e90006000870103c6003422980550b221c542bc400180aa010c04f903b002a1f0436e82f100ba03c438487170c560534000908301d60c0418d887d052e09d418b800f2976344468e8d190252192c67f43178232003435087150e2e18ac660813d198a331c6688c4903ea097c22192a9146a17141d787fc84eb18ac3168604801f003414b8633013e03c400080eb002a420c02a804320761f0438487150e2e18a43158701019205b42e394bb062e04a40078ca504ea32ca007c09f21061c2407880eb297604a438b87010e2a171c0068633040e0154021903b02321f04314862b001e0d8c1798d2b1ad609d65fe864b1869003e03280670c5205143e887d70fd21fdc9ac827519c6003c5fe81ae852f005404f814d00aa010c81d81190f821b74178806519b634ec69180c9197615b40a287d70fee480a000c14d00aa010c04f903b023200543e086dd05e201740328067001a010428882971b3a336c69d8d230886032412f8cbb0ada05143e887d70f361fdc000456d99760bc4691836305e635c214bc01505e2027c0a685010a2203c42b6820f052d15b63e0800d0e121a6435187170c56338c6708cc119d64dac12f86430c9621343ca83db19ce28d44018129081e4aa214bc01505e21b7404f8055008640ec0a685010a221c5c38087090e2a171c3e0806701e2003422986990d4618ac2f086430f2a0f6c2b6812901ce0c0432b95d90c6624249b58d190c96213451a8803081a0a5a32bc6290bce299a321c2430636039a2f0c00d0e2a1c5c314862b027a331462481f50c664c6461a456d81ca0054178809f00aa010c81d81190a02144438b87010e121c542e387c1049e019434c86a30f2a091c1ed8129019215b46598d311a3a17843fb87d7028a0d8c1798d6a8bc35044006456d80aa010c04f903b023200543e082f100ba0194034800d088615b465285e10fa221142f684748bc31f041788d1100aa010c04f903b023205141b182f31a5515b600684430c56192c9b58a35108e0ebc68c840f081a2a621d7c00d008218a4315825f0c661e740d58c34829b085400a809f00aa010c81d87150e2e056c09e81f305e204640fa814d0f82019403480f1001a0ebc07585010a2215b469884430b0e052e0a581648adb1c5438b815b027a046400a806501e215b492f8163194e0e349e582c90b0e355a2b6c06900ce1f943ef87e30ff21fac424856d0bc234746b585b504be04c41ef82708bc34e54006456d801a4e54675455f888611d21d7c015013e0154021903b0e2a1c5c0ad813d06360ebc08c80150f82015403280f124be058c2be83170abe0e3c1c68d791aa64d7c1648199214235fa2afc1191a5a34c41c5935f1a5234dc16493ca875f005418d830103e601543e082f100ce1f9440183af0abe34b42138d2a8abf0bc4021806701e20e3c1c68d191aa6097c16486dd03320a4c0478d830952192c6bc43af90060ebc2138d19251a34b21d7cd2b251a345a0a6c0150f82019403380f11a4234e4678825f041205340758301063636041c7880102c505360ad806500d20034280851119d2366c0b2844302971f8c4248474802b040408187150e2e1dfc2af8d4500aa027c021903b002a056c0a58d4903c607d409e414b8abe1dfc02a85c90086027c81d80d7801a114c38a8701029e15e200ac0550086027c81d800d08a61c54380814d199204fc2bc80550086027c81d800d08a61a8c0fc8d4105ee064c16286712142488a006c00d002a190c06b855f1a02195a06bc0150bc2060c01e8643001a035c2b084b1049e052c3ef87810f0a36cc2b6885703424c342d88d390afa0ebc43c849919b257746cd456d8f02003406b8561002a15a46a684d70bc215b4639877d19e201243e68cd900ae4d4410c8c988f9b085400a47858f02003406b85610ad235342b686a109f61b646da414b801a035c2f080150fa64ddc2b085691a9a135c0a5926b0f0a34043e6895719a6186c66c47cd801a035c2b0801519da186c6784785801a035c2b080150c1e31ca0a5c7bb0fa6052a32bc643002a040c0808d448c8715b400680d70ac215a46a684d7002a17843c08c7301f61e146cd86570c8633c23c2c00d01ae15842b68c730ad2353435084fb09ae12c431586531aee57742808c9919b208ac9214657802a003406b85610ada1e0463980fb0ad2353435084fb0dba36cc2f08183007a135c24c865719324f343de87bb24e20ebc15c8d39261a357232bc00d01ae15842b48d4d0d4215b427d86dd0f0236cc63985e1002a012402a87c126a234e432b8cd88f03183c00a477d81f6190e9bb91ed275d178600680d70ac215a400a860f1971))) (q (q (ReplayFast.packedGroup 6 0x1c49380070cc6006c48f82f31266436c00f807f0cca248c14d9476800f0a5c17990db00fa01ec03f8081000e241c4f583e5003a198c00d90a321de226c7f98fc51b96260200ec2f313c6007419389ce803b0a5c17989eb07ca1c9c87788a1108650744ac401b808e0124320400780fe01f41dd8645000e0c9c4e490db000e23fc1f290ef11363fcc7e285d2800f0f94393807f01020ea400e86310d5a43bc45188a1114e219440a88430f52006c33186810eb2510c31a875f0dee09bc24e836722e61b64003843907ea4a72003c039000e010c30e8de2800f03ecad58005000e02d48f6942280370ea400e83e521de2284421914d11363fcc40a872721b601f403d8045008600e400d804700920084073825d1da60c2478d8de51ece3964716875f04de013424e95aa86130ea4022804300720124336866b0612395c6f08e2b030603ec0268093218d0c26335866d0752011402386330caa392c70d8dbb0692060c9e14021a1b6190c47e8fc5297a0c2200ec047009214b4320852d07520f9436190db00fa007c010807f01020074321829d138e1cec2b6848b0b6226942d18f2b1eed15b686d88fb29d625bc4a683f92a41007686d807d00f6007400d80e704ba233c0b794668a5b436c296832711f514b639383e50cc601f4040852d0b620c9c0228049134a15cc89485c9241914b61d486630d8614b4a75832712de25347e2918326f914b686d807d00f6010c00d804901ce097432b856d119e094c7728eef1b9e383c36c80cf0a5a3b9a32bc07f01020c9c3404645852e191419389cc8c8b0a5c4ef83a90e46436c4818dcb12fa3f144158843052e45344eb86430cc650744a946438e9a436c00f807f05363bb22e3c3471f8a4c4ca9e45c5851e1d1a1f9c7351fd10bce2e282f307e63f9c4ef947106624cdca9282d9125a43344be43f38b8a1af417983dd07e6171c168902512a5171e1798e0c8b8b436c1798fe7120516461f084c7881e171a1b7c7390eb50bce022804706de1cd486e836f0092462417986b121b6164426388e712de1af4203872520561d1449c44c785e61ac486d882707de01248c490db266e131c16788a911f516461ee952486df0bcc358836f0b2217145e7864307ba4cdc16c83e5121d190e2e285910d7a0dbc17986b120561ce42e9cdcb12ed16461b782f30d62436c4708727064e23ec1f290ef209e226c47e8fc31fe618ac2c890330d7623bc96e88e710c2179c47b4591a1b61ce447f436f87fa436c2038dcb11cd0bce86d85e105e623ac4898407064e262435690db11d61af40218047284a257c16c82f907ca0cc428a893e85e7010c02494e305e60dbc20390db0ba50bce17986ad00860124a7183270be22652179c0430092538c17989170bfa0dbc48d42f38086011c39382f30b2222b43d287730eea17241ee947522f50bce39c82f28bc30fbca9245d391de17f447b45c785a222a2179c04300920bcc4c545c58e3e1c9c49345a5864e247a2c8d0db0086012437e903311d61aeca7188ee8adb011c024942a8a430a3cac744c7808a011ca38837d06620e6c87043db8b9a26da1d7c04f0b490dbe0218049098e176427e432b809e44e214bc72d052d0bcea71807b0086012404089990bfa26f42e984c726ae13fa14bc07d008a012404082f30a8a0a5a179c04500920bca193c04700921cc432243178b461cf43ad42f38bbe15e214bc5b10bbe15ca13ac2211bed094637f870b0af108361539538831f3a3c7aa82131dc1052e04980f3166645a206fc72122bd03268ab875e817302e43008609132502e646185fd119502461df81ac80e3129c1b74069a56e49349ae40678afa494202ec00d08a6577a00ac00d08a657c2000c069001a03ec07a801500024cac62a86dd0f8231d4630800f18da110c325805d18b2019c62d8123041201c423c852124bd01c6007858718d9019e006800f18da110c1938c57042a161c9e0887880bb03ec000801526561b7463a80f518aa1f04630800f18da192c033805526a20172033c00d0c5218ac0238071138d017600080fb002a03d462a87c118c24cac36e8c75001e31b43258055001a1c2438a86a30e2e18a43158c5b00ba01140c7806718ce0f6451a83bf18d2090c9c885952142083c1618a6f00e318cc62f406780ba0114064800101f6005407a8c550f82318499586dd18ea003c636864b001a18a431582ef18be18cc033824304a229ba033cc5b0e121a6435187170c5218ac63483db041a28d453780df0f2a333c569405d81f6000462d801501ea31543e08c6126561b7463a800f18da192c078800d0e121a6435187170c5218aca6282ef18be18cc02e864318d20f6c51a87951a862dfa02ec00101f6005407a8c550f82318462f825f001a4cac36e8c7518ae04740078c6d0c96110c02e8069008200ac048806718d2083400c879f109e1fbc9b584790bee06ba033c00d0dba31d462f863318ae1c5c3148701048645446328383041e0d845074001802a040c078800101720bcc02a809f0f8235b46998067029601c4321827482970bc468f8591267a32d2038c1030002005400682f11a3e052c3198da501720154021809f20760bcc6b680f10e2a1c5c09e807104eb109c6bd40718596010c38487150c5618b418d8071277a3ffc0cd859880cf040c000800d002a0bc468f814b0c66) (ReplayFast.packedGroup 6 0x19467e3918323d5189635c86508abb0e7c39f875a8ab7100c3a283e106961dfc9f9889b1f49127600b829488b70b1c166838283570fbc8e1401988b606ac00c8c49181e175c2ef855b0a7617246228bc3093a2cac5be834b0ffa43ca24ec53b0e4e52b45be41ab8032303c2ef85d70356178c62241ab981e17742eb85c908b62fb45be86b103561de445387a9138a1c641cc914b165606e41ce94c114d906ae4e283e50355116e2f18018869b07c40ec82e283570e645954019981e15145b985d7181e151461185dd17ca12fc4da89af1366177c6198c492222155c2ad855d0a76172462a8b2318b2228444d88590b76069461d8bb918520d341a581a90356220c31086250f3e00643eb8833028e32b465b849d08b530a63929189185131663588545136a3e941cc8bb898ab151429d8703068a30c48d487fd114230a4421937d0cc618f2629c249049a09640b94c49981e15142eb8c4918461d2c5be4c49981e15142f18c310e7e2dca607cc0f0a8a175c2f385ed183d30ee1f482e2986b19d431e4c0f8bae177c60785450bda179c6104c0f8e72175c2a287190bba179c2f68bdd2352226c7e18c0f175e0a1c5b44c0f981e17d452d4c0f83725134a7d8ac49807552c2ba4bfd85ae4f8a5e7c2c9058a0bfa5dec0f324692dfe01d80fd202d2cce0279415092e44da592c3d925561c5c1ab898095a7088c0a546fd87c61bf255fd5171f992aae091821d035d299e02c826312ad283e0918583086927ae123922b04892796161837e93c712a428893f687871bec1e144e987f213a22e7c4bf2956173c97c44e987c213a24efc15907050aee15d92ea915b4e7c0498b32907705a441d939e8ecb0b6c05d81b721f91cce385919a87cf0f9ca1882d9069e1ccc1408e7c82d71d940b5488f87c20ff481988ad10521e943bb86f1111d275e34592c090c71ab443188fc939f452c8058357121527361a291b690c7218c01f80410e4a18e24e4c3e507c22bca4e3c123043e06b24ded33d06c61fdc3eb8898800f001c85043b5800e0ed2269c00709a526de0039418934b001c9e44555800e15524ccc007230d265600392469317001c61d409d800e02724c4c00723f918de00386369303001c8df497d800e534a0e6c007039925de003943e92df001c820495f800e53724acc00728b5255e003944092a7001ca1c494d800e42b249fc00727d924e600393fa9267001c84f4931800e4c1a425c007109524b600392c485c7001c1714927800e3fb2491c00722410cde00383368b6f001c2db491f800e448a48dc0072249245e003903c9227001c8584877800e21da487c0071f75242e0039052898b001c2624909800e4172483c00720751a1e00386869207001c80448ff800e3ffa01bc007006d023e003808e815f02bc26a48fd8e4a3fc247dc76b2a0d23de003871306ae0d5416c91be91df1c5438587110e06547a1f9c3e70e6a05641cc89c307e656b42ba48eb800e12d484748e7a19208a410b8e8291c305fc0b1411f80a6047a46fc03f2a31237639f9544919f1d9497847fd8e4a1ff2454c6ad1fb5227e39395c08b57100c2d546618212581232dc69d0cb5102e2058660913305ec9564891823a4d12184c10d0611157e249855e808b133c02240218956008243ec2a7251921ee20b8f6a8a9f153ca93484d81e645a2420c73522f920be39a92c686ff1cd41bf482784664c12402c6c72399200639192d688c325b423047fd8ec246b23fcc749211904963b281248fb31d445de47cd8e6a22623d5c76129351e761f794b88f371c9c43d44c18eca13023c2c71f11211e061f7946a8eff100ca23477380824aea097c735025d1d1e1568804803b001c25c82cb2161001626d800b0f7a02dc002801100390e06115817b0236161c1c0931c8e871d0c77d822f1c311d0e10d82191c6d1bf63d28829068e4b0434583c08733001ca1883e70e6a05640e08fe904ee41721b5c73108d23f74136827906d60e6435dc00708d2152c82e84c50f5519b63a1952c8173015402d851b017119ae7588e4304223c4a05cc66b11be26847f389ef0cda02e44c7466d8a4e174433640b9a30a02e2344c97f0ce3278414389548cdb015402b8ead1c7a01d4039805b04ba3c0a335c5f10bea230a322c18b03121d6a05cc0b90c89195e03a807304b90fb61f6857a8c8b27142f289a08c8712cc23486808c3b097c03443838e6a0e0a304c09b01ea083c3e887c50fd2485c2f0c5e5035d174e51585d11471169633d90188153446c07680e901521b1c355456d8be21794536452d800e2aaa18ac03b062910d6104816487031f2c42480d3002211d21a4c4430926116a193c03b01e61e8a184c51101d10bce301860914b50b7e07d93ae852f06542c585b084df210c859873f073e4df41c8866328d9038e7f38adc81630bec17f869f04da24c2040c0811df610a47774081886a397203fc10d24d901f6003870d0e325194a93803680f708fc8a94049832204cc9d8404783020592022c2df01c602c2021c82f1062217445385bb0d121de201cc00700ae42ba010c58d133600cc245401f800e17740ac873507024b1c38c8336803b010426d849b22c5001e2f08006803707947a84007800e249c0038297125a007c0038dcb121e0a5c49683e10e3e006c00e8516803f1ab42d2401d9142210ca0e890a8037)) (q (ReplayFast.packedGroup 6 0xab41594aab81362aaa6abc60f1dbd355602d80371212111c2bc4d538e624af26a8c28716e909fe13f93fc85474b4c151835106fd35360f98cb69a932eac1ef8b1698fb086410a8e04820b31f471f40f981f204147124d4789322dfa68fcd1f1c2d3516741822b1c31350e5e680aa99ff0b5467f4d4183ca32da69dc0fd01fe3d32606cc0d201d34e60c181891cb534de25a84fe9a6b24e44f640ef864603ba699c0f501f636fa698c5d10b962b3a662cf471d1a3ca46628e529a5b05ec0c28e989a4f349c7a9491b8e021c5c38a891a9a4f3ca43258f4a9a4703140fe4d21871e0e347b24cc388623dea4c6c98d0b96270255acab90b9a2ad218dc31b1fb132de6448cc2841332dc1048e0b042239d2670d4811ea5082610582091c0929266708a490b9a290268fc219042a380a68ecc031a31313e38b8715189d337639e873f0e762db266cc5e318d50ace66c8cdd1e2a0acc79f47b39dfa33ec3d98ca09a37130c27e4d198a8e154c89895509a2b0ba43554d138d460bea687c4ab09191d7e1ce8b628ebb1d74375875e9a0f16ac50c83fd145134069c2837b03a133fe368832899e32c2c2e68b0488a300dc484845099df17342e88be88277060c09d4031805a00c24a7d3b924ce253a65cccb919dd336666e8cd89973040465c4cef9972041407e8dd099d30f4438d4ce78a3612ac245403180620742670c5cb0ba229aa66dc2b505523b52627c13d120d294e083809f189e48f2094c587024604a2245c6cf0a3e146c265848a88bb295c5298a5514124fbc5284011893e18cc22e400b8016336c0084cdd856e0abc15a82ad1e35004602087b10f7a137c9c1801122c5336e3de92a499b30ab466c494f8c5e1c6a156c94f0559336615882b91e2d335e3258aea99ab016415e808e842738a41098df899a74e7c90b8dc699a31f149cf4ccf8b0648ba473c8e71c6e3bec1088ea8999b00f49944cc9861e052a663c059011d33161c7934084eb094c13a4cc39dbe3d142188f408c2f185c7a74cc1a00e501c20d4cbf8442349a65dc2c305920df265cccb901f6040c6ed4cb99b9a03fc76e4cb79d72386410e8e82996b3b7c659c60f1ea132c630d8f50995f0154083808e990b056464291c2995b40e49f8487f920a255443f89ee993f18647a74c9d9e823b7c2158f4699373d4430d8f4c99330b348c84c9787de27b264ac1a125a1324e03a83b8991b43bc392921c99130cc488e8433085e3bba4a9c76b0d924ffc4a94c8780b6129c0474c85858a27b2243c7511ff5059e08d8166889b45b4243844d0af1313ea5d80ea968b024c5a24c0da2aa27b2250c053094129b638c91c294cb04cc0b947698322042462741478faa051a383ca6d14c91a9e9da85b08d4b21e48fb926a8d3712ac9324519975a179c5d1440d881a486c642449b8082458a206d21b081a3034353876d0ed61a9434d861114b631246d885190a3e564c0cf85650ac2016c0848233046e32fc6ca8cb1011e33cc66e82a5009e05ec24d81ef18f11a9e20686a72436321a353d21b0d4e103460681ef0ed2424464446a7881a30343b487110e0e519434d81ef04b61a9c04786e10e221c1c25c84ad0b291a9e1ee86a724ee32261ee86a705f5321ea7b8c0d8c1a36da3b4c7110e0e06440cf8598882317a4a2e440d981a321c644823319de08dc11d8d7d0eda1dac352876920da103420883bf1ade0fdc5c78b7d0b9a07c46d14411881a33543b6876b0e221dbc5a58c67071e0e2c3498d352342356a206c76d0ede179c2068b4108222a9a206c40d081e2a52645cbc307ee2df2644c6a50d36147c606cc0d0bca17c43b5876d16fa1dbc5e18003188530363b6876f181a179ca298c08981b1db43b5876f0ed230646068bad0b9a368c0f883e11add321e3b6876b0e221c1c352869b14b632242cc8cd5033e4e9428f8c95187608ac6434c89832205bc0998cef274a1db43b586a50d36147c64a8c3b044a321e2b68a58990b36a430a8d0e8937126c9b447cf825654ba282c505278e1f3c2af4c8381fe1e8c3d887c50f7a4e7c29380b6990308e48ac4c7f8e6a0dcc38d42ad98fe0ab415b82a91e590ab663f8f23055a3cfa63fc2ab05720ad479340c98e3e0f941d480c90a2d09d663f822504e931fe703822b1ce10e0624a850307012d165a280b48f6706143d94c718a1231c263ec5070a0638ea002c49b000931ee24d83ae89c7114c271445f88be00da63bd41f146920062d1880098eb067408a852c98e715142d68576800f01540034c7181e60e02636c7050e3215c2173c2e7063d1f0e08884af27651df626b877c8c77043402a81a10a590c6642787c284c7098c18c8059096618ec17284c526fd31ae08d93788cdb0d1c1ef87270cd931a6570834b15e5319e5dc85e3178518de06d863698470164160808e964747645714a6d8bce17b458c4a659656178c5914a5b94b617d42f785e91845296e52d8a6d0bc6299252dc5ed0bce296a631c6150c263eb262ccff904d531562fa85f10bda2932624d0c1217d30ee2f885e70bea293a614c8f91296102c4dd4c0f96760d145794bed95f20d145a04bcd8642446c355480990120cd24d9c72707c62f424d7c73912e5220e331897284e709cc926926a90671c7c5e647fda4f647aa1e2c2d1081e0f12269c4d109a51e7e2e8855a8ef31c6c2b884530019) (q (ReplayFast.packedGroup 6 0x4ec3d94c918306062465447c199221f040a04375801a114c38487150e1e18a438082c506ea253a67cc00119f203f462e4ced801a48d49a48cec91bf349446f8d3c9a2f345c46f8d2a9923014c0268c909b430fbc8004d099b4218546844fad858e0dfa7d5c4a528253e962a391811e19366e6cd8a7c9f1b1cd438692b49f0f24242ba4f83aa260bfc8d3902f05053dde70d8a03074a284a79bcf370e7e1d1453d4f37944a1ce4514402d805a008c01582db1301348679b8d211d513c2eabe8ee09bb713cc39448d98a8e4662466cddb17f1218e466886311b13a7637f8e9c9c3f387c7854f758a8a4d944d285989ee31ce496c875a9e371cfc78d4e6b807a01047354f6b94ca3d9e2f2875e9e7f17c42f38c089e573cac7a64d739ae63d1c794830f1c493cb62f885e728a53cae7a58e251e92141475d4c179886179460b4f278a8a15e2276c4ed08913c9678291929e47381c8214f1b8e762e2270fc3051c3d3bc67788f869e2f0ea45a34f1585da1aaa782c6ff0e0616626c0ca7f07522a6a3afcf051b021d7a4acc75112b1316662c82f89e1f100c3a290b723ad387e1858e1e8f5f0ff43d7492385ae248a778c6130c223bc2786c5470ae93c2e7928e229e132b941d28b1e9e0b360458a4f039e0618343058f6e9e073dd43088f709dfb0e741d48b6e9de70ffc21c4edd87ee0e74a394d0f84da4ff2247cd0f091d3b4e2f18a648abb1c8c2ae4d1b88d23f7417a8d1a9d6f039484e4e9f8b02161c74f4d8f80aa016c6c7416b8c461ae40b54eb3985e0e7c5b84a6594ca2b9c1d28b26880f101c2018a94891f425c2474ead87663d94532c3a9164e0e745bc424b874a2cea124c24b14ca092274ec70b0aed15fe1fb857e8f5f101c3d7488580c62e5a2bfc71f0afd010eab983fd0086221480d83c29aa3354461b4e8986621b8a73ec82d11f91236806848c8aff0d2c2bf947c9cf7422c8f34e759f06160c74e4e7197c20a1c5a746f99fe60fe437c94a0919f1884467457fa95a20342bf881b11b902be22580ae9cbb0d2c8db4e59a9c63f446b64e578e6218f2137c34504dd0f0e1e1947e8a9315248c74e4b9f1e160c75148ab88de22aa71fc86d23791de63848778839b07349054e3d8c421c8490f4e2d8e3e4bd48f84e2b8d3a1b8270bcde31d6e08b4738420b8416490a699cd3301e63862009c03b00261eb26aecd5d1c2d386e1d4839d1449385e4fa83f713e538560aa8159076121369a0926b07fe21343e84d13880a0fec2008a8c98ff344c63f82fe8ef31c0438b87150ef13846038827f190d36b66d683e107ca2812706cbcf05fe0de41dd4c639c1a318c6f24e0d98c63c42703c67f0cfa023a701c095013636fa700d11b0dae4f9a6fcc6131d7137de34e86e4984745b478284fc896712cc6114de58c223c320a2c1870289378e11082271cf5378608e93d92911109eac58f45084e3d1a630c0f315572aac97e936e91c30e2c4704873a6fe21ca5f6cc6117d9319e7d88eb10b0a3ea2030c06118cd117e8d3906709fa0b6c16b845e90e701c46c74099895e13f204bc099012e21ca6edcb9d17ea0a1c5ab4dcf8e421d626cdcd9b14f1371e96a89d30dc9243e6e38dce839f073c4874dd1868e0f7ca764dbb87f62d2a6d9cdb31b7536ae7df8daa9b5b28e41ef8a149b4f36b46d34dcf9b9e184c30a8faa9b9f3c3c3088f0a9b9b14dc29a808e9b630b5c01b4dab9b6236aa6e5c76d20e9371e305860f0c1a3c226ddcf8d0c263bd26d9c60b0c1e3bca0abc15102ae00dc6be91749b631e646d6c60b0c1e3c426d5c7991b4d36a62018b409b4f3c4c3098fb09b4b0434aae4da38daa1aaa285c5270a15367e10a86150c1e3ab26cec69d0dcd366e51c8287144d0ace3a787350d9e0aca6cccb7d00062f0a6cbc7512965136600684df09b231ba6cad0b517dd02a608680a89b27068483e4d319d563acc3258e88956b34c455a44c989920cda6c8c4b9096a1b926c7c6c50a4536366209445188934de2588d369b17003424f84931b3936161fd86fd106e55da6c1ca3515be1cec7e34d81874a0ea45714bd798a22f5c0018b8e8cf719ec8ec433d9f523ecc79d433b86760cf40474d7f87f21e6a6bec33f0682023a6bdcefb0c2a3e6a6bcc1bb076923f61fc89be919f23f435688cf1145319623f8d6c98c30d2c1a38ae698bf319462d8c5718be18746304d03a6c6340a6bbc19f21210dee2d685af06f5357e6af8e149237003c48d4d73a2120c141858e2092b325649b2484d8f8a21326a2c7bb05bd10d6091843498fb28c42f28a2c987731f46a2456d8ada30ec52c48f78e2e23da002c0ff0009037e39d80de931717744c54805805a20126b8d4691c21352e07f8d4a854746841514c9380ee324a646c6ad1919283e0c58a0e886b05f421a4327809a0c9a179c5fd05e535be1f091a495f708f457d40ef848203ba0b3c17b02cd0a9e153925a9adb1b14aa743b5ab3e0ed22a7c4cb0a9d16de1e885b6866f1c6419b431581f60c523bdc7270ef525f63a8897c92df1cd44b74d6b9e8e089c75d4d699d4e08847654d679db23a241088e209abf085410c8e00999333247a342b38a360acc28f805b127d104661d84109abb0ffc1fc8a189ab73fdc306860f1e1932763a7936104864d924cbcf471d1a0e2c7a04589847e02060408c9c8567146c4cb8588855b) (ReplayFast.packedGroup 6 0x1cd44c28be307e23f524c2c9850ee250cc62e49859ce247145c946d196062e4c4c28b4f17c61b4462e4b4f95661cd45a7498595661cd44c28be3169f0fc4970498596062e4c5598a3f07c20fec4c2809d17be2d3c3568725069620348b5881b106e53545f04b039566531c51f948f0bd22f72559cfe717c62acc5f28c57160652f451f4b0396060f945a7839d298220e441b87a521de2f7c398900317c1315e5818be3172631743688a3f04a636145a746d18da210645a78c5717c12ace5598e7117252ace5818fe717c62acc62fc5f5147d2ace1f5872707ca424c5598b4f0d7a415c28a88af06622054a4e942e98bb2f8c5c98ab3169e2f8462dc3e105a242147f988351062229c1fc947d10660e94ab24c5787ee0f8438f83a50e7e0d2c406881b106e0b548448390989f14f490f4a9fa5322a7a621c72307523dc2611c19703223c925f3c34b14fd2f167de81bf178a2f3254fc7af153d2f3616d8db0930313ac28e45ff8302046c92b45f98e3e4bda28fc6b113010dd625c8e2b2b250506362851e80bb050402e42f38bfe0dd42ff82f30bf218045264bc785b20fac8a581e305f52cce39a943a964b4564977900e89b313645044abb87ca2c1254fca9f07ee2ac24edc6b10d5a2f9a4e7c3fd1b512736317911b2139263647b89e893071f3c80749818df2226a4a9c73f23c1253e0bd924492432f1c1d28b4292373a7c73a49078a8a530a47dca5d14be219c4fc48df85b218721bac2f306e922b60869132805b056c46e4001800200b2444c001297d221e0008f8c90e7000478a48618002380242bc0011a2921060008da2904b00046e54823800241523e0c0011a851ece00092b485d70004175478d8002254a3bcc00119811c6e0008bcc85cf000417342638002098a38bc001139d0b9600082e4815300040544715800223ea387c00120251c2600089808e03000482446f380023592355c00127fd1a8e00094f08d430004959469980021e32343c0010de518be000912a8c5b0004430462b80024fd2314c0011081028e00080a28a1f0004287431380020c4a09cc00102710c7e000831e8c3b0004981461b8002476a09bc001026d04be000812e8ab300042ac45b7800216da055c0010155181e000900a8a3b0004355450b80021c6a276c39f139913665058a11140617144f8448d80021dac3c58ce8879f366462143878d8e556a01ac02f006a13443434217842e3a421c2c55b2751003616c800c86eb2fec3038a4e866f100446e42ad96ba4ba45bb41cba8ce347c3aa8e13043208546ff405d80ba385c10a8e72838f1ce48fa41418436385a070cefd1e11035e1ef8edc80870f8402140d59f6e1232060d1c71845029687d887280d312f428540058bba001202ec20f1bc501360598d32808303cc45640398e723c6a00ac0a509d900460268c82801f03f4008400d8ede2c92004c181166500161a9833680030014000805d03ce2482000c0090001002e2be95968003001400684530002571406b89068003001402e815900d24d2c006803900d2002c62e84df002a001402e8001070a15f435081c70a02003c681400b8c1e00e2000c0390082001402e8159002a066c331800d08a61a64314806909b21b9483e8cab00024a8c6ca8cfa80031364006849f0002186c0708c6f1ab2062400540698c5e18b400280c100b9010601c80410c1e342a020c0150082580436c95fe80830054002805d00721a8c317862d0082342cb0095e9058e053c01b80bb05f10106002861b0a3900e6002805d0c5e18b401c8069008203060a780bb006d01a600286df1b690106002805d19fa4c9442b4039800a342200ac70f0ef2001600280150e2a1c2401c807928ca4a0201ccca9002b0014004c9db00b6016402b87090e2a18a431594652b2e329c4d589a7135219949a981ca800b00140f58009002a159436f80c0802b00140f580050aca4c82004c0090d4600140fb82fa801307d4002c009000a00540f88823252a21da004c0090d460bec00ac1ef000900260f88005802a001401c8823194a00e2002c03905de0054006814118ae001436f95cd1a1a36e465e80011922127c46f400580720054177814103ca315c006804108a6260c19c95cd01aa317c004800500023244034414180720fbc62d40c19a1a184c6d740158e2e078c01c862f05e207e462b89ed0d4618ac1e78c4f002a2aec3e08d8b0672221c6c980d50182337c6508cf519f6187467b40c1994600046488ccd267e345a01cc6a302820bec0a095b30d32078c15682c50176030462780151b2200e2156c6a305ee05061ba81f919f2079438a8699104a1b9400684530e121a8c38786290e020fbc17c894f070e2224156808d002a177494785390afa14040a08abb123505066c58141131a338c66f87b31941338e006804119221ec43d187bd108a4cd42af8cea86eb07e41ba88258c5218ac41282c70d0212e400a4825904a56cc38b89ed2629209635181f91b420be2002c00d1a0a328467d81850009208e4118824994b0b2493c801498b7364c00a4069a18a01a262bd6010029263662e8c5b18ae000409d4117822e12d4499406999da317a004c051001234a46888ca500d2338a1bac37519f9261e4c685cd0ba2261a654c7150e0200342298b988d4312d400684530d424d5c6d28073038d1ece0068453023a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d042ff8edf059a3d4c3098f4f0042127c7a485ff1dbe15846594021854a3d041668085011a02244818f2900a20b1478c803f0bfe3b7c6ee80fb004201b43d687bb0c1e3d443958ebb047e077c03dce8d075e394a036cedf00da05f40c581831d1a3d3c729807b048604ac75d87cf133638942be8f4b1a4e1cac284831908f500862ff8edf1bba0b1478c803f010a023404489031e52097c1668f53054a081c7a387011c4a00841488e8d047a3aec3098f4f052a0a4c0c18e530ad23d2439587bd0fea504214ac4a3093e12647a68f491e961444223858d272d0a4e3808e2501f63ca402887a3062a1fec26b861507fe0a547a689e31a4d0a461038085011a022448182cd058a3c6479485ff1dbe37747a380fb1ea605f41c782911e9e47cc3f1858302d10a460be815b1bba03ec1668f53010a023404489031e520b141528cc51e3200fc02885691e92127c3d687f3282100867a385ff1dbe377407d82c51e3200fc042808d0112240c794825f00a20b347a982a5040e0084746817d071e0a443fd88030f461f94252849f26863d3c7a485691ca5008610382a5010a02340448903059a0b1478c8f2904be00fc2ff8edf1bba3d1c3808e25047a3aec010818b03063d3c729812b0e561ef43ff82931336349a395d3351bb9008610382a5010a02340448903059a0b1478c8f2904be00fc2ff8edf1e8e1c04712823d1d7603ec7a980210f7a0b7c309861509ae3d3c7a6955d13c6140407293890cba3d2c69387470bda2b5a010c0510ffe1ec49388293094a3d2c32380211e9d1c0607d8f2900a23d4c049830f26e61f243ff92b905260e3c3238d271d1a00847a7818b2a8d17fe042808d0112240c79482070bfe08cc0ea82351c4a33246ee45ff87ae02447468085011a02244818f29040e3aec38081e903da07c47298ddd1ea205ec04a85ff0b6a38940d7823b0fda3d1c3f08bdc8e03024474682c51e320214046808912063ca47a28701137a394a380c1e7179d19fe2fb939e884b07dc72943d781223a34091811b0a5a3aea1dbce53092212d425784a91e9e3d247a58187088614242c093d0853b3aec6b582238b6a06ba048c191012208e414e87690122332c712810f1bba088c3de8bbc84471094729809104724f4c9078f41030a500206ccf4503e23d42048c7691c4a1094729819100ae3d1c048820704623aec08e809b04b617fc7a283bf035a1fb43f787d50f9622447a080d90a0e14247a68f4b18ea12a44819065244e0c941eb8a9e81b3026c90b80d900ca0c3ca448f2906b60eda048c7691c4a3d1c0c890c302de09749648ebb023203c40878f4d1bba088c04d85072b1a485c7a887c703e21fac0488f448bff3aec04d811d040e096c0f681f11bba3d44079958d0b6a3d340d787ed0fde1f543e587bf24fe334c9e68f4f0a02135caae442599023d1c2ff8f4103d210947a245ffa2b204ac14f8f4703a63aec11b8e250bfe53cc10381eb03ce07a4a848f511bba3d142da80f3077e04c43f787cb26aa0c04203c407294517fe095819102e511ae75d8f451bba17fc3ea948911220d6c1b18f411b5a3c6416292ab08d517fe3de92348ab307c47a2452d83a6394a278c1d51bb912ce11081d31d7502de26e923f016d11de74685830bfd11ae1ad8f82853b430c75d427182fa060c74691591ca505e627886e302f2132c9ba926f03f207b465a41799a9e13c425785010c5e21cc17588231e8a3c6416b855900e211ac7a5844104e202240bc81551ca60d8c0a487d10fae21143fb933d1e520a743238477092e3d3c0cf81a1196d09c627884af08d600a47a281110dc6500c259852d054a3ca47a0825f06ba09c43fb87d72812394c0f38cb68ab3353c08884af10460b5c1758f1910e63d1431785010dc618c4a4c872b0cfe57b479482a70fe21f142ac9079195e015c7128e8d137a394c0f381db1dbe3aec07a936e8ab3353c25788731e8a181c17580750e02065c0ce89b70ab20df46d647019a9e0bac78c88731e8a1c0472989bd1d1a064c65b47019a9e21cc0cc8cb68adb4ce488d862e8ab306440ea84ff9d1a088475d44df859a23fa165c2cb058e3c641668f410312069406384df1c4a3aec04d8e5306c2172c6f044df8596093c27f8ddd09be3d242b48c9e89ff0b2c1668d4c867f160c74a42f3867e23aa170c3eb1262262c17092ab03722f8c38082f320d20b6481380c504ca17744c084ff0ab2243c9188f6b1e0515663b785590f162fd2179c0c507d624c4834898b255606e45f187010bba26041794411882215b2179cd5b212217740aa95831aee308c943878f05e526062ee8be307d60b648139069058603143b7898118be15cc0aa8dcc98bf177469b88eb0336244cac14c5d8c2a184c7b74c57811642425fac3eb29c227a25f2c46509fd2f8e34e8be30bba45c25f1c6d720d12f866e986131bdd06f61ab81bd2295262e16c83eb018a262c91b4bdf9fce2fd2591cb2315d5271e1df89c697bb048c1c781628023024c01d8010972712e404782cd2aad2d3e0b78f74964b38841c68e04960704dc85d4ab38c8a0eb421c4985a30625ca376c057221d1b4609b817689d3108c7e74335855e040419a926926ed13061f082d109d21bb437884c11cf914561ce83e50e4e145421b868325ce20da09ac177026a2c921f8c6d117ca317c3688be51566) (ReplayFast.packedGroup 6 0x8476f80511d76006c11f8e8d01ea03640ef81e31ca62d146ee40d9804232d200dc0211dbe014475d860f0036109a028c05100423b7c65980211dbe1594036405180423b7c729811d0c12014206ac2f50e55031e3e487d526ed01b63098f4e80cf1f54028c02102fa3b7a010c0911d1a004410380211e9e067c0288e2500aa042400389a5011e3d347a584b10b0e3d249c9884f0fce183443c927c80a300847a780911d1a004402885871e96016c25589b680a3031c03380211e9e081c02884b5096212ac7954051802226dc03380911d1a3aec0918011040e016c7a5850900da1f8c43c80511ca638547a0406d8f9621249cf93c70abe37747a681791e91019e29682331c4a019c7a6850701f208d47a380211e9e067c0488e8d0022081c0bd811b07023d2c02d84ab134a21546ee939f0f921f543f088e11e824edc9084067846a3d1c1198e2500423d3c0cf80911d1a004408a84b5198e023c7948325061e159a010c0671d76074c12c802080cf02447468583040e048c02387df0f761f4c3f580d91bba035411d8bbd1c49008611a8f47046638940488e8d0b0616840088e53023618447a68115076e023c66386ed1e520c9418788f48023004475d802100ce37740ea81e1073632da033c0111d7600841cd806d1d1a019c0ec8d4080db00440948eba80cf004475d8207196a08cc11a81d31c4a3d1c4268e5280230044010808d040e01b408f814d1dbe0244746817f0262079c0f58ddd1ea2025403380c0829b01b42ee8cb28263022404686a71ca5047e7a7811f1d1a0244949411f80423d3c03684d70736047c76f81310f761f4c16f8ddd24fe35347294131804201b426b811f1dbe1f7c507411f82460634103811f0fbe053208fc7bb0fa61fac06c8ddd279a389411d80d481b3079c93f8e5280db0044010839b010a0234103806d1dbe047c6ee80d9026105f69bb8e5282633b7c71286151e9a14e4280939f0f8e183c65b8f5103ee24a4729411f804201b476f8291196503664f1927280db0084103809107ae3a340368e2504763d1c47087df0fa61fac06a8ddd03da079c7a288911ca503567a380911d1a0f5c0d2809501aa271c06c406d8042081c04d811f1bba0244746806d1ea207ac7298559013605fc448835f0fa234fc6f087c50cfd01b6042808d2b1a16d47a6806d18c1047e0488e8d02fe081c0f781ed03ce3d447a28e5306be16d46f04011840e3d2c0be8ebb00223b7c01080911d1a048c028811f1bba07bc7a887df0fd616d40c5823b1e8e07b409883bf1e89047e0108f4b00223b7c0be8ebb01223a340bf8169023e3d420b4c095197d047e0be8ebb012a00ec0108f4b00223b7c0488e8d024601443f187df0fd605fc03d80f31c4a08ec7a389c70ab101ee02982a5052a405a028c0911d1a05fc103858702c90046103808d010a0a940108f4b00a205f475d829d1bba05a40088e2501f6014c03d8f53058e3c6414a80fb00760624127839b202e32dc3eb935d084901ee010824f07360a9424c8cb7010207dc121807a802303ec01d81890022047c7a64011892a004208fc0530a72140490b87c90f62047c1494169853a377407d803b02fa00840c48ebb00a23d2c1528085011a081c7a881691c4a32c47a685390a02082c90b87c924e20b2c7a94169853a37740be8ebb012a00840c48f4b02d232fc74641698042093c1cd8168853b0a746594291849e0a4214ec24f00420a461cd81f9196d05f60be802107363d2c0948e8d02fe32d4746820703aa08cc11a8ddd1c4a265c2848587107505f60948f4b03c637741488edf02fa0a5624b829389263d3c2b08f488523377474682070b0e0a441208e250a124e7c3e487e118d6077c7294291849e00841cd8080825300841cd80910b1101460288129012232d20b4c243010104a60288f511aae0084746817f1e960e6c10381291c4a0a4475d8235132e161c28481690fc61f2c9cf84f0852304a40288f511e96062e712809b00423a340bf8cbe82530084746817f00a23d4426b8f4b0736081c11d8233132e3aec2c3812302d21f7c3f5860d1e9a03546ee81791e921f6c0f38e5281ab3aec04a829c80a33d2c0298021054a081c06a8ddd007604a476f80911d1a05fc0288f4d1a76125480b87a302fa1f8c3e28ebb278e048c71288e104763d1a028c02102523b7c0488e8d02fe03546ee84d71e96081c2778f490926110c0be8ebb024601440798e2504763d1c47091430fbd05f601080911d1a05fc1cd82a5040e08cc11a8e25132e03cc1938509252104a606a8ddd09ae3d2c01082a5031203ec30a8f4d09de1dcc7a440d589ae3d2c01084f309ea3d347a4812901aa3b7a094cf4b0886008410380911d1a05fc0be805101f208cc0948eba82fb140c7a540d58312040c028c2a50ee500867a085ff1dbe008406a8f4d059a062c1628f19010a023404489031e52326c1528051030607d47294051820600fc02887ad0fe607d40fc8e53267a3d1206acf41059a00840c585ff1dbe0b1478c803f010a023404489031e52014415281791e92338414887291bb6135c3718f510b4a1b1c9718e2501ea0a4c30280d50882116430c883f1e9e1eb42c6817d1d190a4e7a98f4b1a4e110c337886f08b10a467a086c5139505e63e186c502f1062e7a984a3093e3d347a490e90f8501b628085388043)) (q (ReplayFast.packedGroup 6 0x31945e641cd8ed61d3c30d83510a8a51949d6953b12de07342b0854e83934a2c5a040818b9a07245a3808123e246a41204081968e1c7c9d683f50a8a1d3c18087610d9e1dac45088a710861ea41338adf07ca0ea421b843902020ccc1778a3501024fbc38a873116850bbe8ec92e90cc616843ae408195be0ea4421881512761c141a1808106ce28d46c191d30b4e150cab042679142210c451886d0e3e1514a3283010e6a186c040893f146a1ae497986630cca2d0c821851d16760b3c358816a839317349d683f50f360b442a2874f0afa14043b583e1039247c444d8ff307820d0c37b861b0e2a1cc457482f515d62c8c97486630b4238b20e4c79b021e186c1a189bf1062229c8f38266836752f40d981c90bc60f8459f424187c2047c59d41c9a97a06cc0e482410bc62dba133c11f16a909062e683f90f360b448f8889b1fe60f041a186f70bc62b9408f81591142210c451830107e21ac40b58b6d0e9a090477692d3192d0906331867505e22daa0e4c5e3167d06cea5e81b325162de45a08b6916ee33741fc83e10b460724331866516ea410c5a880630d62509457341c99c5a174408f8b5083670c04a5e814116822da41f08b790e3e06cc3318675225241bc5ba41b3a97a0c040a08b4104821d3477692d316f21c7c1f08b69253a0fd436793fd0dca2dd419881b321de438413488a114ca210c0e4424186021d3477692d302822de45b485a307c24a741fa91730a5e4ff44ed8b51284a145c2e88ae7114a1cd43d382ee83931d3439e85a322521d6c331839b1dda4b4c4ef4141a53a45cc3a6876b099a561412081c90282529c36c884109023bb4133878c85eb43bc451886d0d5a1ae4332816b191a4d8ca4342f19b9e0e6c3e642ef8e9a1dac29286d90c3e3bb4a67824f09021434288884104ce4a2404487b3048a04e43c642dfa4921dda165c34717cd0a7639a89390a150a5628e82db12450a4e21e8b7a85234a3c93c42719f921c8c39e888d110220041a38b488417323c0eb891a83e705f49458dad228217cc6a441df82fa4a2c6d69141034317cc5d5418d9f92518c8f1418b8e3e043a0bec3e507c2450457a85f3251636b20bcc2d50672473c91e909a82d357dcafc4167abee2ce20a6c6d72a2504de4e48b0a826324bc1f0891082533be40ea8dea823f1774a6f410f821e2c9c08f810f25162c9a087c5e7166e043c2f192db163d043e09b878702522bf40878b27125604c484985fd131a2c5209bcb37026204a4a5e8afc8263284c08785e9164d04a60948fe7166904a61f0810f164e41640878b270b9a04a45438131162a2bb4871942d10622cb445391e722ba2c22098c10f0b3904a6094810f164e532c2f18b1e82531dc43cc410f821e047e50985d72a7617cc58a410f821e2cd43cc887b29ce2bf458483e10ba22bb48f3889b1fe6421487182cf150e2094a658b150bd62c7a087c5db0e5d03e62cb8f050a8a54fc8b340f18932192c24e847881b33af41108e8e810f021c045808d169d028e2318bcc808b028c02240d5821e0972048cebf1d220874714408186b2412c8ec835122c901ee3a7813680db2c0c2c791a280cf55ac3ba405f8cc63a22028c797204101360f791a68017081c32b40098012324c717400980b2015c7028b250016002402680511be501360ac800900b2015c592890c8013019c70e800905ea0bc4719803b885e001a004c35b004e019c70e800b00b2015c5928e21055638140bf805b1c76017c6df803b001237cc0b3835f0fc638cc177800701fa2dfc25084931c8a503471c40099b7e00ec02c8057164a3884155805b1c763814036856503d6077c720804d0012382a036cdbf00ae38140bf805b1c76390c0368e1903a605a4705406d80da10c4719406d80ce38741cd82ef261d019e00580571c0a05fc1b0835d1be638cc0f481f303ba07dc70c8dbf1c1608247218e03086a49143ef85cb1a89002e02b8e0500b638ec2c2800b1c8101468fc816680370aac1c6832a800f006c76f8091000e13fc00d8edf01223a34003822b1c4a12cc729811b045a3d1c3308f41104e0c8c794838d02fe050c3e887dd0bde059a010c1af27ae050a003c0071ca601447a7801b1dbe024423b400780363b7c00381970042006c76f81eb1ea2185c028c01b1dbe067c00392c900a23d4400d8edf03de37740ec8ebb03d6394c0f88f4500ce3d0444887d70f7e34ec91a406780363b7c0288f5103de07c40ec80911d1a001c0f58e5302f63ff407885df08d5014600d8edf033e001c964860d1e9900869648f4c803749cc3098f4f00423a3400d8ebb000e49d2010c6131e9e093c0108cb704a612d400d8ebb1966077c72981a10d4d008600d8ebb03ca32ca00dc0071a9e006c08180fb01ea3d346ee856d1c49006e65986131e9e15943098f4f000e09c41298d4f1ca600f408e93770fa21f5c3f4860f1ea2182430a8e251e9a015408684b5015214447a5856d1bba02540d785e300f61a9404781951d1900469589216800f008476f806d00423b7c9398021003638940088007033606847a080811ca6006c71280211dbe090475d860f1ea201444f184d709e6377416f80670f7901460288e8d00423b7c1038f4b0b0e21e469f87df06be0d843dd8f4501aa3c62028c01b1c4a008476f824300220204309861503263d3c0038f4c8037) (ReplayFast.packedGroup 6 0x16402b92db12aa26b42398f391d560ccc1c784191f2d049602d8057024a1d3c9b24125824a565405c807500f226a42d889ab0e3e09d483d89910d860c642e689a3257e44ec7de8687258625944d381a5059e24641a386ad07c60f1a18cc4d700aa002402d80590096015c03b8f3b1d623ea419e8fb108e211bc36e86430302001c7d180f70552126a13ac1252b2a02e403980790a720fc402f85d106322312092c0b900ea15f413a9387024909d62be80b900ea4e1c02d805704ea3aac2c08eae84eb161c02d860b1f4d049602d805718cd006e13a89c51fae27bc2e6805900363cec05c8359136a049402d80250046009c02a80570bca25644d086dd0d8a502c88a837686b309d42f189c4824b016c02c865f067a277200dcfd713de09d405c85dd131e04944e887250035049609289371fae27bc13a89c506b21c7c4f343598bba263c35880190b9a02e4292911905ea0d7445189dd0cc621444f393f10e7647742fc41259fae27bc393812504ea27141ac835d817214942ee8e57131e114c656911886b33f5c4f787270cc6279c2ee898f22322284421937d12b90bd602d80590cea1972092c2751fae02e417a801b93de27142e689d122f2228442188a310a2188445a805500121494039805b00b2015c03b807909ae12fc9f894270bc614e422a80f3136a412c4f389dd0d021cec33287591a62049479e817f00350c6602a80b900ea015c964866a84eb450405c807300f214e4a738fbd038a01d403b807300f24e2c02a805704ba107c47341058e1a477a05cc27500b60154082851b0632264496d89a10172179c4c943198bde178c18c88c286672764482828f12a90cbe9ac924f10f90cae4a289430bee252a193c07700ea0ee402a805712a205aca3343238a8a166a18ac05900aa1b1c1974275aac6015402d851b00ae0c5419188c30cae09d41938963038a17a44c9432780ae015402d851b118609d40128023077a0744acf85ef13210c8e02a805b0a360c547f3899f2ac656644c8832312c60c6429e85cd12861e144ce4323804a015420b81b918a50c669458992862b558c02d80570bca0c542f5959d0b2e4a2c4d143158be6232cacf85eb11890bd62ee898e8173175c9c681bb01710bc6143810e85d7015402b827480f74bbc8a8807b083d0b2e26685bf03b2482a160c1c52aa903e689784cd2262151c07c915904874a1c8c985730b2a1cc4038420f8e92189206ecefb041e3b3206dd1d90972412c16087510d9652542a28693032a023c121851b01b603743ec42438a8a1a4c0ca91d90ea21b2ca4a84b920960b04299808e80bf0e5ca5e811f01021b3c3c78793219e4a14385873707ea10f4121805f04e20f84149405f80be0f8451a826707c20f9416585a307e2259457b809d0ba2219c5d842cb851e1ae41f0871f2382193c449888d10da1e9487891a90cc622144e44267954a178c553405f85e20e9417a805f059648a202fc34b100e017c8db424384ce090c1d282f105d60bd65db85e317810bc656485e3159d0bae2058c2d0597178c61f424384ce090c41888a7235247c41f885cd0afe2e52121c2670596438c51a871f04860fc45ca85a30b9a536a121c3a5028246a4198824311450b2e38f8ab5074a47c445088a710861ea48e0941d156610e421b85a30b4e0adc12b88f111e64a6a133c2670526438c9418ac685272ed42f18bbe84cf099c138cc2f0bc63102133c831114e33bc8f383f10bc62fa2121ce3f0dc5090633a947682d70e941ce810e828310dc8318fca81bf536488c40a38a160a741a890e68103020494287970102535c38594cb02d5020604086cf0ed6050405184c30a5e43ec6b682410f2e2e1c13393ad0e9e090c06f84f909f615142b0859881bf2a7435c8b8b08da0bac7ee8545170616642d080de84cf2a745c386b9171635b423684c31cb22dc417585a301be3f745c1424189861b3c3b590f5219e215c72c40a3872e028a0e6c3b30b463b4c7bc40a3839a028a0b5c08102d62dc20e6c0810e9e2dc48a0824082d7178c14940a382820204367876b20b64d842b783f516922a745c5951b170e2d5c3b382d10c461ae40518b830e421994357826715de1cd40b581cd0d2e12fc5bd85472b0a0f2428541cd90d6210c32691290eae11b45b885a1232905ae040882d105605ac4218b7b225207345b84267930a3f12051ca9d17162d2439882670a16028c577944f1f8a1c8c2e3882b04da210c441863e814725541a883530e12028c8c442678c462d243b389550a7615145b88271013a2bba0a0d1730f2e02043a6814116f6099c23e867b090a47642a293650b2a1b640ca863684cf02042f18b708483178c5bd40818102072409d8a930bc609042a38a948483178c21e8a948393106475b41b38dfa22347e4413ba97a0204a658a8d29962a6c38f83e1275a0fd4472874f0ed615149458a950b9a20cc45188a11136229c4368815108621647f987a9078604ec30d8343127e0f04167882282774eb41fa88e30e9e0b2c53f83c10752437c348843708720bbc1b38101055e2a6409d866725e50206a5e81b30e9e4eb42a283f528ca02040e4824125162de45738bed07c21c7c8ea94250f3620ac35886ad0b9220545a8836b16e909063a7854528ca4eb41fa86cf0ed6186c1a18353127e07345bc871f07c2019c358851d16a2))) (q (q (ReplayFast.packedGroup 6 0x111404b8261041a1e8203ad1a91142210c9be8663073e174401482851cfd01ce39891a911420f94801405b87fe0d1439f839f148a46dc14786630722206c4108813112a015202bc34507ca0ffc3bd86a512a501563918a4507ca45341b28d0f1485012e1f291f080530f94013c723068a15f439f87771142205485983670d4a0e52012c5dd0e9e1ccc94792791385008e00486c312bd006e361851c801717748cd40099fce008c014892f0036002c3c380b900ea016c02a805700ee0ec44aa839d08061e644f080250012009c7618e991eda1c8c14388db0246026c4bf81ad08261fb448287e10d7a4d7c7b84043880614541ce83450e8a0f9439386b5209a34bc78788af102a42cc919836721ae0abc12f8272805302e4005801b0f0e1e64013807700ea008c1dd804b005222e446088d7117e0f94201885f04ea145421183cd0662010a025c3fd07c2012c02cc9b305e1012e48689510e4e0d1c39c94168053002c01483f5260100a600580230052012c2e4801b0f0e1e6405c807300f2173402c85c31f7a14e202cc055001201dc03a83bb00b225b44a58a651d5a14547978413060e23e2025c5cd0ba224747de8914805301dc03a80230776006c3c3879900b60164014810f121a1ce438f816b03463cbc7b687590cc6192c32e89248053006c02a87870f32002403b807500460eec00580570e4e0f943bb88a11136229c4218fc30f5200a44bd8951004a415c209890080531ce41d48fc71d863a646678438804f01d402a8057040e4b2410440238046009c014801b07ea0c543d74029804e00a405c804b07de1b5c833404b80e601e436285388053009c0148339222900a601380230016006c3c3841d0052009449e402980521d141a5804b120a179c3cf88f91f7a23b2025d23b07c21a22014c95511ca179c2c8894b0d621a1c4a040278046006c3c380b900b201541f782d50f5e10743448027127a23941f08f7f1e6238c436f83071e85009e00d802305aa1e1c20e87af004b01d402c805700ee1e641dc8d20804750c4005c00b0b92008c013903f004a00a4834897f1f6a1734961896c8053002c01185c9004e40fc01280b900ea01cc1f780c5005213ac0ac82050ae609740dc8fb4805302e429786d70036181cacd40278046002c2e480270052012c7da907b12c2172c4b685d50e5a0774786404b87da009a014c02300361e1c01481c503721042014d59b0035009e011800b0036009483d959b018a02e401382d907d641a491b86dd208500964c381c512fe17444b040238016069400d83fd004600a406591eb106222c482680250f0e016c013804b05ea21fc6cb8d6f0cda269a065c01b125e17d42e688b903762472025c2d50672010e3639114804b006c4ec85f50b9a0092014c00b0b921cba012c9bb03762352011c0250016006c0d28d6f0b9240fc03a807300ee01e401189871fbe0f6a012c3ef0016172481f81a500361e1c011898729c221fa011c0b900e601e489891410a71002e011800b00ae015461d8d5f00361e1c2ef87988017002c011c07500e6008c12781d303b20094014823504b900a602d805500ae04a47338ea71f2a38d404980f3023605ec2c38509245a034a012c01b005206e420183fd1279008e00d8023004a00a620188be804b008c00d87870052232c0e28043083e0092021c0b900e601e42ec85bd1b1e14e2012c05b00aa015c7538f951c6a161c28488c51fc2230a011c01b037606e4ad081bb034a008c2ef801b004a27042ad894a8047515c1fa8023106222c400d85e7209a26ec02c85f10bda264c82589a28047515c1fa80230053179c00d4025808619c2011c01b00b247ac48e903f07de27041f08d6f0ab60f1479989b9065e0a0478e401b8046558c00d40238396006caca80b90dbe1e5c014802305125674376804b08320094040832a804b04c40b58025019a032c4ea840b12f503364bf840b13b1032e38f80cb12ca178c4b640cb819a173416f404b826201d402d805900aa0c941249301041626b44b289451356316c47a4025920a23a4480857f11e9008eace80730172016c02a80790096008ca5391310a71008e03a807304ba009401181d105d6032a014c0b90db21b7c03a807707de018c0ae83b906321c64122959d0e6a00a403c93e1235d091638c870d07de1dac02a805706e631fc3c081e704890c6603b8075051b0ee48e14289817201cc02d805500f2529ca73853882bb01d4039825d01721b7c0ae86d900c601dc03c828d05120bac680959f0b624b0a144c8bf116e2304a1688d28397006c03a80770512072a146c07500e60974aca805900ee1e5c4aa833313c2236c1dc83a504a63b520e5c0b90db21b7c03a807300b6015402b807920d252f429c825d294e56742cb80cb00ee01d41dc805500ae072c19342898772270a0aec05900aa33fa098c13102ba0f7c4bf427580b2015c751815f9e6a0e347ad415d87ca04c2066ca651851012e3a78322803702e403980790036012c0668ce4824b0bdc0fc9492819b565402f805b00aa529c867807500e6015c12e8c3b019723142f188ca8097016c02a804b294e433c0928fd7135a178c4e0404b824a565402a800900ea01cc02d80590096015c3c1899f1166276413a88db0196033412e895504a6359c7418f07051a0a240ae815f115509d6aca89d900b6) (ReplayFast.packedGroup 6 0x3b146f480fd174e1ef43fa94111f020a7c75185691f563e3a14fc12b053e3dfc182816f15a608dc719443d83d63e4221ad39f1c65098eaa9882f04c510be2c7861a812f0b0c04b42438a8a090a088c11100e50af615e8096802314240084425884a08941108dfc884b38241158e72826715142cc859f0b5a1222043c9690266021c24443a7a2ce194c81a40ff874e095421c40b7812a03fc05b416987ca25cc8ab8fca827b04f401b416782d2059a1f9c3f900cd0a4e1fb839d2949077e1f5942e83431b448d19159250d014663e85e90be62e8a016cfe70342077c149802d060201448d488a70f522284421871f0bd20fcc4b58b4112ce0e94a0e91c1299212942d482b701fa4a6a1f9c2532352229c3d488a11086228c428871f0ba217a45a0957723822be42d086110a8a138c8d741df805a077c1f9876b08490fce01683b58bd22efa016c2932996135c51b91a9114242cc42194cb146e1c7c3a787710ed6540c50c83f52382009c2d08a050a8a186c2cc834300590a4e14983f3076a28ba1f9c3f305261dac2f98ba1084b133431743f385262ebc1da85e9145d0ed61498bb523522284421871f167e507433183a5114621442e886b10832072494e8ba1146a149c9f2914d08a6395c5d842ef8a9a544414e4293852601442f185ef14610a4e0e482ef0afa014414942ef8e3e168c8d485eb1142210c8e08b3c84cf112426a844f0ae105de7f38bd2806751248d1817702ea23bc2ba85730066022c8cb41a180a22f040d081c90bd228e20d0c05101f32f042f28baa80a303e402891412516068451c40f9a516450407c8a3703bf17cc5d440f98ee245042a385d7251646a445387a903be03e45d08a2d0e9e4f7459e828902fa1d7ca6040f9a51645040ef85d704ce168407c85f3145d099e8d488a110861c7c2f991c11431077e2f585ef145904ee0ef928b13ea04ec2f78aa483bf099c09dc13b1fce2aba09dc54503be2a9c09d92df1142210c1da8aad229a28d4177843c83bf109455886c329fe0fd421788a70f52077c1da843904a60fca1dacaad074a2a320efc77103be0ed40dd954c885f2ab48d494f5154104ee2128ab1155210bc45088430276168485985450e6210d421ec5e5154510d638a83430e9e2ab49d683f50b32056c46e8a8c827710945588aad0e3e179455191c10bd204ec4fa442f8b9a2ab48d491f115423f7c1f28a80884b10942f38aa6884b15342f88aa30bea10f44fa43f3a51627d21f6c5e716e900be16b8e78805700bc01580bb02610f8e16d84cf0a390f6ea37820087af0fec21c43cd8d4a0e4a1e4c3f504dd0f1e62e8ee90c223b9a1e2c6a511b90ede0dc800c8763064496443af821a1f021ccc3e904e5015638f805481971cd41a780cb2ad90e5612983fb08721bf441b438f84da437a1c6d0d506c2489a14cc6c30c0d036e363944b069e1cd416e876f0c0e0ce48e7942f22ea01e405c938f0a16121c19440a3a2ee560202dc3e520de3f2202bc837087101561d2880d07c220dca60404b890a036a021c463006d00a61a583c0804f009c2e480291491009e013839f0096228485988430aba168c02186b100ad010e013889b1f86415c450805b14960ffc1374029804e00a41cf86b10ba246a445090b3108615742d180568053316c02a40278e4600a401385c91492028c446937d1f92198c0218a3e8147203402aca2b07d609ca021c029004e29242e489f7008654cc14c820a8087009c2e48a491fc200a42a38a4527de010c5218a4b0e621c3c3298e56804f00a41f289f7068a0e7c02588a1102a210c9be8fc90cc628fc02a839f2a660a1401340098012028a14ec00905390a560048294870300245c942f380120bca170c00905c10dde0048bc486e700245e6436b80122632006c009001900d60048034822f002408b4361801231d21aec0091f0d0d660048f22869b002470341cf8012073a0abc00902ad0cf6004845e8677002419d433380121322197c0091af90cae0048d34864f0024228432580120d32191c0090e2d0c6600486ba862b00241cc42f580120fca178c00911ed0bae004836a803f002400f401d80120072171c0091b110a2600484d2850f00244db427580121552139c00913310986004899484bf00244c4424980121c22122c00912ed0836004895e813b002404e420b8012255a104c009127d072e004893883470024499415d8012212a098c009125904a600482e282430024493400580120012066c0090b6d032e004891e8173002448b40978012244a047c00910ed01e6004890a80ef002426240758012242201bc009006d01ce004808e805346a445088430aba168c01489f900ea01cc52e4075a3522284421937d0cc615742d1839f229a297c363859306721e64372876b04de0fd44e64029a3522284421937d0cc615742d088150ba21ac41a2839f0e46151403983e50ef60d9409f826d0052476403a914d13f60b5419c82f905ee07e41214075a3522284421937d0cc647641f286b10e4629bc03a874f21ca29d203ad1a91142210c9be866323b229bc1f2855d0b420e7c44d8fc321661744013864923ae29d49d6859907ea056c4a940298ba20d141cf86b100e60f943bd91a911422054391836510c6210c9be88a310a21d841ad807508ba12f47f793cf0caa2344537862323a61adca4180290242)) (q (ReplayFast.packedGroup 6 0x41eae395cf17f1006e3b5801a82072b442f18aca818728d4236820e817f1cd42a4873522ea02fc16d837302a20d7205fd17505ee0bec13e80bf018601d412f405f9fc61d3402f40fd877641f416282f681db03b436280aa81eb03d407b8dd881eb388c07e8dbc80a7031402940f387d60eda078c3df072903ae3b682ee81cf056c19f40d38ed60aca03ec0c500f901e61a9807880d71cc4035404f811a013a068c7211f7100ae1f7802a808b1aac02240c78ee205f205bc711052902a60cf8c22813f1c4c443409b841a0b8204cc04b25d1025e16b8c5880ff0664706407d8bba0cf203cc5dd066501b603c807c80d7119c1a6863c80a701dc04c9170809f1cc423393b90c81012638290d2807f179ca1e403d854e0c1c4044011807a00440688ef68023014c0088e4b00a63e3c01f81d9009100fe01f80111d460884762403f802201b4751403d807a014c0088ea3007e399472594ef0d4900f60298f8f1aea18447c5807f007a125c04d80a8807b014c7c786111f1604343058f910c263bdc0088e4b1d4600fc732811b02f600f402780970a0214447c280c70abe3e0425784ef00d6027c3d18ec50fba02dc02340c780223a8c01f8e65023605ec9294097807e39940088ea327be1edc762407f80a63e3c0088e4b1d4600fc732811b02f6081c92a804680d712bc15280eb033a01ca029c0111d4601ac762822100a63e2c01f8e650c2a3bdc0cf86a50afa161c7c284ab0b6101ae0298f8b0c2a18340798ef680a700fc73284b500a63b14035809701a6093c0fd8ddb09e6140403f8e3301ea031c90b40d380a63b1404b8ef700223a8c01f8e65023605ec25a805302861f443e2806b03de37a476285dd2702140404f843480d7014c01f81ff00d64b2a04bc01104423a8a035c19f096a0044751803f1cca081c353405380d6025c02940b7840e00447518d7527be209c289871b045a3dfa04bc57d00223a8c01f8e65273a1a92035c0530afa025a029c05303c637a40088ea3007e399408d817b03b23bdc10a806b1f0a025c2ee814313c61f442f58cd11c65025e77b80111d460854036c03f0d4a3992035cef700223a8c10a803f05563992029d3a11f22183c77b403f80da014c036806b1f1604540cb939b00223a8c091803f016e025c7c040b780223a8c2b48f8f1c96011a04bc06d03ce37a404a81eb1f2200fc0088ea30246025c3dc87e90445025e0088ea32706019407e816302ca3d14725806b1f1601b40088ea3096a045c15e815e807f01b421e87df0fd601b401f80111d46048c04a822280d701b40f58f9100223a8c0358ec5024601b411085b503ce02dc6f4406b83a601b2029c1d31d8900460088ef70c263e3c30a8f8b096a4e640088ef705d2004477b806b01a2014a035c58b0b1e004477b8d750312060c7ad8e650ad6142c1b883b280a7034c2c68f8500a6162c2c7857d012e004477b8d750c1e3e442b285610ac639947c08e6b0a16157c42388450fa620fc3d1814906920a94035835b0c62499c78f40d38b1a3e140088ef709263e042b090fe81a303ec0818de8812f034406980970a02004477b86150c1e184c7c58f911f1e12d46ed936703f5034e0088ef705d203442808d750b1a3e1428185091f1602a471940d1812e399428080111dee185430786131f163e447c784b51bb604646f48e33047a36943be8ec4812f0044036cef70c1e184c7c885651f1d0046008806d1f1e18447c5406d80da3e44008860b1f1d01b60f5883d1d8a00447c78e65030e047403681430faa07bc6f480970761026e2888f84812f081c11b80171c6501b67c780498c163e4201fc1e71bd1005e04d87c90fda17849cf401181e201b4008816d2595004603684b5129a04540248ec501e2163c2c6857d032205bc11b82391c663dfc08c80111cca07ac7c881b10b6a00fc7bf8f851eb6039c00e8cd507a63e4c79a83890c962dda008ce330136081c08a84b51f0a04fc00b8007061603dc06880110f9212643ea8f9306c20b1c7ad935d1e3d005e7c282c9003a32ec66a809707a63d6c7c98f3521da0e2466b4011807a38cc04d82a500a6034c00887c9002e1ec40c28f5b059a0b2415f8f931c3e1d1c79a406d80923b14078858d1f0a15f47c5806d040e08dc71985051f021834083406d9aea01b47c5860d0ac63e42083c5611f2103ce0ec8f9081e306440b991a3191e3b140838de90256399410382371c6603cc08c92170f9203c41488f5a8233140428495911f09041e0c881ef1f2218349c38f8a81e31f5408c8185028503ae7ad82b104c63c7a04fc07f1bd214447c285870a26013c6ba8123044205943f1809f1eb603ac43080e7075e3dfa075c5010a223e142c38123044205943f188490abe3e043f28803047603947bf838b01ce1b747c982b9093203c423a847b1e6a110432382bb053d039e2148006813f0d840478f93000e0adc6a3403f858a00fa03fc09f020e0ad4073807f040e3e1407581e7046e399475182ab8b0e1a92075c2ab020e027c15a80eb000e3bdc28986e30c263e3c31d8c8885d3184c7c742b585aa35d42878593020e5472155cd750555040e6ba8103020203d47c58f451c660aae174850f06724b8a131cf5b1aea0aac15a82b91e6a3d141318f92853f4ff44e9403f9e3e0afc79a82cd1f2602340478007007e0a9404481d303ce) (q (ReplayFast.packedGroup 6 0x205485983cd09d50f3e3a7876b0a8a186c14e820908fe327429143898bc60fc217ac3cf05bb0e2459582dd069e27a216ec38916560fa416e9149239e078c17a431d81360c7483441df873a48cc21b826d0662077a1c4c3cf07d60e241f284e289d70d14a4b44e3aac6004217fc27303e5044664380710ca619dc70840bda80a0bfc90a8f690dc612dc088401f8bba05648e1801f0e2601e405e86d509ab1aac10143118d721d24188422f9fce08ba09bcfe7026d036e7f380da81f33f9c07c41519fce0542013cfe7004d059e7f3816684e33f9c13841f39fce07ca269cfe71199133e7f38bd689933f9c6c644c59fce556225ecfe71d6512e67f38dac89673f9c6a444b19fce2ad2083cfe7020d12b67f38cf0894b3f9c52444a39fce174a250cfe72a09127e7f38678893b3f9ca27449b9fce514224ccfe72225125e7f3910a892b3f9c85c44939fce2e1a244cfe71691121e7f38b7a890b3f9c5b844819fce2b3a23dcfe7151111e67f38a6288ef3f9c56444759fce2eaa238cfe7180111be7f38a5688d73f9c58b44679fce27fa22fcfe7144d11767f38c1488b73f9c61744599fce29e2228cfe7176d113e7f38afe888f3f9c62044459fce29aa221cfe7178111067f38c20887b3f9c61f44359fce29f2216cfe716c910967f38b8e87db3f9c51c43d99fce29da1ebcfe718990f567f38b8a87a73f9c56c43bb9fce31421dbcfe718250ec67f38ac2875f3f9c61643979fce30ca1cacfe718310e2e7f38c0a87133f9c622437f9fce2bba1bccfe714290dce7f38b2086e33f9c59443579fce2cc21a6cfe717b50d267f38ab8867f3f9c5f5433d9fce2d5a199cfe716150c9e7f38b9c86173f9c5f943099fce30e2183cfe714e50c167f38ad485df3f9c60842e99fce2fc2166cfe7165d0b1e7f38c26857b3f9c5e442bb9fce311a15cc357006d086e7f391071865037606e821b044e3ae215bc19703ce424417d427b8aa6151c39a832b180609ec68c40e781ce165c1f842b59fce366a159c16b1b0104e67f3813914c107060e0914a85632dcc2f18b7c854f0a9c60485e317fd050e08e8bb302850aae2168006854f17ac2f28c1e853f17bc14ac5e9183d0a3620b917e84fb074c7d2427787f6344c200802d1675098e6898d5c84bf16ac68384091b7508f67cf86131df508be3cc82298e9e540a111c9cf1915033639a9177019a50c20ddc1bb274d085e1ef83d682a7054c73b8e0f04523b8a10ac3df034e0fec3fe42139d8616d47bd421184f22ff4382863e841f07a40f88574803305648d780190ae508361f0871f0ece1a147fa8516806751248fd905f1a4600ca0ffc02d08350666016813a81d71d3c2a980ea832706dc740419186a250dc13b837f057e2cca0c4cb69074a307a0c3ca1f074a29820bec3e903a604a2073c0e71d2a160474941538426084410b4129869e55fa07bd159048600ca06dcacf0bca2b0a050cbc30bca2eb204fc09f1305022679f8c16808b1b4c022406780ce2e0c04480a080cf04a407b80db16d61b0c3a794cb0f2a2e040338a9681ef04a407b80db16d6054c5ba8a232a9a0b5434c85f316bd054e2f48a2281ef288c07b85e916e903de0a980db16d615340448b850e9e18a407b415381b62dac2a68a23257e2d4c2e891e7114e1ea42fa8b850d861d3ca7f862917020fd47e98ae881b7036c094c089170904361bb868681ef0f9457440db8bde17ac511808116bd02861cb8b84811302242fa8a2281130fb42f8897116bd019e20b8b4307ea019c574879b036617245b595090141019e38f83f501022d7c20b8b4307c21dac39a83ef00221e2c04488fd00ce20c435888a716a61ddca7380a18b9a2dd2044c3430bca142c5ba854d0bd62daa042c0db01ee0214044834f017243541ec86e91b3a0f9c37392152a2645d4360929701421a0491184ad064d02161a780b901b61ba4094808d010a043422d4129869e0a3207bc15901ed043603982e31f5903de1a7900f0172036c374845b24f1036e0ac834f01b6061c1a79279201d036e63180b9869e1dbc0be80db017250cc0a980f705b2237c1ec8dab0b7a296a07bc12902a632dca1980b901b605f4086942f06f232dc1a7835b1b56004400384331c9238649778e8311321f5c3df80f71ba6078c1ea40f781ee2c020a9d433022a4b247fe8190821b1dbc88d810d0de603b2094c199017305641a780b90d86008c0be900f252a0f9c303937f1d3902e61a786c30e6a1dbc28580b9025104e650f88fb14c5036e1a7873502be036a05cc34f0e6a181c05c8277242650da06dc0db02b2062206dc2d92ada036c211901481b70d3c1ec808902fa517c59980db02a61b1c807819302720ce41944139814e0c242cb40db869e0f6439a876f1ff61d4409c80da833315ec3cc419182a626c2081c1030bda48920c4c34f181905f61a7815902f9061e16489e482fb403cad689ec82f734fc7544173877641f4a3d416f9cd20d8c790416d87663dea0b1c32f0dcd057e2a2871482a32b740678c1882371094116822f044e37d208cd13111b10356a9882d90232046c95583d906ae079c06a823902a202ec0f7819f0e321c343828d551806358a0a8d53102360b641ec81e703de41aa06ac11b05b20f64a9881ef03ce03540cf906a81ab0354a98412b833a225a08dc1d52a610466a9881d523fd) (ReplayFast.packedGroup 6 0x154403b80b682430d4c03b801b05b6001206fc0df07c2031c12594e7023e1b0c3b580c307ba0b940908893111a21b43d286c30ed6030c1ee94e9018a00bc19585e501860f8409d873507ca2ebc5a084610b8a45e451a85c9283e0564601844c8657031401785dd02b2135403a42e58b4203142ee81590016152c01780bf20d627b403b82e48243037c38f83e1018e092c8e094e70bca2d0206fc71f07c2031c12594e7023e030c5d18fdf174a4b7c450884301be178c5d040df967a47042d085450015031e06183e107ba031c06f832b0e3e4a2c8d488a110860e245d180810eca0644a5a8baf0e9e04821c4d1a9114621442e886b10e6a17ac9e78baf08a60564881432b81be0f849458bbe81bf031c1f086c30186037c19585e517521d941e7432b818e037c2f1828c81bf1c7ca5588a110860f8401684d701860f742f180df06560d862f28ba0865702043b28191074a027403a8bb1235e45340388c7681bf228442184d70e9e179406f87650322048206fc735167a5074331806302b2241c0389102818f030c1f085a1018e037c38f94ab1142210c8e0808102cf179459e40df87c2030c06386c30bca2ea43b283cf0bc613ba063d28b177e16840b380c72282037a0b3cd7901bf1c7c06f8b40818f4a2c5d185eb175d030e1f083e5018e030c2f3816681870f841f2832b15ea047c1f083e5018e030c502832b15ea092c01685fb15ee106c9d640c387c20f941958af5031602040e4811f02760e24087911911462284436884323825074a5a85a10cc62bdc48391d901850cae1f083e50bca031a140c281011e0d84874428184b6067428d84df0502023ca0742818a36129c28d84ab011a38542b9415780c6462414092cd0cfa118c16d815706550f161f086bd078a223c44d86eb0eed0c861f0851f2351011e1d2857f008d0346877915701a10a569d6876b005a092c297862b064243e2146c29518620a345da845b081e043c4d98b6e881f0a5461884ef051a2ed422d8503158e131c356840e8a070a345da82951862116c2a08c2511522dba277c28d176a0f8422d43e78cea55e41204295852a29841f3928b183d0f9e14a8a61051a2ed422d83e10b6617341f382a6881f1ac46128fdf07e10f9e1468bb508b60724040811f158e438c73d83f0852b0a542f9914117fd0a7e0c88074851b0b0460f829f14c252f4146429f85820a7a1e2c2d1081e1af43c442cb804a4722146c5e71861011e023947c832b0f14275409fa97a53fc22d83a508a20fdc1a5809f076606540e4929d08ee0ebc3fc809d058d0656a7f845107ee027ca7f82cb0765027ea5e94ff013e0dcc22d83a5040e11441ef828d03924a7423b840b075d027e22d83a51eca081ca63845102b20d2c72a86a511ba3a4440f886507de02741be801f2386027c163826d07e21c640ca87210d5e488431c42cb852211c496185e508810a36a7f828d0bc60aa62f284708543178c228428d80ae53fc9458189871617ac2204127812a050a023c73f0e3e0f841fb834b101a083440d883711ba0e4421c8437024e011c12b861905521f9416f880e830f19d4277413988f2287c5308a2f18b60fdc38f83e113f2203441b888d139a52ba02bc7930f2a08bc01280570bd629542378a1d0afe28b202bc479143e29840c38a2f0e3e51f41f083f7101a184c02b41058ba217345a840258e9e0414a5e81890522270c012870d0272542c2f783e50bc628320c4c105004a1c348ef81392296542c3c583e5031207360be808483130734087408587d20212082c105082e009438585ef0bd6178c237932d088900963a6874f004a0a34a63818908f10a36a5e83b30e9e0094242845b074a1d341d7870d08f2094c20082cb27a604e41ee914508ee0a848ef828f0f163cba012c74f004a0f9c14684ffa97a282a1f3c0250e9e13f409c42cb9dde1e2c771428d87ca04e638683eb059645fa012c70d07d2451414683e70e9a1d3c38681892a160094252813885971e2c0084189869e0624a8582a38bd22da20c4d4e507d20a8c129840103120ebc23b828f059605640944189831200941f8418987d2174427f91e70022229c3c587a92b1253042f4818889ff0fa427f871f23520e9445088a710861ea4a0e94c90cc60cc43618607017237da165c2cb1dad13fe1ee834f228a0a8c12985ef16de30ac563943122ee0a3c0be82cb8f163b6213bc3e1033217cc27e84d704ee00b41ee85e9040e106c12985ef253a2ebc5d08b3f146a0a8c165950089fb0f941f083dd09fa17a406344fd89f617a42f78b1889f7175c13944f987ca0f84ab184f50b4213e4087871f235217cc4508843238217a40638ae30c5a2b9a063c0c715f113e63a782070c5200b4aa644f58e9e4182278c2bf241d0f3603b84fc864f198c1c3424b96762e6c1938b9704960f345cf84030e8228d427a95630bce2e5455f89710bae0fc4515841f006654da193cb9b09e20c9c38f83cd173e018c33192050cea28d2278caf3079a2e7c193871f0e6213c480188a1115e1dd434191d689eb2e441e685f1173d13c64e4832689df1b04398863d27fa4b4c73f8658879b0f345ca83890bd228aa1e6c389145645042f98b9087130e249458b9487130e24103876b064e15f45cd871f0d864b6c11783f51676092c2e6873f0bca2e4400083cf15e6272460787771142))))) (q (q (q (ReplayFast.packedGroup 6 0x2360368661033e12d49649387011a558c27181f1050102360cf92c90d8a1dac1d983e3079d01b6330819f07ba0ecc39a8277192a020cab18ccb0d860ee43b5878b011a0b2416282bf251e321431f812f28ee05649b283510dca0b74052800100d90b76329955d0bba3c9a13bc2dd0766020c13b819f04ba50cc330841d28c2464415f86c706510b7696d829084ef1a7c13b9071052109de1d982d5286904de09b83df0495095603d8434832b53fc1484121aac60482093cde704aa049a0b7d563005e04861f58010821b1aa4a9440eb8d6200bc37c9570815f05bc008409b8a8a026203dc45f08b202bc2d184790e9e540c1fa85a10a8a16640ad859501360fb407584450ed60d2c8ac841b11ba208444a862f067201eca0e8663070e1434086407b8e3a1c8c390919300f60de43ce8306815f116404d83ed01d6111422f8121060e188439080af189e11e2057c45902420c1c390845f0e7e026c1f6834b015e1b0c3b5874f0c36540c1fa841b074a4704445881907220a141f7862f05aa0ce4a9a80bf0412445a090c09d015f11641bc872301360fb41a380eb088a117c2ae888d1116204c40c80af0afa1d3ca8184b907ea0652057c5e308f1026e361809b01d6111401295030d8602bc1aa83d1064604362f2814c815f03ac222845908be0e9409083790bc611e42a283450596126c23386c302be1cc418387f907b202640de8607229602bc8da40eb858203ac361810c83eb534484240eb81d607d423c82758bae4b0c12195550972074c0ee8db283eb17ac0e6d141029903ae0759141029a17ac23c40eb8bae16841f686c329fe03ac0d8845907ea0de40d286510e7e117a0a6ca1d039a11bc017854514aa05340fa8a090e6a0d3c1f4871509c507d6237814d06b60b8401341cd949a05340fa8025039a178c52741cd94aa11bc0178a4d029a151c31481cc83eb315452c41cd94123f2402d888d14a21e948118fcb147906ce1fc81b2829b28b42378a1d008e295207bc6c900ad02c635284ea809315347e69421034a1724359402f87ca02c402480f7029a00bc58285e7161900be01780f702c5053601780f7029a058eab181cd2861053607b9563009202c41f280c307ca043c38f910d11363f0c058802f07ba053416e873929f62a1462585f5141905360a683e50bce17a450b414d87ca043c38f910d113600bc3b081b922960ecc1a185e728b22bc46b08ec30e7e16e43da40f781ee00bc012950281ef0534058802f297a03dc53285e91eed03de0fa802f082a0fd40a694bd009202c41f280f722960d0c13a8abb141a2b9c27e857d02c509d6017841507ea0f94024827507ca178c0b185e91405058e1f2810f0e3e02c402480c3221a228442190b30e7e0e4c1c8941d2382056c14286630b4251dc0b1828f09ea2a0a0b1c3e514222c742f984f9219e2c4a07bc1f5005e0fd41f2814d021e1c7c0588049018652f4012876f034a0f4428580f702c61bd437d853d04ee443445090b310861d6c2d085e9004a280ca7e84fe84ef0f9402482758bd2281a0b1c3e5021e1c7c05880490186058c25d85cf0b76217445292df0e622c1a07bc1f5005e0f940a6810f0e3e52f402480b11576283457384fd235217cc39f88a1114e2c4442187a9219e1d6ca6484f90b420cc45e380f683eb0f940a6810f0e3e02c4024802f297a1c0c29d8719229606940fa8abb15ce46a44508843296a057c58c41f58e3e173c50385fb02be0fc20b1c299005d05360178121804a0c543144049805e048404d86c300910486170802e818717442564049869e45dc18e89e8802b1dbc31791cf0672078c0fa8bc7001a005402440bf868242aa058c02f07ba13ea017c0c30e6a056404e802f0a8e175c68e407782b21cd4601929514d900be1f080c3013a02c45dd802f00ee17c428c8061023e151412580990ba228d411190508163179c017c3e100ee030c04e8bcb07ba02fc8bc88a50f4e00bc08f80b10496028454f40bf8b9217442e6824b05ea0314a5b8377029a1a1a017c3e100ee030c04e8bcb0e4a1ab40ac83dd22f2228c432802f049603142ee9583024241ac00c80bf238611940474121849e168469b819f0c3e0cbc29291a72a2613da017c3e100ee030c04e8bcb22f2228c4288bad0d5a0f742f98fef147602cc017803f0bae09d2058c07707c2030c1ee80b122820bd2058c09d1796047c12580a102761744392910d1146214436286ad02b2178c5dc8163016602c4292853327e2114c00c85af05e6558c1c090e8816302745e58725023e092c88688a310ca1b140ac873501620cc409087250d5a486431a826d0cc60df44f682fd23b20e6c1a182cf146a0c445a54163897e056439a86cd09ce1494090c453003231cc2d7956302c502862e88725221a228c42886ad05aa473c19c869901660bdc17a86cd04da1494193880a807f00fc05040c799863c4a05bc4a91f3501de03b80b707ba0f84aa694e1005a092a05bc0c300ee0f8405b824b0ed60f740638a3704ee17cc5d48001053d031e03b83e1016e092c38f91a91142210c06380df945e52d450c40c787c209dc2a385e90bde2eba05bc6c300ee1dac06183dd018a17740ac832b2336560c6bb92cb290901de03b83e1018e092ca73811f177e17945d4407787c2031c12580c307ba037c0c887350d8601dc090871480ef) (ReplayFast.packedGroup 6 0x4e4069880d10d202842e685d100ae283450391412a2a1a8c07b84d880af00ec0a085cd0b9204e4069880d111a20dc1fb8feb0c3247043618057213229a20a0c03b0272034c0178bd1000629ea069c0a102720ef401d802f14060d1c069825f145255cc79b868c81a702845018347077a00ec0178141143e1b0c09983f508360b5419c8a2501a61a2c35883c1143620ac8168815071d034e1de8141143e00ec0508a030d8604cc1fa86fd106e00bc02a843904ae10dc51280ff08360ce416a83010ed60d1c45d88bd02721dd445188a110a2205406990df029a09b415780490d420be494d8a21143602cc29486cc81a700ec01781390eea228440a8141143e1b0c09983f50142280c1a3916b034a0ef420d83390ed618bc2f28a21144a06c486f826d01a505060508a0300761b0c0a0805707ea1bf44468fc9144905063b580a1140600ec5128fc9036622344f987a505aa1a8406588250949028604e87350142151c2eb81591a3903d69e7852708a6575430f40a18e6a04e401d802f01421dac07a83ef008e29a453895230b9a1ab4877942d051a228c4fe815f10a253a431791cf148e08240598fef029903d6050803b005e019c35690ef114621441de8141083603d20a0ca21007600bc1f780110b9a1dac39a94e90672473c50d80f5005602cc2f1878b02263fbc50f870f053a11fc0a640a18272050401d802f21de226c1de841f028628a4a168a0107de53a40bc80a11495050e01d802f0efe179c5104141807600bc0338bd114e904e601d812500761c7c392809d14e104ce9d6805682531c7c18b40f58d861dac02b8a21275a178c09c4075a7fa1cc4136815f06860d92021c35d00ea053c0218570807700ec12a82c109310386309855c80ab03d424e8125025e3ddc9458a650b9a52f402a812901c20acc16f80811ecd038607a812f1eee4a2c53294cb039203842fb875e825f04bc8a085e914c904be2f9875e825304a4a2a810e81eb03d47bb85f528b104ae1ee85d705fd03d6a2c80f512e255243af860301c104a60b58f16824f14a422a84e0824b1c9c0c541198e461c7c23d40e3a97a05bc84a841701c60dac1f580a50762073c2fe8480822f0d5415c40d587d6035202ac02f0939011e02a8046822b154c08c40c3805e050205ec0c30179044e1f7829e81f74c8c14a40d38d52049205bc02f096502d60178d2e815f081c352406b811601aa049c02f0a2d023e1ef829280131b2c0044017844a005a043c02f09c501ee3a781332b0e021a029cfdd04f20c646a940318062004201dc07b056900c601d80311df610c47b2823d022e35ea018c03100760f740ec81d503a63e846f68e691976014c103823304620a1c71b8ea9092231c4ac680b71f2d014e1ee803b0062074c0ec81131ffa35dc835900e8063024c0e980d300a607cc0478030812708f401d8efb0862364c7b2408f8076076412c8fa10c1a182c7cd82f31f3d014e73483dd00a602bc1af8f6502560f7401d80d300a602bc77d8e6906be3d94161828304a61cc425c81b7036a01d401b8463203e15da029c0d303e600bc02981e3018a02f47d0405381a607cc0178e691bda014c77d818301f6498c3ef837102921f5c3df80b5012638dc57d8cd91d51014e08a8f6503e600ec017808f033a07648488fa1017a06d402941158076361c21881851df607647d0811509ae05243eb87bf279a352c71b8f9b0466209c88d8312822b07cc01780bc81a700bc8bb80d3093a3d92069c39b014500ee069803b07ba109c77d84571f3600ec1ee84271df6003c3088f9e81a7001c0698ded00760f742138efb001e3e7c0ce820704b6045411b82331d523b342c18181174e42a454541159c6e01040a585070a1235cc7cd8f970952240a069c03b07ba109c77d800f1f3e07bc3058fa0807700ec7b240a5814a52f4ab140cb805e47c2052c1b9077a081c0659095014a07c411d81ef047207ac09483b3022a3b0c72d8e031a5a050a052c0cb010a04540659093010a0ecc77781b901a6184c7b98f790aca12d405284f306d61ca208ad4590bae03d62f38a64814b0ecc1de8207014a3b0a069c6151ddd032e01284170f2102f619985cb06e1029677781271cb502362428397080606e414683a5011a11dca4f84130766558c7b2408d872e12143a281b9060253ec45790b3286202341b98521075d02360dc86c122960faca5e836b0c0e1c341aa865b1dfe0a6a039c6e1095e4fe2036c5e516c500f6362853106ea318a00eccef088e172c5ef400f803a12d40079281007a558c36a94fe807b00f400e84b5250204540cf8903022e003c1c6907300da07a41d994f30afa081c1ad91b106da2a7c6c38e69085e05ea036c073058a02f201ed2cb003b067c00e808304b9007612d801d0522325437485ad0345007600795630d860652007c291011a326400e806d0cc2067c04183b323224a54a308ccb04ba240c1ad8735054a0b141038159001e4d9438683ef2afd003e2be819f0ca60b7479381f103de03d40078e8b1a7e3942007c00f0d4e37ec7438e851d423a6c319803c801f397c7308e4d1cc6370426d800e811b32640cf875101060ecc94a825d1206032ca3b828a803b00740468c9923b10236330832d251e098200ec6c5011a034c0529563003a1b9a052c0a501a719841d980d319cd029636295630dc1)) (q (ReplayFast.packedGroup 6 0x36006804307d60ecc02a94bd037a0052006c043058200340268446801b010c006804da97a006e2f48024802b00bc0128e27043208ac770918b1d1d003602183eb297a009416086c3002a0dc42438401031a11042a29071045e0b2c24085f30716003404c848d087a1cc427686650611005602182d907d60ecc02a94bd004a006c16080bf05c2049400a802f0022094c77082b727460974026906b0ae6022c0e0914b228a11249bf9105104e0f9c36f848a809b52f416c83eb017e02a412e4015a97a009416c801b05820fac17085c9002a1cfc5a8910d005e094c4538ee10f5210fc02640158b9252f401282d905820fac05f876f005e032c45088a710861ea43ad85a1002a03b4713805d0802101454a405d843210e2021c16f00d2017439c82c1008653ec24c806ba126038a021c05500d2017439c82d907d602fc17088af1162205442187a900860dfc3918fc7135e1684331806b212606e405280f313d24aac38283430e1a41ac636813f02aa04441b494b304da124c31f866500cd01ae1d9805500d20094204806a808722c43d488af076601540348403008601ae035806f2ac60ce41f580d5196d01be01282d907d602fc3b780ed09d2108c4f4806f03b6078c0a987050e3249d42ba406b87d6473c21195630145010e03484032166015402e873905820b641f580bf212606e405280e313d20d0c1c88393051e056c02180bb03260bec91c825900d60cba021d09313d21c341a1870507d606e495580f310861ce43b182e1022e01d430386c1087a0d5c3918fc70b42010c1d384972af6023203ac49f0d3a099c22585a12616310c1ab405d80d20fac087816f00ba424c0dc80f301c60f544f492ab20ae1c3445790b30a420f5c36081872616181c91c844b0176045a02ec16f0582111c02e806982de0eec29f82e107d60ea4034956300ea0fac16c80931ef6067407e409387d607640f78fcf239e0294211407582de0eec170853f07d6138cab180690752024c1d980a500ea0ce465b40938766031a03ac025084a100416c83eb017e1dbc076842306d60544714406f849e47a488240698b9209cc083405d8c02009202bc0a7227e0742029c5dd018a0bec03e82d705b601bc0a7835d040608140da92ca80a3177406280531fba11a40a782790799010602e8247004900ee7478ebd043a389a013c53706f5009601d802f00a2048401380251406015c4f883ff07660154028810f007600bc1f582e10582281c05e8a0d01863d642f28331029a0bc45e3402780a20b643b78025007600bc70d83b300d201d4361829900ae12ec1f582e1058202fc0558027094a389c5108a1b01961ac42f188a3114e287c42887a902660fd421c85e50c2a0104272407580a205bc01d406980a200ec01780690f0e0482034ca2500a2009401d8a7b00ae27f403486b105c2291a034c3ff00a2009401d8125005e1dd445088a7102a1ea40ef40578596014602b809314760144016824b06021dac08086a118f9014602b8a37004a281401d80510cc601a403a8a2f00b6178c5199023146101d602b8025140a28dc1d4803b0a8a037ca7a80cb14622284421875d12e6168439d85e5146a4ba40a6406980a2198c02b8025140a28dc01d824b0d6205a4064873d0e7616845178a350a8a4ba40a685e504ea28c2028c0570276024c51d8025140a28dc1d4803b024a00bc05c88a31142229c429881510861ea47e48a2f00ea28cc31093ef146a189ca6786bf08da014412587ab00d20c0c186843680a3015c0498a3b007628dc0128a05005e02e44508815024a0ea44218fc9145e01d451993ef146a4764a7a805081bf00ec2e485cd2a1e28c205cc057146e00ec01790ef23e228cc82184a28127015c2f385f1039a28c2012c0b900ae28dc07b803b0126228442180df00761c7c05c802500ae151483f8a1881bf03dc01d80931142210c38f80570172037a07bc0b900ae00ec35686b114663f7c12540b981ee009401d802f07d203fc01184a501723bd49e99191138502e601283e9017200ec01780f701fe008c25286151f1103fe1f48087007503de1cc8025807600bc01280ff00ae044c09c802d01ed04e620d86c30265044e02b8a3b0bae179c5184101833204ec351824a81ff175c02b803b005e009451785e3146103de2ee824a804b0fa405c84e3004a18a419285571de1034e00081128143047492e933480af00ec01781390142034c1fb834b00ae1ddc35988a11136205407b85b3028200bc7f9908505a6203441b83f701fe13ac010c11d004103de01d802f01a604e402b877711363fcc84282d30d2a1a2c167834b07ee1acc4068837014203dca918101141600ec017877711421d842f2814d013628442dc91b28283011c087410181a600ec09c80a107ee203441b805706961acc017877711363fcc84282cf0d161a5416980f70352228440a88a310a20e747f580ff09d648cc21b826d066240b40138101148e18543664101a4ba2e9a07bc03b005e1ddc45088151146214450688c711920e747f580ff09d648cc21b8101023a09b41578331248206bc81687ed14821ec429484e480af00ec09c80d3101a20dc05083bd005e015c20d82d501ee17342528a0d018a023c40888151fe622844eb908481ef0ef402b841b02821a8c01d80d3014217445038027148d015e2e481410076) (q (ReplayFast.packedGroup 6 0xac0fd807384b20cba034c05907e2000c01d955f067a52f41258bdf0a8a0e94019833f29960d24205830b013217941a64049800600ecaaf805907e20cf45ef83a529960d24a5e824b07f20ccc09b8fc508160122030c003074a0b441fb834b077a102c18887f907ba04dc198815705d10166001803b2abe00cc2f1833e809320ac137830a8007000c12583eb0092021a001c04900762fdc0018b58809300bc0198059001a092c0238be9003a17a4012806117de027409282df00910186006824b006601640238be90bd20094392942d0093548c0248ab680b3006c361802f00b21cc403085cd0bc60fc4a7594cb02be092c5478b55068620cc84588fc80c300cc5a8405980662d44033801b0d86178c1f894eb2996092c00d8081169a1ab42608a8e8093532c1f8403b801a01a4125806100b201a401d824b15c2018433683f107fa1c9c2f885e7169a01245a8406980c21e1c1f7808680c31e1c00684d2809b072c09e401b80d21dac030807f275a006c026802300e5013603a807b009a04145a8800d00f601345bc802504a601a403f93ad07ea01d401780cb114e1ea421c83ab075a10ec45287a7114621b44a3894900c214045a0841b0602021430f852b0a524a6a042c74f005e1dac2d087550ea6186c2a2890706860ab4236820d0dde521a03fc07b009a00942f485ef16d10186012825300ea01ec0268069004a018403f93ad01f6003420d407f80aa0ecc03d804d00ea00bc034802500fe3b848fd80d903b207547ac91c7020901fe02a83b300ea00bc012807f0b9207c40f280411d6a229c3d48227087101fe02a83b300f6013403a806900fe3bac2e6810516f22da45738d1b0107016c033407f80aa0ecc026802f004a47ec0f681d7238e04140208e97114e3b043d4821f087101ee03d80692282433c151802480f717bc012407580d200948a085e9090d01ce261877921f501be1b885e306e501a601980250bd217cc5ae40618bd201540788ae680bb179422e404d8066558a021c7230e420b32020c1250eed00ee125834718d100ce9458041007644c43c5874d0e9e1c3437f85470d86010c02681750bae54ec2e0912f1e1a45bc354812d00e6091494b815903ba09ac0778032809b010c2eb80410dfe05547864043804a010401d91310f161d343a7870d0dfe151c8ce91a3065a0a44021819b0bae54ec2e0912f0af255748998e2b252e519c1c180548087151c9dd93871c5644f201dc03b00821d3c38686ff0a8e175c0ac92c31806453c0d5403b80821d3c37f85470d86175c945803b008646745cc827d0099010e0218041251600943a786ff0ed6175c0d0812b076601540c740438076010437f85d70a8e421c0ee8d1c8077010494580250e9e1bfc3b585d7034245043a6870d210e082c09583b300aa00ec0f0880504f2025a01dcf55045a3a3a019c0250bae04ac1d98055006609f401d40418ed6151c02187310a16175c02081c504e60f2c44e404180d24a2c2eb9141008601843b585470e62142c361879520ee5444897820b2a56010420d828904ca09a424783b30256015431f86db0db2043452980e900ba377c1968f591eae13740734069a516175c8a080430d8653fc0d88553008201ea030d4f5204500ce012803307660154785404d9f7a4e9c26892cf18ae371a021c04d0a8e44c42eb928b2aaa44bc2a9804303ae075403092af233101866bb91a6808755540df85d70aa64a2c898804d0a8e010c85d9199048605c2021c6c300861e542eb912f0d524a2c01285530256151ca889555228244c4026806103c201a403792112636057408a406f80aa519a034c0250d86042c45680e901de371c65c808300aa367c76d8e771dce391c7728cdb18f501860128205247a35c2026c043009a55540ee812b0bae0ecc02a8ee10c1e3d6202ec3cb04ca436420d404d832e074c94593a703d2079c84891a68087151c14493a70a8e0a243b586c30a3a1dac2a387350a160d4c1a880ad006e175c2a940418cea4ff412085d714cd00d60208043006a15f411495631d9a3aa47d085b5009a048cab1800f1eca05fc9228165012a1f7c6f687d303ce07b4734889109c50136ab1860b1f3d00d60208043004a093401a9087009a0174084860b0c1a17ac2f1929d004a096403084c5180e17440178bd906b230240688c0480c300949b09389023e020437f870b003a0e940308f99250e083c7b086df03ce01fa030c00f27423d7a02ec0611d4d01360218025006a421c020805d009a52f42e68baf16d2011c146405d8882179423886cf013e0202026c0251d4e02bc73381e9005e3df201ac041008600941268035271a013402e85cd0bce0e5a02ecc4908821744a6f83f0809b01740268e7280bb31242c180690a2201743068f9880d3161c763804d8b6a17b417a40358082010c012824d1d4e00d462480e5009a01862c185871f3a3e5402ec4ab2501013602681030bce0e5c0178f7d1f9e0fbc030879b0e0d013617a8ac508820f147e78bae806b3b2c2d980350b8601342c185871f3a4e5c7ca404d843600bc7be81ed03d237ac7338095129d010e1038041023604246b493a30086182c7644043840e010408d8109274635a4110860b1d49005688d8d9c801b0034a1883eb002a05f40c880cd010900560b1800d85b20fac05f8043297a00343b782cb01d9) (ReplayFast.packedGroup 6 0x1ea402a83f5113e0d9c1e18fc508720cd421b40058002049400280090086012402285e3004f0d1c0178033159a009c1fc8fc50f3620ac2e4801d102a0baa022c347000200bc0198047008a3f2444688290f4a204c7e280cb0b920bac2584049800200cc1468047003602040248bfb152217346bf4049851a000401985e5158a307407593ef0006014460d404380120004092802f0066043c023801b0102010c5418b19161e1734075805d0099010e000810f008e006c04080330bd6178c58840098002002408780470036020457185eb15c900260218001024a00140048347005e1d9c02485cd2a4617ac29e804116c254345b14049808600040048033009215fcab4405d80a2000a024c00100aa03c401284190766010c002800900661dac61e8c0916f211cc1fb8f5d1f6e18ba021c001039201540788024801300041468047003602040198b5b0bca2da2002c00500361d34a5d8005003602040048001006601240218ac51632306c1fc95e4809b2c3c54188cf1635010e00080430b9a20cc44d8ff3000a006c0408033157a17947e28ae28093178c002801b01020024021804500662b9a022c0830001010e002801b010200cc1534027805e30dc56686ad07e500263a687310119001600081250066011c1a583f702d62034087828d103603c4a91874b072200941428241186e50b456684192a8500060198005008a026c13880010b420022000c001000a011404d804d03920f9c019808104e2010c01382d103ea0f7c0374009800a0004022809b009a017c019808103920f9c01383f7092a0ecc24e874d0e7e00241e386d91dda0a140378391214a3f12004c033049e53340374001808a001439a874d0ed60004069809300c60022022c0050d8600cc3b58045010207241a583f7000201241e7809d00e2009c02e83a504e1009e1e9848108ee009c182407187ae10f415d8027075d01763a4828f0722208444a8271229a0c242f182c680930014022808107ee0d2c0e4849d07660174024847b06ae0b44188843308150126002849d008a072404083df00920f5c20583d28093001424e804501020fdc1a5873f0e4601240518fc5277e178c41580af103901263918005008a020439f83df093a017c1fb834b023e072410383bd0d8600cc25884810bc6027c03f878b0a8a01241c9881b10b620a46e885b907850126391815b0d4a16641b385a1102e012202ec3f70696081c02e83df087220e441b88152166210c41490e307a6046446e8fc901610176087847b06ae46dc3fc828f0cc60b3439892a7009e411c13f82871da9011600283bd0d8600cc3b5802500360fec1a58071074a1cfc022804d0e9e15149d6841b00ba0cdc1c8815b050a16642cf85ad0b5e0cec16a831f2a690176129805c809b009400d80710e7e0e941a583fb04a600cc026839300bb42cc41c85e9042e0dc2026c05d00490116012801b00e20e941a583fb000a0ef40198037013a0fbc0c88135008a17a421e84810ff20c22022c11f07de02743b580d30002056436183390c5e132c14e91cf009a078c6e38250806f1cd43b58545275a057c387841b06a60d4423f8045006d01c60128253003600141de80330ed6111c2fd81a7051a1d3c9d6841b01ae043c0498063899618ba002c033000a06242f18005055101760b084a1042a0dca013c53d0b4638f2002c6c3006601ec01294cb29fe0fd402e8005088e121c24080a300160dc2002c07b004a532c01980db00f6009402e806305a20014842887107ba06942ee80c5004d001636194ff07ea20ac00285e521661174235826f00fa0eda002cff3106a177436194ff07ea1d3c3b5873502b2186c7938079000a1f0c0db820303fa0f7412780a908710176361807b004a53fc1fa94cb014e0174031c5e50115017603d8025299600cc06d86c300f60094031849d299653fc1fa80a70a8a1d3c168805d06960fd41de873f00e216842cc815b0726206c41490850bca02da038c3bd0bca11ac05b872303e9018e03d802529961b0ca7f83f5014e15143a7876b0c360d4c1a8806308fa061c6cb897d090601c48d785a10b5e02ac168805d0bca0bbc39081f507ba02ec197813080c701ec01294cb0d8653fc1fa80a700c602ae2f283b080c701ec01286c3299653fc1fa80a700c602a61d2805c80c701ec01286c3299653fc1fa80a700ba0d2c2f283b71cba1fe4331806305dd029e3b38033088e121c24083a506960b440518371014e10f43fc809d0611029e3a7876b0c360d4401984870e7e0e2c24080030a8a061c6cb830900e2188439086af235e21d42d092fa81470e9401983df1f8a102c415826f087901ee01985e900f501f61cf807c80ff0dcc25e807e80fb1cfc14795a4804f080403e820280171cd40ac83ef001632ec029400b8a8a1d3c3b5861b001601e40138004812f1ac42e885f881271dac00080d30539023633a8c3522da4f6a045c0810859021e06285dd07b61aac100407d82aa053c0f38085065e01f2042c53517c901fe22883af090a102c23b407b8be60e2a03ac0e3027501a66fc8ece80c3174400140598bca2a42024c8950ab900ee2f484428007000c01d955f0092009401985e9067d012601d80032abe01641f8874f0ed6532c1a494bd04961b0c5ef833d0092056430d835306a201a41ee8061061611f44be81b70176)))) (q (q (ReplayFast.packedGroup 6 0x179c0f2803d11363f0c2e885630ac218f401b800900164e6402580a50075003e005871f0006446445287a70ba2003c30f8f1109b6158478040218b42184c2d48df917c2008472440078bea00942f685e700021ce4004800b0cc600d400185d1012e168430986110b52013c0038da7009a07940fc800f1c923ae4010c0950041001e0058001001217d401280350006174439c8663012e184c308804f0dba001c01f85e70a0207c42148044809f37940f88fae806b43d429790fb1ada1034173403380aa05b2005c00b006a179c01940459f4208d411c823b1da23ac472185ed200a0194555400b806a00244b89585004a0b041298409000a002c77d403f8e3e071c7e5401988a6006201dc385008a2ddc05a8066806b003401f4033801a00ea018c237046608ec01a8031212600cc8d8802d076601541094031846e08cc11d8035006203940044037814a00da026cda703ee14cc25b82e30dba32da000c00109c5012600082f4808f000415840458002088a021c00104bd00660008018807f0004267403b8002132201cc001007100de00089ea80670004203403180022a7a016c0012ac500ae0008b8c805300045c440278002256a011c0010841007e0008ada803b00045ea40098002002400e928b01120bd42f283950b9a032c017871f1142229c42187a916ce0e9402391c1007e184c779806a803b0004004928b0112003479640159d6234fc737400f8002081cab18dd304b207c40ec81eb09c637246e1800f1b8a34fc1ad835f06c60052007c11d04b2081c11c82371bda36fc70183bf035a1fb43ea93451bce003c2788def1bae0514187835b02e601d200dc60f1be100566ea88971bcd002e0eb80308013002c0049555000207140e181d703b2074c271820b04f607ca005c00100120094ab1800b0e86467caaa800880170004004956300160c6c00a93a7038a06fc02b400b804a0374ac481bf226a005402b400980021042002c41f0003003400480010066007c000801b0d86002ca7f83f5004600bc0028033003a479c45387a908722284421874f0ed6009c37883430dee0d1430d810f0c261d6a013c00100361b0c00594ff07ea008c0178005006600748f381991142210c85985450e9e009c5df85e51752026451a87492375009e38f873f25d9008e00486c3001653fc1fa801b000200140cc802d02ee122439f8023004e0af439883e702be28d4818828f236e0e44331809d0422208413f804f0766113c44a82870aba184c76a40278002002c361848900460014019817729fe0fd400d81990ff228d404d80f880471d3c3b58343068a186c227400b800200cc005801b00660004002801d005e479c45088a710861ea401185e3051a1c7c1b0801b000200140cc800901020ffc8e086130871008e5df8129175d006e02a8001001200cc00d801f8102059c5a0401b800200140cc83ff074a006c12b8177005e00cc00e91e7114621444328bbf097e1ac44bc897507460e840ac835b073600b404e83ef12420df4093826d25a63334a218e4f051e19ca00dc005000205dc0198bbf0bc60a342a2802f003a479c45387a9114a1e9c45188510d62056439a80090d8610ec07a8331175200ac1e74009800200cc012801b00120e6c09783a513860ed2004c005000200cc006801d0012006c01280050be6007c01794f923cd007e01280010066110c23a85fb006e1142004c009004a006c2008253000a000436180330ed60ecc00681ff03323b8c4448e29019e00747b181f103b23d5404880b7275a47ea00ec5d10b96110a004c005000200340164005801a00240128005000200cc01d40098d860024a7f8005001a0004019800b8542110a004c001000a105c001811f006603e2002c003000a0034005802f00021b0c0198009177e2be40288bbb00b64fbc8778baf146a2284a7f83c916810026005802f0b9a010445387a91142210c08f85dd0002014406280850012030400e828d0bee2ea200ec05510862054092802f00020c5c57b8b3f17620d141b3855d26fa4fbc09f85a10cc628d494393da8013015400086c329fe0fd42f2843917522cf40708af4800b00bc00180050046007a002c02500361004129802f000200cc092812f087220dc3d290ef0eee17340068051177500061de8001005e0014004801d0006007e36180330ed60fbc043801125ca007a00ec0010012006c02380250bd200140ac802f00661dac2e891e71136229c7f987a921c617cca608acd18120e6c1f7862f0412403a004c005000200bc019876b0012011c1fb8027000600748f3889b1fe6438c01482cf0086178c146874f0c36532c1a9835104922b02021c009000200bc0238033004e007400191e711363fcc8718acd299607241534027800a002e2ee81590e6a0fbc062805300ee01cc10240098016020400485e30bca2d6a005c009010200ccab38b688013020400280010066532c0048a9516ba2de4190800b00050026a65808100da00042e6874f0ed6001430d8343005e47c444d8ff311fa0162002c0010066001408780470036020457185e515cd00160028001005e1b0c01983470e4e002402194cb29fe009c1fa8047152a3f14a12879b10561ab42e48105102a0bac03340438002009400d82531b0900260008727068e001401786c30b9a1ddc450889b114e53fc40a88591fe6) (ReplayFast.packedGroup 4 0x7b40eb81f1006239bc6f88ed10066390c08e835b028e005a007c00700164a2c024802f0b9a000400783b3006601540f281f703f23bbc6f38e5b1d8634e4050400f8016001c0178735251601242e691f11142210c451885100121c7c0078f131ab61854309852f2382000c02393f108a60564793400f801200f40058007251601242e6802f23e222842f188431146214400086c50e3e07940fc8037002a168414b869b2732163c8e08d6d292215842a78099004e000c007829d007200a404b864504ae31e467986670cd2004a00ac00b18c61494297800300324fc2003c00b005e0024280800b000217d42f385ed004a001c49a80030ba200540f481ed03ae07c47378df11da2025408e81af0fda1fbc3f087cb10f24e7c75882371c850056005871f0012001c49a80032232228c42886b10ba2000439c80211e26356c6db8615002a006c27282ed09761a3c30e82ab20550056005871f0012001c49a80032232228442185d100423c4c309836f0bea1ce42f6801502b200ca00acf13016600940fe8fc70856005411f8fa08043002c38f8009000e24d400191191142210c2fa80250bda179c000873903ca07dc0fc802106de003c322803500d22f8473680950752378201ac0090bea00944b8800b0e3e00240038935000644642fa80250002)) (q (ReplayFast.packedGroup 2 0xc8ae8d50800b002c02485cd001a00040178011003a00ac1f78125021e010401982df101a22840fc801f106e205416a808e80030024005802f0002001c0128253001e0fa402180051df607b40f891c700c23e82007c3b300aa3bbc0f681f1238e018401940078016001c94580490b9a00bc000800f03d2) (q (ReplayFast.packedGroup 1 0x14005800100061334ac281bb038a098c0118fa0800b0004266876d0c5d000e2e485d129be000a000c005001a000400580090bce2efc5bc879f1152) (ReplayFast.packedGroup 0 0xb400480010bae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31906 : (runProg 6 (evenMask 217) (s31906,get4 s31906 0) p31906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31906 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z702 78),Z4936,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1559 32),Z5723,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2417 47),Z6913,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u68 Z167 68),Z3835,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z908 86),Z5194,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1803,Z6042,Z1803,Z1803⟩,⟨(R Z2716 u124 124),Z7200,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4244 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1129,Z5339,Z1129,Z1129⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,⟨(R u121 Z2932 121),(R Z7467 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4418,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,(R (R Z5496 u91 91) u124 124),Z1337,Z1337⟩,⟨(R u47 Z2194 47),Z6586,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3206 u118 118),(R Z7747 u64 64),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u47 Z718 47),(R Z4958 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R Z1603 u96 96),Z5794,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z968 u91 91),Z5223,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1836 4),Z6110,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),Z7255,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4291,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1169,Z5388,Z1169,Z1169⟩,⟨(R Z2028 u111 111),Z6386,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2948 57),(R Z7538 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4552,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1399 32),Z5533,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2242,Z6658,Z2242,Z2242⟩,⟨Z3325,(R Z7793 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3635,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z745,Z4994,Z745,Z745⟩,⟨Z1659,(R Z5835 u124 124),Z1659,Z1659⟩,⟨(R Z2609 u118 118),(R Z7030 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4068,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u68 Z1006 68),(R Z5265 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6170,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7349,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4324 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u120 (R u86 Z1224 86) 120),(R Z5423 u91 91),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u57 Z2099 57),Z6454,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3010 57),(R Z7642 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4644,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1469,Z5564,Z1469,Z1469⟩,⟨(R Z2344 u111 111),Z6738,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3762,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u1 Z823 1),(R Z5026 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5978,Z1744,Z1744⟩,⟨Z2665,Z7131,Z2665,Z2665⟩⟩,⟨⟨Z322,Z4190,Z322,Z322⟩,⟨(R u117 Z1067 117),(R Z5315 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,Z6238,Z1945,Z1945⟩,⟨(R u120 (R Z2906 u118 118) 120),Z7434,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨Z1302,(R Z5459 u91 91),Z1302,Z1302⟩,⟨(R u106 Z2173 106),(R Z6529 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7700,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4724 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1504 32),(R Z5677 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2394 78),Z6831,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z706,Z4941,Z706,Z706⟩,⟨(R u32 Z1563 32),(R Z5729 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u47 Z2421 47),Z6923,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3854,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z926,Z5206,Z926,Z926⟩,⟨Z1814,Z6058,Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R Z7226 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4252,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1136,(R Z5360 u124 124),Z1136,Z1136⟩,⟨(R u47 Z1995 47),Z6334,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2936 121),Z7474,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4490,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,(R Z5502 u91 91),Z1346,Z1346⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,⟨(R Z3233 u64 64),Z7755,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z722,(R Z4965 u91 91),Z722,Z722⟩,⟨(R u32 Z1611 32),Z5806,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6983,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z976 4),Z5229,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z6126,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z7264 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4303 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1178,Z5395,Z1178,Z1178⟩,⟨(R u48 Z2041 48),Z6406,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2955 57),(R Z7577 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u32 Z1407 32),(R Z5539 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2261 48),(R Z6672 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R Z7829 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z755 u111 111),Z5000,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1692 65),Z5856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7081 u64 64),Z2620,Z2620⟩⟩,⟨⟨Z289,Z4091,Z289,Z289⟩,⟨(R u68 Z1013 68),Z5283,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z6186,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),Z7365,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4339 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1245 57),(R Z5429 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6478,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3014 57),(R Z7666 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z638,(R Z4682 u124 124),Z638,Z638⟩,⟨Z1473,Z5575,Z1473,Z1473⟩,⟨Z2348,(R Z6778 u64 64),Z2348,Z2348⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u65 Z851 65),(R Z5033 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1755 106),Z5994,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,(R Z7144 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z329,Z4200,Z329,Z329⟩,⟨(R u86 Z1105 86),(R Z5321 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1950,Z6262,Z1950,Z1950⟩,⟨(R u120 (R Z2911 u118 118) 120),Z7439,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨Z518,Z4390,Z518,Z518⟩,⟨Z1312,(R Z5473 u91 91),Z1312,Z1312⟩,⟨(R u106 Z2177 106),Z6538,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7711 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4729,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),(R Z5684 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z6847 u64 64),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z710,Z4947,Z710,Z710⟩,⟨Z1571,Z5741,Z1571,Z1571⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6936,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩⟩,⟨⟨Z175,Z3861,Z175,Z175⟩,⟨Z938,(R Z5211 u91 91),Z938,Z938⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z7239,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4260,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1151,Z5365,Z1151,Z1151⟩,⟨Z2010,Z6350,Z2010,Z2010⟩,⟨(R u121 Z2940 121),(R Z7482 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1363,Z5521,Z1363,Z1363⟩,⟨Z2230,Z6622,Z2230,Z2230⟩,⟨(R Z3260 u111 111),(R Z7765 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z732,Z4971,Z732,Z732⟩,⟨(R u32 Z1618 32),(R Z5815 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2560,Z6992,Z2560,Z2560⟩⟩,⟨⟨Z225,Z3886,Z225,Z225⟩,⟨(R u4 Z984 4),Z5234,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6140,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R Z7289 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4309,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨(R u120 Z2062 120),Z6422,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7588,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z622 u14 14),Z4618,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5553,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6688 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3353,(R Z7845 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z766 32),Z5006,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1706,(R Z5872 u124 124),Z1706,Z1706⟩,⟨Z2639,Z7108,Z2639,Z2639⟩⟩,⟨⟨Z302,Z4099,Z302,Z302⟩,⟨(R u53 Z1038 53),Z5291,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6206,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2847 117),(R Z7394 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4360 u91 91) u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),(R Z5446 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6494,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7684 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z651,Z4692,Z651,Z651⟩,⟨Z1485,Z5580,Z1485,Z1485⟩,⟨(R u48 Z2362 48),Z6787,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3797,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z885 u22 22),(R Z5044 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1777,Z6010,Z1777,Z1777⟩,⟨Z2690,Z7173,Z2690,Z2690⟩⟩,⟨⟨Z334,Z4217,Z334,Z334⟩,⟨(R u86 Z1114 86),(R Z5326 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1963,Z6278,Z1963,Z1963⟩,⟨(R u57 Z2918 57),Z7447,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z541,Z4402,Z541,Z541⟩,⟨Z1317,(R Z5479 u91 91),Z1317,Z1317⟩,⟨(R u106 Z2183 106),Z6562,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3158,Z7719,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z694 78),Z4921,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1545 78),Z5696,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z6880 u64 64),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u47 Z714 47),(R Z4952 u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1599,Z5752,Z1599,Z1599⟩,⟨(R u48 Z2467 48),(R Z6945 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z182 1),Z3868,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z956,(R Z5217 u91 91),Z956,Z956⟩,⟨(R u4 Z1828 4),Z6086,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z7247 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z4280,Z387,Z387⟩,⟨Z1162,Z5382,Z1162,Z1162⟩,⟨(R Z2024 u111 111),Z6366,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7511 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4542 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,Z5527,Z1367,Z1367⟩,⟨(R Z2238 u111 111),Z6634,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7782,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z737,Z4977,Z737,Z737⟩,⟨(R (R u32 Z1629 32) u64 64),Z5826,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2585,(R Z7015 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4060,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u4 Z990 4),Z5256,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z6154,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),(R Z7306 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4314 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5417,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R Z2078 u112 112),Z6434,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3000 57),(R Z7617 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4628,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5558,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2308 47),(R Z6710 u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z785 78),Z5011,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨Z2660,Z7126,Z2660,Z2660⟩⟩,⟨⟨Z307,Z4113,Z307,Z307⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5310 u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1935,Z6218,Z1935,Z1935⟩,⟨(R u120 Z2902 120),(R Z7422 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4366 u91 91),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1282 u91 91),(R Z5453 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2164 106),Z6510,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3074 u64 64),Z7693,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4704,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1498,Z5655,Z1498,Z1498⟩,⟨(R u78 Z2383 78),Z6819,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z897 86),(R Z5054 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1789,(R Z6028 u64 64),Z1789,Z1789⟩,⟨(R u120 Z2698 120),Z7192,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4224,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5332,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R Z1973 u118 118),Z6302,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2927 57),Z7457,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R Z4411 u124 124),Z546,Z546⟩,⟨Z1328,(R (R Z5485 u91 91) u124 124),Z1328,Z1328⟩,⟨(R u106 Z2187 106),Z6574,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3182 u64 64),(R Z7726 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4928,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1555 32),Z5707,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2413 47),Z6906,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z703 78),(R Z4937 u91 91),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1560 32),Z5724,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2418 47),Z6915,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u68 Z168 68),Z3837,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z914,Z5199,Z914,Z914⟩,⟨Z1805,Z6046,Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z7201 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4246,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1132,Z5354,Z1132,Z1132⟩,⟨(R u47 Z1982 47),Z6322,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2933 121),Z7470,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4420,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,(R Z5497 u91 91),Z1338,Z1338⟩,⟨(R u47 Z2196 47),Z6594,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3208 u118 118),Z7749,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3581,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z719,(R Z4960 u91 91),Z719,Z719⟩,⟨(R (R Z1604 u91 91) u96 96),Z5795,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6972,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z969 u91 91),Z5224,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1837 4),Z6114,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z7256 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1172,Z5389,Z1172,Z1172⟩,⟨(R Z2029 u111 111),Z6394,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2950 57),Z7567,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z595,Z4592,Z595,Z595⟩,⟨(R u32 Z1400 32),Z5534,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u48 Z2248 48),Z6660,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3327,(R Z7814 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z748,Z4996,Z748,Z748⟩,⟨(R u1 Z1663 1),(R Z5836 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z7033 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u86 Z270 86),Z4080,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u68 Z1008 68),Z5266,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),Z6174,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7352 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4328 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1235,(R Z5425 u91 91),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6462,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),Z7643,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4646,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1470,Z5565,Z1470,Z1470⟩,⟨(R Z2345 u111 111),(R Z6747 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u65 Z840 65),Z5027,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1746 106),Z5982,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,Z7135,Z2666,Z2666⟩⟩,⟨⟨Z323,(R Z4195 u91 91),Z323,Z323⟩,⟨(R u117 Z1069 117),(R Z5316 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1946,Z6242,Z1946,Z1946⟩,⟨(R u120 (R Z2907 u118 118) 120),Z7435,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨Z514,Z4380,Z514,Z514⟩,⟨Z1305,(R (R Z5461 u91 91) u124 124),Z1305,Z1305⟩,⟨(R u106 Z2174 106),(R Z6530 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7701,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4726 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1507,Z5678,Z1507,Z1507⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6833,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z707,Z4943,Z707,Z707⟩,⟨Z1564,Z5730,Z1564,Z1564⟩,⟨(R u48 (R u47 Z2455 47) 48),(R Z6931 u64 64),(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3858,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z928,Z5207,Z928,Z928⟩,⟨Z1815,Z6062,Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z7228,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4254 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1137,Z5361,Z1137,Z1137⟩,⟨Z2000,Z6342,Z2000,Z2000⟩,⟨(R u121 Z2937 121),Z7475,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4502 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,(R (R Z5506 u91 91) u124 124),Z1347,Z1347⟩,⟨Z2219,Z6606,Z2219,Z2219⟩,⟨Z3244,(R Z7758 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u47 Z723 47),Z4967,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u32 Z1612 32),(R Z5808 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6984,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z978 4),Z5230,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6130,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7277 u64 64),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4304 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1179,Z5396,Z1179,Z1179⟩,⟨(R u48 Z2045 48),Z6410,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2977 121),Z7583,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z619,(R Z4612 u124 124),Z619,Z619⟩,⟨(R u32 Z1412 32),Z5540,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2266 u42 42),Z6674,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3341,Z7833,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨(R Z756 u111 111),Z5001,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1698 65),Z5862,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7084,Z2623,Z2623⟩⟩,⟨⟨Z290,Z4092,Z290,Z290⟩,⟨(R u68 Z1015 68),Z5284,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z6190,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),Z7366,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4340 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1248 57),(R Z5430 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6486,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3015 57),(R Z7672 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z639,(R Z4683 u124 124),Z639,Z639⟩,⟨Z1474,Z5576,Z1474,Z1474⟩,⟨(R u48 Z2350 48),Z6779,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z859,Z5034,Z859,Z859⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨Z2680,(R Z7151 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z330,Z4206,Z330,Z330⟩,⟨(R u86 Z1108 86),(R Z5322 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1951,Z6266,Z1951,Z1951⟩,⟨(R u57 Z2914 57),Z7440,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z526,Z4391,Z526,Z526⟩,⟨Z1313,(R Z5475 u91 91),Z1313,Z1313⟩,⟨(R u106 Z2178 106),Z6542,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7713,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4730,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5685,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6852,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z711,(R Z4949 u124 124),Z711,Z711⟩,⟨Z1593,Z5745,Z1593,Z1593⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6941,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3862,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z940,(R Z5213 u91 91),Z940,Z940⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z7241,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4266,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1158,Z5368,Z1158,Z1158⟩,⟨Z2013,Z6354,Z2013,Z2013⟩,⟨(R u121 Z2941 121),(R Z7485 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4524,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1364,Z5523,Z1364,Z1364⟩,⟨Z2235,(R Z6626 u64 64),Z2235,Z2235⟩,⟨(R Z3261 u111 111),(R Z7768 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z733,Z4973,Z733,Z733⟩,⟨(R u32 Z1620 32),Z5816,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2576,(R Z7000 u64 64),Z2576,Z2576⟩⟩,⟨⟨Z228,Z3966,Z228,Z228⟩,⟨(R u4 Z986 4),Z5249,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6142,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,(R Z7292 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),Z4310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1187 32),Z5411,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u120 Z2066 120),Z6426,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2981 121),Z7593,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4619,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5554,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2295,Z6694,Z2295,Z2295⟩,⟨Z3355,(R Z7851 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u48 (R u32 Z768 32) 48),Z5007,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1712,Z5895,Z1712,Z1712⟩,⟨Z2646,(R Z7117 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z303,Z4100,Z303,Z303⟩,⟨(R u53 Z1043 53),Z5298,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),Z6210,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2848 117),Z7400,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4362 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),(R Z5448 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6498,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3062,(R Z7687 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u78 Z679 78),(R Z4699 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1495,(R Z5584 u124 124),Z1495,Z1495⟩,⟨(R u106 Z2379 106),(R Z6792 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z887 u22 22),Z5045,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1782,Z6014,Z1782,Z1782⟩,⟨(R Z2691 u56 56),Z7179,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z335 4),Z4219,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u86 Z1116 86),Z5328,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1965,(R Z6292 u64 64),Z1965,Z1965⟩,⟨(R u57 Z2920 57),Z7448,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4404,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1322,(R Z5480 u91 91),Z1322,Z1322⟩,⟨(R u106 Z2184 106),(R Z6566 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3179 u64 64),(R Z7722 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4922 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5700,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z6900 u64 64),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u47 Z715 47),(R Z4954 u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5790,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u48 Z2469 48),Z6948,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z964 u91 91),(R (R Z5219 u91 91) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),Z6094,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z7249,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4282,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1163,Z5384,Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z6370,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2945 121),Z7520,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4543 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,(R Z5529 u124 124),Z1394,Z1394⟩,⟨Z2239,Z6638,Z2239,Z2239⟩,⟨Z3317,(R Z7786 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3619,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z739,Z4978,Z739,Z739⟩,⟨(R (R u32 Z1630 32) u64 64),Z5827,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2602,(R Z7021 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4061 u91 91),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u68 Z999 68),Z5259,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨(R u53 Z2820 53),(R Z7342 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4315 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1215 120),(R Z5419 u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u57 Z3001 57),(R Z7629 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4632,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5560,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2320,Z6717,Z2320,Z2320⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z786 78),Z5021,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1736 u42 42),Z5966,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,(R Z7127 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z316,Z4116,Z316,Z316⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5311 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨(R u120 Z2903 120),Z7423,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z493,(R Z4367 u91 91),Z493,Z493⟩,⟨Z1288,(R Z5455 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2167 106),Z6512,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3075 u64 64),(R Z7696 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4706,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1499,Z5661,Z1499,Z1499⟩,⟨(R u78 Z2384 78),Z6823,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z899,(R Z5055 u124 124),Z899,Z899⟩,⟨Z1790,Z6030,Z1790,Z1790⟩,⟨(R u120 Z2699 120),Z7193,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4230,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5335,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R Z1974 u118 118),Z6306,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2928 57),(R Z7460 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4412 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R Z5486 u91 91),Z1329,Z1329⟩,⟨(R u106 Z2188 106),Z6578,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3183,(R Z7729 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z699 78),Z4932,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1556 32),Z5717,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u47 Z2414 47),Z6907,(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u78 Z704 78),Z4938,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1561 32),Z5726,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2419 47),(R Z6916 u64 64),(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3840,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z917,Z5200,Z917,Z917⟩,⟨Z1808,Z6050,Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z7205,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4248,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1134,Z5355,Z1134,Z1134⟩,⟨Z1984,Z6326,Z1984,Z1984⟩,⟨(R u121 Z2934 121),Z7472,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4480,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R Z5498 u91 91),Z1339,Z1339⟩,⟨Z2198,(R Z6598 u64 64),Z2198,Z2198⟩,⟨(R Z3209 u118 118),(R Z7753 u64 64),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3585,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u47 Z720 47),(R (R Z4963 u91 91) u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u32 Z1607 32),(R Z5804 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z970,Z5226,Z970,Z970⟩,⟨(R u4 Z1838 4),Z6118,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),Z7260,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4296,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1176,Z5392,Z1176,Z1176⟩,⟨Z2030,(R Z6398 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2951 57),Z7568,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4598,Z599,Z599⟩,⟨(R u32 Z1401 32),Z5536,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2250,Z6666,Z2250,Z2250⟩,⟨Z3331,(R Z7822 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z753 u111 111),Z4997,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1668 1),Z5837,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2611 u118 118),(R Z7036 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4088,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u68 Z1010 68),Z5277,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z6178,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7361 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4336 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1239 57),(R Z5426 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6470,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3012 57),(R Z7651 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4648,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1471,Z5572,Z1471,Z1471⟩,⟨Z2346,(R Z6763 u64 64),Z2346,Z2346⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u65 Z845 65),Z5028,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1749 106),Z5986,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2668,(R Z7136 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z327,(R Z4196 u91 91),Z327,Z327⟩,⟨(R u86 Z1103 86),(R Z5318 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1948,Z6254,Z1948,Z1948⟩,⟨(R u120 (R Z2908 u118 118) 120),Z7436,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨Z515,Z4388,Z515,Z515⟩,⟨Z1310,(R Z5462 u91 91),Z1310,Z1310⟩,⟨(R u106 Z2175 106),(R Z6532 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4727 u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1513 32),Z5679,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6837,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z708,Z4944,Z708,Z708⟩,⟨Z1566,Z5731,Z1566,Z1566⟩,⟨(R u48 (R u47 Z2456 47) 48),Z6932,(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3859,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z932,(R Z5208 u91 91),Z932,Z932⟩,⟨Z1816,Z6066,Z1816,Z1816⟩,⟨(R u53 Z2726 53),(R Z7237 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4256 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1143,Z5362,Z1143,Z1143⟩,⟨Z2004,(R Z6346 u64 64),Z2004,Z2004⟩,⟨(R u121 Z2938 121),(R Z7478 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4508,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R (R Z5507 u91 91) u124 124),Z1349,Z1349⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,⟨Z3246,Z7759,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u47 Z724 47),Z4968,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u32 Z1614 32),Z5809,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6990,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z980 4),(R Z5232 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6137,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z7279,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1180,(R Z5405 u124 124),Z1180,Z1180⟩,⟨(R Z2053 u56 56),Z6414,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7586,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4616,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1413 32),Z5541,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u106 Z2270 106),Z6682,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3351,(R Z7836 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z757 u111 111),Z5003,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1700 65),(R Z5866 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z7085,Z2634,Z2634⟩⟩,⟨⟨Z296,Z4097,Z296,Z296⟩,⟨(R u68 Z1016 68),(R Z5289 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1911 117),Z6194,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2845 117),(R Z7369 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4346 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1250 57),(R Z5443 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2121 121),(R Z6490 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3036 121),(R Z7677 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z640,Z4686,Z640,Z640⟩,⟨Z1475,(R Z5578 u124 124),Z1475,Z1475⟩,⟨(R u48 Z2351 48),Z6781,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z864,Z5035,Z864,Z864⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨Z2681,(R Z7166 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z332,Z4208,Z332,Z332⟩,⟨(R u86 Z1110 86),(R (R Z5324 u91 91) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1957,Z6270,Z1957,Z1957⟩,⟨(R u57 Z2916 57),Z7442,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z532,Z4392,Z532,Z532⟩,⟨Z1315,(R Z5476 u91 91),Z1315,Z1315⟩,⟨(R u106 Z2180 106),Z6546,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7717 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4731,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),Z5686,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z6855 u64 64),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u47 Z712 47),Z4950,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1594,(R Z5750 u124 124),Z1594,Z1594⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6942,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3864,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z941,(R Z5214 u91 91),Z941,Z941⟩,⟨(R u4 Z1825 4),Z6080,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z7243,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4268,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1160,(R Z5370 u124 124),Z1160,Z1160⟩,⟨Z2016,Z6358,Z2016,Z2016⟩,⟨(R u121 Z2942 121),Z7501,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4530,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1365,Z5524,Z1365,Z1365⟩,⟨(R Z2236 u111 111),(R Z6628 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3263 u111 111),Z7778,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z734,Z4974,Z734,Z734⟩,⟨(R u32 Z1623 32),Z5823,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2581,Z7005,Z2581,Z2581⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3970,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u4 Z987 4),Z5250,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6146,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),Z7296,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4311,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5415 u124 124),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u120 Z2068 120),Z6428,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7596 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4620,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5556 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2299 47),(R Z6698 u64 64),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z5009 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1724,Z5954,Z1724,Z1724⟩,⟨Z2649,Z7119,Z2649,Z2649⟩⟩,⟨⟨Z304,Z4104,Z304,Z304⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5301,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1919,Z6212,Z1919,Z1919⟩,⟨(R u120 Z2893 120),Z7412,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4364 u91 91),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1279 121),(R (R Z5451 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6502,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3072,Z7688,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z680 78),(R Z4700 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1496,(R Z5585 u124 124),Z1496,Z1496⟩,⟨(R u106 Z2380 106),(R Z6805 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z888,Z5046,Z888,Z888⟩,⟨Z1787,Z6022,Z1787,Z1787⟩,⟨(R u120 Z2693 120),(R Z7187 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4220,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1119 86),Z5329,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1968,Z6294,Z1968,Z1968⟩,⟨(R u57 Z2921 57),Z7449,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4409 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1325,(R Z5482 u91 91),Z1325,Z1325⟩,⟨(R u106 Z2185 106),(R Z6568 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3180 u64 64),Z7723,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4923,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,(R Z5705 u124 124),Z1553,Z1553⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6901,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z716,(R Z4955 u91 91),Z716,Z716⟩,⟨(R (R Z1601 u91 91) u96 96),Z5791,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u48 Z2472 48),(R Z6958 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z192 1),Z3874,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z966,(R Z5220 u91 91),Z966,Z966⟩,⟨(R u4 Z1833 4),(R Z6098 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z7250,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4284,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1164,Z5385,Z1164,Z1164⟩,⟨Z2026,Z6374,Z2026,Z2026⟩,⟨Z2946,Z7527,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R Z4544 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),Z5530,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2240 u111 111),Z6646,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3319,Z7787,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z742,Z4991,Z742,Z742⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5829 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2607 u118 118),Z7023,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4063 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u68 Z1002 68),Z5260,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z6166 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),Z7343,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z436,(R Z4316 u91 91),Z436,Z436⟩,⟨(R u120 Z1218 120),(R Z5420 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u57 Z2095 57),(R Z6446 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R Z7632 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4638 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨Z2330,Z6721,Z2330,Z2330⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3739,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z5023,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1738 u42 42),Z5970,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2662,Z7128,Z2662,Z2662⟩⟩,⟨⟨Z317,Z4118,Z317,Z317⟩,⟨(R u117 Z1064 117),Z5312,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,(R Z6232 u64 64),Z1939,Z1939⟩,⟨(R u120 Z2904 120),Z7428,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z499,(R Z4368 u91 91),Z499,Z499⟩,⟨Z1299,(R Z5456 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2169 106),Z6518,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3077 u64 64),Z7698,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4708,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1500,Z5672,Z1500,Z1500⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6828 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z901 86),Z5056,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1799,Z6034,Z1799,Z1799⟩,⟨(R u120 Z2704 120),Z7197,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4234,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5337 u124 124),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z1975 u118 118),Z6310,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2929 57),Z7461,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4414,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,(R Z5487 u91 91),Z1335,Z1335⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,⟨Z3200,Z7737,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z700 78),(R Z4934 u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1557 32),Z5719,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2415 47),Z6908,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z705,Z4940,Z705,Z705⟩,⟨(R u32 Z1562 32),Z5727,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2420 47),Z6917,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3841,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z922,(R Z5205 u124 124),Z922,Z922⟩,⟨Z1813,Z6054,Z1813,Z1813⟩,⟨(R u53 Z2723 53),Z7217,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4250,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,Z5357,Z1135,Z1135⟩,⟨(R u47 Z1986 47),Z6330,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2935 121),(R Z7473 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4484,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,(R Z5501 u91 91),Z1340,Z1340⟩,⟨(R u47 Z2207 47),(R Z6600 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3211,Z7754,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u47 Z721 47),(R Z4964 u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u32 Z1609 32),Z5805,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6982,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z973 4),Z5227,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z6122,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z7261,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4302 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1177,(R Z5394 u124 124),Z1177,Z1177⟩,⟨(R u48 Z2032 48),Z6402,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2953 57),Z7576,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z615,Z4600,Z615,Z615⟩,⟨(R u32 Z1406 32),Z5537,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2259 48),(R Z6670 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R Z7826 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z754 u111 111),(R Z4999 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z7071,Z2613,Z2613⟩⟩,⟨⟨Z281,Z4089,Z281,Z281⟩,⟨(R u68 Z1012 68),(R Z5282 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z6182,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7363,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4337 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u57 Z1242 57),(R (R Z5428 u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6474,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3013 57),(R Z7659 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z637,Z4674,Z637,Z637⟩,⟨Z1472,(R Z5574 u124 124),Z1472,Z1472⟩,⟨(R Z2347 u111 111),Z6767,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u65 Z849 65),Z5030,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),Z5990,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2674,Z7141,Z2674,Z2674⟩⟩,⟨⟨Z328,Z4198,Z328,Z328⟩,⟨(R u86 Z1104 86),(R Z5319 u91 91),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1949,Z6258,Z1949,Z1949⟩,⟨(R u120 (R Z2909 u118 118) 120),Z7438,(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨Z517,Z4389,Z517,Z517⟩,⟨Z1311,(R Z5463 u91 91),Z1311,Z1311⟩,⟨(R u106 Z2176 106),Z6534,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7710,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4728 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 Z1531 86),Z5681,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z6838 u64 64),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u47 Z709 47),Z4946,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1568,Z5738,Z1568,Z1568⟩,⟨(R u48 (R u47 Z2458 47) 48),Z6935,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3860,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z935,(R Z5210 u91 91),Z935,Z935⟩,⟨Z1817,Z6070,Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z7238,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1146,Z5364,Z1146,Z1146⟩,⟨Z2007,(R Z6348 u64 64),Z2007,Z2007⟩,⟨(R u121 Z2939 121),Z7479,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4512,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,(R Z5508 u91 91),Z1358,Z1358⟩,⟨Z2225,Z6614,Z2225,Z2225⟩,⟨(R Z3258 u111 111),(R Z7762 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u47 Z725 47),Z4970,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u32 Z1617 32),(R Z5814 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z982 4),Z5233,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z6138,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R Z7286 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1181,Z5406,Z1181,Z1181⟩,⟨(R u120 Z2059 120),Z6418,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2979 121),(R Z7587 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4617,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1418,Z5551,Z1418,Z1418⟩,⟨(R u106 Z2272 106),(R Z6686 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3352,(R Z7839 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z758,Z5004,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5868,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z7097,Z2635,Z2635⟩⟩,⟨⟨Z301,Z4098,Z301,Z301⟩,⟨Z1023,Z5290,Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z6202,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2846 117),(R Z7391 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4359 u91 91) u124 124),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 Z1268 121),(R Z5445 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z6492 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),(R Z7681 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z641,Z4690,Z641,Z641⟩,⟨Z1476,Z5579,Z1476,Z1476⟩,⟨Z2356,Z6782,Z2356,Z2356⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3794,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z879,Z5042,Z879,Z879⟩,⟨Z1771,Z6006,Z1771,Z1771⟩,⟨(R Z2689 u56 56),(R Z7169 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z333,Z4210,Z333,Z333⟩,⟨(R u86 Z1113 86),(R Z5325 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1961,Z6272,Z1961,Z1961⟩,⟨(R u57 Z2917 57),(R Z7443 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4398,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1316,(R (R Z5478 u91 91) u124 124),Z1316,Z1316⟩,⟨(R u106 Z2182 106),Z6548,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7718,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4732,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5695 u124 124),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z6877 u64 64),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z713,Z4951,Z713,Z713⟩,⟨Z1595,(R Z5751 u124 124),Z1595,Z1595⟩,⟨(R u48 Z2465 48),Z6944,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3866,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z942,(R Z5216 u91 91),Z942,Z942⟩,⟨(R u4 Z1827 4),Z6082,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z7244,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4270,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1161,Z5371,Z1161,Z1161⟩,⟨Z2022,Z6362,Z2022,Z2022⟩,⟨(R u121 Z2943 121),Z7510,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4536,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1366,Z5526,Z1366,Z1366⟩,⟨(R Z2237 u111 111),Z6630,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u120 Z3292 120),(R Z7781 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z736,(R Z4976 u124 124),Z736,Z736⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5825 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2582,(R Z7008 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R Z250 u14 14),Z4056,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u4 Z989 4),(R Z5255 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z6149,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),Z7298,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4312,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u86 Z1211 86),(R Z5416 u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u120 Z2072 120),Z6430,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2999,(R Z7604 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z627 78),Z4626,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5557,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2302,(R Z6700 u64 64),Z2302,Z2302⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u48 (R u32 Z778 32) 48),Z5010,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1734 u42 42),Z5958,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z7120,Z2659,Z2659⟩⟩,⟨⟨Z306,(R Z4112 u124 124),Z306,Z306⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5306,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1924,Z6214,Z1924,Z1924⟩,⟨(R u120 Z2895 120),Z7414,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4365 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1280 121),(R Z5452 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2163 106),Z6506,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3073 u64 64),Z7691,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4702,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1497,Z5586,Z1497,Z1497⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6817 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z895 86),Z5049,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1788,(R Z6026 u64 64),Z1788,Z1788⟩,⟨Z2696,Z7191,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z340 4),Z4222,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5331,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R Z1971 u118 118),Z6298,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2922 57),(R Z7452 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4410 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1326,(R Z5483 u91 91),Z1326,Z1326⟩,⟨(R u106 Z2186 106),Z6570,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3181 u64 64),Z7725,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4925,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1554 32),(R Z5706 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2412 47),Z6902,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z717,(R Z4957 u91 91),Z717,Z717⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5793 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6961,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z967 u91 91),(R Z5221 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),(R Z6100 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z7252,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4290,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1165,(R Z5387 u124 124),Z1165,Z1165⟩,⟨(R Z2027 u111 111),Z6378,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7530 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4548,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1398,Z5531,Z1398,Z1398⟩,⟨(R Z2241 u111 111),Z6654,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3323,(R Z7790 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z743,Z4993,Z743,Z743⟩,⟨(R (R u32 Z1632 32) u64 64),Z5830,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2608 u118 118),(R Z7026 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4064 u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u68 Z1004 68),Z5263,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z6168 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),Z7344,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z440,(R Z4322 u91 91),Z440,Z440⟩,⟨(R u120 (R u86 Z1221 86) 120),(R Z5422 u91 91),(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨(R u57 Z2097 57),Z6450,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3003 57),Z7641,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4642,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1450,(R Z5563 u124 124),Z1450,Z1450⟩,⟨(R Z2342 u111 111),(R Z6730 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u1 Z814 1),Z5024,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),Z5974,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2663,Z7129,Z2663,Z2663⟩⟩,⟨⟨Z321,Z4120,Z321,Z321⟩,⟨(R u117 Z1065 117),(R Z5313 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,Z6234,Z1942,Z1942⟩,⟨(R u120 Z2905 120),(R Z7433 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z505,Z4374,Z505,Z505⟩,⟨Z1300,(R Z5458 u91 91),Z1300,Z1300⟩,⟨(R u106 Z2171 106),Z6526,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3078 u64 64),Z7699,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4722 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1501 32),Z5674,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6829,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z903 86),(R Z5193 u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1802,Z6038,Z1802,Z1802⟩,⟨(R u120 Z2705 120),Z7198,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4242 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u86 Z1128 86) u118 118),Z5338,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R Z1976 u118 118),Z6314,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2930 121),Z7466,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4416,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R Z5494 u91 91),Z1336,Z1336⟩,⟨Z2193,Z6582,Z2193,Z2193⟩,⟨(R Z3205 u118 118),(R Z7740 u64 64),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u78 Z701 78),Z4935,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1558 32),(R Z5722 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2416 47),Z6912,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31906 ok31906)
