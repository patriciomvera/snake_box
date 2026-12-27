import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s23693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263641554998) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 9298185928430976794668) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192721) (lf 1022438071625023508) (lf 62128917192721) (lf 62128917192721)) (lf 1007675)) (node (node (lf 1384601) (lf 138546787303429) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 98961281613876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1876195) (lf 1022438075651555408) (lf 1876195) (lf 1876195)) (lf 3244337)) (node (node (lf 12013723795) (lf 98961281417244) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 102263037722682) (lf 66524279136297) (lf 66524279136297)) (node (lf 893003) (lf 7674674275065304383502) (lf 893003) (lf 893003)) (lf 3408241)) (node (node (lf 51129237020685) (lf 1080990361923141660) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834058006599) (lf 138546921832526) (lf 47834058006599) (lf 47834058006599)) (node (lf 958563) (lf 120957017227296) (lf 958563) (lf 958563)) (lf 136347495137287))) (node (node (node (lf 1138823) (lf 138547525812278) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 810743598894448686) (lf 15637881001) (lf 15637881001)) (node (lf 16443449493) (lf 1022438072027676698) (lf 16443449493) (lf 16443449493)) (lf 3416479)) (node (node (lf 7453250302387237781643) (lf 1117018059967332359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 1035926878798266420) (lf 11879702697) (lf 11879702697)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 1677910037) (lf 136347495350300) (lf 1677910037) (lf 1677910037)) (node (lf 104466155454634) (lf 1135009369001033786) (lf 104466155454634) (lf 104466155454634)) (node (lf 1071986468854513834) (lf 6493992585651732906004) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3416479)) (node (node (lf 1237135) (lf 8412499018511429255212) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 138546921832544) (lf 7047028807) (lf 7047028807)) (node (lf 8121131109) (lf 7674701309857208188966) (lf 8121131109) (lf 8121131109)) (lf 94566926090284))) (node (node (node (lf 1155205) (lf 1135009369605242938) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 95663283601454) (lf 1417261) (lf 1417261)) (node (lf 53332287348809) (lf 1044959919126413348) (lf 53332287348809) (lf 53332287348809)) (lf 3293455)) (node (node (lf 11745239183) (lf 138547391611004) (lf 11745239183) (lf 11745239183)) (node (lf 12550824099) (lf 6443073590) (lf 12550824099) (lf 12550824099)) (node (lf 66528037642341) (lf 6789140486433576091660) (lf 66528037642341) (lf 66528037642341)) (lf 3162451)) (node (node (lf 14563877013) (lf 125351037075484) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 1135009369135480890) (lf 1564735) (lf 1564735)) (node (lf 15906676909) (lf 96767089967126) (lf 15906676909) (lf 15906676909)) (lf 94567060045852)) (node (node (lf 87650737709102135901454371) (lf 94564442882092) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638143177) (lf 1022398488668962828) (lf 15638143177) (lf 15638143177)) (node (lf 8523817079) (lf 8117459209618201296958) (lf 8523817079) (lf 8523817079)) (lf 837765192095219717))) (node (node (node (lf 335889) (lf 8926511180) (lf 335889) (lf 335889)) (node (lf 1062946280693858444) (lf 1035923580263383086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332555702301) (lf 936849884207251512) (lf 53332555702301) (lf 53332555702301)) (lf 3244321)) (node (node (lf 10805715085) (lf 810743593928343580) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 125352782102582) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904835915977) (lf 118756651761676) (lf 136904835915977) (lf 136904835915977)) (lf 3375461)) (node (node (lf 18143888236557) (lf 126450683002908) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465954111648) (lf 1135039055815114828) (lf 104465954111648) (lf 104465954111648)) (node (lf 1974385) (lf 120956614574106) (lf 1974385) (lf 1974385)) (lf 9060319260)) (node (node (lf 8412490009117514285188) (lf 1035922479140929580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114897932) (lf 1022399588314824718) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13872496543863466164280) (lf 837768495663366196)))) (node (node (node (node (lf 286727) (lf 8926183478) (lf 286727) (lf 286727)) (node (lf 7046766629) (lf 9150666019036560490540) (lf 7046766629) (lf 7046766629)) (node (lf 16107839688) (lf 1022418280549646358) (lf 16107839688) (lf 16107839688)) (lf 16980541676)) (node (node (lf 1138699) (lf 126452897726560) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 1116991671688069172) (lf 1450033) (lf 1450033)) (node (lf 1876069) (lf 1022438076188426328) (lf 1876069) (lf 1876069)) (lf 3473719)) (node (node (lf 10182728842672787832836) (lf 1035926877187244060) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308765289750265880) (lf 1035930175722340410) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 614443) (lf 107761669537806) (lf 614443) (lf 614443)) (lf 3506545)) (node (node (lf 10805797007) (lf 1117024657037197340) (lf 10805797007) (lf 10805797007)) (node (lf 98531217785703672605851654) (lf 1135039055815114838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 6789194542823244169252) (lf 811059) (lf 811059)) (lf 138546786828295))) (node (node (node (lf 1204363) (lf 102263641702458) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 1135002771930923054) (lf 3959808043) (lf 3959808043)) (node (lf 120960776175764) (lf 1022408385615937568) (lf 120960776175764) (lf 120960776175764)) (lf 3178761)) (node (node (lf 80999653353768227677749252) (lf 1117019159478976517) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833321) (lf 1116991672091082804) (lf 132503030833321) (lf 132503030833321)) (node (lf 108203214782563297027211302) (lf 6051207673089068548108) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743)) (node (node (lf 2214797333) (lf 102259816349724) (lf 2214797333) (lf 2214797333)) (node (lf 855786745484361882) (lf 9150611983537613340730) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7584194637) (lf 6789194534027151147028) (lf 7584194637) (lf 7584194637)) (lf 3359103)) (node (node (lf 1318945) (lf 783720901618548780) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1080989263351119972) (lf 5973352521) (lf 5973352521)) (node (lf 7852564533) (lf 101166881374256) (lf 7852564533) (lf 7852564533)) (lf 94567060471852))) (node (node (node (lf 122887) (lf 8926117964) (lf 122887) (lf 122887)) (node (lf 3288703013) (lf 95663954706478) (lf 3288703013) (lf 3288703013)) (node (lf 66526963769369) (lf 1022421580158320678) (lf 66526963769369) (lf 66526963769369)) (lf 3277077)) (node (node (lf 2214731791) (lf 94561624227868) (lf 2214731791) (lf 2214731791)) (node (lf 3825639461) (lf 138546787237942) (lf 3825639461) (lf 3825639461)) (node (lf 66527500738601) (lf 7010510422517748121612) (lf 66527500738601) (lf 66527500738601)) (lf 3227993)) (node (node (lf 1269787) (lf 138546787221532) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 8456355916) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523751535) (lf 8117423158830949711894) (lf 8523751535) (lf 8523751535)) (lf 95666571690012)) (node (node (lf 12013854883) (lf 837764093791649836) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 1022407284762116108) (lf 1663171) (lf 1663171)) (node (lf 8523800679) (lf 118760007204926) (lf 8523800679) (lf 8523800679)) (lf 95666437718062))) (node (node (node (lf 1106053) (lf 125353251864654) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 1116988373556199470) (lf 26941189316623) (lf 26941189316623)) (node (lf 2072797) (lf 1044959920468590648) (lf 2072797) (lf 2072797)) (lf 3178789)) (node (node (lf 14027071633) (lf 95662746484764) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296204436) (lf 131949851967542) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132506789388457) (lf 81373390077966) (lf 132506789388457) (lf 132506789388457)) (lf 3359079)) (node (node (lf 1946378261) (lf 8456421404) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 6443155534) (lf 5033746499) (lf 5033746499)) (node (lf 13577312605488510795824) (lf 6494001599448057430048) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 5771591685)) (node (node (lf 56628540203047) (lf 1026915279751987244) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920481182758551566) (lf 1022431474152505358) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 136905775325369) (lf 98961281417223)))) (node (node (node (node (lf 548875) (lf 125353251864630) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 1116987274044571692) (lf 11879653543) (lf 11879653543)) (node (lf 131955422724240) (lf 1022438071759241238) (lf 131955422724240) (lf 131955422724240)) (lf 1720444884832141422)) (node (node (lf 5033287691) (lf 138547391594592) (lf 5033287691) (lf 5033287691)) (node (lf 62125695688721) (lf 1135006070466002996) (lf 62125695688721) (lf 62125695688721)) (node (lf 107598678076771388835266596) (lf 15235514460) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113)) (node (node (lf 12147957909) (lf 98964502642716) (lf 12147957909) (lf 12147957909)) (node (lf 16711622837) (lf 1035930175722405946) (lf 16711622837) (lf 16711622837)) (node (lf 1941707) (lf 120955809267726) (lf 1941707) (lf 1941707)) (lf 3408249)) (node (node (lf 1319063) (lf 136347898544156) (lf 1319063) (lf 1319063)) (node (lf 1035937878814244998) (lf 138546921832534) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 7674674287159932289060) (lf 2007267) (lf 2007267)) (lf 8455946247))) (node (node (node (lf 1597587) (lf 102263641866298) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 837765193974366254) (lf 11611234467) (lf 11611234467)) (node (lf 48934106587159) (lf 1022438072430329888) (lf 48934106587159) (lf 48934106587159)) (lf 3293449)) (node (node (lf 79174300680324) (lf 1135039056419192944) (lf 79174300680324) (lf 79174300680324)) (node (lf 16174686353) (lf 102261024309302) (lf 16174686353) (lf 16174686353)) (node (lf 9076870068535266394278) (lf 7674539165976971395084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457357)) (node (node (lf 5972959257) (lf 1035930175722176540) (lf 5972959257) (lf 5972959257)) (node (lf 3959791645) (lf 9150620990736868098106) (lf 3959791645) (lf 3959791645)) (node (lf 7315693613) (lf 104463537258516) (lf 7315693613) (lf 7315693613)) (lf 3473791)) (node (node (lf 10625756950164750401552) (lf 810742496698466348) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027399367) (lf 1080990362862747750) (lf 14027399367) (lf 14027399367)) (node (lf 16712114357) (lf 114361021104176) (lf 16712114357) (lf 16712114357)) (lf 1080958477629521964))) (node (node (node (lf 1171591) (lf 6443073543) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 1135002771931185198) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885001) (lf 1022435873809694758) (lf 16711885001) (lf 16711885001)) (lf 3277079)) (node (node (lf 3288473613) (lf 94563771711516) (lf 3288473613) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 138546787303478) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 108807751456828358694338600) (lf 96766418878476) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277149)) (node (node (lf 12550627475) (lf 125351037091868) (lf 12550627475) (lf 12550627475)) (node (lf 12819308721) (lf 138546787303500) (lf 12819308721) (lf 12819308721)) (node (lf 7449927759) (lf 8117288053041151606810) (lf 7449927759) (lf 7449927759)) (lf 3624108039)) (node (node (lf 88255274378863047984037892) (lf 8855274919476792344620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 120959433146436) (lf 7986798647) (lf 7986798647)) (lf 1026916381478387758))) (node (node (node (lf 1646727) (lf 136348368306254) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 837768491838160948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287299617) (lf 15235268670) (lf 53332287299617) (lf 53332287299617)) (lf 3309861)) (node (node (lf 1812111379) (lf 1035923578652311580) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 102259816497210) (lf 31339772698647) (lf 31339772698647)) (node (lf 136905372803241) (lf 7010483402019495477262) (lf 136905372803241) (lf 136905372803241)) (lf 3539303)) (node (node (lf 6241361947) (lf 136347495694364) (lf 6241361947) (lf 6241361947)) (node (lf 55530505150531) (lf 138546787385422) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789224625) (lf 7674674284960909033504) (lf 132506789224625) (lf 132506789224625)) (lf 9060483100)) (node (node (lf 127005338427555) (lf 1135001672419557420) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843434573) (lf 1022401787740766228) (lf 62127843434573) (lf 62127843434573)) (lf 1121531563521933528) (lf 1035926879268028468)))) (node (node (node (node (lf 1138821) (lf 136348502523958) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 810743596210094126) (lf 12416524453) (lf 12416524453)) (node (lf 14832836805) (lf 1022418280818081818) (lf 14832836805) (lf 14832836805)) (lf 14093884496544902529086)) (node (node (lf 13624254603) (lf 1035953267547095140) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 1135006070466150452) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003074085041039229092) (lf 5682263784414951669772) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178813)) (node (node (lf 10256777027746147745798) (lf 5771804700) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 1026922976333529146) (lf 1531963) (lf 1531963)) (node (lf 1958059) (lf 84672327663636) (lf 1958059) (lf 1958059)) (lf 3187075)) (node (node (lf 1269911) (lf 6862972516317008347180) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 126452293746784) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 120957285662756) (lf 1859763) (lf 1859763)) (lf 810742499852582956))) (node (node (node (lf 106501) (lf 1035930175722176519) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 8855274920576303972398) (lf 12550791339) (lf 12550791339)) (node (lf 12618104419557713788950) (lf 1022418281489170468) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162383)) (node (node (lf 9961448974183116652550) (lf 1135043454465704056) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 1116994970222805046) (lf 3959873587) (lf 3959873587)) (node (lf 1908841) (lf 7674566187574735667212) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 12416393367) (lf 102263037575196) (lf 12416393367) (lf 12416393367)) (node (lf 8389042221) (lf 9298239979323086733370) (lf 8389042221) (lf 8389042221)) (node (lf 16175177957) (lf 84672461881366) (lf 16175177957) (lf 16175177957)) (lf 131950321729543)) (node (node (lf 1319057) (lf 9297969755648862617644) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 1117024657439916144) (lf 14564270277) (lf 14564270277)) (node (lf 2007269) (lf 7674701319752812838968) (lf 2007269) (lf 2007269)) (lf 94566926499884))) (node (node (node (lf 204807) (lf 136348368306252) (lf 204807) (lf 204807)) (node (lf 1062946280693907620) (lf 9150611976940543574062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1810587) (lf 1044959919931719728) (lf 1810587) (lf 1810587)) (lf 3195163)) (node (node (lf 5436219409) (lf 1080958476085461020) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 8456503350) (lf 101716973625493) (lf 101716973625493)) (node (lf 128108608659657) (lf 104463000387596) (lf 128108608659657) (lf 128108608659657)) (lf 3440993)) (node (node (lf 1532059) (lf 138546787237916) (lf 1532059) (lf 1532059)) (node (lf 104465954111648) (lf 8456503372) (lf 104465954111648) (lf 104465954111648)) (node (lf 7449731119) (lf 101165404979226) (lf 7449731119) (lf 7449731119)) (lf 102258473926663)) (node (node (lf 125906229436579) (lf 94563235102764) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344237589254090412032012) (lf 1044959917515800588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2039929) (lf 127557308317776) (lf 2039929) (lf 2039929)) (lf 1135002772535476270))) (node (node (node (lf 1646725) (lf 8926265430) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 8486340042399976734772) (lf 97318524477583) (lf 97318524477583)) (node (lf 827491) (lf 1022438074980466758) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 10134659219) (lf 95665967710236) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1035930175722324026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9150634525732254580904) (lf 90169483231246) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391851)) (node (node (lf 2214830093) (lf 1080989262411497500) (lf 2214830093) (lf 2214830093)) (node (lf 15369543875) (lf 1117024657037197390) (lf 15369543875) (lf 15369543875)) (node (lf 1085498367919390896) (lf 8117423164328507850784) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131950321729564)) (node (node (lf 1035923583082487942) (lf 1116987273641721900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192781) (lf 1022418280415428628) (lf 62128917192781) (lf 62128917192781)) (lf 1121531562716496056) (lf 1135006071070359604))))) (node (node (node (node (node (lf 155653) (lf 8926101558) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 1026915281496997932) (lf 3825541159) (lf 3825541159)) (node (lf 101553310987325458780586000) (lf 1044959918052671508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072701)) (node (node (lf 1646745) (lf 138547525812310) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 1026919677798481972) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1892579) (lf 1044959922079203408) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 12013756563) (lf 98961818288156) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 102260353384506) (lf 66524279136281) (lf 66524279136281)) (node (lf 892971) (lf 101164599672846) (lf 892971) (lf 892971)) (lf 3441009)) (node (node (lf 6241361941) (lf 1117019159478976540) (lf 6241361941) (lf 6241361941)) (node (lf 47834057990211) (lf 138546787385430) (lf 47834057990211) (lf 47834057990211)) (node (lf 958547) (lf 7010510435711887654948) (lf 958547) (lf 958547)) (lf 136348502523932))) (node (node (node (lf 1204359) (lf 8926511158) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 95662612332590) (lf 1400875) (lf 1400875)) (node (lf 14832672917) (lf 1044959918455324698) (lf 14832672917) (lf 14832672917)) (lf 3514795)) (node (node (lf 1155085) (lf 1135032459349426276) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 9298239976024551850036) (lf 11879702673) (lf 11879702673)) (node (lf 57731273252903) (lf 7674512144379207122956) (lf 57731273252903) (lf 57731273252903)) (lf 3227973)) (node (node (lf 2214797335) (lf 138546787041308) (lf 2214797335) (lf 2214797335)) (node (lf 104466155454618) (lf 102263037886522) (lf 104466155454618) (lf 104466155454618)) (node (lf 1941613) (lf 8560027921910960783380) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 1564823) (lf 8486285994806401679404) (lf 1564823) (lf 1564823)) (node (lf 5436416069) (lf 1035953267077333092) (lf 5436416069) (lf 5436416069)) (node (lf 8121131061) (lf 104464745218086) (lf 8121131061) (lf 8121131061)) (lf 94566926106668))) (node (node (node (lf 1220741) (lf 1135009369739460666) (lf 1220741) (lf 1220741)) (node (lf 26941055131685) (lf 1026916379263598638) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769431) (lf 15235055652) (lf 66526963769431) (lf 66526963769431)) (lf 3326223)) (node (node (lf 783705509597364358) (lf 138547525828732) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 125351037075510) (lf 12550824083) (lf 12550824083)) (node (lf 62129454227529) (lf 7231862344203410636812) (lf 62129454227529) (lf 62129454227529)) (lf 3424599)) (node (node (lf 12416458905) (lf 126450682920988) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 5772001356) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980484269) (lf 7674674279463350894614) (lf 16980484269) (lf 16980484269)) (lf 95660598853637)) (node (node (lf 11208532131) (lf 1026915279751790636) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1022399588180606988) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 108864402407486) (lf 8121147495) (lf 8121147495)) (lf 837765197128482862))) (node (node (node (lf 598033) (lf 8926265422) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 9298239972726016966702) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 1022431476971077688) (lf 68725987057693) (lf 68725987057693)) (lf 3277089)) (node (node (lf 11879456909) (lf 95661135872028) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 1135033558256894006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904835915945) (lf 8560280119092047478796) (lf 136904835915945) (lf 136904835915945)) (lf 3391845)) (node (node (lf 2214830107) (lf 131948912230428) (lf 2214830107) (lf 2214830107)) (node (lf 12349472928) (lf 131949851967564) (lf 12349472928) (lf 12349472928)) (node (lf 62129454063665) (lf 127553684439066) (lf 62129454063665) (lf 62129454063665)) (lf 5234720773)) (node (node (lf 8412526037914533249156) (lf 1080958476085723180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523106831) (lf 1022401787338113038) (lf 44535523106831) (lf 44535523106831)) (lf 13872496543863466033208) (lf 98964972601396)))) (node (node (node (node (lf 548871) (lf 8926265398) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 9298239971626505338924) (lf 7046832169) (lf 7046832169)) (node (lf 14027391120) (lf 1022425977131155478) (lf 14027391120) (lf 14027391120)) (lf 16980541660)) (node (node (lf 1006739467) (lf 131950321729632) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 1135006070465986612) (lf 26941189365777) (lf 26941189365777)) (node (lf 57731139018789) (lf 1044959922616074328) (lf 57731139018789) (lf 57731139018789)) (lf 3522871)) (node (node (lf 10182836929063844724740) (lf 1080962874132037660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 1080966172667134010) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 109412288176133264657432618) (lf 108861181181966) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424627)) (node (node (lf 12819112091) (lf 1135039055815114780) (lf 12819112091) (lf 12819112091)) (node (lf 98531217821732469624815622) (lf 131949851967574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 679987) (lf 8560081973902582349860) (lf 679987) (lf 679987)) (lf 138547525812252))) (node (node (node (lf 1335435) (lf 102263507501114) (lf 1335435) (lf 1335435)) (node (lf 3959775267) (lf 95665967775790) (lf 3959775267) (lf 3959775267)) (node (lf 134155184308372) (lf 1022413883174158368) (lf 134155184308372) (lf 134155184308372)) (lf 3211529)) (node (node (lf 81000833945388945089052676) (lf 1117019159478976519) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 1135006070600597556) (lf 11879686289) (lf 11879686289)) (node (lf 128108608413863) (lf 82472767504396) (lf 128108608413863) (lf 128108608413863)) (lf 3342663)) (node (node (lf 3825410069) (lf 102260353220636) (lf 3825410069) (lf 3825410069)) (node (lf 3959857197) (lf 9298185936127558189114) (lf 3959857197) (lf 3959857197)) (node (lf 7584194605) (lf 96766955749396) (lf 7584194605) (lf 7584194605)) (lf 3383707)) (node (node (lf 53328528777241) (lf 6862999537914772619308) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047094345) (lf 1117018060370149476) (lf 7047094345) (lf 7047094345)) (node (lf 16980582645) (lf 104465416306736) (lf 16980582645) (lf 16980582645)) (lf 1026915281966759980))) (node (node (node (lf 188423) (lf 9060335692) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1135002771931119662) (lf 26941055082509) (lf 26941055082509)) (node (lf 12691792317210438467608) (lf 1022425978204897318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162391)) (node (node (lf 3288473615) (lf 837764092583575580) (lf 3288473615) (lf 3288473615)) (node (lf 3825639445) (lf 6443155510) (lf 3825639445) (lf 3825639445)) (node (lf 66528037642313) (lf 7674593209172499939340) (lf 66528037642313) (lf 66528037642313)) (lf 3277145)) (node (node (lf 32437539397651) (lf 8456339484) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325103) (lf 125351037157452) (lf 12819325103) (lf 12819325103)) (node (lf 7584211023) (lf 104463671476246) (lf 7584211023) (lf 7584211023)) (lf 98964972404764)) (node (node (lf 1351717) (lf 837764094462738476) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 1022408384273760268) (lf 1663115) (lf 1663115)) (node (lf 8523800663) (lf 120959030493246) (lf 8523800663) (lf 8523800663)) (lf 95666437799982))) (node (node (node (lf 1187975) (lf 126452763508814) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 1135002772065714222) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332555800657) (lf 15235219512) (lf 53332555800657) (lf 53332555800657)) (lf 3195173)) (node (node (lf 14027202705) (lf 95663283355676) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930803) (lf 1135043453861691446) (lf 34638441930803) (lf 34638441930803)) (node (lf 136904835899593) (lf 82472901722126) (lf 136904835899593) (lf 136904835899593)) (lf 3408231)) (node (node (lf 51129237069845) (lf 125351037239324) (lf 51129237069845) (lf 51129237069845)) (node (lf 13356277955) (lf 131948912230478) (lf 13356277955) (lf 13356277955)) (node (lf 13577312604388730732592) (lf 91270202834976) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 5771591687)) (node (node (lf 88858040197222780681601030) (lf 1135001672419491884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920481182758518798) (lf 1022435872199081998) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 136905641238745) (lf 98964972765236)))) (node (node (node (node (lf 286739) (lf 125351036895239) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 1135001672554086444) (lf 12416524455) (lf 12416524455)) (node (lf 5839151171) (lf 1044959918186889238) (lf 5839151171) (lf 5839151171)) (lf 14093884496544902529086)) (node (node (lf 9597722763) (lf 138547525812320) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672361) (lf 98964502855732) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705812644005) (lf 15571116136) (lf 134705812644005) (lf 134705812644005)) (lf 3309881)) (node (node (lf 810731505810817156) (lf 102258474139676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622825) (lf 1080966172667199546) (lf 16711622825) (lf 16711622825)) (node (lf 1941675) (lf 127552879132686) (lf 1941675) (lf 1941675)) (lf 3424633)) (node (node (lf 12819112079) (lf 138546921832476) (lf 12819112079) (lf 12819112079)) (node (lf 1035937878814244998) (lf 1135032458745249888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007219) (lf 101166076067876) (lf 2007219) (lf 2007219)) (lf 9060728860))) (node (node (node (lf 1597603) (lf 1026922978548154426) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 837765194645454894) (lf 12550774955) (lf 12550774955)) (node (lf 65426915254343) (lf 1044959918857977888) (lf 65426915254343) (lf 65426915254343)) (lf 3326217)) (node (node (lf 94567463469188) (lf 1135039056553410672) (lf 94567463469188) (lf 94567463469188)) (node (lf 8855234388183685070992) (lf 1026922976333217846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781695141208057757862) (lf 8117261023746805940236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359055)) (node (node (lf 5973155865) (lf 1080966172666970140) (lf 5973155865) (lf 5973155865)) (node (lf 8389091373) (lf 9298194943326812946490) (lf 8389091373) (lf 8389091373)) (node (lf 8389501005) (lf 107762072190996) (lf 8389501005) (lf 8389501005)) (lf 3506559)) (node (node (lf 1297089471455625232) (lf 810742497369554988) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 1117019159881777254) (lf 14564270279) (lf 14564270279)) (node (lf 16980549861) (lf 118759067680816) (lf 16980549861) (lf 16980549861)) (lf 1116987274514333740))) (node (node (node (lf 1237127) (lf 9060483148) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1080959575597514798) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711884953) (lf 1044959919260631078) (lf 16711884953) (lf 16711884953)) (lf 3293463)) (node (node (lf 5435957261) (lf 94564442800156) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 125351037239350) (lf 101716973740197) (lf 101716973740197)) (node (lf 108807751488355205353373736) (lf 7231952416195958210572) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3318163)) (node (node (lf 1269907) (lf 126450682937372) (lf 1269907) (lf 1269907)) (node (lf 12819308705) (lf 8456421452) (lf 12819308705) (lf 12819308705)) (node (lf 7449927727) (lf 87971265249306) (lf 7449927727) (lf 7449927727)) (lf 9060139036)) (node (node (lf 99517145063587) (lf 9150422824656682041388) (lf 99517145063587) (lf 99517145063587)) (node (lf 51132727140365) (lf 1022431474018287628) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986667575) (lf 127556503011396) (lf 7986667575) (lf 7986667575)) (lf 1035923580867362862))) (node (node (node (lf 1187973) (lf 138547391594574) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 837768491972378676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1585320401323098192) (lf 15235317828) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407)) (node (node (lf 1812127763) (lf 1080959575597105180) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 102260353368122) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150666052579048063176) (lf 7674566188674247294990) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260777)) (node (node (lf 18143888187405) (lf 138546787385372) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 8456503374) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1085498367919587536) (lf 7305766425083811184672) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 125353251864604)) (node (node (lf 783718705347707014) (lf 94566456410156) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 53331750412361) (lf 1022405086275698708) (lf 53331750412361) (lf 53331750412361)) (lf 1121531563521933496) (lf 1080962875541815348)))) (node (node (node (node (lf 1204357) (lf 138546787041285) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 810743596881182766) (lf 15637749925) (lf 15637749925)) (node (lf 14832836757) (lf 1022425977399590938) (lf 14832836757) (lf 14832836757)) (lf 3162371)) (node (node (lf 10403045515) (lf 1080989263820882020) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 98964503003188) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707908163813707907236) (lf 5903624713299868942348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 6442893340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341787) (lf 1035930175722487866) (lf 4228341787) (lf 4228341787)) (node (lf 1859787) (lf 7674566191972782178324) (lf 1859787) (lf 1859787)) (lf 3219847)) (node (node (lf 1269903) (lf 783720898263105580) (lf 1269903) (lf 1269903)) (node (lf 4899528773) (lf 1135039055815114848) (lf 4899528773) (lf 4899528773)) (node (lf 135256306630834) (lf 96768163708966) (lf 135256306630834) (lf 135256306630834)) (lf 94566925910060))) (node (node (node (lf 172037) (lf 1080966174076698682) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 9150422825756193669166) (lf 11745452171) (lf 11745452171)) (node (lf 12618104419557713690646) (lf 1022421580024102948) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3211535)) (node (node (lf 9961593089371192508422) (lf 1135043454599921784) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 1135009369000722486) (lf 12550840499) (lf 12550840499)) (node (lf 62129454243941) (lf 8117288045344570212364) (lf 62129454243941) (lf 62129454243941)) (lf 3490127)) (node (node (lf 14563877015) (lf 5235114012) (lf 14563877015) (lf 14563877015)) (node (lf 8389042205) (lf 1080966173606936634) (lf 8389042205) (lf 8389042205)) (node (lf 16980517101) (lf 7010483406417541988374) (lf 16980517101) (lf 16980517101)) (lf 94560953008133)) (node (node (lf 1335331) (lf 810742499382820908) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 1135039055949430896) (lf 15638012101) (lf 15638012101)) (node (lf 16443547829) (lf 104465953177656) (lf 16443547829) (lf 16443547829)) (lf 94567060717612))) (node (node (node (lf 335879) (lf 138546787221509) (lf 335879) (lf 335879)) (node (lf 8707655931444491223180) (lf 9298185929530488422446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14765605018) (lf 11811971120) (lf 14765605018) (lf 14765605018)) (lf 3277083)) (node (node (lf 9731956877) (lf 1116987273641295900) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 1080989262411497526) (lf 134702591025317) (lf 134702591025317)) (node (lf 128108608659625) (lf 107761535320076) (lf 128108608659625) (lf 128108608659625)) (lf 3473761)) (node (node (lf 12550627475) (lf 8456355868) (lf 12550627475) (lf 12550627475)) (node (lf 12752191664) (lf 1135032458745249868) (lf 12752191664) (lf 12752191664)) (node (lf 16175194343) (lf 104463939911706) (lf 16175194343) (lf 16175194343)) (lf 102263641554972)) (node (node (lf 99517413531813) (lf 94563771973676) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827885064449117683724) (lf 9396051980) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528306077785) (lf 120960775323736) (lf 66528306077785) (lf 66528306077785)) (lf 95666438127662))) (node (node (node (lf 1253521) (lf 9060483158) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 8855274923874838855732) (lf 105015240155279) (lf 105015240155279)) (node (lf 843875) (lf 1044959921408114758) (lf 843875) (lf 843875)) (lf 3522863)) (node (node (lf 10403094675) (lf 98959670804508) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1080966172667117626) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150666052579047833768) (lf 91268994875406) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457387)) (node (node (lf 51129505521677) (lf 1117018059967332380) (lf 51129505521677) (lf 51129505521677)) (node (lf 15369576645) (lf 1135039055815114830) (lf 15369576645) (lf 15369576645)) (node (lf 1085498367650955440) (lf 114359947362336) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 131950455947292)) (node (node (lf 1035923583015338118) (lf 1135001672419639340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395921) (lf 1022425976996937748) (lf 53331750395921) (lf 53331750395921)) (lf 1121530463204868280) (lf 98964973010996))))) (node (node (node (node (node (lf 90119) (lf 9060319286) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 9298194935630231552044) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461298454544) (lf 15234924564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 14020088513050675347548)) (node (node (lf 1646761) (lf 125353251864672) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715618958) (lf 1035926877187440692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1859779) (lf 13959454800) (lf 1859779) (lf 1859779)) (lf 3424565)) (node (node (lf 801725406134829203) (lf 98962489376796) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11511025036863824265240) (lf 102261024473146) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 909387) (lf 8117423154432903200782) (lf 909387) (lf 909387)) (lf 3457393)) (node (node (lf 6241361933) (lf 1135033558256893980) (lf 6241361933) (lf 6241361933)) (node (lf 56630687948871) (lf 1117018059967332438) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 7305658340891777351716) (lf 974947) (lf 974947)) (lf 138546786828293))) (node (node (node (lf 1335431) (lf 9060728886) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 95663954509870) (lf 3154485291) (lf 3154485291)) (node (lf 16443285653) (lf 15234973722) (lf 16443285653) (lf 16443285653)) (lf 3547567)) (node (node (lf 42334217707533) (lf 125353252077668) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 1080962875072053300) (lf 16174686383) (lf 16174686383)) (node (lf 108203214782563847118798918) (lf 8117234002149041668108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661)) (node (node (lf 3825410071) (lf 8456159260) (lf 3825410071) (lf 3825410071)) (node (lf 104466155389082) (lf 8486529196882861523002) (lf 104466155389082) (lf 104466155389082)) (node (lf 7584194661) (lf 90169885884436) (lf 7584194661) (lf 7584194661)) (lf 3473789)) (node (node (lf 1564815) (lf 9150368781461153497132) (lf 1564815) (lf 1564815)) (node (lf 5973286981) (lf 9150666049822886068324) (lf 5973286981) (lf 5973286981)) (node (lf 8389566565) (lf 120957419880486) (lf 8389566565) (lf 8389566565)) (lf 94566926172204))) (node (node (node (lf 1351813) (lf 102263507894330) (lf 1351813) (lf 1351813)) (node (lf 3288703019) (lf 1035923578652557358) (lf 3288703019) (lf 3288703019)) (node (lf 53332287348761) (lf 1022413883576811558) (lf 53332287348761) (lf 53332287348761)) (lf 3178773)) (node (node (lf 1187857) (lf 783720896249823260) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 138546787221558) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62129454227497) (lf 7305649320498383061004) (lf 62129454227497) (lf 62129454227497)) (lf 3178841)) (node (node (lf 14563942553) (lf 131948912148508) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 136347495546956) (lf 69823216705591) (lf 69823216705591)) (node (lf 1957999) (lf 101165136543766) (lf 1957999) (lf 1957999)) (lf 95666437472284)) (node (node (lf 12013838499) (lf 1135001672419295276) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 1022401787203895308) (lf 5302231115) (lf 5302231115)) (node (lf 8121147479) (lf 114361960628286) (lf 8121147479) (lf 8121147479)) (lf 837765192095219719))) (node (node (node (lf 335897) (lf 9060483150) (lf 335897) (lf 335897)) (node (lf 26941189349391) (lf 1080959576537169966) (lf 26941189349391) (lf 26941189349391)) (node (lf 68725718491165) (lf 1022435875017654328) (lf 68725718491165) (lf 68725718491165)) (lf 3326241)) (node (node (lf 14026940557) (lf 837765192095219740) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 126452293746742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136905372803301) (lf 120955675049996) (lf 136905372803301) (lf 136905372803301)) (lf 3424613)) (node (node (lf 51129505521691) (lf 136347495612444) (lf 51129505521691) (lf 51129505521691)) (node (lf 4765294659) (lf 1135043453861691468) (lf 4765294659) (lf 4765294659)) (node (lf 13577312605488510992464) (lf 6125057710773940551712) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 5234720775)) (node (node (lf 8412526040113556504708) (lf 1135001672419475500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43435743043599) (lf 1022405085873045518) (lf 43435743043599) (lf 43435743043599)) (lf 13872496543862660726840) (lf 98961281417221)))) (node (node (node (node (lf 155659) (lf 9060483126) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 1080958477025542188) (lf 7046897705) (lf 7046897705)) (node (lf 16107839632) (lf 1022431474689376278) (lf 16107839632) (lf 16107839632)) (lf 16980476124)) (node (node (lf 1812045835) (lf 131950455947360) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 98964502839348) (lf 62125695688749) (lf 62125695688749)) (node (lf 107598678076773038304280644) (lf 15235481688) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178809)) (node (node (lf 10182836931263069331460) (lf 1116991671687872540) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416622761) (lf 1135009369000886330) (lf 12416622761) (lf 12416622761)) (node (lf 1958125) (lf 114358739402766) (lf 1958125) (lf 1958125)) (lf 3252619)) (node (node (lf 1319067) (lf 131949851967516) (lf 1319067) (lf 1319067)) (node (lf 127007083520195) (lf 1135043453861691478) (lf 127007083520195) (lf 127007083520195)) (node (lf 111830139851395718072385586) (lf 96768029491236) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 8455946245))) (node (node (node (lf 1597579) (lf 102263641718842) (lf 1597579) (lf 1597579)) (node (lf 3959775243) (lf 837765193303277614) (lf 3959775243) (lf 3959775243)) (node (lf 134154915709076) (lf 1022431475360464928) (lf 134154915709076) (lf 134154915709076)) (lf 3227913)) (node (node (lf 95117487743115) (lf 1135033558861054054) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686381) (lf 102259682132022) (lf 16174686381) (lf 16174686381)) (node (lf 135805189808295) (lf 6789095450437302304780) (lf 135805189808295) (lf 135805189808295)) (lf 3375437)) (node (node (lf 5972893717) (lf 102261024309276) (lf 5972893717) (lf 5972893717)) (node (lf 3959857181) (lf 1026922978078392378) (lf 3959857181) (lf 3959857181)) (node (lf 8389501029) (lf 7674674278363839266836) (lf 8389501029) (lf 8389501029)) (lf 3408255)) (node (node (lf 53328528777233) (lf 810742496027377708) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047159881) (lf 1135032458879664228) (lf 7047159881) (lf 7047159881)) (node (lf 16712114405) (lf 107763951239216) (lf 16712114405) (lf 16712114405)) (lf 1035922481221517356))) (node (node (node (lf 319495) (lf 8926183500) (lf 319495) (lf 319495)) (node (lf 3288702989) (lf 95663954772014) (lf 3288702989) (lf 3288702989)) (node (lf 12691900403601495359512) (lf 936839988602601510) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3211543)) (node (node (lf 5435957263) (lf 94563100622876) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 125351037157430) (lf 31339638464533) (lf 31339638464533)) (node (lf 66528037642281) (lf 6789194529629104635916) (lf 66528037642281) (lf 66528037642281)) (lf 3293529)) (node (node (lf 10404224881745549475850) (lf 5772001308) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564859) (lf 131948912230476) (lf 1564859) (lf 1564859)) (node (lf 7584210991) (lf 7010483408616565243930) (lf 7584210991) (lf 7584210991)) (lf 98965106622492)) (node (node (lf 55528894341157) (lf 837764095133827116) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1022418279878557708) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 127556100358206) (lf 8523800631) (lf 8523800631)) (lf 95666572017710))) (node (node (node (lf 1253511) (lf 131950321729614) (lf 1253511) (lf 1253511)) (node (lf 34637770743823) (lf 98961147215924) (lf 34637770743823) (lf 34637770743823)) (node (lf 53332555800609) (lf 936853182742134846) (lf 53332555800609) (lf 53332555800609)) (lf 3227941)) (node (node (lf 1204243) (lf 95663954444316) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 136347898544182) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904835899561) (lf 84671925010446) (lf 136904835899561) (lf 136904835899561)) (lf 3424615)) (node (node (lf 1946378253) (lf 126450683084828) (lf 1946378253) (lf 1946378253)) (node (lf 1017924579749298371) (lf 138546787303502) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 132507191877809) (lf 7674638256163890004000) (lf 132507191877809) (lf 132507191877809)) (lf 9060401180)) (node (node (lf 88859811084653856798556166) (lf 1026915279752052780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 15234875406) (lf 1712209) (lf 1712209)) (lf 136905641107641) (lf 1026919680013271092)))) (node (node (node (node (lf 548883) (lf 131950321729590) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 6862999539014284247086) (lf 15637749927) (lf 15637749927)) (node (lf 5839151123) (lf 15234940950) (lf 5839151123) (lf 5839151123)) (lf 1720444884832141374)) (node (node (lf 10403029131) (lf 8926511200) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672337) (lf 1135006070466068532) (lf 62125695672337) (lf 62125695672337)) (node (lf 128108474179749) (lf 7674485122781442850828) (lf 128108474179749) (lf 128108474179749)) (lf 3391803)) (node (node (lf 1237015) (lf 5100716060) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1116994970223034426) (lf 16711622809) (lf 16711622809)) (node (lf 1958115) (lf 82473304375316) (lf 1958115) (lf 1958115)) (lf 3449251)) (node (node (lf 1319055) (lf 6641611587432091074604) (lf 1319055) (lf 1319055)) (node (lf 126457260597382) (lf 125352782102624) (lf 126457260597382) (lf 126457260597382)) (node (lf 2023651) (lf 104464611000356) (lf 2023651) (lf 2023651)) (lf 783720902088310828))) (node (node (node (lf 7158066364012550996100) (lf 1026922978682372154) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 8412553062806469427246) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 15235022880) (lf 48934106488855) (lf 48934106488855)) (lf 3195149)) (node (node (lf 94567664820356) (lf 131950321844336) (lf 94567664820356) (lf 94567664820356)) (node (lf 1466419) (lf 1035930175722176566) (lf 1466419) (lf 1466419)) (node (lf 9076843046387410583718) (lf 84671790792716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408207)) (node (node (lf 10268893333) (lf 1116994970222805020) (lf 10268893333) (lf 10268893333)) (node (lf 8389091357) (lf 1035930177333149754) (lf 8389091357) (lf 8389091357)) (node (lf 8389500973) (lf 114359142055956) (lf 8389500973) (lf 8389500973)) (lf 3539327)) (node (node (lf 10625756950164750401552) (lf 8412526040109193527340) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 1135033558391292006) (lf 15638012103) (lf 15638012103)) (node (lf 2072821) (lf 120958090969136) (lf 2072821) (lf 2072821)) (lf 1135001673023848492))) (node (node (node (lf 1368199) (lf 125353251864652) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 1135002771931267118) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354006106264) (lf 15235072038) (lf 136354006106264) (lf 136354006106264)) (lf 3326231)) (node (node (lf 3288604689) (lf 1026915279751708700) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 131948912312374) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506789404901) (lf 7674674273965792755724) (lf 132506789404901) (lf 132506789404901)) (lf 3375457)) (node (node (lf 12550627467) (lf 131948912164892) (lf 12550627467) (lf 12550627467)) (node (lf 12819243169) (lf 131948912312396) (lf 12819243169) (lf 12819243169)) (node (lf 8523735119) (lf 90170288537626) (lf 8523735119) (lf 8523735119)) (lf 102258473926661)) (node (node (lf 99517413499043) (lf 9297996777246626889772) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132458639373) (lf 1022435872064864268) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 118761215164496) (lf 16712130791) (lf 16712130791)) (lf 1080959577006932014))) (node (node (node (lf 1253509) (lf 138547525812302) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 837768492509249588) (lf 97318524510375) (lf 97318524510375)) (node (lf 1585320401323098144) (lf 1022431477910601798) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3227943)) (node (node (lf 5570224147) (lf 1116988373152940060) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 102261024456762) (lf 65424633159703) (lf 65424633159703)) (node (lf 9150666052579048063144) (lf 87970459942926) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309929)) (node (node (lf 2214830101) (lf 8456503324) (lf 2214830101) (lf 2214830101)) (node (lf 11953940559313576148996) (lf 1135032458745249870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1085498367919587504) (lf 7674701306558673305632) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 125353386082332)) (node (node (lf 8486285992611741450374) (lf 1026915279752134700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 1022407285298987028) (lf 62128917192783) (lf 62128917192783)) (lf 1121531563521802424) (lf 1116991672560844852)))) (node (node (node (node (lf 1335429) (lf 138547391594550) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 9150395804158429397038) (lf 12416589993) (lf 12416589993)) (node (lf 16443449541) (lf 1022431474957811738) (lf 16443449541) (lf 16443449541)) (lf 3195139)) (node (node (lf 11476787339) (lf 1117018059967332357) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 1026919679543509044) (lf 11879702701) (lf 11879702701)) (node (lf 9003056068993060733092) (lf 6051198665889813790732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 10256777044238889312262) (lf 125351036895260) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3959775259) (lf 1080966172667281466) (lf 3959775259) (lf 3959775259)) (node (lf 1859755) (lf 8117288049742616723476) (lf 1859755) (lf 1859755)) (lf 3375485)) (node (node (lf 1564827) (lf 783720898934194220) (lf 1564827) (lf 1564827)) (node (lf 5436416071) (lf 131949851967584) (lf 5436416071) (lf 5436416071)) (node (lf 2007157) (lf 7674674288259443916838) (lf 2007157) (lf 2007157)) (lf 837764097616855084))) (node (node (node (lf 303109) (lf 1080966174210916410) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 9297996778346138517550) (lf 12550758563) (lf 12550758563)) (node (lf 12618104419007622332438) (lf 1022431475628900388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244303)) (node (node (lf 9961593105863866925062) (lf 136348368355448) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12148170915) (lf 102263037575222) (lf 12148170915) (lf 12148170915)) (node (lf 66527500755045) (lf 8560009903114404757516) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 10805780629) (lf 5771984924) (lf 10805780629) (lf 10805780629)) (node (lf 8388976669) (lf 9298276008120105762874) (lf 8388976669) (lf 8388976669)) (node (lf 16175177901) (lf 7674593214670058078230) (lf 16175177901) (lf 16175177901)) (lf 94566925828124)) (node (node (lf 2617548835) (lf 837764092583657516) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1135043453995942008) (lf 14564335817) (lf 14564335817)) (node (lf 2007221) (lf 114361557975096) (lf 2007221) (lf 2007221)) (lf 810743599364210734))) (node (node (node (lf 598023) (lf 138547391594572) (lf 598023) (lf 598023)) (node (lf 1062946280693907596) (lf 1026916381008625710) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1810525) (lf 15235153968) (lf 1810525) (lf 1810525)) (lf 3178785)) (node (node (lf 11879456911) (lf 1135001672419213340) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1117018059967332406) (lf 134702322458773) (lf 134702322458773)) (node (lf 136905372803303) (lf 8560226075896518934540) (lf 136905372803303) (lf 136905372803303)) (lf 3490145)) (node (node (lf 12550627467) (lf 6443155484) (lf 12550627467) (lf 12550627467)) (node (lf 12752191648) (lf 1135033558256894028) (lf 12752191648) (lf 12752191648)) (node (lf 16175194287) (lf 114359544709146) (lf 16175194287) (lf 16175194287)) (lf 5100503045)) (node (node (lf 125906229502117) (lf 94564443062316) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947084) (lf 15234859020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500640313) (lf 127558113624156) (lf 66527500640313) (lf 66527500640313)) (lf 95666572345390))) (node (node (node (lf 1384593) (lf 125353251864662) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 9297996781644673400884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 811075) (lf 15235334214) (lf 811075) (lf 811075)) (lf 3178801)) (node (node (lf 12013707411) (lf 837768490630152220) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1116994970222952506) (lf 1515577) (lf 1515577)) (node (lf 9150666052578913616040) (lf 7674638246268285353998) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3285391)) (node (node (lf 6241394717) (lf 1135032458745249820) (lf 6241394717) (lf 6241394717)) (node (lf 1026930679425286276) (lf 131949851967566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1085497268139327664) (lf 118757993938976) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 136347495137285)) (node (node (lf 1384489) (lf 94566456492076) (lf 1384489) (lf 1384489)) (node (lf 62127843418129) (lf 1022431474555158548) (lf 62127843418129) (lf 62127843418129)) (lf 1024123) (lf 102258474139653))))) (node (node (node (node (node (lf 155655) (lf 8926117942) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 1035922480751755308) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461164236816) (lf 1022405086409916438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 139104597410012)) (node (node (lf 7379454317793767374980) (lf 125353386082400) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 1080962874132234292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1859747) (lf 15235416144) (lf 1859747) (lf 1859747)) (lf 3424567)) (node (node (lf 83417800140907063963435012) (lf 1026919677798285340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94300641405253634983526424) (lf 1026922976333381690) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 909355) (lf 104463134605326) (lf 909355) (lf 909355)) (lf 3482023)) (node (node (lf 10805797015) (lf 126452293746716) (lf 10805797015) (lf 10805797015)) (node (lf 98530627489893313900199942) (lf 1117024657037197398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 91270471270436) (lf 974931) (lf 974931)) (lf 138547391594524))) (node (node (node (lf 1597575) (lf 102263507484730) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 1116988373153005614) (lf 3959791659) (lf 3959791659)) (node (lf 134155184308420) (lf 1022407286104293408) (lf 134155184308420) (lf 134155184308420)) (lf 3383707)) (node (node (lf 42334217805837) (lf 125353386295396) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 9298276004821570879540) (lf 11879686313) (lf 11879686313)) (node (lf 108203214782563847118798886) (lf 81373255860236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439)) (node (node (lf 5972893719) (lf 102259682131996) (lf 5972893719) (lf 5972893719)) (node (lf 102816283967642) (lf 8855464078357723643962) (lf 102816283967642) (lf 102816283967642)) (node (lf 8389533805) (lf 7010510426915794632724) (lf 8389533805) (lf 8389533805)) (lf 3506557)) (node (node (lf 855771900466610318) (lf 9297942734051098345516) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047028805) (lf 9298240002412830916708) (lf 7047028805) (lf 7047028805)) (node (lf 8389566517) (lf 7231952435987167510576) (lf 8389566517) (lf 8389566517)) (lf 94566926254124))) (node (node (node (lf 1613957) (lf 102263642112058) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 1135002771931103278) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 1022418281623388198) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 1140973581) (lf 810742494416699420) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 6443089974) (lf 1482805) (lf 1482805)) (node (lf 66527500738633) (lf 90169349013516) (lf 66527500738633) (lf 66527500738633)) (lf 3211609)) (node (node (lf 14564139161) (lf 136347495530524) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 138546787237964) (lf 69823216705583) (lf 69823216705583)) (node (lf 7584211047) (lf 7674701301061115166742) (lf 7584211047) (lf 7584211047)) (lf 95660598853639)) (node (node (lf 11476983971) (lf 94566456148012) (lf 11476983971) (lf 11476983971)) (node (lf 5167996995) (lf 1022405085738827788) (lf 5167996995) (lf 5167996995)) (node (lf 8121147447) (lf 8117540274411494113342) (lf 8121147447) (lf 8121147447)) (lf 837765197262700590))) (node (node (node (lf 79791760605869320014184452) (lf 125351037091845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 9298276001523035996206) (lf 34637904994343) (lf 34637904994343)) (node (lf 1567305453124812828) (lf 1022438074040942648) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3424547)) (node (node (lf 11879587985) (lf 95662612267036) (lf 11879587985) (lf 11879587985)) (node (lf 1098977826827436180) (lf 1135039055815114806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132506789388489) (lf 127552744914956) (lf 132506789388489) (lf 132506789388489)) (lf 3457381)) (node (node (lf 15944730714125) (lf 138546787303452) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 138546921832524) (lf 5570601027) (lf 5570601027)) (node (lf 13577312605488510992432) (lf 6493992592248802672672) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060335644)) (node (node (lf 1368103) (lf 94566456328236) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551622) (lf 1022425976594284558) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 136905775456473) (lf 98964972617780)))) (node (node (node (node (lf 286731) (lf 125351036895237) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 9298276000423524368428) (lf 11342766245) (lf 11342766245)) (node (lf 131955422724240) (lf 1022435872735952918) (lf 131955422724240) (lf 131955422724240)) (lf 139104597410012)) (node (node (lf 1812062219) (lf 138546787385349) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688745) (lf 1116991671688085556) (lf 62125695688745) (lf 62125695688745)) (node (lf 107598678076773038304280612) (lf 1044959922884509788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211577)) (node (node (lf 12147925139) (lf 1135006070465789980) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 102261024538682) (lf 12416622745) (lf 12416622745)) (node (lf 1941731) (lf 118756785979406) (lf 1941731) (lf 1941731)) (lf 3375481)) (node (node (lf 10805764239) (lf 1135043453861691420) (lf 10805764239) (lf 10805764239)) (node (lf 109964519030918) (lf 136347898544214) (lf 109964519030918) (lf 109964519030918)) (node (lf 2023669) (lf 7231952429390097743908) (lf 2023669) (lf 2023669)) (lf 8926511132))) (node (node (node (lf 1335443) (lf 102263641784378) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 837765193437495342) (lf 11745468587) (lf 11745468587)) (node (lf 134155184144532) (lf 1022435873407041568) (lf 134155184144532) (lf 134155184144532)) (lf 3260681)) (node (node (lf 774698310208405636) (lf 126452897923174) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686377) (lf 102260353220662) (lf 16174686377) (lf 16174686377)) (node (lf 9076870068535266394310) (lf 7010456379322219577356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391821)) (node (node (lf 3825475609) (lf 1026922976333217820) (lf 3825475609) (lf 3825475609)) (node (lf 8389091381) (lf 8855473085556978401338) (lf 8389091381) (lf 8389091381)) (node (lf 7315693645) (lf 101165002326036) (lf 7315693645) (lf 7315693645)) (lf 3441023)) (node (node (lf 1297054836503805968) (lf 810742496161595436) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13490512069) (lf 9298240003512342544486) (lf 13490512069) (lf 13490512069)) (node (lf 2040053) (lf 108863462883376) (lf 2040053) (lf 2040053)) (lf 1080958477495304236))) (node (node (node (lf 581639) (lf 8926265420) (lf 581639) (lf 581639)) (node (lf 3020201997) (lf 1116988373153267758) (lf 3020201997) (lf 3020201997)) (node (lf 12691900407449987383320) (lf 1022431475763118118) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3227927)) (node (node (lf 2214731789) (lf 94563234840604) (lf 2214731789) (lf 2214731789)) (node (lf 3557072917) (lf 136347495612470) (lf 3557072917) (lf 3557072917)) (node (lf 108807456308923179341512744) (lf 8560081960708442816524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342681)) (node (node (lf 1270030489893355530) (lf 6443089948) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1564847) (lf 136347495612492) (lf 1564847) (lf 1564847)) (node (lf 8523735143) (lf 7674566195271317061658) (lf 8523735143) (lf 8523735143)) (lf 3624108037)) (node (node (lf 88253503491431971867082756) (lf 8412553061706957799468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132727140421) (lf 1022421578413490188) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798679) (lf 114362363281476) (lf 7986798679) (lf 7986798679)) (lf 95666572099630))) (node (node (node (lf 1384583) (lf 131950455947342) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 98964502659124) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332555735073) (lf 1022431477373730878) (lf 53332555735073) (lf 53332555735073)) (lf 3260709)) (node (node (lf 1543675923) (lf 1026916379263352860) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 138546921832502) (lf 34638441930775) (lf 34638441930775)) (node (lf 136905372803273) (lf 6493974567954688507918) (lf 136905372803273) (lf 136905372803273)) (lf 3457383)) (node (node (lf 51129237069837) (lf 131948912312348) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 131948912312398) (lf 1613893) (lf 1613893)) (node (lf 132507057660081) (lf 96767761055776) (lf 132507057660081) (lf 132507057660081)) (lf 8926265372)) (node (node (lf 88859811120685952419553286) (lf 1116987273641639980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750412365) (lf 1022399588717477908) (lf 53331750412365) (lf 53331750412365)) (lf 136904835801273) (lf 1026919677798285319)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947318) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 810743595539005486) (lf 11879653541) (lf 11879653541)) (node (lf 1522263958621798418) (lf 1022405086678351898) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 1720444884832075838)) (node (node (lf 11476770955) (lf 9060728928) (lf 11476770955) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 1116991671688233012) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003074085041039229124) (lf 78074720927756) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522875)) (node (node (lf 10256632912558071889926) (lf 5234933788) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1116994424494424216) (lf 1135009369000951866) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1958091) (lf 7674539170375017906196) (lf 1958091) (lf 1958091)) (lf 3473785)) (node (node (lf 1564833) (lf 783720896786710572) (lf 1564833) (lf 1564833)) (node (lf 126457193447558) (lf 1135033558256894048) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 114360215797796) (lf 2023603) (lf 2023603)) (lf 783720902222528556))) (node (node (node (lf 1089541) (lf 1035930175722176517) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 8486340039101441851438) (lf 11745452195) (lf 11745452195)) (node (lf 12618104419557713788998) (lf 1022408385884373028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3244301)) (node (node (lf 1171471) (lf 131950456062064) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 1080966172666970166) (lf 3691421747) (lf 3691421747)) (node (lf 9076870067985174806694) (lf 7010483400919983849484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440975)) (node (node (lf 10805780631) (lf 1135009369000722460) (lf 10805780631) (lf 10805780631)) (node (lf 3557138461) (lf 9150666026733141884986) (lf 3557138461) (lf 3557138461)) (node (lf 7315497005) (lf 127553281785876) (lf 7315497005) (lf 7315497005)) (lf 9060139013)) (node (node (lf 1319065) (lf 8855247897879028072492) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 9298276037806919712880) (lf 14027399365) (lf 14027399365)) (node (lf 16980549813) (lf 127555160834096) (lf 16980549813) (lf 16980549813)) (lf 1135001673158066220))) (node (node (node (lf 1630343) (lf 131950321729612) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 95665968119854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1810635) (lf 1022418282294476848) (lf 1810635) (lf 1810635)) (lf 3162395)) (node (node (lf 5436088337) (lf 1035922479140667420) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 138546787385398) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904835916005) (lf 101164465455116) (lf 136904835916005) (lf 136904835916005)) (lf 3408225)) (node (node (lf 1269899) (lf 136347495546908) (lf 1269899) (lf 1269899)) (node (lf 12416589985) (lf 138546787385420) (lf 12416589985) (lf 12416589985)) (node (lf 8523735087) (lf 96767358402586) (lf 8523735087) (lf 8523735087)) (lf 102263507337244)) (node (node (lf 125905692565667) (lf 837764097147093036) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947140) (lf 1022438071088152588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16645021926) (lf 120960238452816) (lf 16645021926) (lf 16645021926)) (lf 1116988374160179246))) (node (node (node (lf 1384581) (lf 8926511182) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 837768493180338228) (lf 97318524510351) (lf 97318524510351)) (node (lf 1585320401323032608) (lf 1022435875957178438) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309863)) (node (node (lf 5570256915) (lf 1135002771930857500) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 1026922976333365306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855486620552901755048) (lf 6125057700878335901710) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359083)) (node (node (lf 51129505521685) (lf 1035953265466703900) (lf 51129505521685) (lf 51129505521685)) (node (lf 13490495683) (lf 1135033558256894030) (lf 13490495683) (lf 13490495683)) (node (lf 8892402629997261095088) (lf 7969849211738563002400) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 126452897726492)) (node (node (lf 1035920284480454790) (lf 1080958476085887020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750395977) (lf 1022408384810631188) (lf 53331750395977) (lf 53331750395977)) (lf 9187586568371679461560) (lf 1116991671687872519)))) (node (node (node (node (lf 1597573) (lf 138546787041287) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 9297969756748374245422) (lf 15637815465) (lf 15637815465)) (node (lf 14564237461) (lf 1022435873004388378) (lf 14564237461) (lf 14564237461)) (lf 3260675)) (node (node (lf 13624270987) (lf 1117018060839911524) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 9298194940028278063156) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003074083391570215076) (lf 6124985642184786214924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)) (node (node (lf 83573018345606) (lf 131948911968284) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124557991190806554) (lf 1116994970223116346) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1663147) (lf 87970862596116) (lf 1663147) (lf 1663147)) (lf 3391869)) (node (node (lf 12819030159) (lf 783720899605282860) (lf 12819030159) (lf 12819030159)) (node (lf 5973286983) (lf 1135043453861691488) (lf 5973286983) (lf 5973286983)) (node (lf 8389599349) (lf 101166210285606) (lf 8389599349) (lf 8389599349)) (lf 837764097751072812))) (node (node (node (lf 565253) (lf 1116994971095728186) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 837765196658720814) (lf 12550758539) (lf 12550758539)) (node (lf 1777753) (lf 1022435873675477028) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 96216999387275) (lf 136348502573176) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 5771984950) (lf 12148170899) (lf 12148170899)) (node (lf 66528037642343) (lf 87970325725196) (lf 66528037642343) (lf 66528037642343)) (lf 3342673)) (node (node (lf 12416393365) (lf 6443073564) (lf 12416393365) (lf 12416393365)) (node (lf 1423205655460020252) (lf 1116994970625966138) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 16980484325) (lf 91269531746326) (lf 16980484325) (lf 16980484325)) (lf 94560953008135)) (node (node (lf 2885984291) (lf 94563100704812) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 1022395190134030348) (lf 15638077641) (lf 15638077641)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543)) (lf 95666571755566))) (node (node (node (lf 204817) (lf 138547525812300) (lf 204817) (lf 204817)) (node (lf 1062944631225090188) (lf 9298194936729743179822) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 68725987057741) (lf 1022425979412856888) (lf 68725987057741) (lf 68725987057741)) (lf 3211553)) (node (node (lf 14026940559) (lf 94566456066076) (lf 14026940559) (lf 14026940559)) (node (lf 828761849185206420) (lf 1135032458745249846) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506789404873) (lf 114358605185036) (lf 132506789404873) (lf 132506789404873)) (lf 3514795)) (node (node (lf 18143888236565) (lf 125351037157404) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752126112) (lf 1117024657037197388) (lf 12752126112) (lf 12752126112)) (node (lf 16040911023) (lf 118757591285786) (lf 16040911023) (lf 16040911023)) (lf 8926101532)) (node (node (lf 6641602578041397330052) (lf 1026915279751970860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939107644646129676) (lf 1022398488803180558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13872496543863466164312) (lf 98964972421172))) (node (node (node (lf 1646737) (lf 126452897726550) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 837768495193604148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 811043) (lf 1022435876628267088) (lf 811043) (lf 811043)) (lf 3211569)) (node (node (lf 10403111059) (lf 98961147199516) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 1135009369000869946) (lf 66524279136309) (lf 66524279136309)) (node (lf 909421) (lf 96766553096206) (lf 909421) (lf 909421)) (lf 3375473)) (node (node (lf 1946329101) (lf 125352782102556) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 1135043453861691470) (lf 1630279) (lf 1630279)) (node (lf 974965) (lf 8560280130087163756576) (lf 974965) (lf 974965)) (lf 136348368306204)) (node (node (lf 2751782949) (lf 9150611975841031946284) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 1022435872601735188) (lf 62128917192777) (lf 62128917192777)) (lf 1040507) (lf 102258474139655))))))
set_option maxRecDepth 524288 in
private def p23693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c0398075003201a41f284dd0fbe3adc3ca47df854a157411c834b1c3609fa034c043008a3adc03447ad88f61eb23dec45d085d1eb62a985d10f5901a600c80690f291c7e73c871e8f5b07a42534795808201147598e930fc20ce43ce40698e5601a403b801d03e61ba402280411d5e0d343ef879506721ef43fd87f1069207a46c1824f19911e5602180450f2a1ee43cc87ad069207a46c182cf1a4d3ad62d7842e8fbf01140208eaf0fbe0ce43cd46e989061ba2757c2ad0466096a456c167182d1cae02180450b6237e2374c4dd0baa33da370cd1f197e059c6a946b989ba156c2ba41f58e0e1ae200cc0471d62228c23c8019097213744568eb50b22166428e85151d5e1fe42d481f51b0e0a943da88c10a6207342e4854f091e1b8439586e91d7a129c0f3827e9d5f010c0228eae9d6b006426e88ad0972011c75888a30086011475a855d1b0e1ed415288c11d823ae42a785c90a6211e42d4848f0dc21cac3748ebd094e079c13f82391d753b060218045039a3ae275ac01909ba22b425c80471d62228c23c8043008a1f642a98eb5103a17440f484a70dd21cac3708eb70972011c75888a308f2010c020801b003a01143fc85a9091e14c43da82ad04b616bc21682330bce3afe162859a9d7b0d2c75dc32b1081361e0208045053e08bc12d41f59d6a01dc034801909ba00740fa87d9115a011440e81e91b0d3ad602180451d6a3ae63fc8eb786220b7a75ac0471d62228c0208045039a1ed4759c2ad04c138de28c8578803300640228c430032011c75888a318e6122c6494d8583fe314a67bc55b09610066460801910e519ee0218047085a10bc21f845d08e5006600c83e58aba0a942ba401980320ab47594019808e3ac44518069003a01dc3da8019115a17542ad81f309610066298801900d201cc06187d9003a01dc25081f5103a01e400f806909420e442e482250aaa17fc022834903d20f941248e3687cb17242aa85ff069207a467b8d8507ca19ea758c4811d613ace020804504c13ac62d684e5092d3abe18882e48dcf1c1c373462d8e1a18b403346658d7e06c434d86648d7b1af40334e8f80ce3a3c0e74ead8dca1c543914e999d363a642fa46c58d8a192e38c864a9d33050c74c4eab83623a86750864e9d531b1c323c71b0c8d0a6e33f829a9d4f26ec19789d69d4b19840da4641853202e434186d30c813a8e07781189d2b0d2451e470b95763a5457746878e2a1a1a2c6c7150e161632364c70d0d9118e638c86389d431c343304e9f86862bba31ac71b0c693a7615c8ad69d37051474cc0e7010d3a5e1a28e95868e28a2749c333065e1e62748c3bd0be1221e4428887010d3a3e335862a9d1b113c317c0670c5e1b2a35ec62d0e1a1af2336c70d0cd9229e45288a7010d3a2e06f80869d13051c0434e8785620abc0434e858aba0a0a741c601068a1b72740c2270456073a361c7150d8539fe6e7848b1b2d1b7e36f86ba9cfb051c10e8e7b81d6021a377c7070ddd39e639086d68d671cac3594e3d88f638f273bc5c90a9e184273ac51b08b512961c284a49c0b38141904e738a761822738c4610a6e029c7044e6f8b6a182a736c3bb010d393e732832708b60b047274dff8c1618342c98dfe9cd7197432bc7190cad39a63318e678c5e019a732c51f08b51b3636686938da61a4a731c5490c211bee2ae85788a171bec28546218c421c7a730c3f10ad1397e11c834b0649395e72b86c28c2f17fc30b4e5d847e05741934e5b8aaa185a206c40d0d651b762e686148c47188c36e4e598a92173430846138aae17fc2e683490c25395e38a872e9cab17fc30287291ca717fc2e4854f0c2512a623d84a89ca3085410784988def120c24381f48c4f189c37b850a9c9f0b0c1e583c900693936376872e9c97121424380349c93172c30846b18e0e1ac2723c159064939162b3871f0e421c02721cde10dfd39062a48e3f8bfe184a71cc4810b6614fc24c4de3851a15a2394ce390e5119ee23d8de28c4b189433d46ed8e2a1bb237cc6f90a1538f61c284a89c6f186471b827084cb140c284856904ca0fa271dc22905720c7a308c5ff0c2138e6395871c8cf31c1c33c4e378cf21c1c3984e3583e6157c0fb4e3380aa07cc2af8e1c8c5f1bf43174e3186d60e42174c045041e070c0f142df85be164c1744e2f81fa166a716c2bb064138ae0e181e09c53084410782589acb08041038d64872701541c94e2780aa084c0434e2581f6044a70fc0fb027e044a007c207001e000412481cf1c3e0a5a1c9c1f700660e4a711c057076a021a057c041015d38861a983571b55387e33f866b8e3619aa70dc0551c3538761078055038607da70dc1f7003a021a353c7190d4d386629f85b30c11385e1898315010d38561df80869c270564708c34d1c01383e0a98157006938362ff82b90b9a0c7c6f586129c1737c4239440d8e561b52204c40900fe1032704c3ef1c0f0f141ee4e058b261822701c3ef08ed380611983249bff144c1904dfd8a8637ee2da86089bf30aec1734df78902125a6fac31105c537ce1dc85f09be3378436a4def8a8618226f6c45d08b537ae39686958e421a526f4c3ef08e513ee1dd84fa9bcf09641a882e09bcb17fc2ab82251bc7184c285872d0df31c8437c4de18e561ca26efc6230e6513d61e2838507cd13ce279808509e9) (q (ReplayFast.packedGroup 6 0x390c2b2468b8f5a07a4378868b05f517ae2788019010d179e2f585e70b353dee13781ea9ef304e42f685e91eef047c080c1010b353dd634186429e2b03bc085466589ee3c5427e440381ae19942014f738a821262002c00501553dc609c8213062d3dbe32581169edb033c01c804b01de18a43238f6b82e604227b4c0f102be042232ac6830ca93d9e04084549ecb01ec22a4f63828a1152722c5271c893d861d0862c9ebf144428f82589ebb0c341ac4f5b88aa16bc2ea859a883b10742cd4f5981de0422249c1c503c50b7610d802f1c5e0b7424981e29eaf083c0f94f55820e00340544f53812a02c231dc6350c753d4604b8f4f81ca02c27a6c21703c5391672286049cdb011c7364f4b8d7e17826b6c0cb019235b27a4c08f017533be06b80cd19dd3d1e1d48c828ccf199c31544d38c5619dc2694e31875e38c27a2c6bf0e5d3d0e0de81ce9e83094c0f04f3f9be211da79ec0e101693cee323864c9e73036c05a4f378aae38fa79ac3ef169913d61f78e7109ea1acc3564f338412399a798c8d90672242a797ce670d961132796cb0b07de2bea795c43f1db13ca62e08f1a9e4f0f0427e4f25839a16a424742b7856e1632791c5c30b193c862db86089e3f08bc12e4f1d845e0a0a4f1c53313c53a8e2dd8ea29e37181439486149e3316ec6fb4ed58b5a3b525aac53316a93c5e29a86049e2b175425b4f138baa16c2780c34b1e013c4614e835e9bcf07746f383208b6316c418885f49e1f0aec1934f0d83ba12624f1c53513c53c2e72687ac9e130aec1914f07847e0c92782c4170c3d3c0e0ee849e9e0308e47164eff8d7e178a734ce69035d3bf61bf843a9df7167c7064df58b6237d277cc51f04b929ee53d8aa3065a2ce253dc33b066a29ea4dbc9b706760cdc50549b795460cf44db4ef780fe0df277ac2bb05c53bce0ee8ef18a82127a777c23306413bb639686210c093bae29685a50c093ba61198e2c9dcf025c0574ee583aa096276ac5d51da93b8e76f84749dc3135c2f84eaf86963aba72bc3110be510e672b84389dbf1b5c36a86211bc23b7630284ff0c213b6e28286109db312e42f84ed789720dfc2574ed589ae12bc25a850d0abe3b467288ed103e53b4e2af84ae9da3070c24c472186d60e3a11dc45f1c1a0fbc3908726817f08ec05f82829d9f08540f9469b86e61a6c0334ecd8a7e16cc303449789d6125a765c2fd05c13b2631087109d8f051c22a4ec5844213da761c283050a08dc0fb46738ce618aa759c13f02253abe11c8320853318ac33982989d47077417046bb841a080c35d4e818c3a18ea72ac64b0c3d38ee2dc8df685470a8c15080869c1b117c6c1c5330c091cd61f784f48e43188c239471b83520d8238cc21f09ed1c5615582a7010d1c4e299845f1ca91c3622185de8e0f08a418f464181961902132c55904c91c162408d82892f120424b44a58b9e129237ec3451c1913d62a884f48d7711ec35d46f580963a8a379c53d1d651b9629e8eae8dc700f474046dd868638ea369c5ff0db9123623c848c820f00ec08341d1807a07420e7c03d039d0dce01f837286eb00fc1ba40a9807202a2055c0390155046e025811a8233012c08c411d8096047208bc04b022d042e01d810a8173012405c40bb809202ea05ec049017907b602681ec83d701340f5410d807604320f7c04d03dd042601d81088713013c1c4438b809e0e2a1c3c04f070d18562ff8614894f11ec25346af8e421aba367c7210dc5005e37e80168cdf1bf433746a98dfa1bca31fc6fd0c7d1a8e37e86a88d3b1c3435146758e1a19d2327c70d0c9d1a2e34e868a8a171c1c28546c18e0e1c120e0c71503811afe38a87128d0b1c5434246a58e2a1b9234dc69b0d491aae34d86ce8d431a6c35f46838d361aaa33bc6d30de919ce36986828ce31b4c33b46678da619c230ec71b0c39196638d86a08c671c6c32c44178e32105a30dc7190c3518c638c8672882f1b0420b41c18cce0702033c63300cd18ae31880668c5318ac033461f8c52019a00bc61f002d187630e80168d2f1a5c34e87351c7d396e2ff8e5a863f180418f46058bfa1812247c479091d124623c8490999312146644cf7890633da719c20f1c6538d602a8e349ca312047284e3180ae38c2760c5551c9138ae1078e2a9c3f010c70f4e25808638920f9c05503e507de02a81f683f701540fd439780ae0e5a1c8c05707210e3e02b838e872b015c1ca41f980aa07e20f0c04503c102ce02080b281630104058436d890a0db2089c0430225030e02880c2896f120c25b411f80a6047a05ac041016912662408498893b120424e44b5890612d2259c483096512c624184b0895f120c25741df808a077a0f1c04503c5079602281e486fb011c1be449b8902126a24fc481093d1f7e02287de9d6314e47584d878a7a361a37bc0550ded3af61268249198d186e30d80169d7716bc2f9409f813e1482082c59b020a377e28e851b0142392a35dc54f094d18662ff855507d218646ef86ba9d2716442ca85f09cf3014402a82809be716b427285f09b07121c28e81e304b535d61e283ef07d1349e2d784530be933c668382691b45125e2d68df3092d17ee6ab816119a117e62fc858f0bf533261d983b906d91fc62d7859a8fbf01bc01281e28f2b35cc67883e31ae901a62d784510be1006603c8077008a) (ReplayFast.packedGroup 6 0x19cc14b46a981ca102a317c5950b220efc748442582ae054c72544218432078a20ecc23191e05dc0bd8c0317b20e4e07d82e9812a392a09bc5490b8238fa080c5bb1e190166025805919d50176317844a80b71434289828280b32fb4027804d1a1633ec1c984ab095a107402c85f11ef217ca02ccbed009a33ec0278d0b072612b420e810100b204ec687405985d2122402c804d19f63dc46818bed009e342c1c984ad083a04042558d130942017402d85dd09a21aa43658137023d0ba602c804d19f63dc46818bed009e342c1c984ad083a04042558d1305d233e42108d0f0bba1fdc7cb82cd022633a2210c04d19f62fb40278d0b072612b420e8101027510760278d0b009a33ec1c984ab1a2612b402c8bed0b2616bc2dc8f7105d2340c67c84251a1e10742108d090fde33a2363c5411bed0e4e0268cfb009e342c36381f7005e0e4c08f44258b7216bc7d285dd1a121fdc21282cd19d104ee09d811e8d8f013c685808501020e44018811e821703e40894059809a33ec0278d0b00b23e6c09c813b0726340c68784ab0bba344a02cc2c7000e01647cd8111026e33a4363864702153e6e7d085bd009a33ec0278d0b17da3e8a09bc05900ba04dc09d8cf51a1e3e6c2274fa781f2047a7d0c085010616f47d04fa58bba122c45047ef859a122c3f74fa3823e00c408084ad07213e860268cfb1f4207dc017811e9f43013467d804f1a162fb42568f768727020c04083929f3f084c0fb4f9d81f204d408f4f9b809e342c2388d0d07620e3c018811f1f3301ec2054f97826a04e467482cd1a053e560e181de9f270b0411e83209f2304f40894f8f896e3b3c2574f8d893e086c6fb4f0782ba3c1a7c5c1411c49160e2d085829f133bfc3974f859c2e021c27885f891d7173471f40ad815a23aa474c5ab1bdd1c4631f865a815b23e447688e90b9618443968621015a23cc3888f0311ed1c464d1871091d323e42aa88e88afb3a1c2bdc57d0a1a15ea252c47b09493dfe2d58e729e0714ec6fd4ecb8c0a3b2676485de815b02b447c4ea58e4a1b042b240ad815a23b272ec62d1d49379e2a0825c94870f141f34a4189721592478c4c10bbd23be164848e815b29042a486110e621cb439986c10c42188c05688f7148623d42d5860b0c12386422e852311de239c1fc84730aca10fc25c84bb0be217544784a438a9218443968621015a23dc6fd88f90a9223b44d185130a46150c29f88e7118a23bc1fc84c1133e159452183411c59369615f8e2f05cd32b62f08a598d7e1c0a521c8e10e060734352848e9347268c4764a2387760df250ec3851d821cc40fa83e6934723e44d188f70b3a286e234860a943315242948a1587f215924d1c59d0b3e16942d388f511de23844d1872d0c4202b447985391d62139424c81dd1efe0aec18885f9083e0b8a4d1c5a511de167c47a857f0b3a39dc73188f111e6135c29c8ed10dd1268625c82890acd267e2a485c109823df471f499d84b2097c4cbc2ab016126561e4837c8f8f1cc439786e70d7e123c2f081cb1d951d163a280ad066a28ca3e1c59705c11d1e51187308e8b02b419d833d1436267c21ec233087913b60ee854104b110f61a68e2c815b149c056843d08c60cd4302833d0b3a167c2d284ed134a28ec52c82bb046615046f347438d9e1c02395cf4b0e5d1c4670688e68bcf130424784370bc1160e260848c89db167c2d38a1c887b02b42938f810c0a167c47a44378d9e1c42056c5e71c1a15fc22f85a70b4a160c2ce83f9086e15240568335067a10f43e187c7142a28d44cc831103ba150416f849f05c20444087837906f60af401a8715046a096221ec33d087a384c4ca443d867a0aec18882e105c6043c21e8e13134110f639582bb067a12040ee81d90f2e39743f880b3006a17541bc83c906da265c4ce89a306fe1844398872f0e661bbc3618623095210f423b82f102c605e40ac8cac815b02b4293854911c2369471f87310d8215942b4820b0e66188c15d88ef06220b840ee88c511d611cc14a844108ee04c43a187471cd102b605688e111de3dfc0ee8541093e0c4421182de815b23843a4874511de3dfc2a081dd1e0610ac24c837906f60c44088810f09da39b41708715057a286405680348bcf179c7c24a1984c209740ea82350069179e2938a190bce18142d38a1694471b042b34a198a4e288c231833d0c0a169415d85af062228641704a239b4a10dc2a48a230e6238fc520c5cd11c5288e36083110a4e15242fc84b90ace0a241a6835a9433290c0ee899a886f10dc21f8a191482288a7c3cde10c21288e516834514452906706857f0a923e1a50cc437087e29046d285491432285c2e58f879f1637c43084f839c8618426d2c2bb068229160ac83229483149c2d386051c1a179a21bc43f0a92185c39986231f1610dc2f3c46311cd10de21f8f890a92185c39986231f161cbc3618f830a4e18142c1857f0b4a169c21f8a41086e285c15d8a430902114422985af1f0e3d6c2f3841f148a12746ee84a31c3a36927c5c3f908be11ca7c4cf830a4e152422e86050afe16942d38e3f0e66188c20d845d0b5e10fc23983f91f0f290c50b84810576166c2f482e29f07149c7c186050afe152471f87330c4610fc23983f91f0b239c19a8a2c9f07118c7c0c45f11cd3dfe472833311893c362a08f0c9efb))) (q (ReplayFast.packedGroup 6 0x38cc12c50818972040283fc0450082095a83ec5290a4a2d6a15bc5c7056d41ee29b850a9e1f08cc7874e618a9639822f3c5250bcd41e604b80b0a0ef267404a825e8e871d0c2b3507581c602d2258c4d70baa12c2839c4bb176941c625f8ba2a0df0974801827ca0db09748018f1c89f7126427d849e9f1b127c7c681dea0d7025405950698c4e1bfa833c2ad20cb14f42bc468984520ae40f482f704e219e434447c38b1e1f0a772c2311dc9418e25c8566a0c3157414f853d0aea096425c81cb20bf14b42d2848ea0bb149426086e70d82160c1e78564a0b714f41198258a0b31304395c72b026d1d1e2a48525026e13043a35057897a1eb282ac5a909824102656ccad0acd414e0158231133910de29885a90982410421b8f24a0a3130482746cf8a4a12ec367904ca09f0d248208f45026d413625d87aca097196c0a7504185fe171c2f040078252001a185c133061517ae27785ea9eb7120c7ad4eed8a4e3bb27e8c50f1fa1405e1d690409d5703cc7554f6d82463db250ec55514391a2e2e8868a91d71524475411b824e046a34ec3ad0d390b3609582cc9fef033480b4ff1819a3fda7b5c1271fe13d0e0ff8f4285d301041744d138a7a344a23fc1291ed5070623f81c09fc305147ff4f6984323da224ac3bb09291c1628787048b0714942c14faf8a1e3f82252c55109493d0610b8f409adb03346b64cef81b233ba35dc5c90d75278e29389e28deb048437a46dd8c021b7233ecfaf0cf9239605688e480b3012402c4fb581b63ed2779c5bb1de538ce0e18e329c5701147154eed9dda23aa81bc2bf206d3c7e14f8f1ea0932b9c59c834314c53a2610e8e88a08f039405a50458b7212721cac3b10729046e21a80f30235410e02581270c593c660ef8f1903c10746102848b037a074204fc5ad0931027606e80c3013a027a820c20d026618b281fc53d0aed1a7609985dd089d002e01f869d0c5a002c1b9400381c602ba000c0010006053a166c2cd021940f632f81aea077143428c82589c2b087c70a503981d2104281bc2bd00693d5e0e18f56a06b037c2055033878a0f5a818c3b107213d9621484270b7a3892142c07f1ec909f6142851904f9016e117829d00b60972817c4dd0bf140b6199892c9d0b0a94742502b81c202be04a80aea05308d4050502784521bf2812c18d08b5408e0a786570c8909de07782769eb304847ac50218a7212627cbc24103c913467cb84d08a43022c290501f832e0d6a290c0c7015509461288520a03b06f40f5501b807e0e8c73350198766021a80bc08f1fed3fee0b0803901ae048c7fd45ed8bd217b47174261809e397212bc2570a26098280ac1451fe5404e25081f6a02305cc807c1b51eaa197a806c0e10161402e04680aa9d57048c7558118a01308840434309824a083408b83091fb71a4c3294277824209dc7ed50078116031c05d500589ca14e42ba50038126036c058500181f204ea7ffc3bd08a93d860278f6085b70b6c169859a9eab18d47aa4ffd87aa02aa7fdc04b1cd13fe61de80e908153da616981e28d9b088427c410982523da204bc09701321482003c03b036a197c33086470c5a001c084430b889e1b341854495892a0df27cac26f0171083e1078f949fef0f8c05d4fd780763f5a7fac92f120e0cbc4be4ff3808203840434ff1886a04627e3c2031f8d3cce315869306093aa601e812700960eb4799412d825a0424754844a9e77088410c849884ef3cec084409d813a09dc0614721875e1c8270ac0eb1c293fbe01f83a51ccd3fb604780b8993305d40b18c989fd7150c7dc4fe982f2058c5e24c13886a304a367c48f0d9e1baa7f3c09b1c953f9660f847118390ba67df82e89fc314747f04fe38a920fc450e4fcd9f9a30e41678bf897d303245f44fe184be3d3412e4fdf859604ac0834fdd82423f6e07781169f8f0bb41824d859f8e36146204f43859e3d0a7ecc13102522ffa7ebce670c9204227eac0450082097a7e8c51d0b321204243859104ba09641c98fd09fa7399c2ee869106153d3624084871e993f4617181e29f9f06541434fcd85960b245fa4fcb81be3f2604980b09f8f08241028c369d1f06f47474fc582ea058c5f84fc3819e035c5e94f558c8e3d527e0c943097a250262cc17518b13efe010806b01613ef612c8fbb85b210827dcc5910c113ede641847119153ed604980c29c5338a40fb4c5982f22f02622cc4518b208046294c45841608146224f7987663de27d9cbff08e22ff27d8cc2d02be30725f7cbfb086a2fba7d1cc011925267e292899e980312042418c008d8b0464362844a980330047d18977897e13044bb4135818e399a085c13502153ebe31c80b88843120424384209f5b1204241896d097a25aa320c04d04d219027d5c1230231302e027804b18153ea66498fa5991a17746354fa38902120c4c084bd12f13e867d0847108de32227d0cc8108da31fa7cdc481090e086c0f1470580e601f407280eb0e093e5e33b862a9ef3120c24283908e971d2c3a680869e1b3234643847118693a461db837c9a270aa411085748727010c1c94c018902120c3fbc97b131212ec4c1467f876e1fba30ec61d0cfd05de0bb8c3117ae05cc0b08c011f1630820bbc7f7178e05940bb8bc51f162f023fbc17b02de060460b8f8b17e51076647816508391fbe07284108ce7) (q (ReplayFast.packedGroup 6 0x176426084cb131513362668e82891f15042478e83099a1ccc311872d0d2a1cbc35f8731056e04b473785c70b7213fc0808ef306de14242c084b90d821bbc35886fb204e1eb4441817102c6223c5a38b5d09aa11dc473c3f516c1223e88b8e0316ee13545bd4883929225644c283c509aa4474294898a8df723dc5238a4b08c20fbc1e283d90d0b05e423b45099de60de408084b903ba15042dc909d0bc2177c17e84431d460b7c08888831de604041dd90370e2a445227fca1f121e409c0b8816308ee2a2c1f78a90899b168c17f82b7025a39bc2e3872f0d7e178c221832d12cd123e2a08467869e43221fec509223d0b461f78a42856f04b41a285c70b3e0ccc19a82b707fa233215bc32f066a167c1a285c7056e0b4422e84cd08ce1a1427f85330cce38fc08090d90e6212e426a88e70dde123a342c45d1e35199e299852d1281119e23388fe899b2514233c5331e350b462cf812d068a171c16883fd8a66117c78d42d188ce0adc19a85c7128a0ab41fe81dd09da3d7c16843fd866a0adc4a284670b8e17644a084790a5a132c1fe88e6899714f4156822f04b209740ed86fa891f1eb44a14467866a0cbc47f443187da11ca1fed0db22421cc2168c2231a250ade2e38345025a167c77681370e621b0422f845d0a4e1524197833511fe41742e3859f066a04b41a28eed08be250409b872f0d7e267c23588f0825b39bc1a285c7057218048418561026e1cbc34286870d7e3fbc23382ff0b464154195904105f2178c25c84cd0996049c196832f13f62e4c2a085b9093237dc5ab81cb06f60b440778fd7025a03141fe84310822321415b44679cde119c247912313f5123e2338333066a234a233ce6f21060d1409b87310a92119c54c8667204e123c52a85a121b22e4a333c5610c022d5c2948b7108120f141f88c85218d123e73784671532223c15c85c7068a420c09b872f0d0e3fbc39686950d7e1cc43739027063e295428190d917261d1c82c84c1133e160c478848f06060c0406c83a50cce1b8a233c2b90b8e0d1484181370e5e1a1c7f787310d8215242cf85271dda0cd422e8467120a25ac82ec6d10446147c68946c5824e1b127f7c04d00960bea4d0c56521260f6a368c101134213b2233c59f1dda04dc39786bf0e621b9c2a485c70e8e41644cf858311e2417406c830306023fbc3688466a107420c19a912512dd42ae12c825d03aa00d4855809508b54496841832f066a0ccc2cf85c711a62414156912511da449e1a7906c8df715741f286fb077e039427c848320f141b6117853d20d9449611490db0e621cb4310893f0a66360c22e8d132242147c23c84ed12d5423e299908ea10739bc8418b9aa19b11e4297911c9e773cec18b50838b8e0d14737912513f6449c39886ef055a25cc8418b9322522954866912b865a2a62894c32d1532040425c84d50f5a2e5a841c5c71cde44944fd83450a7a449c23c8731055a2d5c297912914aa0d3c8415129a23a0f145b851279c7e15545b851259cde448e1988972a24308a488e911f8786344a88ec6010aae08a428545b78b6e182a88dc5a3208144660ea9052a22f15241a282b90a520fe42b284b91bee0dbc1f083d70a1205b418f5115846a13b2889c303060239a21ffc601044e14ac2854367868a04dc39886e70e5e171c15c860108f216843a39059133e160c2c680d906060c041ff83670d3544462c188f106de10fc21348f18b4223c2887c0d51cd139be2348e6ea21b0ae418f86dd044e269a885c36f085d44262d0852f091d441e29e82ad04ae40ec12c8f519ea2419a882c3ad0c59440e1a7827ea2030fe44cf50ff826e38fc2aa8b7aa1fb14f41f250fb87ea11ca87cc53b07c943de2aa8e3ea1d3155c87450f59a3e058c0bc8d191ea6329a879c22f050143c68018280a1df01f403d8316a1db14647c750eb82da32fa874c5551495439e2ad84b2a1cb1c8425950d584820cc486a50e386620cac48750d59292237429483f1078a435473050278aae409a6f3c2331bcd18362a1860ca1c30a040f382f6a1bf149c3024b6f8a9215545b750dd80a601440d350db86923cda86cc29d2199435e2a18f20a1ab09341ee50c9853a420a689c3450572116c0a490c90c2912fe10c903b1a25129e25f85c70dda1afc25382ed0bc13b5e1e285651dae0f9a869c53907c943463948ec09d8709f410a8ec2a19f04e408f4eed8a923bb2866c22f09d9432e71685131e4141ee1e2907aa19337ac18f506d8aba41b2863c31d0a1543162e08e62a187120c2798c92a183025480646fb854a1bea85fc28d0acd42f61468746a17714ec30645598ab20f1431350b9855a0d7a85bc5391bed42d629e825aa16714f412e44a98a9e12a2858c5250a1542be10882b2a15b2d5c5b883f1173541861179060a157147c1e483cb1faa00d204cc0b320d6026422d50a98a76181a853c04500860b9a836c29f20d9429626a8498a14705740ad8e4aa143395408c509f8d821b6a84ec047008a127a84dc5c715793c8e23d8f22a12f12e484b5099a06e166a84bc10112fd42560808b2ca12712e41b78df6a123280c25d8a06895f1754257508f878a142a253c547097e170c25345058a0a0f72846c0f1020d42068408af69d7f00c40198ebea1170fc481950898a964212843c52509821592842c3f10ac9420e117906f20da) (ReplayFast.packedGroup 6 0xd1451d4acf8c262b3a584c33513112be62a48616956b12ec25244478976111a522c34d148929e686283f91c1529661d98390946f15247be8e6292630ab485944978a7213948028df3092e15cc73e85f290730efc80444d189a22c6a41bc62d0c7a02e2268cb0915f21344230893089a32c4457c8b351d821ccc31184d10b6a20dc39886b1078a0fbc239843f084e0dbc1eb85231bf520de23484d08a8b172c73144d1966629645998b1b166a2c442e58839106e151421f8443088211145988d13146e2cbc73187310e5a1ccc36086210c463bac2688476946f2ccc59a8b110b9628dc5928eeb196e1c7251bcab509ca14e42fc8af907ca0c442998a3714f20d242d38f1a89a3152429385690aca082c06a84d09a27344c58d454596362cd458885cb0a8a2cbc73187330c4611cc1fc8af88a8b2ccc58d8b351622172c2a284731a272c241f78af8996f37847608b088a8b1b5476f8de10b3e16943088b31164a15142ab9005054a28da38fc3f50a4e11cc38f860494bf170430844998b72126252dc3bf1d89296657c8465126129461d380d1149704c41058e6884eb08440e3827503e5290e0ff8e8e8173022c05c46078b56181a50fc13d1c49285671c897e933f00a403d811292fb110c11d45058a0a1592447d05f1d5a3baa07ac0f51e45220e2ae822f053e43c412e44bf81de3f5a154c2a9097d216e24090c28f8f172c87b44a98b9212a2298c5311e491bee29d8f20838b07147b446c78b421f1a34cc4bd17511a165288a5f070a292a2ddc3bd0815141e1958a128a0714fc84e44ff855a13360ee84ed20763d4437944cb87de40ca264c6c108cd131e292848f898223c452c84678a960fd42b244478a8e1592218c53f1e41105e2948e6087ff152c1fa908687fb3ab430243c789720fb481f436b86d60df218fc5b90d8d0ade0808b928447065c7e7412d897243f207bc0f7056e39bc2e38223025a436c47b8331134d04b611180f7056e04b473786010e621cb439986950c460c7c23c83fd044e0f1a1fec34507fa443218fc345056e39bc07b82230e5a1a5488687330c461cc4096860107fa089c19890e312fa16ec47b8557129207d44ac831f05f20fbc1e2853908f60f9c4c2837f09aa3b4487343fd91ba279423081631c0627aa1b3c3f91bc50c7e87486c108120c7c1b38a4716c20a3429583f50ad10d9e17c83ef19090c7e5258b7b168e0a341fc85290ad1088e74180f7056e04b473784170c020ae411184790e5a1a5439886b101ee0adc0968e6f068a0c7c1b383c78662252417c895886cf23744f2816d02e214bc1ff422381ee0adc0968e6f082e088c1b38e6f0e5a1a5407b82b7025a1cc40fa83450572180418f83c7066225f44a490d309aa261423d854f20f625621e3c2a50aba28044f2844709aa28141a7854f1d8627ac05b8d7486cf39bc15b80f707fa152409687310d820d9c2818227078d088e21880f7056e04b47378467044e088c46e846113c9119e15c83450e5a1a5418f8431097203dc15b8e6f088e0cc4869897c888f0a942ae88dd140205b40b185390b7237dc2bb834f06f6411c20581b9196d10c673782b701ee04b41b384178a06089c46e89e509fe27aa1b3c2b9068a1cb434a831f1cde0adc07b83fd025a1cc436086b10b8e0d9c22e8417066243544ac441791ba27940b6852907ff38244f543fd94160cc44c543c7942a27921b8c5490ac9088e152855d09721ccc311872f0d0e1cc40fa80f7056e04b473783450b8e0ae41118507044e28044f285390aee27ac1f68d7508e602dc2ee90e086cf15241fe840906ce32141fc83f5168d0d9e300850b07fe0cfe29489e485f3155483d40f79d060d9c156853d0572171c1a2872f0d0e3fbc39986230e5a1a5435f87310dce119c2478241056e04b47378601099611e42d0858d05f241042f085df06060c04223844301ee2d442d091090a5e072c01e848d04b2095c1b88223046a0c7c058814b018a3c1207bc8f71292409c866833f01ee0f1c20b869885f3180415c872f0b8e39bc09682b7091e119c3998623099611e42d0858d06ce0ab41a284bd0992131c2668431148e216c5ae90270ab605c417c4431899a39bc09682b7091e119c3998623099612f425c8367055a1a1217cc4b9207e0fb42e3872f0d0e3fbc3998623086211dc23982f9035606b422180f521411a1629784ff08c21ccc3118a4b16ee409c2ad8163207e0fb423b44ff88c21cc43588e0907de1ccc3118684899b39bc09682b7091e119c399862309961cc447b8949219a0f144ac44cb92fa2d6c52d8461204e058c7018b7486cf132c737812d0572171c1a2872f0d0e3fbc39986230e621ac415b836716c2262c29786fa899739bc09687330c461cc4358848f056e25f45ad8ba707f241f427f443189721774218903e86cf0adc0968e6f068a440442d836688cf0adc73783450b8e119c89390fe88cf132c15c85c7068a1cbc3438fef0e66188c39886c10d62123c15b812d1cde220c23385230a7a133437d85491429220e24782b7025a39bc23385230a7a1334737812d091e0adc44184c107f213fe23084ff16e9220e737812d056e1bee2308b7b0a130fbc27fc6851c1113365ad885b06ce2d82265c3450e621b9c266829d045e123c15b812d1cde243c4be84cb12924404884898b039614f412c44cb92fa)))) (q (q (ReplayFast.packedGroup 6 0x6610e8a11028e0c5c2cc851d06a20c842c8850f0c1213e428a8573055a00641de8e87118641043dd47db843a28440a384f90a2a1664240850f0906164418890a70d3215cc15883bd1d0e22bc4534507891a28440a384f90a2a16642878591141208742838311214e1a642b983e505620ef43ee80868a0f166428e8351064208742c8850f0c1228440a38507062e1f6c2c8850f0c12284427c85150ae60f941588019077a1f7470b4a09891a1644287860909f214542ba86991cf229941888ea70fb71f6c552448d97560c44246848709020c4c0f185910a1e182452d851d0b32120c5d9835106420cbc5048b2c97671474287825906722eca7a3cc551ea231c273cca5b17752986240848314c2299425d8a5c942313e42ca85910be2284473c4ea78b323aba508c59909f2147428785150aea0d4419082ad0b2239cc2ca85f1192641cc5084e798d32324a5d4cba918e91a665d584810906262434c8bb09bb7376c1d683ab18fd376e7a38c8a989312042428e909753320c2518c4e95372a6c6494b998906121c7cf4a9b98aa128c63e4a5b8902120c7b44a0d992631cc2458c4293532ea45068aa48a0f29ac5558b41053a141a3edc32f16751c160ce832689f326a43ed870509f21474287831106a20d2c7cd8a9b1646096419589fc93531454382851d0906121c11081f704fe1f6c27c85990a1e1644188829d0c120c847538ba08fb71c1427c85ef0906121c11081f70a2a1474240850f0b220c543ed835106a639e414086091e1a037c1df85eb1d891f6e2418487044207dc28a851d090209fc4d482a514b51c1627c85ef0906121c11081f70902376c18883151f362e644d483bf1d8a31243828f8518e11c162408a5d0fb61c146214f858902120c1df8ec50ae23d461338c5c9893120c243822103ee31525ccc5990902120c5cc8b9514ae2b6454d81e9189230dc1a181cd16463bbc4fe4ddb89f21474287859106220d447cd860904b2376c7a88a9b17420ce44fe4f5189f20c447cd8353062a17bc2418487044207dc2408f511e1a315462183bf03d23b1452e87db0e093d462408ae109f21474287831106a23e6c5378259188607344e34ddb8902120c5d18aa11bb6281a74cc2210b2a120424185911d8a3a6480c49a989f20c447cd85ef0a3a1664240850f0b223c341ab8609064209647a88c428e0b28843ee81cd1f0a1c144d444f989061204279822116f213e404183170df6145428e85990a1e419c2bc8351064241ee8398a1311be0cd44eb5073a0e62d0419e8938a0e70ccc1988992a0af0f0482b48ad915a41c60b9816117e141761108b78a0af087c7824a118902120c5088a02a0a712042438e8a9ea33a9c7a88aaa9d4f3a9c820c339066629fa80cc5150a1e15e2614cd870f71309e5e38c2b0496309a134c269185122b64568bf2a0130f047824fe784221bda7e7c07f00fa3c1262bcc571872092c5e64f8f8b2a16442fa4a11942212f450348bf887e10b2457c8af097a22fa7b4d07317593d465d681cd14251236240848309192a762a6854714c1123654e84bb15410ff61fe848c9e8b310c62e824b17b93c96240848300fe01f427b4bab89062eaa5d9c481090642425d5cbab098212ec5d94bab8902120c8388baa9e47158c62e4e8b842e0782506c1cd1419376e0e68c429bab12f442d4bb98bea0f0438c4bb781fe3f9a5d2c5950902120c2c884f3042a17d45cfc3c109ed2e1e1de840e96f30efc7824b5f8a2614642ba4b37819e04a40b981ae963f2c7c6a9816f197d2c7e0b2817b19692c261de8e8a952f36046ed84711bad1e1e3c383370ff1211e19c833d0e9520be3c7833d118120a62a084d7013d11b6237846d1ba9199627784f1010d12ce4168831087e12cc4218829105e199423986d51bc23b0442346658cca20c2259ce190965297e1e28a1c90530fbc41448358aaa297a259c8350966210c2d28831087e08ec414466588c61d6a264c52d1cee12ec26487308967211c418805700aa01bc038882f105237ec1f783c50a1a14ec33284b3143a1342504c4bb09a112be26e84ae83af15040eb905290df21bc4368034812f02c405a853d012d27e602b901893132d7c17cc2f91412173c4c48bb916f22e1c2aa8e710b963e1c35642f985f2384c59b460f8a86183a17ccb09176e27e43988469177218046fd8ecd16be150c5d28a0908f2089c17c8b7893f32ee45c38ec116f125c610e82b28b9f25c454b8b1f0b9e0cc44fc45cf962237f45cf45518b9e154278fc5bd0a360f2c84c4501851a105a1f0c47921610f661f0850107b13c16241848109f12c4654b8b11163d3b4673e871c9c7b0d144754c3b85760d341914a97869a056470989f906460aec54b833712e10b06160823d06511a5e0e68c3a8aa3154471e468185762912336c3c906d9162e04a80348b0f162c2c383470d2e1c1a0e7c5bd008a010c1724009840e0a5c340866d0c5a00240e7470d8b8a1c326f1c54b1bc53b0e2ad8f8e848714f478f41bf840e090c0df81ce9d5b15cc2ba80eb08153a3e58b80f715a139f66f08612996f32dc3094e6188ca3baa6f1c4c12109344e51e8349157532de726905695932c3407b8ac8966b2ce407b8ae6966703dc5624b3186622712597c0f7124502b678080ac964b17048628f4511e12c6e2e5896496230cd44b84a27944e) (q (ReplayFast.packedGroup 6 0x376c2418fb708063ecc2908c65001a38c463b400d841a03840b980cf00721204243804f1ec218a431b864708fe0434166800d058e30fc7cb80a88a430384639809b18923edc2018fb315d2376c2388c63041a1164070817318e6312406784831fca14847188c748a4303c40278fd6880731cc211809a877722a40f2889c813731cc624809a86170884736409b96f203844d4809b19122f541e987ba813703844d48c73090212145bc837d07323e84098809b08961b24330855302fa05e45eb409b81c204c44d48c73090212145bc837d075e0eec1cc8085010601c45158fa1008e120c04d841d191e31ec5818943070a100a04dc5950b22026c106820903c60c2c2fb8c6702f60f4c3ed89468617120c2438fbb03ee36120f1cbc91f762f3204dc5211f421204243809b00722b947dd81e3179a0b1c2ee830a8a433e9c605409b8262035c7d08e670c521b2c31a844f01363fa47d08fac8137026c52e8c7917a214845f34a5d886a06645e18c1117c214860bd8520935331cc240848516f20df41d783bb073201c451580e11f42011c6408c7f17a6320c63a8131007205ec067804f13522eac02e8435174629746064bab841a08246318fbb18792e8e21a81a1181926a607d80f9135230725bcc591085639d47df839296ef10d4225482580a620924d4c9a918192cb60988123181d2c1e027804d18952c0e64183d317b114861e9852095d304c40978c6495cb00f401c8bc8954b035c5f44aa1807600f45fa4a9d9916304c63d4a61923203dc49546c581e61b12070c0e1186a06545f649c78832107c51543ed8ae63e8a070c0e107da31cc53089c687bf0f7c60049c7890638c42ca8481090a271c1be83df153a01a46004a9d99060f8c63d4a6f8eb61e0c07b875294cb3f343a64a61989231ca52ec1991bbd296e1d7837c87db31cc1f68c49190d12fe09084be8e33120424185710e310fb60708c73138e24ec1f6894f07be0fe44aa4a2b890212142c8837d077210aa503c51b20490386639851b140e038460b845b084604160b48bf281c3281c070810494433ea44c48a1199263c8c6434a09890638c2082cc731cea02dc240848508460df463980470b2a16642c88071032204121efc5150a1e15ca070cc73090638c46398a0701c2282460d40e1940e31cc50880e1014614742cc8e7508ba02d47f58191032e0ca400c8a2107be2c1419a8b7087bf172c1ef848316ee39dc399862308ea10d460a43df89020f7c19a8af087bf14cc51587250e3a1ac46f08edb07bd28ae19a8eeb160d28865b68335160528466248c87090638c41f18c7c94132824211817118f128260b48bfa87fb169429683fc8b17120424280951dee02c207fc05301fe162a503c18d1869271e2408485144518ee31d80a8935310d475547bf85e61efa457c1411ffd209607c8e4a8fb712042418fc08f7711bc0bd893e8def0c6c17989128bd70c44712409b80a2026a2c5c487090a01042c545a9842209e437b455381ae06c2283c5990b220b8c7a641eb84060bc40f544f78b52169c500428798d20b2462041e5897a12ec4c441cf80a201541434019803231ac27b81cf05da120c2438507039e0d0400c85531926145428e84810906079413f82a50e8613ca27bc7db039e0d04241848709ee07ec7a38a2a89ef00640e783410b2a145428e850f0b2209fc0f285f30aea1eea0e7c1cf115e271c2ca8591003217cc2fa83c1104a120428e85990a1e120c304836315de05142f589a909ed17ae28a850f0af203a42f549c7915e073c00c85150a3a166428785910c122bbc3dd85750af22de44d4c21b04b20b844e3833914dd22be0e787db9046209400c85950b32120424385910fb617cc2fa8743043e13bc15682b1010e07840a082e11f9a29ba3edc5910a1e182457784810032166424387bb055a0abc4e381e106720b8453747bb89062b942408ae11baa2bb23a1c5950902120c2c88bb90be51a662418487042207da04dc043090e121404d80fb0069154e00c85950a1e164425c83e50be61a620f2c483090e08540fb41cf839e07942cc84f90aa63abc344c5d1155629fc19a89108ba3174419d832d168117464c9832f1271154e5358a21067623e20e7c1e5003216642c882e10ba2164428785530d12073c19a83310c12284a0e7c0190b32073c28e8743147e428c19347438b2216642878eaf13ae182483946898b321a2449c8eaf11f11a5e28a851d22051a262a986890b22143c30489928d130ccc46f45538906164400c859905c238740e582e3039e145428e850f090e12147f581db0aa609747e883270d120a04049810f00691a265358a3f066a23e22a9cfeb0902120c144829d055a29745358a6514c214b454e85528ba3120c70e85150a3a1204243806f00a21f740f0829d0501154e3a1905e89f3143c7dc41e589f2098c2a981e9069a07922a9c483090e141a27cc5530906121c13181fb09f231520f2c48309022e8c28e8599090e38b47778aa1140e079434b45538906154c0f4850f0b2218245da8335130d154e241848704c6141e0fd8c5489f313440f48a3e891b41cc46f401989f2324c5cc84f90a2a1474240850f0906123428380190aea1a645d88ae9062207a42108c3704b226a200cc507091a0bf428e859909060a241a883210fb600645d88ae9167617442a983430d11) (ReplayFast.packedGroup 6 0x411425c911b104511fe45e88c10b3e22d422790df0e4a1b0429488a51bc621da227c45f1129113602280470b7214e424f444b8896100e02180470b6a100a219c043008e16bc21784690866112e4178c288867011c02185af085e218423488c10a661174216843f112a01d4039804500ee01e445a83f910ee1c7c2a5867b0b4a1b6c45386c114824112202cd871135100e234842e87bf163c21643bb8a4614b4293909d11350df62d68ef086d7093c3cc427b906606d44204261902206d440e4205903a1fe417f88b883cb022c063863b0171078e14e907e836b16cc28141b1845e150c7ea40dd81ba42ba0cfc3af06d504d601c80490269043671a8f1d03e5041e75081ae81ff2cbc4c740e19252038449689390aaa16742e086110e5a16d431089371c1a249a070c5af1269026e011811280cf001c1b785910859018e28a850f0cca15d202fc00706de1644213400d80c6031400380cf0192003402f8fc3177e01742d48bd9179601945e883650946019c5e1819b178a03cc04d838b0caa3eaa04dc06517a210d42dd8bd480cf033c02f800d1f8601745ec80c9177e16a45e5806517a2128c04d8051176e019a04dc0070902120c022809b1131019e02f80cf001a03245df85a917963f0c02e8bd900ca2f44251851d0b32120c5e2832709a20c6c033409b89162f22033c19f179d017e00680d700ce2a9402885a9189e017c07081a10135038624384811e8230f41c98bfd1e860904001409b81ae019c606800d154a16a4627851d0b323074193816301361bdc63740a98636244a04dc27b1f69017e06b8067090e00342408f41187a2a942d48c4f00a201040498e4b01da017c334866f0c9202a46068f6f01360bc4637835118c502a602080ff104a3f145fe82cf020d026e02f82f31edd019e0648fcb17d901962418485206101761df8718802b0d941c3400d81aa3172003cc73138e31cc24084851446001c0068015191608145cc8c50802b00340038067001a0054102805d000e31cc62480e10136313c238806481372e64003406580ca01840fe8481090e2e645fb8bcb1b0a10840f082c70482404200ac05d001a019403081fd000e31cc62480e10902121c7db8c03002a10840f082c7048205d404d900f17b1026e003800d00cf005424084871e822e64622405d801a001c7dd801597323612006cc730136108c0068bff01c23f6400380a9080631cc6248c7f01ae376c1668c1f002a162c5ea4015801a03846398c491fb22ffc63f80d7015200ec6458c771ec219840da8c73189203840d48f0c801b31cc62480e103ca03840068471000e31cc04d8c491bb602a420181310902121402e803b0c52019c32386830d560df403f83bb059a11347f285d9002a3d4c5e9401598ea05cc23f8f6d021a005460682c707163dc45d4405d81c20034639809b1892108c7d9400d800e31cc04d8c491bb602a4201800d01c204c417e842304c210140f1862d00ba19841ef8bc117de066483881b087bf100c09882fd03c63a3402e82cd184a0f7c0b98bd1086a06645e143df8bb20f7a202c09b18e631246ed800701521214240842304c21a741be807f08060034070813105fa162c80180b10112101401d82cd0c5a306c5f1863d1fe11016098848117f62fc45ef83e31fee18f432186c90c5a1a84225844f007a219c20284330bb6179a34ec40301c204c46398c4907762ff401d805c836b05cc0da452182c2402a0f1c03b007a00e40f18bc088072e6458343bb81c204c46398c4918ea013c21a8c0d03323074166842317f90b360af840284c331cc62480e103cb03145528fc91f8502a65048c72801b31cc240848514b603840988c73013631247db800d17b2098464180d71bb631ec02780391cb9003663d804f01c231cc04d8c491906035c7db81311bb6108c601803b03c9001e639809b1892376c0708481090a2ba400680070152322c6418bd91f6e035c2118c0306fa00ec1d78c7b009e079602e8629153a191c07f8109184502a6639809b001a001c0708ae91892376c2408485084602a46328c63179a2fe423880d700760df41d78c5f009e017431484350c8e302408480ff183102a6639809b1892108c166800d000e03845748ddb03ca026c6398423189203841dd8c7f17fe2f5406b858b015218a47f2864702110eee04d8c730846312407081a9077611c47d98bd30b16400c7d88fe5154a100e0788fd68777026c63984231892038405480d7154a400c5e942cd8b2a16442fb85150902143c241803b15422ffc28385dd0aee0eea0f2cc73001a001c2ca85910bee312428a84810a1e120c02482cd0bba2284455857303c90b365ea900317d502a60708c730c52019c32386ab0d3a2ffc5ea81090b16307a006c51d0902143c241848703fa00341068209040a30e46238e2903c100360fe8483090e31a410181f718a5001e05480e1019e31cc04d8c491bb600341308423000e300a130c0e118e605cc2118c02801b026c0708c73001a09840b9842317f109866398c49001a02a407080cf00722ba46ed8a0904c2317a006c0a901c22ba4639809b1892376c00682cd08462ffa166c0e1019e00e46398481090a177452d84231d1a013c5fd400d8152038406780390b2a16442fb8ae918e631246ed8173141200342ee87811cb900360068c76815303845748c731892))) (q (ReplayFast.packedGroup 6 0x1014208842f089616e427e856b089a0be4588444d88be0fe46eb442f8086011c75a44058086011c75a884f0086011c214843f003a112c42c85b90b822154263884885f3130444340378f96184c404401d85f200743f985a7089a222c706871d1bc2006c3ea8613102900762de82c700360be43ea8739089a010c0208037003a0114023807703e6205430987330c4610bc216888b0ef2117421f84750cf605d40bc81ad03560cf41fb8c9d1486327a17cc4bf080a16a417c87988b53101403a807300ee01e4423440588661014199833d0ead12fe02080450de5113622684bf10ae1f8c3d08041008a0cbc3728826895f156c257453184663f5225fc44d097e10160218041008a1bcc16f84050f3512fe2268043008a205416f840586221012226c44d08660ccc413444d86721f8a219c043008a16f46fc44058b7a010c0208045080a03dc6fc879d0de620ea202c041008a262437987b28777398c1bec72921bd0a562de8e5685271ed40da87aa849715242b341e3808a011c1be41b18086011475b401f814e331a00dc44d003e100c00d401f836216bc0238433008a20441308809208a3ac425c8803102a0eec2a485450e621b042b283f91015006e03a801b008e06c408f85af089a10cc039801f008a01dc03c81e311464114758849f0972135c458850d0a26148c2a08e1b072215243da824b10820d2c13f82890529092e2a48e3d0e620cc436082930acd078e0d885af089a101412584bf03c61eaa25fc1b10b5e011c0229045093e135c2a087a10bb61e9c39983f90c4619ea125c1b1008a011c1258eb1093e15043d74405889a12fc0d8804706660ce431d8eb1080912fe29a80750036011c0d8811f089a10cc00f804500f2152419c833d0666101482284d709720e4414982958ace1bfc6f085da8527010c0208045008e0a4c14a8249049a330c6548c9d198a0e6c02584be889b14c40d88043008e16bc217844d08ba3bac201881c889b11342d4845d1dd6100c44845a9808e06c40218eb4889b06c42d7844d0e66188c2d48403036216bc0218047085e10b422e843f10ba37a443945a98086011c3de8eea889b176c2af84330b9a06c400f80791d0618447318555089a16cc2d4863b907622c478083390fe516ce0d8863b09ba43e22c5c5a51c1914c6219858b0b9a14c438e8de10bb616cc73184330e3a3784741863b90763c043f983370ef1176e21985cd0c2239dc2aa886a8b6701e400f81b10aba16a61c784ae8b171c746f0843310123b04403453188661c746f081e3089f1e9476087a2880b1fb4780883285f30cec39e424b880a1eaa123c3310efd08160208045008e363c669824b1b4d06c60d8884f05f2091c219880301ee209c78087e30806217410284630ebd081629685a1067218143d087231b0e1afc82a88568363100c12382f9089e1304298843300e601e420585b30b1608142d48d87036116ce17c8531086616f4225845d0b663bec38e8de1106a201c78080f7105516ce021804710e622fc23f4205886601d402280770b1616a43da8873039a0fbc18b82051b2116a626084331df61c746f08835067211322c5c7e70ff2141641a87291df5113e298843305f2170412384890b16113c41a87a3080621cc22f8505111e16f40e687e68b1701cc03b80791b0e13f4208856b8082011c6738dd307a23762281c1cd111d113e2818403089e1ed2298c24705f2100c44888630ad61cb431085308ad720d421945319cc21dba281c5a10086011c397872d0d7e18842ef8eeb087e1174214447f9bd237c441a444f8e621cbc37386bf0b42010c02385310bbe10fc21685bd0b6a1fe20d8c1b1116111364368d870f450be642c85cf05f20fbc43842f9848e173c20182f91b0e1ecc45c885908be3bac39386230cf616f419c87f485f321642448073008a011c03b807905f213f420883f91cfe3762123c44f086617fc0398041008a011c03c847f0b9e227c42c85b9093e1134291854105f2104412387b288ff10cc022804708fe22140da85b9093e1134448844b0a82222c2cf845d0ad61e9a23fc433089e01cc022804700f211fc0da85b9093e113422585230a82104422e850310ba1e8442b859f0ad73c5c38e8de12189140e2ff8041008a011c28185051162091e2a483f919be365c6e78c850aca0f3412390688a0b170402180470b3e3bec39186bf0b51140e3da87af1df615241fc8ea488ff113c42a847f0806228a23fc59f1df61c8c35f870d10f9113e219807500e60114023807700f212e48228855110a227c227889b08220fe440880f710663c043f6831705fe36f2227c047008a4114442889f10aa113c87c88a2889f3bec38e8de1086620d4434443388662182225c043008e10ba219c44b116a01dc2198079089e06d427e88bd0b1611fc16388bd00ea01dc411831705fe36fa23fc077086601e4225844f036a13f423f88bd114a168445a85290b1601cc02085b30e2e1b9c3609109112a10440d883f919ba1ee4125856a88ff10cc2ed88bc889f112c45a8529086622f42c580471182167c28187fb089e11fc86f8ef30e4a1ee444a878f0d621b041fc80a70a09176e2e388228b671fec2de8043008e16a645f85de8b1701d40398045008e01dc03c84b9098241144534503889622d421988bd1182167c0228047089e437c39186bf08fe) (q (ReplayFast.packedGroup 6 0xf6238cc4e502011c5e01c803f078a14a41f883da8e2b12947268ec08e1314a41f889a08def038c15946e5851239122edc3490bb51b7e2f783628b5716ac50d43d987f20f620fdc54104663c3c0ee9076829b03cc0a6406383f207ec04280330721006e00d80628d97006c58446c780363a62332c01b0cc91aae00d8f1e8d4b006c4fc44978036125a2bec01b0af91a8600d90aa8d3b006c7074683803640da33dc01b1d1119be00d8e14883b006c20e442580361092151c01b0545195600d87148c93006c74346438036393a31dc01b1c4d179e00d8e22806b006c01a40878036021a2edc1e90b0d16ce5138349068e2ae22d4d10b000d161e2a88e4d0f8d15ae00d83bd1cf5159e09281168a6314946f145238a7a220a09dc3f1027514862ab8586889b1684226436b81e20daa00ac39b002909e615d807880630ecc01840dd84f2037227ec1ff203902e606380b8898f16f477a42e78b7a0b9a171c5bd05c512fe156905a893f16f4363449d845e41ba24dc5fd211d123e2d085e6889f1704395444d8b824162225c5bd1b4910ce294908a885f006c1e0821f1d35078e1e881e2880b0cf419c891088073b446c143878036428c73a4375826204bc2f1436b82d23f7a172c5bd05c90be60038bcf07a231ba170c6df0e11024e049900c8527006c70b427b803620e2130ccd719ce177467040bb8c7e1a8c05d8011070d091e1b2839b06e908162d7842a83c7033c29041cd8a4a1714221848e8363110c47841818a961b040fa83f11dad04ee1e2854b07cd04767ed811c823304645d084611325046622f846512e9027e14e8f1d04fa38cc81d40798b7a0b8203bc1751fbd01d62de82bf05cd01ce0938118808f0fe41f88b04808b006c0438e89043e17ca021c01b01d6385474485f2808314e4272809e806304ec0188390803f0bbc7ee401b803e010400d83350f1d007e00f801b1089007e219801e8083100c00d88c0803f006c20188c1003e0cec3c740378b4e437a00fc01b0ff500760e6801e8037078c00d88e9003a06c43fa85431faa08cc41f832d0efd006e03b81e300e600dc17c81b100ea1ebc292801b008a155c0218041008e0b3c6538d3309161e8422783d11ef901de03981810e7901ce225801a808b1fcc146879880370be40d88073003601dc1598041008a01e43cc81b59b1a093c668407980e60be400d80770566010c0228d8d059e34aa03ac073003601dc15981b5008a226c3d587ed051a11346c6401d8362078c0da82f9006e006c03a80730082011403b85d900f20c5c00e82b3040a226c3d587ed051a0bfc6c4824f1999081617c80370b420814123828d20a21e62123c07700ea176418b8041008a1fcc3d781cd05fe0934660420580e60be400d8077056600dc309872f0d7e01d42ec8317069217043a387f30f5e0bfc102401d80f203dc01b83490362078c00e854320fe3f541448233080a1d1c13d407983c6091c03c85430a6101e60f1801d006e155c0d885c100ee0be403c81b50bb213f4149807300360acc217836b04c111360218041049e0b3c650436b808201142d085250982362c6568ccf05920daa217c2f910290a4e17c8815051241fc01b828d0f35091e03b82f900f2078c0da85d909fa17040d88037003a010c0228405048e0a24146907f05261e743cc85a109820d1c39582c90596348a202c2f910761fcc1968778848f078c0da81b1003a091c13d87ed065a1dca123c5c1006e155c2d0852509821d1c2b38cad068e1c0c3f086a511dd06c60f182f9006e155c00e8043008a435c21982df05fa06c42e08247102a09843cd85a10a4a13041468cac848f0be401b801d069203dc41d879d217a09ea0d8c1e30866435c0d887b3048e20fa0f1c01d00860114202801d0ff2078c02180451a4a11340f18037003a0114165842f06a220741a48d94889b11340f180451b19113600e82f91162113401b41e3803a0be4458803703c61136144828d09350f360b38d5683c7113400e8043008a3ae400e82f9116211341e687b503c6228c2928043008e12fc37f824b09160b3c699449ba0fe1ed21e6c44d003a0be445880370aae17fc00d80730082011c03b8241044a14ac0e682b3114636b46688c5b0b5a1274380885d079a1be2226c01d008222e42268cd120fe093c3da444d803a0be445880370936228c2268746893701cc17c801b00ee0acc00e88b1006e011402385411de6127c24d87f90b3a12e4827881c893b0114023909d093a148c83144bf803a00dc73e881c889b0d2440e41818082011466380431a4a06040b38d9908b23552225c041008a3af2217c043008a364c1678d2e85f33c0c00e8043008a0be43fc84058b7a0b7c6fc881d0622210407b88b885f3007417c82c70f0d08162d08045040a362424585e085f300747818041008a1bcc3da40378036007420187d8803b006c01b801d0e3a37843e486131005007601b82f908ba0074293854921be3bac2d384050e621b0400d8045008e1f2442a87e3208a3bcc25c90bf0f41101601b801d0a8a213201bc405003a15242178545003600da217c3f90a4e006c02280470e621cb436086210aca15a42c584b90512411483f87d1051a1eaa202c2f908ba011c3b784050e5a188419d8eeb0fd6221419e8ef30f4d101643c85cb1cc6007217cc01d0ac201d4039807700f2) (ReplayFast.packedGroup 6 0x16a62c885a88a6b14d46dc8d4705e2368229ac5351a860bb469e453585de0bcc6ce447b890a3afa1e8c0d508f5002e23d80d907a100160058005002300fc316863707aa3ff4008869a800b18dc00244fb80aa084404344d387f20fd442544a98a2608dc1178f188607083418141e39aae33440f18dac894f0154043430785e20c1a23dcd6d19de33f21f9c3c108a90f4e2378db087a3032c67943cd80ae0ebc04343698052047a1b3c129035d0c0e1d68fd283d71fbc33f83bd0859004e00981ea860315042d68df685f710d443f42f7861a1d5a00ac3e31fee3dd400a40ab81a6187c31686390c6e401c1f780aa81ff03fc49b42d78d4a0f0476942a1842207ca145c12105de007c7ed830484e305e464c422593120fe41fa8b44838307041128ce5079e336a112c3d107a637420e0cdcf19be0f546eb41b599fe0f8c6d741b19d7a06d207ac3cd19a102fe07b898c81230aec048893708d216da048c2bb125a0aec49c8913014a165c2c986d30e621cb43608621012224cc4938efb08be28641fc893509720c442fb843f0f91024604882bb014a244c49c86d30e5a188407a80bf125d03d629c83e509ca24d477d892681230aec052891312721b4c39886c111ca06c449782a11266024425c84d50fce1342048c2bb036224bc2c982bd1272029448986d30e621b0447282a1126614e43c385570e5e1a1c37786790b9a17f43aa87590b2e0ad467b81012042134446581cb08f607a43d684a90a6a08940e08de505f60bdc138827307420da435d812505160244269861f0c36167c07a42a18aae149c15084b90202249c1b388ca83630aec052891312721b4c3968621017f1fe477540a58576029448980bf11ca0d2449c40bf857602940d88935017e167c2d08937086224ba05fc0a5057624b405282bb1256244c0d889350b8e02fc4998597088624e42a2872f05ae1b0c35f84a70972178c26882ef1dfa3b4a16bc7310d820a8650c892683630aec05283110eb60d042cb85930be616c41e0835b1a4e0a8a05fc2bb014a244c3ad83410b2e164c49c834911ca0a9405f8935062217cc3d18360817f029415d891312721bec49b892d12561fe42cf84430b9a1d543ac8edf08ea11cc06b8929106a0fcc39791131dfd02960d88345068623e41a080a5017e237c0ca809e817f06c41a280a50666264c6fd84690a224092052c1b1068a0d0c47c8341014a3c4446f40a585761f640d88345100626442e3834311f218042cc85970482089c29b833313261bec3cd80bf20ea102405282db1b2e093c66f40a58df6090447c8793057a0a8429b82410f1a1e4405284fb05ad0a8615083990546044416f8e1903c10b5e16b8d7119e632e41808303106d0b5e8898d0119aa02e412786391b22197416b8b371a5913ee144898d01ba256c2a58417078a1bfc3138c6105da3132052c241014a335465c82ed0192332c06e8c94817f1bec4c6899106821e4c2cc85970b260d647ae82fd05aa0b6c187880710161c0c35f85e10bca168421f897f085a14fc71c84fb06f239b42af80bf0d05202e37d898d12ea119c4ad4809823e069a403c4b909822852401c34103620d141a188f9057616ac1888359053a1232305c31106b906c6305891f0362248c492834711c60d04199906d11911fee19988c88c1706c449189250576246c30589210b3e17041dd845f0fb1182e48d89230a4e0d04188891508be0fe430589188363246c37d82bb123e24942d589210b82431439786bf1232110c0d8891d1d9a117453c87d88ff3117c493466d8cda00d23fac75b06661e2a3f9c2d51c3d1fb66c08185197d05ae6c0816b1a3d1eae3d58834892f16b424b43c7870a12941e383ea8fd7050c074827a8fcf3c2c30946cb80a21b2a362c3a90d891f8e1f18ff71eea0e22072c0e5076e102a3f0c1c903ed1f6648a894b068a249a3eac34312491f462348dfb0a22116a3e5c4711ab9085602a8215010d1f267058af88f7b0fe41f789548f7725bc49f83f1129d1ee61a488e48917093c24582fe8f6b011c7968b1c808f011c57a83f515e11ece6ab8d5d0ac6358a0e7c5130a1a073a3d7c7af16462b641a18a568f5f1ebc519834915611ebe1a3834514491e86149836085ff1e844e7834d05fd1eae39986231c051e9e0ac86428f4b0fe479f47a194061e844e180f70b5627fa3d1c1b70372199238dc3c9079600d2305c5490a8a1cc439986c10c4615a423b82890e3513de15e81e085ff0bfc2d784f708ba1e8c3058a008f4713dc46a846313e913de4e184f7139e280c1a28dcb08d21e86500833511a913de4fa87a11402280c4e185cd02b23c244da89df09ee383438e8de10c2215544f447a188d237fa17fc9f513fe270c50180f7139e173434089ed136a27a422185a305fe3e2441a46ab87921aaa3cec175197d0546161815106451e6e4ba898d07f2252a3ccc2ff0b8e178a3c7c1f3042608542f947879ca207ca33ec21b04420b921bec37d0a89003e12480cb040e09ac14b800f0cf91dfe03c82bd03e51de607290788237012c08d839f1ca91dce093839f16ed1cae2a583f50e551dbe079814e8ebf0d1c79b475786b6085c03c44d78baa135c2d685f28e8f0ec481a473d8baa1384034473982663cca395c473213e1592394c1b9036e021a393c379021e00d238fc113005e077a1ecc039007e))))) (q (q (q (ReplayFast.packedGroup 6 0x371c6bc8d491a0a0324098807f036616f433086c90ee637043908426818725cc4ba891b12d617342d28f1a80ff19fc3c8867f066a0cec53b404183aa10a403f864308b6026445c85cf00820f3420486bb0f6a0cd419889fa808321b41e485170a2201042b984e5144501fe21481d50c86116c288851f079622e416e899d0b9e08144368f9d0186094c03f8ee51121030e22d83cb0a3e14444ce83c910da125412e829d055617e40618351034d01fe7ce851f0a22267445c85cf0a2e0f0c80180b1034e01fc1a789951eae12c445688b517062dc45cd8b571fc62e5a16ec2ad05b907563d3842911560754453463990c2218c2608638914f067445e88a70306234c496832b120922f645c860b0b9d22e642e884f116311943cacaf516b203dc560442b90ba173a1e6c973205a234a0eac7a7116216f445584290856109c088819911720a9c1558655079a0edc1bb8157033a066c34e868303aa1e5403c48b984ae0b640ce835891631e9c21488b1116b19fc232833515e922c63c88972915b04645ac48ab812a06741af80e301611e56188809f0f5e173c3ca817d10b922a6482833911a522964fd8973066e2a623cacd771a7635cc3ca88a4914f387c1ae48a5886a2da2306c60d0169029605282e29147239447c88a181ee238a44fd049066a2adc51c8349167522761a38706913724dc487832b11b92266499898b112b0ccc46c4429885211aa448c205021e1c6a214c42908111fb63f6817902fa3392445ca6112c9221e19988d0910b264c20288de8ba3174453f83351555220e2c5894490ff29ec485898b065e24ca181c133060510a63d38428869708e41a58e8490fb16c42cb8df490ef174448841d383a601e23c6c7c30f190a060f882808ccf084c0e3458f867a26aa2b8c333107110a6214846a88db0ccc19c88fc885310a485d86670ade15b42b8846d08b6010475683b71c76163a236c5710ada15bc2368ead076e3d92333c429103a116c333804180820812333c81d08b60f2c2368511085242ec2c785b9084e10ac33386ab0e4e175c0ec90a48ccf3cec1b1458f88b60f2404c8e91084e16742de88770b1e1a6c33380e10c0a1c741978de111f63a0c48848778c6e1a6c43b863708c221e657f884b96662d9231bc9371096263a2f0c59f1e51163e22f858f14e20ce44e4458f865e0ccc4d64429855a0b7440e845a85bb14f428b83c91ebe18dc04b877900f640fc24a84270852163c2de82dd022516862d085e090ef04645b348738d7e1e6457748718b961734565483b90762e72235c46b152d21b62d784268e3f19942f8446d81063e62020c3c9079616bc2138e91076e0104205807d00f61c7c0ec8726846308c401a446b88da35f42358d7a909f213c590486b81be16ea434c5110a2e15e2433ca6b1d3e2d0205fc989126602fc48f4863972a2c6407b8ad290972cbc4c9427f855a0d3c425834f04fd213e4278ba090c32e7458e80f715a921764ba885b923603dc4964859800e0f541e78bd284ff08bc87e855d04fd215e1e083bd0aed21561e083bd0af5213e07b8ad6909b0dbc758484b8aba030478e4847964229548138ad69077211c41d83f5169121261778d2e84ab1204241856104aa216a423c3f91075099e678826704d633ea145cda91a8234ac1458daa8fc70e743f140f581ea34aa422c95b12ae24a407b89168ff30e74734478f8ff234aa37ac1c90f1d02ee37a80bb0ca121060798faa907f167c72244678a4e119a090c1211e29010e1de8042801300f4004483b96e60fc45ac43d187a237120b2c16502c22f5a41cc8db119603dc464427f842a09fa255cdab1a820bbc6d440638956018a3b7c08f0edd154e2378552906f16cc41b8b3f06862bb241bc5b314d120ce537879284973904721824a89b7067c26d8e308a1b1434289827e8e371c6c22d482f9f0615a2415c1511e12044a413ce011dce0c92412cb1f0d35208e18883628f2344ac59040cd819a036467f40d381a2034c6d8416782ce345c3c88d4e82cf059c3c881611945059e0b38d1a903b06741af48158192033c64b4811938a269c0f48a048ff305cc66847578c4e321a0e3c1c703e5128e2518db68ac71d5c69482c91a4109a61348be482d705ac0be87f882d705ac6a944a39b36128c6d743d18ac63732005c3d10015202e17982f11b750bb66a58d3f05da3512403c31100f11aee34d86bb030a32e2401cd810ff3058c6b0469b8d761a6a3fbc07100da11523facd2b1a6e158c69a47d99bae36d42b18ddc8f9339ac0a744d789ae38720afcd7b1a6a057c6ae47bd8f7a35ba166c2cd1a55138e27180868f7b34ac0af8d568d77058c0be86ba8f3738743f082e48f23057c0b98cb089ef0b8c27b82de8f1b1aac22d47878fea1d023acc68305c51d5e16782cb1b111b860a3831684e309c4370447b88f60e3a3aac0851ecd1b4e4568bc720e22f040af8bc48d7705e4659469b997605b46a8467f920a25cc197892c8cf3263c49a832f1219097e287851d04bd18e631c817902fa338a31cccbd030a35fa31bc5111df1060e31b81831936061468e463782f205d40be8ca48307060c0bf8cba84ab158412a46278ac21eec3de83f5127509564bb87f682cf059c65c425184aa09422f2c36d00690cfe293852b067d0b3609482cc800b0f5400245c784320c5a2d6c3b308a9) (q (ReplayFast.packedGroup 6 0xcec53b815f16320b1477541158d9221c42ea805b0a921844398807f02be0cd45c9852516e2045415186ba822b157c08a415f8b7a1754770411583022d5a02dc05b1e06057a02dc05b022a07042e7822710b9070608a85cf00b6056442e40af8ab6175a02dc0af02be045414287f700b6070415687d1016a09c420d864303a9070608a805b015e057c14285bb038209c40af8115050a13c405a41c1883621a422d40af82be3c0c0ac8115050a15f4057827f00b6060c457841f03822bd45ab833313b915f60af811509e3016c278427f83aa04540af828504fe173a278c2ad10aa3b1c1b1427f88ba3d4c121884f0f2a167c19a8b231466100c558415f822a173c21f815f04fe25d44b784691d9a2c944b5427f84fe04540af875500b60d3486584b58dc20d7213fc11502be0a1402d827f096a183441244b582be045413f85b5050a016c20d82711bde02d213fc11502be0a143aa805b1ea609fc2e78ecd1e4e18e213fc115050a3d4c02d827e82bf057c1c3c159044d057e0af81150855057e27881150fee016c2e7828502b22e1c1c3845d0836057c856883b0b3e19fc2e086050e3a37840614387870e12d2278c05b09e20d3c78881d489e304542e78861109e1ebc2938335164622c42f044b58b5a209213fc41b02a743d40bf879c822b16ac08a827f02a6234c4b98339120a30ec102427f822a054c25a84f1022a09fa278ce1112ea25744b9892d065e24143b8845b129e1eec1e186ab143a17544b644b5822a10644ae845d09e225bc13fc94f08a2114c08a897512ba09fc37a84b489e325cc4ba85450e5a188401b8eeb120a3bcc4b541158b560452232c5d30572163208ac1151742119419e89fc88cb054c7088115023f2e8419a8b22822b045430b815300b613c208ac61708ca04540a9841b08a6016c08f86d30b5e1144229834d21ba19241b085e90bde3ddc2be886b034d047e02d8f39016600a408f834d034d185e23281531c2114862ae829f20c911960a987d108c913c604c882488cb075408a805b055a13c221cc5fb1add0fc62cb8f76858b119457a411582a616ac08a8227869a384478482dc822b16ac2ff8b6f022a089c1a0834f07e2185c398872d03ea1b041518b1d16422c140238af51562149c23283c5080609942c086f885471cc4358816d02e20cd45cd8b7116ae42b42948e06844f054c228845300b643742d58711040904560a984090b56089c08a834f07e20a8c438884685470ae419a8ad6844f2c740238d5c822b16ac113815300b643742d58115034e400c21c83f105460b1221cc3471a9a05e465741158b9616ac21f811503421ea41f8852108721d7a3d4c453054617a43e5851d0a2a0a0a1f8c3f114a5054e0ac8153033a016c2298451125a1dc42d589730666234c388c65505890fc652a87111499054e2d58153033a016c0ac90b904090b1640a807e82a716ac0ac8153161e089e19a8b8282a70564228845302a6089c41883f0844f054c0a48227066a2e8452a85cb1d3a211a113c29d05461ea444b822716de1bf4406415382b2067402d815316420cec40a8a7682a7016c0ce85e902a605640cd8149066a2e8444985cb084a1fc415a884714aa0b1413e48478ebe37ac44e42c583920b1440ac31106c11c4652b8a4921a21d122f4c5e906c113c62d58710892713c424946f58b5e114c37485d50dea3d6a388c82300fd1aee4238ba0896b23b44b685db12350a8e22984510545087e4ba88ed1236409c496405b828a12d41f9821f1fc23d8c1dc8755028a0d4c0c687cf032a0d5c2bd85cf0fa21c4402d86bb063e081202dc05b04091c461ab857b06a63cf418f809f0e211f3e7848316896b05140dc821f06261a941ab83530bde17a4228863b052612d4028888904fa128c13387ce843f065c10f47cb8b5e3dda3c8c5110a2e15ca3b9c2ad04091b2619a8b9a8d771c442e745e78b7a0b8c2cb85f2843f051410f8fe101d20ef42f3835b09f60a9432486e90d91179e10f83bd207116b635d845a843f051410f85ad1ec60ee41f987f70eaa0d6c0dc818d0fa2179c3b982ad040a1e9c0a88f931e0e115c2f247738b9e0d6c1598e11063e1c4643088630f5e13046e645e79cbe0a74102421f837206440a285ab06b6114427d8711043e165c2ea8a450d920fc632a8204843f114427d85af1d76011410f85e7004a214c40688650d9214d476183f111191c4615282a310a62234406886507e214d21e8c3d11b551b26444887b101a225c43285db0f9d1aee288851720f11a8640a80c719e913a63e58d5289cf13a427380868d37144428b85768cff149c5aa466181e2408c84644b18ede1c447a4449585de159a020c05f00810b7645282dd115110a62ed8b96808339bc02041b38e5e1afc39886e72221030e5b78610808310a40d980410c860812020c4290366190c03f8429008206cc3218495034a3c447da87af0d36030a24ac429008206cc24a81a300fe10a47ce809f02d61ebc06144958366069c1a78041068210a403f80c302d61a6c087845b092a0f2c4cb449588b6144428f83c90d41030e4b9897512ba253c48d885d11da176c2e7896d062240bc3c6896f03ba149c06141b3836610a43d3820485bb229419d833d136508161e681d583aa0cf419a89cc83ab27ec1988b208367066c0cc87a7085201040ce809f0f5e) (ReplayFast.packedGroup 6 0x26e203dc04708c6007403d80c302a63b0439887330d62188c0538a890b3e0df419e8335150e26b41078a7082a72a34554811f8b3e25f2061c4630bfa2a4c3f287e915022a3c2e585331df6167c22185e10e461c7476f847308ea1b0c35f8de107f60fdc0d5870d0bc639dc1068f330c3e0bac17786a700b60e2421d407b808e118c061811f1d821cc439687330d6218843118eeb014e2a0c03d85391d6213943908a6d07ca12bc50b85db150901ee02380c3023e3b0439886b10e5a18843998623014e1b04204807b066a29c2053c4630a66142203dc463069a384c0ac807b13c618142ce89b7148a05442cb80a6823f11f420240c3867a030c70989ae803b007408f833b008e2db45c88b8d106a1cc43588b5108c21eac73881a913e2054c747411f808e0cb419d801d066e0b1408f8443067e21e219bc047065a0cec00e83371d821cbc35f87310d620fac5b28e131ce2283a1f5c5a308861e64562833f88c211fa107c34d041d0cde7098426865b007419d8047065a2ef45c0804716ce110c2d183ef08e621cc36c432d88c22d9a00ec01d066e0cec1968b1682bf13bc0af4337803a0cdc19d833f07d5104e1f78a5e867f0cb419f43d98a8a1ccc31187310d8207d4358855508c20f6450c8433027635d420b8de91ce20e9c027820b01961114339433f808e104c59c823309a22bfc39a86b703ea1bb4398833f1a26394a209c0470a8a0fd439887330c46104c2688a5f15fd104e2d7804715fe1754360846114323cac6f443eb803a0cec1968b0c867f0d3c0ea4337803a1742119c5af0baa12bc39e847a803b13d400e8e1302a9083e11990b91c024304498418187de239a0b3c34d046642e4156818112620d6c0db885506263fca00ec01d0676011c1a68e13041e059c70980470b960d3419f83370e6a1adc35a86ed0d5e15440ea8e7110210cfe2aa8b5d08262b8c3568de10d6638fc1688d75069202dc1a5868482cf155476087310d6207d437786c102ce0fd419f85690512104c1c287350aa20fac56281e703d202dc13e8a46882728147388b5c841f0cec7098412803b00742aa8e130676011c1a68ec10e621ccc35881f50d82188c10784af06fe0b4419bc33713c9083e0ac82c10baa120c02385af0fe2102403d82c302ce029c22e846110be1c6a0b3ca0b1ce22d82053c55507ea0cfc87d856508ee10fc25c81a90bee3acc0b3401d8676384c4f588750baa0d34053855b0dd2083c24b8b4700f600745ba40a79c2627ac023834d16f610245a3807b07f2029a27ac4f51722384c19e89f289eb14fc023833b176a2e047098a1309ea2d9a29fc33b118617541a68e13142614fc2ad86e9092e083c03d8b67003a2eb229fce1314262e04023834d17760fd4204807b16ce029e0538cde89e3110c201c5a30f310eee2e0859f07750b7616e8a3c823f047c59e407ba0d63cf403d415582aa100a1e6c3cd09e226e41988a7c89e30cd42c743cd86760f3419b89d4897f0cd453a4429887e17da202c429080a0cec4dd447d9c261742215c0b3133e02d2155c59f21bd055619d833d1361054e1a68e111dde0d7c1ae81550fe60aac058815288532aac19b8a12884f2a44209c33713d501ee05980b51e7200a403d880888072a5419b89f08307060c7c5882485030d1c398872d0d62447434a83dd0b1205b43834237846e0a021edce9710cd0f36196833113710f1e7ce842c870f167c2ef431d82723dda16eca2901ee299a16acb4f01ee2afa162cac916fd07c62af81f1096d0ade0ee8828844f1cb43108744843f12e418f411f865a2a9a061c33b066a29ca02dc47d08261632023ce6f070e011c1e68047044e016c0618771055a10ac188811e8187011c496897512ba172c0618731043e0c744a7897512de15244b9893f0f761024642849a843f24fc4b789750a8a1cc40fa8549129e1eec1e283e9016e087c13fc34f013d089e13f822700fd0a8e2cb85f484ff056403f41c59cde0e1a0c0c34d1dd212fc1568eef06be0d6c2cb81b7055207146f98316808f39bc023868105ba384c02341158a520602023c27f164604542da805b08d2109c1b78b0508d216d42d590a91bfa173c58e89cd218a14ac39886b115ea011c1e280a707b509fe13f8f03022909fe08a8dfd04fe0cc44fe427f822a37f42da805b08d2109c1b7827f0b9e03dc5b785cf0b6a21845658ac713823b0439886e70d621b042c188630a7e1e5405383c50e1109fe2d5811483ab0a942a884a503ce12e428683e482bf1e8c3d0411582be045489381d482bf057c5198b2110622c8c08a805b156209fc2e7859f1162100c3ca427f83aa01fc18882ad023f047c411415f866a2e845c1811500b6213c56b85cf068a09fc03f815f172e394c39881f50dde0cc44fd829f1742153c2ae8b8316e20f1c2c380b703ce43ca13fcad7109e173c5d08a5500fe2dc4789842883831574152900482bf16bc25784dd0baa17dc2ea84830b7a1fc416a87210859047e3d185f8822b047c08a85cf10c204542e7815f1642167c862872d0c4222c486f415f822a173c19a884e822b047c08a815f163a2c3c59084d10a8a1cc4377833b14ee2ac40ea81c1163243640808a3304e312e43f341c1956a2c120afc6c9022a0cd45c18b9700fe0cc44fd8b710e2a12e425d82b6822b016c08a8b1d161e2c842a2872d0c42))) (q (ReplayFast.packedGroup 6 0x19c215809b04a21c5453040b389061204021801b0a1e1644304805d20ae13cc28e85991e1a11641938772808713e412e8105043a14742878043032e0d6c7dd80b304b2411a021c25d020a087428e859908b20c9c20d850f0a2a15d400d8a1113123ea40218fbb0166066428785150aea147479c83530506227c638425d843a006c240848309e6006c19f901e84a3134446b833313090876082841b0a3a143c10e819906c63eec12c8251208e02ca128c51d0a1e096428a857514223c345cd833d13ed087600d8481090613cc19f8362820b019c082801b0a2a143c10e88571ec50876082801b0902120c279818d180a30940b48198820b08740cc845902090876033801b0902120c1e086cd06c5066600d85150a1e15d47d1416b9f5220dc63840438a3a143c7de804282cb30d40b18c248273006c28a850f07d9026e00d8947106e0be2021c01b0a2a120428784830af213cc510401b8036281c0b28043083604e42cc8481013637d43ef8a6482cb16442ca85f50137010c036802302720c44210874d022605aa021c09b003606640a281650b2a1644021901e83333e3c0b2c01b013603a40b283bd0525059600d8143013603a413d8e928137026c0cc801b0b2a164410e8165085e17ca0b2c199043a04e42ca85150b32143c24185910be605942bc84b900f22e9420d86971f9a23ec48488e10fce006210ec01b06ae17bc28a850f0ae604e4003836f090228444bc8311084228320ccc5910b2a17d400d83570b2a16442f8801b0d8e13bc2878609027214742cc835306220c8421082590eae226204dca0700350196036809a803701942408487043a166400d80791e8214743a1893120a5006e00d806d0046044c0328f4d043a006c09c8a648037006c22980650b2a164410e85f300360f040cc421d80ca121c2418f9f043a006c2f78147027216542c8825101d6010c352825c84a3006c2f78483090e3e7c1288485072204e428a850f0ae6120c54d8757130109762418a9b0eed0946228801a8307001c2408c9317ba122c621416b980a0b3c62141658b2a1454240850f090616442bc831d0be504fe506897880cb04fc00d85950b2217cc03283bd0a1e14542ba851d0fde097412880b280cb120c242801b14b204fc2ca859100ca17ca09fc6df0035037e003839b074631d2068c3931ce902ce28e850f04b6001c1b7848108f9019600d85ef0a2a143c2b98139090628444c08b991535006e7c78067027e17ac033813f016618bc5cc8c55009a3eec2ca85910be2017462e816502720b7424084831d8a1584068850f0c12097c28e8599064e001c01f87870622006c08580df00ca05ac0c18e6904d20a6216ecf4f00520c4475940b385ba02cc786851d0b320c9c28785910c12019c7dd825f040902ce0338f0d1cea16542c885f1016612e47dd813f027214742cc84810906117427c897312d61dc44b685a50e3e25bc2a383270dca14742878259040903460068c2b01a22f1a128c00706de143c24382191e31060e1ec80068167145428780e3016505ae59681828273094409c801d0b3237d428d841b204904e6128816b0272106c3f642478c521964123416b8b5205ac09cc25102720ef43544139803a04e42ca85911cad04e6128850f05ca011c174841b0272181c2128c9110b20d66231885e85d3007412882e905c90c7610d8b9e85d3146c20d810f05d2116a172c2510bde14542cc84810a1e120c00e867d05ca2e7c283857885bb116402f42db8e160f6c74a42518b2a16c400e41998c921d0a0c1cc2f024e301a0b5c4590da504167e28105182d05961038201186d04e60b28bc7186205bc60b40b38af23c92057c07100d61042044c0b309c202247ce80b3011206640b581a3003a16f41ac813908ae0da41f8831d015e0b9a059c08903320cda044c4e3084e011c25f84972006069c00e834f08ae400c2b0836304a2411c05980b50af600ac044828507d63b3c0b1817505b2060c16e4251a20e0b6c057c0af04a1109e24b84bf1f7e109c02044e3892e13861569074897f125c40e82ad0005125e19b847f88b21fb223eca0d1e8a0bfa19fc5150a1e0cfc2ba447b80e201bc782416582ca30840bd8bc4867f41742bc42ed85da0bbc19f436986d202ca1f8c5bd07e110ee15885190a2619242738573076e42da16ec2dd1add109e14285ac882f039c15944058a723e321fbcc59178e05fc5f9417782ee017a1f5c4e91abd0bae6d1880b1a95029e22180a682eb05d41758d1e87cb020c042831687b30e6c1d28c76871321e45b3403b807600fc699433f85e6367a19bc33721d6354a19bc16302f232d2196c705064105d60ba81691aa50c2666f816d1ab90bae0b18d18802b00546d8426984d230aa16eccf50c8235aa162c2671b56366c1378cfe802b36bc67f8dad002a355a140c5131c6d08ce2b1828a821b084c086420f85ba29aa0ffc2ef0bba0c220c1cd651ad207fc6b3415589c2138a0a9c2131c6904b623886c481871e942a240a7814e2d0c1fc8b6a814f0fd479a407b825a1c5200ec01d0b6a011c6f78f03003a102423487d1013206340c1846a803b01ec00e8a9502aa384c25f407b803a01ec5488aab008e029c53e8a9115160f141f784611d82297c3998a9f0c4637a42218aa704662a8c294828107b1029e5458aab1d821cc43588e131ce2) (q (ReplayFast.packedGroup 6 0x6240c58cff09560b9c06382771e6603b469582c71f210ba60c88d41024a07f4079808d05ce064c67f8135826a412a173c2fd1a8236ac25581ff04ee36cc20d8d2a800b06446a081251b6a0014063819519fd0b96040808501d208546cd81911a820b9407980ef1aae34ac0c4818b143e33fc6d582c700250b960c88d410102021407482151b360bc410d8d8d024a07f408b86530d260b2418242dd858e007216bc14f1aad0b4e1698d6e85ab400c67f42d383522072151c1af0cbe191c7ac429983520d8a143c83911bd09ee0be8db484d30e741d1825f9b5e1c846d642439246264c4b389590bb626120a6c31b0299017e07982f3022d01260458049019e00e402f8e5c83b733ec1788cea82370f3408d410d8422097a075c93d01d62d4400e8681066a2bca075c0eb1bfa276a075c10d169a16ac5a78b530a56076c2188b4b01d604de26085c121960aec1a0849f026d076e00e893c821b094449e40eb95e60b542d58b51066a24f204bc8f911ca03ac4628333012d03ae47280eb11c20cbc6fe88f681d7043447988f911ca268c0ed88a311ea16ac47b90df0e3a378407541db91da16f422e860f1f0223da086c8f911ca3c0c47b8333065e231447082ad11c603dc47a82430622407a075ce3d11c5025e47b85ab114223d2009c2ef024a3f1c137868d0c9618c40098566801f0074007853d055a3b940758205032e09ec0ca85bd03b60434883809705a6175c0cc41db801e0ab480f80ea812f0ab40dc853d003a156c04b86f303b61ca426f85770762439a102c00f00e201ac7df8931055a102c140400f803a03ac00786fb032e0634784820504d20cf43cf420584d2210a09cc46106b1003e0758139003a0d5c79e8195031a065c163820502da05fc6ab8d5b19da346400782d91aa908160c68cb506ae06540cb801d058e05a464b8cd919a2329c00782d9198d04e614380eb1e7a09ec00e8197031a3c240c886fb0272335c0b68d588273041409c8d5f02da338209cc205088604e419a833d139504e609c8cb519b232ac18d82ef157504e60b68d5b1a720bbc568410582720412143c0eb028a09ec00e829907e60a1a14cc30d06ae2154394428784f61d5400e85bd01d61ca41dc90b709ee106c1de8791204909ee00e80eb032e063478485bd06220d6c0db82af055a09ec2f985f90bce1f0c20f8eb103c20094228864884f70074188835b055a0abc7bf87a309ca00940f08079015612cc134c33506621eda12fcf570efd090e188824281d7022400e825f062206741b1824301d5097e3058088816702cc4b485c5132108c611a82308237046c44d425d8b3e3b2a12dc25511f21f5449c425582d6244c1a388e282ef05dc49342518df60072121c2ad06c5001e00387788113001c0444097800e025a04ec007013908de00385ec8447001c225421d800e1fc20f5c0071c5d0666003859a830b149c1b8418386ca0e2a0bdc5270a6625120bbc91501ee251a0b5c3450f71059628985190ae504fe2d28b2882730cd419e89d2823711b4465832f118d041659e8331141d03ae83a833681bf03dc57d40d1926a0d1449040b38b822c6a055c5930545020e05186a08033020c00c4011824a0042033c55f046d017e02480aa80bb0d344154043824e046a00dc50d0939006604282d68023080c1834007800e0064503400d90b6173a003c007003600643fb805e800f0064033800d0b52001c0088043178e0f540c2810480870064033800d0b520044003817d020a0f545ee401180320342006c01b00ba00642d488af00ba019c0068c3300ba04e410d84810036120c1e086cd000e019c61683cf20ae006428e85990a1e02cc613825b119a01e40bb400d8032001c006841d19060f3c237893e801b04e410d81fd0902006c24183c10d9a13cc2b080190b520504021821520ae003400380b301d611bc6278c6317a63de4026812f02f6037c00840eb8a3a143c12d8859001a001c01f8851127e27740bd8c5717a604bc1d186bd01d502ce00d8483090202cc279413980364022082c7db0036251a075c3cf080d02ce00c8e750a2a02647a980e3008640fa04dc2c70605019e00c8c9080bb017c00cc01b003201c402e8f6300cd0176234805c80cf006400d847b00ae01540298483191a305454d82fb18f90176033801908ba006c24084830f161e0c3ba877700ba167c77585c3097a10fc764405d803611ec02b80530902120c3b687830eea1ddc25e8a9c8087006c7e740198a1e1644304804301663d3400d801d00ba0d5c00c851d0b32026c7e6828708363e9419686788167010c02e83570d32006400d85150a3a1664171841b032e0cb4111816a81373d34003836f09022834483405d80ce010c02e841b003202cc04d90530836026c24084871e82006c24182551f52260c4c482431fce23d462a81e9124102ce03380190166010c02e8fbb01d63eec00d800706de120412a82ad027d03ae82381828167006409c806788b2059202ec0b3008600642cc810500ba0b8c2838faf0305017602180b300ce03ac02e41058b22411c15681ea8167010c0598019027102ce2cc8481090e00741fb8f4105cd026e00d800706de12047d48a0d12f501761de867a8033010c00d851d0b32120428784830b2212e482b84f300ba1824059835506ae0ab415283210032414c03c801d108a) (ReplayFast.packedGroup 6 0x2c0a487bd01e2023c3e44013802606ba00bc0f9219d004e00581631add002e0c88d41031a06540cb8d5719fe36ac07980131b3609f413782f3001618f43278675092a3f7427e8da91a56363416c8015803a025a005c1911a8206540c68d57032e36ac00580131b3600546d9814519fe09bc13e808f00023fb405c80bd018a033466886a51b6236bc1de840f1ffe0e1480a86e90fa500561798cff04de049c21a805f1b5e194c32886710c7e3fb403080cd03de36c425083948027002c0c88d41031a355c079819519fe012c00080550026005c01981bb00ce070c6c68397007a36bc21a8db3002a1ca200bc05500021ca40098263001606446a0818d1aae065467f8197009600041cc80171b6610d46d783b1076a0ebc6d88db71b5a033401f8fed0c7a405c8218da90412054c6c684a90505005e0ca8001031a355c67f83bd07720ecc6d88dad1b5e0d9480987e2802b023c1de83b91b6236b47fb83651d01004e0098db3028a01540ca8cff031a355c00081f9094206e439486a5077a0ee46d78db11b5a0d943f14013831a355c0ca8cff011e06446a081971b56000400a865b03e600ac0dc80b10026053200ac00b0322350421a8daf00c636dc0ca8001002a0ec46d880cd002d005602a8728801706346ab819519fe023c0c88d4101e6065c6d580151b6601cc328863f001636c40668ff71f2a3fb46d78d9b04c6018c0c68d570322350407980151b6601cc328863f032a33fc0058db1019a065c6d5808f1f2a366c7f682631b6e005e7548f571b19002e0cb8dab032a33fc00b80550015005e00b80010e51005e0c88d41031a355c07980151b6601cc32886a3032a33fc047804b00020e641df83b7076236b46d7803f06ca060c00b84a1094606ec0fb4015832235040c681971b56065467f8001028a00e400a80e9005900560c681950072000400a80570e5100560ca8db1019a06446a0818d19fe36bc00a8031073a02ec0404039877a0ee41d98014805b129c0438d9b04fa09bc3df401382da3342005cd9b04fa09bc3e64005823a0c12000c0011aae004c17e800503160d6a002cd6f00260bf414c40018002004c03e8085007633fc002840b1ade04bc0a481fd00fa02146d88043001635bc66884390091001601d8cff00b2000403e808503223504079800519a2002e058802d071d00160098005018e00e400981911a82049400081fd0086187c325800a80870eac1d18db709b636b201dc1490002004c0fe90030e8e33446d8803901a600ec6b78191032635046d5804b024a03cc24a864d0ca218cc80d8e67009a36b41d48db5083236ca01dc0010e8e36c48018cd103fa06846a082691ff500060428daf011a355c0008d6f002606446a080f30076194431f804319a2024c3548cff1fee36c2021c039002636bc0008d6f011a355c0c88d4101e600ec328863f05fa07f40ca819719fe12ac0638ff7008636c47fc8db2807706446a0800b892a065c6d54001811a36bc027801303fa04bc0008cd10bf600e4067800b0ff236c2005c08500fa07f40098daf011a000466885fb001640d467f400b825e02a41ce804880030004009812f035202346ab8daf009e07f404286a9200636c467f800b008e0e747fb84710c7a36cc316841b083200ea000c27b1b6a004c097808d1aae36bc02781fd010a1aa46d883d3073a035c0948e5d0cba195c000408d831a0b4a040c41f1a5500160028db0809b355c0b7808d05ad00c60ca81b4802736a40098d6f01da36c406b82210062039410c8d8d007a01f404280810c76366c02681fd022e399c31486630cd604a47a98d57016a108c16640b59b6e36346d681d1048202d2094cdb504f6154a08bc123026204a46a08db3200234aa076c031010a1aa2072cdb707560e9c6d880e51b5900c66d480131ade08846db8cd10062068c0ce8d411aae03b41d383a104bd03d63908dae81db07f403e80851ff602a62058db0811733440bc8d6e8063004c6b78cd10432363401e807d010a020431d8d9b037a08840fe8dab006233fc04581a11a81022e0fe807d010a020431d8221043236346cd81bd007a004c6b78cd11b5600c467f80cf1b6e048c0458db31d52194402f809b8336355a045c12319a2033c1108db700fa0214040863b1b3608640fe808b1a561e3c151408b9b1a00f4026841f1b5a0e9c314866b03620742018c0cf1b3601346db808b04de3e5431e86751ef607b417984a1094635040188db302624412009c1911a8208646c6807d010a020431d8d9b1c420c34179801d11f60b3c6958e1f1aae01740544005810a00143548cd0800b00140c88d41024a07f4040808501d2026c6db821b042a366c17880131aae03cc04681170ca619343498633060a0b1c00e814e80270bf40c88d410312062c67f8dab0466004c1638a1e813700e417e81fd032235040768d570312062c67f84ab018e026c695828b05ba09da04dc1911a82012c20f8a1f013636ca076c0a303223504092808d01da36ac0c98cff02da03d41d68db3083e34ac165866081eb02340c88d4101e604940fe813481db03cc0a481ff092a36cc326841f0c8e34ac07a8f58800b07f46d682e51b6e0e9c002801d058e03b40b68d5681db00e40c88d41024a0bf40258189031633fc25580c71e6500161d380390322350409282fd03fa012c00282e91aae)))) (q (q (ReplayFast.packedGroup 6 0x259a063c32f067224ac70988d0818b396448c40bd8d8203ac50c85ab12ca130470c895e817729842d589648173117c1dd83f90a52152436a86ff08e611dc2b48565075a04c406a820b1e5d02d614f822f216902a672f90ed0649026e1fa85c9146d024e1f78735081a11ca046c097002b0054518808d1466110c0498a3d0df628e451f8b25146a3b3422e8a791459024e0548a3308c602342cf8a310886176423a81a901261c8c35f870d013628d426080891471026e3e28a3308c602340548a31088611cc2cf847501261c8c35f870d075606ac0d687c10b8a178c106862b0cee1c746f08489147e026c73b84ce812728cc049808c815328cc231808d0b3e005451886d90dae1afc310870d1dd60cf425c80a9146902be2318ee2815304044cc40939df628b2046ca311476023404b801d147628fc5198463013628e4049871d1bc23b045174093867a3bac049409b844e1512049ca350e322662046c5ab1479021e140808716bd0136158804c802716f40d94005800a004a019c005006500c6002803080230014008408b800a10ea043c0050fd5020e0028154810300143944077800a059a039c00502bd01c600287a680df001438f4041800a0102036c0050f1901ae002871a80cf00143ac4065800a1792031c0050cd9015e002872680ab00141854053800a15aa028c005085d01160028044809b00143324049800a1aaa021c0050d3900fe0028682806b00143374027800a1952012c0050c85008e002803480430014043401785260016036818d032e00fc035801d008e019c0328021004a01bc00290d708623c84058801703c2073c26982b303621ec2002c051000a01b40cb806300ce019402b8023004200940138049116e205c41e8345008621ba024c07100da065c031805500a20124026805306ae09f400082670fba0eec3eb405380a600fa024c03f003a0c440248053866a01b40cb8063008e019c02a8053100201cc4164049807e00740368311032e01240234071807e04e4023406d807e0074023806700da01c403b819d08b211ac305845480ef00fc035802101620cda024c06700ca015402985d90b560124459887500e70fd429a4067815e0196102803e80c700fc340801c809b013446140618a9220ba02fc525088d0136410884301ee22ea025ce0b0c21012640c85ab1041010e6e283e31b8500fe01f8e6f0f1500fe01f804302b21d6a021c043007e05243c980510ea60ccc8138741013e1d22021c03f029201243c9403f80da01ac0378071007e30ec708874b06721d0201fc7530ee21d6c3c9803f0ef638f441987310e5a07d4310804b0eee1db402187668097015c02a8ed50baa1dd425b8eeb0a2e37b2024c34d069e1d6c04b90270ea500fe3b887670f2600fc3bb8e770e6207d43b680438e6a1d8201fc79300ae015487384af0ab612dc25c88330f06165c2cf87530eda1c343878eaf1bc2184c04b403d88ce0b8409d403b803a247a009c0131de500e60808ab2806716f43418198806316f411a823103d61d62016c5330aaa17f422f8e0d0e4a1c7435881f51bc238246ba8e5b0c22079413685850ab1007e00e890c802f357418481631e7a35ea009c3790461003606f8b62801716ac4ba800d0b5624fc2da8def11a614dc4ba85cf1e06386448d896f12d6002c09b8904802316e401a83790809002e2d584370b9d001603580210162002c67a8c97000a340c02a8cfb00a633ac0368023004a01bc008811319d205cc3a682cf19f2077c3ef8e190f160cbc3ad8de70ea60d441798d06802300146818311058e014c675800b19ea048c64b808300aa33ec0bc87530f060bcc17a8d0706a20004100824d0e82095c0e581dd05b21dd4674848f1eaa0a6a005cc97000a340c02a8023001633a475982d919f2093c1ab8353000209f412b82670f2d002e0028d0300aa0d5c1a9800104fa05fc1338748800b0044005805500a6076c67d820319d6049400240118022005a005c00b0026005e1658ce88027002c008c2c700c9002e0298ceb00ae342c21a8d0f00aa33ec03680710016004c34880110bb21152009c0571a1634341ce805500a6076c39b8ceb19f6080c09280591cce20341fd88048017015402981db19d6015c68584351a1e33ec0368fff101a1764008868f0c8e19640908ce9083e106c6848d110ea60e6c1b2846106e5000600b8cff0136005c67f80131b62002c6b7801f19a2033c0008db30062350409180f302c21d1c6d781071ed5004e00f80130c6a00046d980311a82002c6b7808d1aae078c096843501e9007e00b82d4802700c46a0801719fe002c6b7864d0026036c00f88411ea6355a00fc0311a8200046d9800b1ade005c67f84351b5e1d1c0164013801635bc66880cf0cbe00c46a08123011606ba000c01719fe002c6b780011b6200c46a0819b1aae048c00f865f01ae004a00fc047001635bc00083d31b6a106c323801719fe002c6b7819b1aae04246954001801635bc0188d41002e33fc00086cb0282051c6958da901de00e46d58033003d00e600b81a519fd00ce326864700ed00c600b81a119fd005e00b808d1aad00b66d88471008d005e0058d6f02c6005c6a0800b1ade048c064802d0c6640f2016c0170ede350200bc1a3005a052405b800b034e005c0058360805b002c6b78d2b02921ef406483671a56) (q (ReplayFast.packedGroup 6 0x9c12a810d123e0e646dd8d4b1b4604941018f330802371401a8053014a0334490405d8032017470988c880bb248c19c868111f500fe48987fb124500ce48988fb065e248a017c02f066a2cc2017c9bd067a2aea00cc35706aa00bc00e8019053a04340c8808e803300bc00c801d06ae0d5401980ab00f2036426b8e2a8067006402e82a5018a00fc017835706aa0364031827500ba0a9401f802f01ce006409e801d06ae38642db8f211e7a38ac21185110f86088c01940638132041407b8f3d00fe1ed4184405d86ae00bc00c801d06aa043406c403f803203ec073813d005e061c00e835706aa023c10884fb021a0a740ab805d0b2e1f8401f804906ee0e341b6405d8b7a01e40cc8e2b03863874256837b00c500be0c68019027a01740358e6f003204f41ab83550216044c08d808f005e0a74150406b803204f402e835706aa01ac14e80d5021a0644175406b81ce006409e810f00ba39bc023835706aa06a4050806b08ba106c03680ab01260bdc010406d819e1232035c06d03b201aa050c35706aa028403681911c56023a050cf3d00320d5c1aa8423014203667ce808e819f211405981770f5624d2050c019021e04f4073835704ea043471582a50f860124019c21109f638ac06e80790f8602840e487e100660e3403240c5803204f40ac805c814b00d402985f8811f0bb4175401986aa0d5c047801903220bb200cc08f019e0d5413a8019018a0c8405280d5812e05ac06a40a5819e00641aa8275018a0c841ab808f014a0a7402840c586ae023c0678019014a09d41aa81c905420a7472380519cde046a00cc0e7036e13ec1088357003a05fc08682e305be131c028879b053a165c71580191c32136483a82610209023e0c680cf06ae0d546dd80c51ab60dac3228657011e352c0ca876f1a0d023e1ab83551b760b2c095818f1a0e023c330405186ae179c028887c815702ac2c9859700a217ca067c191019d03561a18938819f0d546988d1506ae2122066cdbb1b9217746e640cb8b2610b2064d02b104d03166ad81691a6102e65758335157102ce31b8571091902b60128176813341cc4eb83351425024e27585f88123024419a8331141502464e8833d1671002626085490a5a170477583fd111e20fc12e87250e461c741d28249040e1b0435f8de1030a168471f80d902660b2400483490e7101fe0078408809f00ac035403d95ae0cd4558400b838a002c03f40259cde00944c9803d019a263c2e0854b01fe248c308868101921cbc48786bf09e2259a012c025007a0334049804f0122007c2d3802d0b9d0246049803d009e236c21e8025012600f402780cd0c4e24d446d87810efa17f41e2854b0a5202cc4b2861100c21cc439781f50d820f9c1f4818512420e0c06584b9041604044bd84790b4a0f848668465045a08ac14b84150c39013e01e80930f021df401280cd0c4e02642de8091033216fc2e7854b009e3e1c05c4099812600f419c801e81230ccc0484093812600942cf803d019a152c3138529015a1cc439686c10c4215a46c1845d013201c441c824d048a2f6c24d40ad906a0332049c0cd004a167c120802d1c26216a012ce6f007a03343138991019e12e4260897f015a024c22e8024815b264406288df110a14040569072804b0c7c08081d706f221dc012815b01a7057401140cf807a264406685292112031638086211df625d2049c59f0a9614a486f87250d621b0481985310aca0dbc10f897e807b39bc066854b0c4e034c062843f007a011c22f804b0afe08ea01ec5fd078a152c2948975023225a4049803d047611cc395898706fe160436d84b90baa3b4c28581f50d82033a062c0d31cde033431380c5023225d401e80d512d100f61e2854b0a520f9c01e86b50d6612e435786210dfe10cc1ee858b0ad20dbc4bf824d0602237a06ac97506fe0e144c380d50e4a162c76a897e81ab17542d7854b0a521b0476c8564818b034c0668627018a011c027c5290b96018476087310d82061410583c50a9607d41f480cb07ce0e0402786b10e2e1cb4310845f0096162c2198445048d0316069876b0ed225740628de10171034e31380cd1cde158420480d3132617fc1e2854b0a52259c2e5854514be0184398872d130a07d436085d5022a0fa428b855f08b6025c132826b033a31b437c40d388ba264c06487850f120f142a5852901a61ad40fa86b30d5e1b6c37f843307ba11dc87d8a1914a215a2069c7850f120f142a583e707d2248c29485cd1cb2018402587310e66032c1cf86c10c4628645258476819f099404b40cd819e256406685d9108a256c2e080cf12b2189c2948e13119e034c04b8f011202386448b843712a1034e1468060819f2534294895b0c4e172c03085450e621b040c2820b0e66188c3b28763129e117c061847301aa04c42208e68819b16ac4ab40c9801625ca063c94b023e256a05dc9690176259c4958887018e258c07580c9224e025a064c0c912be1694063896312560d1c19988d10a7a0ab453089650d722584389895c8193031c4b1892b0192139444540c986660cbc46881011205031e06380bd12b9031e49580bb018e221c4b340c7887a03ac05d89670a4e24ac2a4891914c238f44b287310e5a0c4436086210062257c2c5895c80633bcc0ee86d106f21f0c01840bd818a1cc448180c7017a) (ReplayFast.packedGroup 6 0x8a436e868b04e610042584013955a249c00984d115e2035419e833b139229c40148afb15ea03542938b010992420404d402ba1b20404138808c8053134458084ff220e2bdc70e8523011a00fc65b8afc80272c042e68029124e00ac57d8e5901aa0cec538833d0026272486c8af6802703542d2833b14e21cb431090df08ba01b40098afc8057249c0148b0115e215542e680d5067a0cec4e48a7120da43641a08af71c7e1cc4373906080532c04046834900522bec0158afd124e2c0406a88eb0e5a188419d8a7100db035419e89c9056e2bd457b84631dd500ae580808d069203540148afb0bb2167c776807908c62bd2014cb01011a0d242e68af10aaa035457a8e3f0e5a188401484d509ba2bdc7758463018900a6580808d06921734578855501aa2bd471f872d0c4200ac57b80291dd500ae2ad85390b7242dc24c8f5721c900a62318926802f06e401580170052011c0048197083e04f422a841b07e60ecc036803d005a0544032806f011100b600480bb009e00b44c480d107a101b634d9024809f03e406389908057065c09e803d062208dc0894017832e3f841de8017007900a6004802b218202c4014841b009d00ae0cb801d008e107c20d810f204a144428b83c90796008c015885708a20f0471d806d08c6118408e80eb01ae033c0e680d880db106c00e803d05b201b40438257077a21543ec818d18760242050ce6f01410266737809880d739bc03540b99cde02e209ace6f20f502ce73780b2805f39bc01740339cde00ca026ce6f009902467378090826739bc12141319cde18da082ce6f020904be7378388825b39bc0c0412b9cde083a094ce6f109500667378018824f39bc43f40539cde014a092ce6f0cf1048e7378880824339bc4c7411d9cde2d9208dce6f171904667378b3c822f39bc5cd41159cde2c5a086ce6f11b9042e7378922821339bc4b341079cde24da081ce6f130903fe737895881fb39bc4a440fb9cde262a07cce6f132503d67378a6681e739bc5de40f19cde2d02077ce6f171103b67378ae681cf39bc5d340e59cde2dea070ce6f14c5037e7378bba81bb39bc59c40db9cde2eba06cce6f168d035e7378b6081ab39bc57f40d39cde282a067ce6f16b503367378b2a81933994160845b06520f241e582c30045031673780470c6e117c03c40af927600944aa40ad815a234446f88d70826233a056c0eb13b2266c4f089bf0bb6279a053c0a7044902ae036803c810b0c6401f86030d11019e10583ad088a443a015c02b010a01b40a08066814b094c37b40a1966a2eea042c02100da0212049c4b90982040403e4087828e17bc1f9406980d2027405f4085857a074a03ecacd010a2b7c5698ae1123a118c2e5880f102601f456e859f0886024c76f8473015e1afc1ba80d70bbe178c1d5820d003a0b1c799407d810a2b7c48e80a100fa2b6c0428adf123a0cf403b82fe810b247403e825115b501f65708085123a01f404340a1866a2aca043cadf066a0cf4559843d05fd01f62d58add159a24745618ad300fa110c53c4085803a247203ec461158501b6187830d0041019628f823f047a0192034c0ad017d00b62ec8143005a00241a9806d00c601a4739853b010e381407080f70656171c12c88c880d317640168143001201b41a9800105fa0c5c87783e50432084c03480bf1c26032475e88d880d3018c2d180091bf600042a1850d1e7a104475e806902d62322036ce1906a6000479090d70df6432c1438f3d017e06c41468e2b0a1a025a034c3d10972113a016c009008e0d4c000802d010a01f410c8221061a01a470980c91d7a23247238239010e103c0b583d111b101a603182210432176407f811b065e0aa4070887f1ee63fd40348928805b17640a183170012011c0d480a101fe00b4059892708be01b2016c59f0bb20904422802d02ed02861a98c3b1e0238b40c480970cce0b1202ac10100aa3bca04ec0251295026646e845f1199024e391872f1db9022e3fa81690f65022670f8eb301fa0c8a03fc0150012022203cc177129501be1a98e2c80d724d4199898e80c723fc012890b00c63c0c48740639206018c4808911008e3b04398872d0d62188447f811f0a66117c2c584cb003e2134483406380c6242a034c8351c860ffa031c02511fd01364a48025131500fe188803d002a065c1b1401985b6219a00ac01505620abc01a80190bf20134088887c805f00bc01f405d8c021192029c091113100f61ad800906b900e61a687ce802b006400482ad06ba0d3400a403588a2114c01040198562005c277801902ca1e4418a8351006a3e4c19083250b26165c081806f1992034a01ac311055a005200cc2b1002e13bc18a831106a20abc152800900a615bc2b683b7013a16bc03483c707be387c0d340158b56046a004c1b700ba007400a8e6f001100562de835706aa3e4c7808ee91c5a0aec17b8079082e022c745400980ba007416381b7032200641ab8355007a00bc14e82a7055a009c0868399002a0cd40048abc802b207c40d8ae70e1636ec6a58da3024a080c79984011b8a00d402980a5019a02e2004c02f05120cd42318015156e155c00480b901563a8c55985a506fa2aba004c7ff0ffa20fc00484b9007101760db819100320d5c1aa8047124a1d443a78e6f124601744898033007e0cbc14e82a7055a))) (q (ReplayFast.packedGroup 6 0x117401c84b9004625fc281802b11bd00e600b80050027004c0ac834d064900de023804f12d100d60388004802f00141a6803508ba005a01ac0050d02018c04e8047017a15143968621006e021a019c5c1213500c62b080a6801b00fc006400f801e0032016c561081100ae03b800c8017002c006402983aa0032013c34b0019004e009800c804b12bc006402389ca003200fc4dd001900562cf85a7003d002e00580728027002c5af400d808e009401380250046004c4c4800d023e00a2006c0231312003400a40298046262400a8b7d01ee2c2a013c0231312005458980f71715008e01180258d02007402f80128047049c00a8013000a014c023833508c62c4c59d8023164e3bac38e8de11d822c2a011c02b056e134200ac01300761a040028335156d00460088362802703b40098681003a03ea009c0ef0ba6037406f80a1068a262408b80fb01ca035c230801d0f8e155409683c50c321cc405b86b103ea39c439a83e701a6036c1bf82b70baa039c29790cd07ae0f74070821d06de028c0f88049057e0db4011804320510046009803c801701fc00281590016004c0128015055e002425a400b802601fc0028f9306460b0c192823f004a0ab40088597004e0a9403180cb0016067c054809702660ce4056402780fe004c0128005011200f2012c68100fe0012009c0250012067419b80e302ea01fc1a8834f003a009c2de87c30222004c2d884510089004e03f8009033a011c1a6817500261184401840908360fac0b18d7b014e35f2013c217014900961a68004804312e42609094802f05640644007800e065c01e4007828a001c07483bd00420c4c7f08007800e1d547b1802506a6002442a8047004e005c0038f63077205143aa82850d4a0d4c00e801302a20194716401380260cd40974017800e3d8c0048855008e1d5400b802506a610fc0d48027003a1184340818d08ea1b5c310808b13123bec0504027828a00b40c68038800f06e4003402584420f04040401b86220072003c3130069001605d8007000a0232003c00500f203e40288007062201aa003c047000e263404280f8800f001c4c385d50b5e1cf46938083004e06e41b1400781f2149c4928547000e1bb4381832f00c600c401e897f069e12ec2338028800f03e40038097065e1eb4826909700c5001e14e834f06c2256c0c8855103ce023a002c01b009a006c0028051000e040c09980ff00f6025a00dc01b0066001400d8915007e009448f401b800a01e4197806306220d142e58051007e05ec00d82b70baa011c30a872d0c42012c441897880970d1415c85cb0c2a1cbc3438fef0e5a188439886c10dce0cbc03180490b7a18042a4804b0eba250423c85a51dd6016c02e845d082a116c0a486fd045a08ac30d86690d3e015c12581bf20bd015e26184c506e61b8c248404b8a9228641fc845f097210a4025401b800a01e41978063007e006c04b86130e5a188402b80af004a176c4a1401b80a20a7400d8257200609fa00dc051053a38741a7801a800b0144002807900c2025c1a385cb0aae38fc3968131065e018c1568621099a019c0628eea80cf01f407b897a800b011c2e5807900c2025c1a385571c7e1cb4310872f0d7e1cc4360822900a218040338131017e149c0348921204e0524037897b03ba0014087807480df0f841e1806e800b0014368406f9bda3baa034c5cb01ee110c049838680cf018c093806f02490186028834f20da01a2028c06100f20ccc028804c80c30144023810d11b21cfc39d88df0a92149c2a285cb119a1cc404c83f90d82030c025806100ce1592028c0b500a201e405983330121014604d88db007e014205ac07901660144188834f0079026e03c85d9016502360278046800f175403c808d012202ec07c810b068a001c0318295097213740818e530e621bbc25280fe800f0704163821d0656043487e8493000d024600a8097007e014429e86b90265023603c832f007e018a03cc079008d020e2ea80830be501e649c810700f224d44948505124d01e64948107124e14cc046845f00f2155430887310e5a1ac431084cb0b160dbc758892e811b172c05d407980f224ca043c561009901be037832f00f30094493406f8bb204c202bc93301f601bc02b889480df24cc07d806b865e018a02bc91f131a03ec05f806b12f2169402b406ba1b20adc080809704e2260202fce131e61015e07d80471c1a2512001c003003a015c07a843d066a023202bc01d000610f42e78057023203cc114854d01721bf40b8816300de030c0944057803a000c2e7828908c60cd459f805f068202e477685a5165215042768ef303ba446411a800500ae01d202fc335003a000c144835f007a06e40db85b30172015409f8eec80070a2400189a511b6041400e834d18760aec716805f05ee071a001c00300d60a3404b406b848201e40358561000225c434090ee80d7000c0354079800600f41a6806a8007090400e833d020a03d461d828d031a000c000406f92ca011c08d806f066a2c52037c01d0236118c037872d0c423bac19e8b8503f627ba037cb8f159e3c04527406d900605c40be8d5280bf0d7c0c482c48007000c23f40078aba14f42908007016900a625d8547124a0c4407c85a5012e1b3c3d681e903961bac37886ed04f2201c34a86250e0624e412d82b500be) (q (ReplayFast.packedGroup 4 0x2400081b9036e001c00b803d07320bf40098003002a04d4017800d01ee1ccc08a86230886357c0b88474802b00f417e80591e12027c02a80190256356c6e480151a960a3c148814b0892110c09190a08007000c04f810480270cd419e801313a6027c001401388c6004c1dd8134801300240084017837202aa008c0470016004422c8175005a106c1f581631afa00c46bd4015819a113407840138556167c1dd83350e4600840198f4a80230104036800b0fda025414280b0801b00bc72c81348017002c0cb801b0079002e00d8010800b001400b800d002a048407c810b0b9a0d3407f8555003e38fc0b580270182002c009401f801a03e402380ff0aaa005c00a8121069a1cc40fa86ef003e00941bf82d101f9007e006810301fe005c08481330052025a00ac00d0212003408580470886005439786bf080600aa00ac00d01f220d407f400d800a384c006803511a100360028e13004600347248ec10aae025c78080630672233a006c00d003e00143408014803f001400f8035867200ae3408062803f011c39686211c1a001470988cc801b011c0028017001a00ac03185a7003e1cb431083390069007e00b8005004600dc73b8ec112a6007c0094037802e0014006806300560ce446840359c1a2332011c017006e00140068063006a) (ReplayFast.packedGroup 0 0x1400780110352002c00e818d032e06440ca8f09008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23693 : (runProg 6 (evenMask 217) (s23693,get4 s23693 0) p23693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h64 h78 h79 h91 h96 h102 h106 h109 h111 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s23693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4316 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),Z5181,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2050,Z6154,Z2050,Z2050⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z171 68),(R Z4613 u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R (R Z5352 u102 102) u103 103),Z1178,Z1178⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6658,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3547⟩,⟨⟨(R u65 Z427 65),(R (R Z4788 u78 78) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,(R (R Z5531 u102 102) u127 127),Z1403,Z1403⟩,⟨(R u53 Z2724 53),Z6986,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3827⟩,⟨⟨Z670,(R Z4894 u78 78),Z670,Z670⟩,⟨Z1770,(R (R Z5752 u103 103) u127 127),Z1770,Z1770⟩,⟨(R u57 Z2916 57),(R (R Z7485 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4364 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z5207 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2178 106),Z6278,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3331⟩,⟨⟨Z225,Z4683,Z225,Z225⟩,⟨(R u96 Z1213 96),(R Z5411 u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2613,Z6736,Z2613,Z2613⟩,Z3633⟩,⟨⟨(R u4 Z548 4),(R (R Z4810 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5570 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7083,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3875⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5067,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u4 Z1828 4),(R (R Z5852 u112 112) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2948 57),Z7599,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4414,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R (R Z5249 u102 102) u107 107),Z1076,Z1076⟩,⟨Z2247,Z6394,Z2247,Z2247⟩,Z3388⟩,⟨⟨(R u79 Z315 79),(R Z4730 u127 127),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1279 121),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2677,Z6795,Z2677,Z2677⟩,Z3697⟩,⟨⟨(R u68 Z587 68),(R (R Z4843 u78 78) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R Z5586 u127 127),Z1553,Z1553⟩,⟨(R u117 Z2786 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z3980 u78 78)⟩,⟨⟨Z833,(R (R Z5095 u91 91) u112 112),Z833,Z833⟩,⟨(R u68 Z1864 68),Z5958,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3000 57),Z7778,(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4197⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4510 u102 102) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1128 u94 94),(R Z5306 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2363,Z6509,Z2363,Z2363⟩,Z3471⟩,⟨⟨(R u68 Z371 68),(R Z4768 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1336 u94 94),(R (R Z5498 u91 91) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2700,(R (R Z6877 u64 64) u128 128),Z2700,Z2700⟩,Z3775⟩,⟨⟨Z654,(R (R Z4871 u78 78) u107 107),Z654,Z654⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5703 u102 102),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2859,(R (R Z7394 u64 64) u128 128),Z2859,Z2859⟩,(R (R Z4004 u78 78) u102 102)⟩,⟨⟨Z913,(R Z5133 u102 102),Z913,Z913⟩,⟨Z1950,Z6034,Z1950,Z1950⟩,(R Z3074 u64 64),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4334 u91 91) u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),Z5187,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6190,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨⟨Z175,(R Z4656 u112 112),Z175,Z175⟩,⟨Z1182,(R Z5360 u102 102),Z1182,Z1182⟩,⟨Z2560,Z6674,Z2560,Z2560⟩,Z3577⟩,⟨⟨(R Z462 u42 42),(R Z4794 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1419 u32 32),(R Z5537 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u53 Z2735 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3831⟩,⟨⟨(R u79 Z733 79),(R Z4898 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1788,(R Z5812 u107 107),Z1788,Z1788⟩,⟨(R u57 Z2927 57),Z7501,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4376 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R Z5220 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6298,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,Z3351⟩,⟨⟨Z249,Z4697,Z249,Z249⟩,⟨Z1221,(R Z5416 u127 127),Z1221,Z1221⟩,⟨Z2639,Z6750,Z2639,Z2639⟩,Z3647⟩,⟨⟨(R u4 Z557 4),(R (R Z4815 u78 78) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1499 u125 125),Z5574,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u53 Z2756 53),Z7107,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3880⟩,⟨⟨Z758,(R Z5072 u127 127),Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z5859 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2955 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4470 u102 102) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u30 Z1087 30),(R (R Z5261 u103 103) u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2261,Z6414,Z2261,Z2261⟩,Z3417⟩,⟨⟨(R u4 Z339 4),(R (R Z4753 u78 78) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u30 Z1299 30),(R (R Z5462 u91 91) u103 103),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2681,Z6809,Z2681,Z2681⟩,Z3727⟩,⟨⟨Z599,(R (R Z4847 u78 78) u102 102),Z599,Z599⟩,⟨Z1571,(R (R (R Z5662 u102 102) u103 103) u127 127),Z1571,Z1571⟩,⟨(R u53 Z2808 53),Z7261,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5103 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5974,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z3010 57),(R (R Z7790 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4530 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R Z5311 u127 127),Z1135,Z1135⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6526,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3488⟩,⟨⟨(R u68 Z378 68),(R (R Z4773 u78 78) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u94 94),(R (R Z5505 u91 91) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2705,(R (R Z6900 u64 64) u128 128),Z2705,Z2705⟩,Z3784⟩,⟨⟨(R u30 Z658 30),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1672 1),(R (R (R Z5718 u103 103) u107 107) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2883 u64 64),Z7411,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4013 u78 78) u107 107)⟩,⟨⟨Z935,(R Z5142 u103 103),Z935,Z935⟩,⟨(R Z2001 u47 47),Z6078,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3088,(R Z4271 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4346 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z5191 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6218,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u1 Z188 1),(R Z4666 u112 112),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1192,(R Z5371 u103 103),Z1192,Z1192⟩,⟨Z2585,(R (R Z6698 u64 64) u128 128),Z2585,Z2585⟩,Z3585⟩,⟨⟨(R u106 Z482 106),(R (R Z4798 u78 78) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1433 96),(R Z5554 u107 107),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u117 Z2740 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3859⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4902 u78 78) u127 127),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R Z1814 u103 103),(R (R Z5816 u107 107) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2932 121),Z7516,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4396 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5226 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2193,Z6334,Z2193,Z2193⟩,Z3357⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4714,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u96 Z1228 96),(R (R Z5424 u91 91) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2661,Z6773,Z2661,Z2661⟩,Z3675⟩,⟨⟨(R u4 Z564 4),(R Z4821 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1508 30),Z5578,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u53 Z2760 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3884⟩,⟨⟨(R Z780 u15 15),(R Z5079 u107 107),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1851 68),(R Z5865 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2976 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4176⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4487 u102 102) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨(R u106 Z2282 106),Z6430,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3427⟩,⟨⟨(R u4 Z346 4),(R (R Z4759 u78 78) u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1312,(R (R Z5479 u91 91) u107 107),Z1312,Z1312⟩,⟨Z2690,(R (R Z6828 u64 64) u128 128),Z2690,Z2690⟩,Z3746⟩,⟨⟨(R u79 Z637 79),(R (R Z4853 u78 78) u103 103),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1637 96),(R (R Z5678 u102 102) u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2818 53),Z7303,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z3991 u78 78) u91 91)⟩,⟨⟨Z887,Z5111,Z887,Z887⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u57 Z3014 57),(R (R Z7814 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4230⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4542 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R Z5328 u102 102),Z1151,Z1151⟩,⟨Z2472,(R (R Z6598 u64 64) u128 128),Z2472,Z2472⟩,Z3495⟩,⟨⟨(R u1 Z392 1),(R Z4779 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R (R Z5521 u102 102) u103 103),Z1349,Z1349⟩,⟨Z2710,Z6937,Z2710,Z2710⟩,Z3792⟩,⟨⟨(R u30 Z662 30),(R (R Z4886 u78 78) u112 112),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨Z1718,(R (R Z5736 u103 103) u112 112),Z1718,Z1718⟩,⟨Z2904,Z7438,Z2904,Z2904⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z956,(R Z5163 u107 107),Z956,Z956⟩,⟨Z2033,Z6106,Z2033,Z2033⟩,(R Z3099 u128 128),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4360 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z5199 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2173 106),Z6250,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z208 65),Z4674,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),(R Z5401 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2608,Z6732,Z2608,Z2608⟩,Z3598⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4804 u78 78) u91 91) u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,(R Z5566 u112 112),Z1447,Z1447⟩,⟨(R u117 Z2745 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3866⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5059,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1818,(R (R Z5846 u112 112) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2943 121),(R (R Z7563 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4126⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4403,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z5231,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2212 u47 47),Z6358,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3382⟩,⟨⟨(R Z302 u15 15),Z4722,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5428 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2666,Z6787,Z2666,Z2666⟩,Z3684⟩,⟨⟨(R u68 Z580 68),(R (R Z4825 u78 78) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u30 Z1518 30),Z5582,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u117 Z2780 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3959⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5086,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1859 68),(R Z5870 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7699,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4502 u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1124 u94 94),Z5300,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6486,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3443⟩,⟨⟨(R u4 Z353 4),(R Z4764 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1328,Z1328⟩,⟨Z2695,(R (R Z6855 u64 64) u128 128),Z2695,Z2695⟩,Z3760⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z4857 u78 78) u103 103),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5692 u102 102) u112 112) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u53 Z2822 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3995 u78 78)⟩,⟨⟨Z899,(R (R Z5127 u102 102) u103 103),Z899,Z899⟩,⟨Z1946,Z6022,Z1946,Z1946⟩,⟨Z3052,(R (R Z7842 u64 64) u128 128),Z3052,Z3052⟩,Z4246⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4594 u107 107) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,Z5335,Z1161,Z1161⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6638,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨(R u65 Z415 65),(R (R Z4783 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,(R Z5527 u102 102),Z1364,Z1364⟩,⟨Z2716,(R (R Z6958 u64 64) u128 128),Z2716,Z2716⟩,Z3803⟩,⟨⟨(R u30 Z666 30),(R Z4890 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u106 Z1746 106),(R Z5747 u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2909 u128 128),Z7457,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4034 u78 78)⟩,⟨⟨(R Z968 u91 91),(R Z5175 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2044,Z6126,Z2044,Z2044⟩,(R Z3103 u128 128),Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4322 u91 91) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R Z5182 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2052,Z6162,Z2052,Z2052⟩,Z3158⟩,⟨⟨(R u68 Z172 68),(R Z4616 u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,(R Z5357 u102 102),Z1179,Z1179⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6666,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨(R u65 Z430 65),(R (R Z4790 u78 78) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1404,(R (R Z5533 u103 103) u107 107),Z1404,Z1404⟩,⟨(R u53 Z2725 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3828⟩,⟨⟨(R u30 Z671 30),(R Z4895 u78 78),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨Z1776,(R (R Z5800 u107 107) u112 112),Z1776,Z1776⟩,⟨(R u57 Z2917 57),Z7492,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4366 u91 91) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5210 u91 91) u102 102),Z1023,Z1023⟩,⟨(R u106 Z2180 106),Z6286,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3337⟩,⟨⟨Z228,Z4686,Z228,Z228⟩,⟨(R u96 Z1216 96),Z5413,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2623,Z6742,Z2623,Z2623⟩,Z3635⟩,⟨⟨(R u4 Z551 4),(R (R Z4811 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5571 u112 112) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2753,Z7093,Z2753,Z2753⟩,Z3876⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5068,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u4 Z1831 4),(R Z5856 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2950 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4416,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1077,(R Z5252 u102 102),Z1077,Z1077⟩,⟨Z2248,(R (R Z6398 u64 64) u128 128),Z2248,Z2248⟩,Z3390⟩,⟨⟨(R Z330 u103 103),(R Z4732 u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1280 121),(R (R Z5448 u91 91) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2678,Z6798,Z2678,Z2678⟩,Z3719⟩,⟨⟨(R u68 Z589 68),(R (R Z4844 u78 78) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,(R (R (R Z5654 u102 102) u103 103) u107 107),Z1564,Z1564⟩,⟨(R u117 Z2788 117),Z7242,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z3981 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5096 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u57 Z3001 57),(R (R Z7781 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4526 u103 103) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,Z5308,Z1129,Z1129⟩,⟨Z2364,Z6510,Z2364,Z2364⟩,Z3472⟩,⟨⟨(R u68 Z372 68),(R (R Z4769 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u94 94),(R Z5501 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2701,Z6879,Z2701,Z2701⟩,Z3776⟩,⟨⟨(R u30 Z655 30),(R (R Z4872 u78 78) u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5704 u102 102) u127 127),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2878,(R (R Z7397 u64 64) u128 128),Z2878,Z2878⟩,(R (R Z4005 u78 78) u103 103)⟩,⟨⟨Z914,(R Z5134 u102 102),Z914,Z914⟩,⟨Z1984,Z6038,Z1984,Z1984⟩,(R Z3075 u64 64),(R Z4266 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4342 u91 91) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z5188,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6206,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨⟨(R u1 Z176 1),(R Z4658 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1185,(R Z5361 u102 102),Z1185,Z1185⟩,⟨Z2576,Z6682,Z2576,Z2576⟩,Z3579⟩,⟨⟨(R Z464 u42 42),(R Z4795 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1420 u32 32),(R Z5538 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u53 Z2736 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3837⟩,⟨⟨(R u79 Z734 79),(R Z4899 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1789,(R (R Z5813 u107 107) u127 127),Z1789,Z1789⟩,⟨(R u57 Z2928 57),Z7510,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4378 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R (R Z5221 u91 91) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6302,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,Z3352⟩,⟨⟨Z250,Z4699,Z250,Z250⟩,⟨(R u96 Z1222 96),(R Z5417 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2649,(R (R Z6763 u64 64) u128 128),Z2649,Z2649⟩,Z3651⟩,⟨⟨(R u4 Z560 4),(R (R Z4817 u78 78) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1505 30),Z5575,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u53 Z2757 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3881⟩,⟨⟨Z771,Z5074,Z771,Z771⟩,⟨(R u4 Z1837 4),(R Z5861 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2973 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4472 u102 102) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z5266 u103 103),Z1088,Z1088⟩,⟨(R Z2264 u42 42),Z6422,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3422⟩,⟨⟨(R u4 Z340 4),(R Z4754 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u30 Z1300 30),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2683,Z6812,Z2683,Z2683⟩,Z3729⟩,⟨⟨Z605,(R (R (R Z4848 u78 78) u102 102) u127 127),Z605,Z605⟩,⟨(R u96 Z1581 96),(R (R Z5674 u102 102) u107 107),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2809 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3986 u78 78)⟩,⟨⟨Z864,(R Z5106 u107 107),Z864,Z864⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5978,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z3011 57),(R (R Z7793 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4534 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5312 u127 127),Z1137,Z1137⟩,⟨Z2465,(R (R Z6530 u64 64) u128 128),Z2465,Z2465⟩,Z3489⟩,⟨⟨(R u68 Z379 68),(R (R Z4775 u78 78) u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1342,(R Z5506 u91 91),Z1342,Z1342⟩,⟨Z2706,(R (R Z6916 u64 64) u128 128),Z2706,Z2706⟩,Z3786⟩,⟨⟨Z659,(R (R Z4883 u78 78) u112 112),Z659,Z659⟩,⟨(R u65 Z1689 65),(R (R Z5721 u103 103) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2885 u64 64),(R (R Z7422 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4015 u78 78) u107 107)⟩,⟨⟨Z938,(R Z5146 u103 103),Z938,Z938⟩,⟨(R Z2002 u47 47),Z6082,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3092,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4347 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z5192 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2097 57),Z6226,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z202 65),(R Z4668 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1195,(R (R Z5372 u103 103) u127 127),Z1195,Z1195⟩,⟨Z2601,(R (R Z6710 u64 64) u128 128),Z2601,Z2601⟩,Z3586⟩,⟨⟨(R Z487 u78 78),(R (R Z4799 u78 78) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1438 96),(R Z5555 u107 107),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u117 Z2741 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3860⟩,⟨⟨(R u79 Z739 79),(R (R Z4903 u78 78) u127 127),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1815 u107 107),(R Z5841 u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2934 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4398,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z5228 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2197,Z6342,Z2197,Z2197⟩,Z3359⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4716,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1231,(R Z5425 u91 91),Z1231,Z1231⟩,⟨Z2662,Z6775,Z2662,Z2662⟩,Z3680⟩,⟨⟨(R u4 Z566 4),(R Z4822 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1509 30),Z5579,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u53 Z2761 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3885⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5081 u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),(R Z5867 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2977 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4178⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4488 u102 102) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z5294 u112 112),Z1114,Z1114⟩,⟨(R u106 Z2284 106),Z6442,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3428⟩,⟨⟨(R u4 Z347 4),(R (R Z4761 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R (R Z5488 u91 91) u112 112),Z1316,Z1316⟩,⟨Z2692,Z6831,Z2692,Z2692⟩,Z3756⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R (R Z4854 u78 78) u103 103),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u96 Z1638 96),(R (R (R Z5679 u102 102) u107 107) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2819 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z892,Z5112,Z892,Z892⟩,⟨Z1939,Z6006,Z1939,Z1939⟩,⟨(R u57 Z3015 57),(R (R Z7817 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4546 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R Z5329 u103 103),Z1155,Z1155⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6626 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3498⟩,⟨⟨(R u1 Z398 1),(R Z4780 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5523 u102 102) u107 107),Z1358,Z1358⟩,⟨Z2713,Z6940,Z2713,Z2713⟩,Z3797⟩,⟨⟨Z663,(R (R Z4887 u78 78) u112 112),Z663,Z663⟩,⟨(R Z1734 u42 42),(R (R (R Z5737 u103 103) u112 112) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2906 u128 128),Z7454,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z4026 u78 78)⟩,⟨⟨(R Z964 u91 91),(R (R Z5164 u107 107) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2035,Z6110,Z2035,Z2035⟩,(R Z3100 u128 128),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4361 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z5201 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2175 106),Z6266,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3317⟩,⟨⟨(R u65 Z212 65),Z4678,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R (R Z5402 u112 112) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2609,Z6733,Z2609,Z2609⟩,Z3613⟩,⟨⟨Z517,(R (R (R Z4806 u78 78) u91 91) u112 112),Z517,Z517⟩,⟨(R u30 Z1450 30),(R Z5567 u112 112),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u117 Z2747 117),Z7076,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3868⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5061 u102 102),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u4 Z1822 4),(R Z5848 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7577 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4406,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z5232,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2214 u47 47),Z6366,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3384⟩,⟨⟨(R Z303 u15 15),Z4724,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R Z5429 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2667,Z6789,Z2667,Z2667⟩,Z3686⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4838 u78 78) u102 102) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u30 Z1519 30),(R Z5583 u127 127),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u117 Z2781 117),Z7193,(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z3977 u78 78)⟩,⟨⟨Z811,(R Z5087 u127 127),Z811,Z811⟩,⟨(R u68 Z1860 68),(R Z5871 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2981 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4505 u102 102),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z6489 u64 64) u128 128),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3446⟩,⟨⟨(R u68 Z361 68),(R Z4765 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z5495 u91 91),Z1329,Z1329⟩,⟨Z2696,(R (R Z6862 u64 64) u128 128),Z2696,Z2696⟩,Z3761⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5696 u102 102),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u117 Z2833 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z3996 u78 78)⟩,⟨⟨Z901,(R (R Z5129 u102 102) u107 107),Z901,Z901⟩,⟨Z1947,(R (R Z6025 u64 64) u128 128),Z1947,Z1947⟩,⟨Z3066,(R (R Z7845 u64 64) u128 128),Z3066,Z3066⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4596 u107 107) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,Z5336,Z1163,Z1163⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6646,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3543⟩,⟨⟨(R u65 Z418 65),(R (R Z4784 u78 78) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,(R Z5528 u102 102),Z1367,Z1367⟩,⟨Z2717,(R (R Z6970 u64 64) u128 128),Z2717,Z2717⟩,Z3806⟩,⟨⟨Z667,(R Z4891 u78 78),Z667,Z667⟩,⟨(R u106 Z1752 106),(R Z5748 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2910 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4036 u78 78)⟩,⟨⟨(R Z969 u91 91),(R Z5176 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2045,Z6142,Z2045,Z2045⟩,(R Z3104 u128 128),(R Z4310 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4324 u91 91) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),Z5185,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2055,(R (R Z6166 u64 64) u128 128),Z2055,Z2055⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z173 68),(R Z4650 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1180,(R Z5358 u102 102),Z1180,Z1180⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3566⟩,⟨⟨(R Z436 u105 105),(R (R Z4792 u78 78) u112 112),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1415 u32 32),(R (R Z5535 u103 103) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u53 Z2728 53),Z7005,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3829⟩,⟨⟨(R u30 Z672 30),(R Z4896 u78 78),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1782,(R Z5804 u107 107),Z1782,Z1782⟩,⟨(R u57 Z2920 57),Z7494,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4368 u91 91) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R Z5215 u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2182 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3339⟩,⟨⟨Z244,(R Z4690 u127 127),Z244,Z244⟩,⟨(R u96 Z1217 96),(R Z5414 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2634,Z6744,Z2634,Z2634⟩,Z3641⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5572,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u53 Z2754 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3877⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5070,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u4 Z1833 4),Z5857,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2951 57),(R (R Z7629 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4154 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4418 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u30 Z1078 30),(R Z5253 u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2249,Z6402,Z2249,Z2249⟩,Z3412⟩,⟨⟨Z334,(R Z4751 u78 78),Z334,Z334⟩,⟨(R Z1282 u91 91),(R (R Z5452 u91 91) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2679,Z6799,Z2679,Z2679⟩,Z3725⟩,⟨⟨(R u68 Z590 68),(R (R Z4845 u78 78) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,(R (R Z5660 u102 102) u103 103),Z1566,Z1566⟩,⟨Z2806,(R (R Z7247 u64 64) u128 128),Z2806,Z2806⟩,(R Z3982 u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5100 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),Z5966,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z3002 57),(R (R Z7786 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4528 u103 103) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1132,(R Z5309 u127 127),Z1132,Z1132⟩,⟨Z2368,Z6514,Z2368,Z2368⟩,Z3475⟩,⟨⟨(R u68 Z373 68),(R Z4770 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R (R Z5502 u91 91) u127 127),Z1338,Z1338⟩,⟨Z2703,(R (R Z6880 u64 64) u128 128),Z2703,Z2703⟩,Z3778⟩,⟨⟨Z656,(R (R Z4873 u78 78) u107 107),Z656,Z656⟩,⟨(R u1 Z1663 1),(R Z5705 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2880 u64 64),Z7398,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4007 u78 78) u103 103)⟩,⟨⟨Z915,(R Z5136 u102 102),Z915,Z915⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,(R Z3077 u64 64),(R Z4269 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4344 u91 91) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z5189 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6210,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u1 Z180 1),(R Z4660 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,(R (R Z5362 u102 102) u127 127),Z1186,Z1186⟩,⟨Z2581,(R (R Z6686 u64 64) u128 128),Z2581,Z2581⟩,Z3581⟩,⟨⟨(R Z466 u42 42),(R Z4796 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1431 96),(R Z5540 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u117 Z2737 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3854⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4900 u78 78) u127 127),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1794,(R Z5814 u107 107),Z1794,Z1794⟩,⟨(R u57 Z2929 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4045 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4380 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R Z5223 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6326,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3353⟩,⟨⟨Z257,Z4702,Z257,Z257⟩,⟨(R u96 Z1223 96),(R (R Z5419 u91 91) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2659,Z6768,Z2659,Z2659⟩,Z3671⟩,⟨⟨(R u4 Z561 4),(R (R Z4819 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1506 30),(R Z5576 u127 127),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u53 Z2758 53),Z7122,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3882⟩,⟨⟨Z773,(R Z5076 u102 102),Z773,Z773⟩,⟨(R u4 Z1838 4),(R Z5862 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2974 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4478 u102 102) u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u30 Z1090 30),(R (R Z5278 u107 107) u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2266 u42 42),Z6425,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3424⟩,⟨⟨(R u4 Z341 4),(R (R Z4756 u78 78) u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R (R Z5475 u91 91) u107 107),Z1302,Z1302⟩,⟨Z2684,Z6818,Z2684,Z2684⟩,Z3730⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4850 u78 78) u103 103) u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5676 u102 102) u107 107),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u53 Z2810 53),Z7298,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z3988 u78 78)⟩,⟨⟨Z882,(R Z5108 u112 112),Z882,Z882⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨(R u57 Z3012 57),(R (R Z7796 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4538 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1143,(R (R Z5315 u91 91) u102 102),Z1143,Z1143⟩,⟨Z2467,Z6577,Z2467,Z2467⟩,Z3491⟩,⟨⟨Z387,(R (R Z4777 u78 78) u112 112),Z387,Z387⟩,⟨Z1346,(R (R Z5507 u91 91) u127 127),Z1346,Z1346⟩,⟨Z2707,(R (R Z6931 u64 64) u128 128),Z2707,Z2707⟩,Z3787⟩,⟨⟨(R u30 Z660 30),(R (R Z4884 u78 78) u112 112),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1706 u105 105),(R (R Z5723 u103 103) u107 107),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2895,Z7428,Z2895,Z2895⟩,(R (R Z4016 u78 78) u107 107)⟩,⟨⟨Z940,(R Z5159 u107 107),Z940,Z940⟩,⟨Z2030,(R (R Z6098 u64 64) u128 128),Z2030,Z2030⟩,Z3094,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4354 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z5194,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2099 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z206 65),(R (R Z4670 u112 112) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1198,(R Z5388 u107 107),Z1198,Z1198⟩,⟨Z2602,Z6725,Z2602,Z2602⟩,Z3591⟩,⟨⟨Z493,(R (R (R Z4801 u78 78) u91 91) u102 102),Z493,Z493⟩,⟨(R u96 Z1439 96),(R Z5556 u107 107),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u117 Z2742 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3861⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5057,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5842 u112 112) u127 127),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u121 Z2936 121),(R (R Z7538 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4400,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),Z5229,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2198,(R (R Z6346 u64 64) u128 128),Z2198,Z2198⟩,Z3373⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4718 u127 127),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1235,(R Z5426 u91 91),Z1235,Z1235⟩,⟨Z2663,(R (R Z6778 u64 64) u128 128),Z2663,Z2663⟩,Z3682⟩,⟨⟨(R u68 Z574 68),(R Z4823 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1510 30),(R Z5580 u127 127),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u53 Z2762 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3886⟩,⟨⟨(R Z784 u32 32),Z5082,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1854 68),(R Z5868 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7684 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4490 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R Z5296 u112 112),Z1121,Z1121⟩,⟨(R (R Z2293 u107 107) u112 112),(R (R Z6446 u64 64) u128 128),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,Z3430⟩,⟨⟨(R u4 Z351 4),(R Z4762 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,(R (R Z5490 u91 91) u112 112),Z1317,Z1317⟩,⟨Z2693,Z6833,Z2693,Z2693⟩,Z3758⟩,⟨⟨(R u79 Z639 79),(R (R Z4855 u78 78) u103 103),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1640 96),(R (R Z5689 u102 102) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2820 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3993 u78 78)⟩,⟨⟨Z895,Z5113,Z895,Z895⟩,⟨Z1942,Z6010,Z1942,Z1942⟩,⟨(R u121 Z3027 121),(R (R Z7836 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4548 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,(R Z5331 u107 107),Z1156,Z1156⟩,⟨(R (R Z2477 u47 47) u64 64),Z6630,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3501⟩,⟨⟨(R u1 Z402 1),(R Z4781 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R (R Z5525 u102 102) u112 112),Z1361,Z1361⟩,⟨Z2714,(R (R Z6945 u64 64) u128 128),Z2714,Z2714⟩,Z3799⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1736 u42 42),(R Z5741 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2907 u128 128),Z7455,(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4028 u78 78)⟩,⟨⟨Z966,(R Z5172 u112 112),Z966,Z966⟩,⟨Z2038,Z6114,Z2038,Z2038⟩,(R Z3101 u128 128),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4362 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z5205,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2176 106),Z6270,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3319⟩,⟨⟨(R u65 Z213 65),Z4681,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1210 96),(R Z5407 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2610,Z6734,Z2610,Z2610⟩,Z3620⟩,⟨⟨(R Z518 u15 15),(R (R Z4807 u78 78) u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u30 Z1455 30),(R Z5568 u112 112),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u117 Z2748 117),Z7078,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3873⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5064 u107 107),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u4 Z1825 4),(R (R Z5849 u112 112) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2946,Z7582,Z2946,Z2946⟩,Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4408,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z5233,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2215 u47 47),Z6378,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3385⟩,⟨⟨(R Z307 u15 15),(R Z4726 u127 127),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5430 u91 91) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2668,Z6791,Z2668,Z2668⟩,Z3691⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4840 u78 78) u102 102) u107 107),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1520 30),Z5584,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u117 Z2783 117),Z7221,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5088 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z5872 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7722 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4506 u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1126 u94 94),(R Z5302 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2348,(R (R Z6490 u64 64) u128 128),Z2348,Z2348⟩,Z3469⟩,⟨⟨(R u68 Z366 68),(R Z4766 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R Z5496 u91 91),Z1334,Z1334⟩,⟨Z2697,Z6872,Z2697,Z2697⟩,Z3762⟩,⟨⟨(R u109 Z645 109),(R (R (R Z4869 u78 78) u107 107) u112 112),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5700 u102 102),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u117 Z2836 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z4001 u78 78) u102 102)⟩,⟨⟨Z908,(R (R Z5131 u102 102) u112 112),Z908,Z908⟩,⟨Z1948,(R (R Z6026 u64 64) u128 128),Z1948,Z1948⟩,⟨Z3072,(R (R Z7851 u64 64) u128 128),Z3072,Z3072⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4598 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,Z5338,Z1176,Z1176⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6650 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3545⟩,⟨⟨(R u65 Z421 65),(R Z4785 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5529 u102 102),Z1394,Z1394⟩,⟨Z2718,Z6976,Z2718,Z2718⟩,Z3823⟩,⟨⟨(R u30 Z668 30),(R Z4892 u78 78),(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R Z1761 u102 102),(R (R Z5749 u103 103) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2911 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4037 u78 78)⟩,⟨⟨Z970,(R (R Z5177 u112 112) u127 127),Z970,Z970⟩,⟨Z2046,Z6146,Z2046,Z2046⟩,(R u57 (R u53 Z3110 53) 57),(R Z4313 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4326 u91 91) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z5186 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2056,Z6174,Z2056,Z2056⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u68 Z174 68),(R Z4652 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1181,(R Z5359 u102 102),Z1181,Z1181⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3575⟩,⟨⟨Z461,(R Z4793 u78 78),Z461,Z461⟩,⟨Z1418,(R Z5536 u103 103),Z1418,Z1418⟩,⟨(R u53 Z2729 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3830⟩,⟨⟨(R u79 Z732 79),(R (R Z4897 u78 78) u127 127),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1787,(R Z5811 u107 107),Z1787,Z1787⟩,⟨(R u57 Z2921 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4374 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R Z5219 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6294,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,Z3341⟩,⟨⟨Z248,(R Z4692 u127 127),Z248,Z248⟩,⟨(R u96 Z1219 96),Z5415,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2635,(R (R Z6747 u64 64) u128 128),Z2635,Z2635⟩,Z3642⟩,⟨⟨(R u4 Z555 4),(R (R Z4814 u78 78) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5573,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u53 Z2755 53),Z7098,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3878⟩,⟨⟨(R u79 Z752 79),Z5071,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1834 4),Z5858,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2953 57),Z7635,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4420 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R Z5256 u102 102),Z1082,Z1082⟩,⟨Z2259,Z6406,Z2259,Z2259⟩,Z3413⟩,⟨⟨(R u4 Z335 4),(R Z4752 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1288,Z1288⟩,⟨Z2680,(R (R Z6805 u64 64) u128 128),Z2680,Z2680⟩,Z3726⟩,⟨⟨(R u68 Z592 68),(R (R Z4846 u78 78) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R (R Z5661 u102 102) u103 103),Z1568,Z1568⟩,⟨(R u53 Z2807 53),Z7259,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3983 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5101 u91 91) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1877 53),Z5970,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z3003 57),Z7787,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4200⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4529 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,Z5310,Z1134,Z1134⟩,⟨(R (R Z2370 u42 42) u45 45),Z6518,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3481⟩,⟨⟨(R u68 Z377 68),(R (R Z4772 u78 78) u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u94 94),(R Z5504 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2704,(R (R Z6883 u64 64) u128 128),Z2704,Z2704⟩,Z3780⟩,⟨⟨Z657,(R (R Z4874 u78 78) u107 107),Z657,Z657⟩,⟨(R u1 Z1668 1),(R (R Z5707 u102 102) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2881 u64 64),Z7399,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨Z917,(R (R Z5137 u102 102) u127 127),Z917,Z917⟩,⟨(R Z1998 u47 47),Z6074,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3086,(R Z4270 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4345 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z5190,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6214,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u1 Z186 1),(R Z4665 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1189,(R Z5370 u103 103),Z1189,Z1189⟩,⟨Z2582,Z6694,Z2582,Z2582⟩,Z3582⟩,⟨⟨(R u106 Z476 106),(R Z4797 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1432 96),(R (R Z5552 u107 107) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u117 Z2738 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3858⟩,⟨⟨(R u79 Z736 79),(R Z4901 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5815 u107 107) u127 127),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u121 Z2930 121),Z7514,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4388 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z5224 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6330,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,Z3355⟩,⟨⟨(R Z275 u78 78),(R Z4708 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1226 96),(R (R Z5422 u91 91) u107 107),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2660,Z6770,Z2660,Z2660⟩,Z3672⟩,⟨⟨(R u4 Z563 4),(R Z4820 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1507 30),Z5577,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u53 Z2759 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3883⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5077 u103 103),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z5864,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4486 u102 102) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u30 Z1093 30),(R Z5282 u107 107),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2268 u42 42),Z6426,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3425⟩,⟨⟨(R u4 Z345 4),(R (R Z4757 u78 78) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u30 Z1305 30),(R (R Z5478 u91 91) u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2689,Z6827,Z2689,Z2689⟩,Z3732⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R (R Z4852 u78 78) u103 103) u112 112),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5677 u102 102) u107 107),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u53 Z2817 53),Z7301,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨Z885,Z5109,Z885,Z885⟩,⟨Z1935,Z5994,Z1935,Z1935⟩,⟨(R u57 Z3013 57),(R (R Z7807 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4540 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R (R Z5326 u91 91) u127 127),Z1146,Z1146⟩,⟨Z2469,Z6578,Z2469,Z2469⟩,Z3493⟩,⟨⟨(R u1 Z389 1),(R Z4778 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,(R (R Z5508 u91 91) u127 127),Z1347,Z1347⟩,⟨Z2709,Z6934,Z2709,Z2709⟩,Z3789⟩,⟨⟨Z661,(R (R Z4885 u78 78) u112 112),Z661,Z661⟩,⟨Z1712,(R (R Z5734 u103 103) u112 112),Z1712,Z1712⟩,⟨Z2901,(R (R Z7433 u64 64) u128 128),Z2901,Z2901⟩,(R (R Z4022 u78 78) u112 112)⟩,⟨⟨Z942,(R Z5162 u107 107),Z942,Z942⟩,⟨Z2032,Z6102,Z2032,Z2032⟩,Z3098,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4356 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z5196 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6234,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z207 65),(R (R Z4672 u112 112) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R Z5400 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2607,(R (R Z6730 u64 64) u128 128),Z2607,Z2607⟩,Z3596⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1444 u91 91),(R Z5557 u107 107),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u117 Z2744 117),Z7062,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3862⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z5058 u91 91),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5845 u112 112),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2938 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4124⟩⟩,⟨⟨⟨Z35,Z4401,Z35,Z35⟩,⟨(R u117 Z1062 117),Z5230,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2210 u47 47),Z6350,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3375⟩,⟨⟨Z281,(R Z4720 u127 127),Z281,Z281⟩,⟨(R u57 Z1239 57),(R Z5427 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2665,Z6784,Z2665,Z2665⟩,Z3683⟩,⟨⟨(R u68 Z577 68),(R Z4824 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1517 30),Z5581,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u53 Z2763 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3914 u91 91)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5084,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1857 68),Z5869,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2979 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4498 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z5297 u112 112) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6450,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3441⟩,⟨⟨(R u4 Z352 4),(R Z4763 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1322,(R (R Z5492 u91 91) u112 112),Z1322,Z1322⟩,⟨Z2694,(R (R Z6838 u64 64) u128 128),Z2694,Z2694⟩,Z3759⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R (R Z4856 u78 78) u103 103),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u96 Z1649 96),(R (R Z5691 u102 102) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2821 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3994 u78 78)⟩,⟨⟨Z897,(R Z5114 u127 127),Z897,Z897⟩,⟨Z1945,Z6014,Z1945,Z1945⟩,⟨(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R Z7839 u64 64) u128 128),(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4550 u103 103) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z5333 u112 112),Z1158,Z1158⟩,⟨(R (R Z2478 u47 47) u64 64),Z6634,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3505⟩,⟨⟨(R u1 Z405 1),(R Z4782 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1363,(R Z5526 u102 102),Z1363,Z1363⟩,⟨Z2715,Z6946,Z2715,Z2715⟩,Z3801⟩,⟨⟨Z665,(R Z4889 u78 78),Z665,Z665⟩,⟨(R u106 Z1740 106),(R Z5745 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2908,Z7456,Z2908,Z2908⟩,(R Z4032 u78 78)⟩,⟨⟨(R Z967 u91 91),(R Z5174 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2041,Z6118,Z2041,Z2041⟩,Z3102,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4363 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z5206,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2177 106),Z6274,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3323⟩,⟨⟨(R u65 Z214 65),Z4682,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1212,Z5410,Z1212,Z1212⟩,⟨Z2611,Z6735,Z2611,Z2611⟩,Z3632⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4809 u78 78) u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1473,(R Z5569 u112 112),Z1473,Z1473⟩,⟨(R u117 Z2751 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3874⟩,⟨⟨(R u79 Z748 79),(R Z5066 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1827 4),(R Z5850 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2947 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4136⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4410,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5234 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2242,Z6382,Z2242,Z2242⟩,Z3386⟩,⟨⟨Z310,(R Z4728 u127 127),Z310,Z310⟩,⟨(R u121 Z1271 121),(R (R (R Z5445 u91 91) u102 102) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2671,(R (R Z6792 u64 64) u128 128),Z2671,Z2671⟩,Z3696⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u30 Z1526 30) u32 32),(R Z5585 u127 127),(R (R u30 Z1526 30) u32 32),(R (R u30 Z1526 30) u32 32)⟩,⟨(R u117 Z2784 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3979 u78 78)⟩,⟨⟨(R u1 Z817 1),(R (R Z5090 u91 91) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1863 68),Z5954,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2999,(R (R Z7732 u64 64) u128 128),Z2999,Z2999⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4508 u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1127 u94 94),Z5305,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2362,Z6506,Z2362,Z2362⟩,Z3470⟩,⟨⟨(R u68 Z367 68),(R (R Z4767 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1335 u94 94),(R Z5497 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2698,(R (R Z6873 u64 64) u128 128),Z2698,Z2698⟩,Z3763⟩,⟨⟨Z653,(R (R Z4870 u78 78) u107 107),Z653,Z653⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5702 u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u117 Z2845 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨Z911,(R Z5132 u102 102),Z911,Z911⟩,⟨Z1949,Z6030,Z1949,Z1949⟩,(R Z3073 u64 64),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4604 u107 107),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,(R Z5339 u127 127),Z1177,Z1177⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6654,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R (R Z4787 u78 78) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R Z5530 u102 102),Z1398,Z1398⟩,⟨(R u53 Z2721 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3826⟩,⟨⟨(R u30 Z669 30),(R (R Z4893 u78 78) u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1765,(R Z5750 u103 103),Z1765,Z1765⟩,⟨(R u57 Z2914 57),Z7484,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4038 u78 78)⟩,⟨⟨(R u4 Z973 4),Z5180,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2047,Z6150,Z2047,Z2047⟩,(R u57 (R u53 Z3116 53) 57),(R Z4315 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23693 ok23693)
