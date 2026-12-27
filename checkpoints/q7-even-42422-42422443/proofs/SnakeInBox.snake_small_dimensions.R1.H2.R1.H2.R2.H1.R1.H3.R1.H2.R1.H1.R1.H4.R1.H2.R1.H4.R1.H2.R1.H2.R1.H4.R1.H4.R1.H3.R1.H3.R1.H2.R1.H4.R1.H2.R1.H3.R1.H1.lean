import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s33439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 127553684439066) (lf 90117)) (node (lf 88255274378863047984037892) (lf 139646903238740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 8486529212276024311894) (lf 14564270279) (lf 14564270279)) (node (lf 1859779) (lf 8117306059743079727116) (lf 1859779) (lf 1859779))) (node (node (lf 1384593) (lf 3375445) (lf 8191291207615796346916) (lf 1384593)) (node (lf 11068532859376786292772) (lf 1144050653720461432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071971074081079438) (lf 1022401787338113038) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893003) (lf 6789122473134578204686) (lf 893003) (lf 893003))) (node (node (lf 10134659219) (lf 3416479) (lf 122058139484216) (lf 10134659219)) (node (lf 34638441930791) (lf 136351119769646) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 1022425977802244128) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057856689) (lf 8117306064141126238228) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832328853) (lf 1035927978779656246) (lf 14832328853) (lf 14832328853)) (node (lf 17114325167) (lf 15301640250) (lf 17114325167) (lf 17114325167)) (node (lf 15101305051) (lf 1022431477910601798) (lf 15101305051) (lf 15101305051)) (node (lf 16577781943) (lf 101165136543766) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1138823) (lf 3522861) (lf 8191183119025716002848) (lf 1138823)) (node (lf 96218610196643) (lf 1144031962157006934) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980235) (lf 9372063002007264231514) (lf 13758980235) (lf 13758980235)) (node (lf 8707908163813707907236) (lf 7305793435686459179020) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476787339) (lf 3440987) (lf 104464745218086) (lf 11476787339)) (node (lf 97318524477583) (lf 1008918473160097836) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 1022418280415428628) (lf 15101206729) (lf 15101206729)) (node (lf 2056431) (lf 6789194530728616263694) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 126450682658823) (lf 127556100358206) (lf 1237015)) (node (lf 105015642841239) (lf 1144034160575987764) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 1022435873675477028) (lf 66526426882133) (lf 66526426882133)) (node (lf 811091) (lf 104463537258516) (lf 811091) (lf 811091))) (node (node (lf 2214813711) (lf 119855693643834) (lf 2214813711) (lf 2214813711)) (node (lf 5033746499) (lf 117661435084876) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 999917871176597592) (lf 15101321435) (lf 15101321435)) (node (lf 1121531563521933496) (lf 8191246163922941165590) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1155205) (lf 3211577) (lf 8191246169420499304480) (lf 1155205)) (node (lf 3288670247) (lf 15033491552) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301387) (lf 131956697071716) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243941) (lf 5682263785514463297550) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961448974183116652550) (lf 3539301) (lf 7305793455477668479024) (lf 9961448974183116652550)) (node (lf 62125695672361) (lf 17046683692) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1022425977131155478) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 114358739402766) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825410071) (lf 963865986829303854) (lf 8117540284307098763344) (lf 3825410071)) (node (lf 66524279119897) (lf 1008906378532044854) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043033) (lf 1022425978875985968) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859795) (lf 7010456384819777716246) (lf 1859795) (lf 1859795))) (node (node (lf 6375530511) (lf 112159246417996) (lf 6375530511) (lf 6375530511)) (node (lf 125907840344261) (lf 1026938369496236116) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 6493893502061884063756) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457101795695841518534718) (lf 7231844337501482516506) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598023) (lf 3260741) (lf 6789194542823244169252) (lf 598023)) (node (lf 12416589993) (lf 1080990363466727526) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 1022405085738827788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404841) (lf 8117243010447808053262) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956877) (lf 3482023) (lf 8117423177522647384120) (lf 9731956877)) (node (lf 3959857203) (lf 9371864819434403758126) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 1022421579353014298) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958119) (lf 5903651739295679725588) (lf 1958119) (lf 1958119))) (node (node (lf 14564139161) (lf 5637570567) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957843482) (lf 9150620988537844842550) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350227) (lf 1022435875017654328) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147447) (lf 8191075027137100775446) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813457) (lf 117656804573268) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 1080990361923141716) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025113761) (lf 7674521151578461880332) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178765) (lf 7969849208440028119066) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 90170691190816) (lf 548871)) (node (lf 125905424130211) (lf 1026938369496236039) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012101) (lf 126458199326806) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280644) (lf 8191102043237306908684) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646761) (lf 3359063) (lf 118758262374436) (lf 1646761)) (node (lf 26941189349391) (lf 17046683655) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 1022408384407977998) (lf 1712209) (lf 1712209)) (node (lf 909387) (lf 7969714093854136991758) (lf 909387) (lf 909387))) (node (node (lf 10403111059) (lf 3441023) (lf 107764890763326) (lf 10403111059)) (node (lf 34638307581975) (lf 1008906378532012084) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1022439171941974048) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 6789194534027151147028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805747853) (lf 1116992772072472630) (lf 10805747853) (lf 10805747853)) (node (lf 1564849) (lf 16643981370) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 1044959921408114758) (lf 1826911) (lf 1826911)) (node (lf 66528305946681) (lf 8191210135125922136086) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1204363) (lf 3211569) (lf 8117423164328507850784) (lf 1204363)) (node (lf 127005875314855) (lf 1080983766396960858) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504387) (lf 125359358771296) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798918) (lf 8191237151226128269324) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8191291208715307974694) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 136347495596076) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 1022425976996937748) (lf 16174948497) (lf 16174948497)) (node (lf 1859755) (lf 96766553096206) (lf 1859755) (lf 1859755))) (node (node (lf 100615582834835) (lf 360453) (lf 114362363281476) (lf 100615582834835)) (node (lf 135801968320663) (lf 1080989262411497524) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 16845668388) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023669) (lf 108861583835156) (lf 2023669) (lf 2023669))) (node (node (lf 4228128791) (lf 126452897726522) (lf 4228128791) (lf 4228128791)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 15235481688) (lf 17114603743) (lf 17114603743)) (node (lf 1121530463204868280) (lf 114359276273686) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8117504229121800667168) (lf 1105927)) (node (lf 3825541157) (lf 1035953267547095140) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 139653278580836) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454243881) (lf 8191020979543525720078) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 783705509597364358) (lf 3457383) (lf 107763951239216) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 1144009971319865390) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 990874388038123542) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 120955809267726) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 1035923580867362862) (lf 120960238452816) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 9371864823832450269238) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905540248) (lf 999895880944042032) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007157) (lf 8117261029244364079126) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613844508686) (lf 1008918475777507404) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1026932878448541828) (lf 1144031961552699476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332287299617) (lf 78074720927756) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555359906676926) (lf 8117288053041151606810) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 598041) (lf 3227975) (lf 8560118002699601379364) (lf 598041)) (node (lf 1400875) (lf 15436128358) (lf 1400875) (lf 1400875)) (node (lf 14027382927) (lf 1022418279878557708) (lf 14027382927) (lf 14027382927)) (node (lf 132506789388489) (lf 5903651735997144842254) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456909) (lf 3473779) (lf 7674728341350577111096) (lf 11879456909)) (node (lf 3959840787) (lf 117659421818926) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 1022438072027676698) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958063) (lf 84672327663636) (lf 1958063) (lf 1958063))) (node (node (lf 6107127819) (lf 136347495333895) (lf 6107127819) (lf 6107127819)) (node (lf 34638576148527) (lf 9372062982216054931510) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 15235219512) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 8191093041535610290198) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476967587) (lf 125353251864660) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 1117024657037197396) (lf 4899528773) (lf 4899528773)) (node (lf 123709622460577) (lf 5903651734897633214476) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293453) (lf 107762474844186) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 7231916398394055458848) (lf 286739)) (node (lf 125355399856260) (lf 1080981567373705302) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 130307766132933) (lf 96766418878476) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812045835) (lf 3490135) (lf 127554355527716) (lf 1812045835)) (node (lf 34637770711055) (lf 1144009971319816236) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 1022425976594284558) (lf 62128917192721) (lf 62128917192721)) (node (lf 614443) (lf 87970459942926) (lf 614443) (lf 614443))) (node (node (lf 14161240211) (lf 9060122629) (lf 8191291221909447508030) (lf 14161240211)) (node (lf 105015777091763) (lf 475188) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571270) (lf 1022408385884373028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085497268139327664) (lf 8117396136133673811988) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14832377997) (lf 12214919222) (lf 14832377997) (lf 14832377997)) (node (lf 12819243169) (lf 1008918473160163404) (lf 12819243169) (lf 12819243169)) (node (lf 69825498701911) (lf 1022438075651555408) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496543863466033208) (lf 7674728322658879438870) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3375413) (lf 7305793446681575456800) (lf 1597587)) (node (lf 127005875364007) (lf 14630469639) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140421) (lf 131956428636256) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608413863) (lf 114358605185036) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 122056931524646) (lf 9887797105876965343236)) (node (lf 7010555477762724118670) (lf 14362001452) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 15234924564) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224444023323630321834) (lf 8191210130727875624974) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 819738705199775878) (lf 139646432804871) (lf 122058944790596) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 1080990361923141684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 1022425978204897318) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007219) (lf 118757188632596) (lf 2007219) (lf 2007219))) (node (node (lf 6375858209) (lf 136348502523962) (lf 6375858209) (lf 6375858209)) (node (lf 46734412161093) (lf 8855473095452583051340) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 15235514460) (lf 17114587351) (lf 17114587351)) (node (lf 1007675) (lf 8191345243114743496726) (lf 1007675) (lf 1007675)))) (node (node (node (lf 581639) (lf 3506491) (lf 8191327234213792120864) (lf 581639)) (node (lf 7046897705) (lf 1117018060839911524) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 9372063008604333998182) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500738633) (lf 6124994650483552600078) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3441003) (lf 8117504237917893689392) (lf 3288473615)) (node (lf 11879702673) (lf 8264961095818015064110) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 1044959918186889238) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735143) (lf 5682272796012252938260) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893333) (lf 1116988373152940039) (lf 120960775323736) (lf 10268893333)) (node (lf 16711622839) (lf 8486466144289054965814) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454455960) (lf 15235153968) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852564565) (lf 6493974572352735019030) (lf 7852564565) (lf 7852564565))) (node (node (lf 6509830161) (lf 1117004866834595916) (lf 6509830161) (lf 6509830161)) (node (lf 12027736542807803314182) (lf 1035951066443415636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600452128) (lf 7969660049559096819724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3514795) (lf 90170288537626) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3195211) (lf 7969876235535350530084) (lf 1253511)) (node (lf 3959808043) (lf 1144040757645852679) (lf 3959808043) (lf 3959808043)) (node (lf 14966939847) (lf 1022438071088152588) (lf 14966939847) (lf 14966939847)) (node (lf 136905372803241) (lf 7231817309306648477710) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14027202705) (lf 3309943) (lf 7969930289725995352120) (lf 14027202705)) (node (lf 31339638579221) (lf 123156980039726) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 15234973722) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992464) (lf 7674566191972782178324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111115) (lf 1105972) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 123151745450042) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224362949183415074970) (lf 1022439173955239998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114800375) (lf 8117315072439892623382) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013887651) (lf 126452897726548) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 17046683732) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976446263456) (lf 6493974566855176880140) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195157) (lf 114359544709146) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 96767761055776) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 14362001415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175256454401242972170) (lf 126458467762266) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 128108474179749) (lf 101164465455116) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403029131) (lf 3277145) (lf 8117396146029278461990) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 12214255660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 15234875406) (lf 14027432137) (lf 14027432137)) (node (lf 2056429) (lf 90169483231246) (lf 2056429) (lf 2056429))) (node (node (lf 10182836929063844724740) (lf 95666437472300) (lf 118760007204926) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 981902372551442484) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 1022421580024102948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974947) (lf 7969849205141493235732) (lf 974947) (lf 974947))) (node (node (lf 1810581) (lf 8926167098) (lf 1810581) (lf 1810581)) (node (lf 12416589985) (lf 13690896460) (lf 12416589985) (lf 12416589985)) (node (lf 6376087639) (lf 15235416144) (lf 6376087639) (lf 6376087639)) (node (lf 136905641238713) (lf 8560172038198548529174) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 106501) (lf 3408183) (lf 8560172043696106668064) (lf 106501)) (node (lf 8486322024707362447494) (lf 1026943869403299936) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 100344827939109294114947140) (lf 8855473108646722584676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266394278) (lf 120955675049996) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3391845) (lf 101166881374256) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 15301640236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609772716176) (lf 1022407285433204758) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194605) (lf 8191237152325639897102) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870385950048390) (lf 95661404307463) (lf 118760544075846) (lf 963870385950048390)) (node (lf 31339772813353) (lf 16107044916) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 1044959919260631078) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023603) (lf 127553281785876) (lf 2023603) (lf 2023603))) (node (node (lf 4228079631) (lf 1105978) (lf 4228079631) (lf 4228079631)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051153) (lf 15571116136) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884496544902529118) (lf 127553416003606) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1630343) (lf 3490115) (lf 8560289137286418513952) (lf 1630343)) (node (lf 15637749927) (lf 15301640199) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 139654620758136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404901) (lf 7231799294908138962958) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3375473) (lf 120958090969136) (lf 5435957261)) (node (lf 16174686353) (lf 1116988373153038382) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 1022405086678351898) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114734831) (lf 7010438369321756573716) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393365) (lf 11678048302) (lf 127558113624156) (lf 12416393365)) (node (lf 16711622809) (lf 123157516910646) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 1130507972423172152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16645005540) (lf 7305631311597431685142) (lf 16645005540) (lf 16645005540))) (node (node (lf 1319057) (lf 13691314252) (lf 1319057) (lf 1319057)) (node (lf 15503794375) (lf 1080989262411497556) (lf 15503794375) (lf 15503794375)) (node (lf 123710025212113) (lf 5903633720499123699724) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227913) (lf 8191147086930162090010) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253509) (lf 3211601) (lf 8191246171619522560036) (lf 1253509)) (node (lf 95668988559498) (lf 1144046255673950320) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040648847) (lf 15234859020) (lf 16040648847) (lf 16040648847)) (node (lf 9150634525732254580904) (lf 8117261024846317568014) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812111379) (lf 3449251) (lf 8191327247407931654200) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 126455514972206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110882003) (lf 792721501991600160) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192074449) (lf 87970862596116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1319067) (lf 100064484294710) (lf 1319067) (lf 1319067)) (node (lf 8523341879) (lf 14362001466) (lf 8523341879) (lf 8523341879)) (node (lf 53332555817037) (lf 16845881406) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783975) (lf 96767089967126) (lf 17114783975) (lf 17114783975))) (node (node (lf 29140078370853) (lf 688133) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 9371927891819419615318) (lf 7047094345) (lf 7047094345)) (node (lf 843875) (lf 8191075021639542636556) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 8191345245313766752282) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 7231862355198526914592) (lf 90119)) (node (lf 88255274414891845003001860) (lf 139647037456468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 125358687682646) (lf 15638012103) (lf 15638012103)) (node (lf 1859747) (lf 8191093036038052151308) (lf 1859747) (lf 1859747))) (node (node (lf 1646737) (lf 3424597) (lf 114360215797796) (lf 1646737)) (node (lf 11068532859376786292748) (lf 1144050653250650119) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1071978771065159822) (lf 1022405085873045518) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 892971) (lf 7010483402019495477262) (lf 892971) (lf 892971))) (node (node (lf 10403094675) (lf 3359103) (lf 127555697705016) (lf 10403094675)) (node (lf 34638441930775) (lf 9372062977818008420398) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1022431475360464928) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057660081) (lf 8191093040436098662420) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269901) (lf 1035927978913873974) (lf 1269901) (lf 1269901)) (node (lf 140200551833775) (lf 1144039658134208570) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 1022435875957178438) (lf 14832853197) (lf 14832853197)) (node (lf 16577650871) (lf 7231979443291280621590) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204359) (lf 3359023) (lf 101165807632416) (lf 1204359)) (node (lf 100616656707747) (lf 1008926172358901850) (lf 100616656707747) (lf 100616656707747)) (node (lf 1663171) (lf 139652607492186) (lf 1663171) (lf 1663171)) (node (lf 9003056068993060733092) (lf 7674728317161321299980) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624270987) (lf 3473755) (lf 8191237165519779430438) (lf 13624270987)) (node (lf 105015240155279) (lf 13690830892) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 1130504671472320532) (lf 16174948553) (lf 16174948553)) (node (lf 1958091) (lf 7305703364793423233038) (lf 1958091) (lf 1958091))) (node (node (lf 5838675991) (lf 131948911886343) (lf 8117459212916736180292) (lf 5838675991)) (node (lf 100617327796375) (lf 15033172020) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 1022438072698765348) (lf 66526963769431) (lf 66526963769431)) (node (lf 811059) (lf 8191237155624174780436) (lf 811059) (lf 811059))) (node (node (lf 4228128795) (lf 119852807700487) (lf 4228128795) (lf 4228128795)) (node (lf 97322144410151951708749891) (lf 9150566957436944203852) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202833862875) (lf 1022439175700070488) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521802424) (lf 108861718052886) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1220741) (lf 3227961) (lf 8560181050895361425440) (lf 1220741)) (node (lf 3825541159) (lf 1144037459580928096) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 9372026978707803340900) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755045) (lf 5903624714399380570126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956875) (lf 3359079) (lf 7674728336952530599984) (lf 9731956875)) (node (lf 62125695672337) (lf 819750793317351470) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 1022431474689376278) (lf 14698602707) (lf 14698602707)) (node (lf 16175177933) (lf 8191327224318187470862) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893719) (lf 1008901980485435399) (lf 8191327260602071187536) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 12214288438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930377) (lf 1022431476434206768) (lf 136904298930377) (lf 136904298930377)) (node (lf 1859763) (lf 7231817313704694988822) (lf 1859763) (lf 1859763))) (node (node (lf 6375858199) (lf 963882479369502796) (lf 6375858199) (lf 6375858199)) (node (lf 918844288368394372) (lf 1035945568885194836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800657) (lf 7231763265011608305676) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443678942) (lf 7305631313796454940698) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 204817) (lf 3342661) (lf 8560081973902582349860) (lf 204817)) (node (lf 15637815465) (lf 1117019160351539302) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 1022407284762116108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915977) (lf 8191029986742780477454) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715087) (lf 3359091) (lf 8191210153817619808312) (lf 10805715087)) (node (lf 3557187619) (lf 11677630510) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1022425977399590938) (lf 1761367) (lf 1761367)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 7969822190145161576596) (lf 119852807651335) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104749883086422042) (lf 126456051843126) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 1022438074040942648) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800679) (lf 8560009908611962896406) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 119855693643860) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 1117019159478976596) (lf 15503909063) (lf 15503909063)) (node (lf 123709890961617) (lf 8117243009348296425484) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 8191210137324945391642) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 8191102054232423186464) (lf 155659)) (node (lf 92370051022980) (lf 1026938371845161046) (lf 92370051022980) (lf 92370051022980)) (node (lf 14564335817) (lf 131955757547606) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280612) (lf 7231916387398939181068) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7379454317793767374980) (lf 3408215) (lf 8191345250811324891172) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 17046757502) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1022413881966198798) (lf 62128917192781) (lf 62128917192781)) (node (lf 909355) (lf 8117288046444081840142) (lf 909355) (lf 909355))) (node (node (lf 12013723795) (lf 3473791) (lf 8191246185913173721150) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 12214255668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 1044959918857977888) (lf 122609976533143) (lf 122609976533143)) (node (lf 8892402629997261095088) (lf 8191147083631627206676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1319061) (lf 12214255621) (lf 1319061) (lf 1319061)) (node (lf 1564833) (lf 1144050653250650170) (lf 1564833) (lf 1564833)) (node (lf 53332690034775) (lf 15235334214) (lf 53332690034775) (lf 53332690034775)) (node (lf 66527500640313) (lf 8560145016600784257046) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335435) (lf 3244337) (lf 8191210140623480274976) (lf 1335435)) (node (lf 100617059360931) (lf 1117012563415990362) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504331) (lf 8855473106447699329120) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798886) (lf 107761535320076) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3375457) (lf 8191327237512327004198) (lf 1155085)) (node (lf 105015105904783) (lf 688172) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556937) (lf 1022431474555158548) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056395) (lf 8191183109130111352846) (lf 2056395) (lf 2056395))) (node (node (lf 118207768879251) (lf 1089580) (lf 118760409858116) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 1117018059967332404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1022413883576811558) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056437) (lf 8191291198819703324692) (lf 2056437) (lf 2056437))) (node (node (lf 6375612439) (lf 131948912001031) (lf 6375612439) (lf 6375612439)) (node (lf 14161600707) (lf 8855464088253328293964) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 16846094424) (lf 14967070935) (lf 14967070935)) (node (lf 2056315) (lf 8117540252421261557782) (lf 2056315) (lf 2056315)))) (node (node (node (lf 122887) (lf 3391803) (lf 8191291205416773091360) (lf 122887)) (node (lf 7046766629) (lf 1035953267681312868) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 131956831289446) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 81373390077966) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3309929) (lf 8117459201921619902512) (lf 1187857)) (node (lf 11216124826914660876304) (lf 819750793585803310) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 1022438071759241238) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 8560289127390813863950) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 1080959575597105159) (lf 122059750096976) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1008906378532257846) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 1022439173015715888) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131109) (lf 8191048005539336503318) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613844475918) (lf 1026932871938015239) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1026932878649892996) (lf 1117012562409111636) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944728738600517712) (lf 5903624713299868942348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 8191075029336124031002) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3293511) (lf 8191210142822503530532) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 15435874311) (lf 3154485291) (lf 3154485291)) (node (lf 16040845521) (lf 1022425976460066828) (lf 16040845521) (lf 16040845521)) (node (lf 136904835899593) (lf 6493947546356924235790) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940557) (lf 3506547) (lf 8117450199120411656248) (lf 14026940557)) (node (lf 12282388643) (lf 119858445107246) (lf 12282388643) (lf 12282388643)) (node (lf 65427317923927) (lf 1022439171539320858) (lf 65427317923927) (lf 65427317923927)) (node (lf 1974385) (lf 6493974571253223391252) (lf 1974385) (lf 1974385))) (node (node (lf 6107389979) (lf 425989) (lf 6107389979) (lf 6107389979)) (node (lf 4228341815) (lf 139650191573046) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 16845832248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 90170020102166) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013838499) (lf 125351037140999) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 16107044948) (lf 5436416071) (lf 5436416071)) (node (lf 8302034753247350751392) (lf 7231817308207136849932) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326221) (lf 8191246166121964421146) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 7305703374689027883040) (lf 548883)) (node (lf 125355601207428) (lf 1117010364258517078) (lf 125355601207428) (lf 125355601207428)) (node (lf 6107537483) (lf 9371954915616207143002) (lf 6107537483) (lf 6107537483)) (node (lf 130307766132901) (lf 7231952416195958210572) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2885787659) (lf 3178841) (lf 6789194543922755797030) (lf 2885787659)) (node (lf 61026049777679) (lf 5637570604) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396644407632368042000) (lf 1022431474152505358) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 109412288176133264657432618) (lf 6493992582353198022670) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7748434236364146507923) (lf 100064618266629) (lf 114361960628286) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 139646432919604) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 747687706351681572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974965) (lf 8560117993903508357140) (lf 974965) (lf 974965))) (node (node (lf 1810593) (lf 1144014369836744758) (lf 1810593) (lf 1810593)) (node (lf 1515697) (lf 1026932871938080844) (lf 1515697) (lf 1515697)) (node (lf 6510338135) (lf 1022439175163199568) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456473) (lf 7969876227838769135638) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597603) (lf 3424565) (lf 7674728328156437577760) (lf 1597603)) (node (lf 6715398561535624495238) (lf 14630838362) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 9372026976508780085344) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 8117540246923703418892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797121270329483268) (lf 3490145) (lf 8117396151526836600880) (lf 9887797121270329483268)) (node (lf 8781505959783715651750) (lf 14630469676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 16845537300) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941613) (lf 104463134605326) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 819750793317302279) (lf 127556503011396) (lf 963853893275631750)) (node (lf 9076653869361651826838) (lf 1117019159478976564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048106303450790821912) (lf 1022431475763118118) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056439) (lf 8191345242015231868948) (lf 2056439) (lf 2056439))) (node (node (lf 1812127759) (lf 475141) (lf 1812127759) (lf 1812127759)) (node (lf 55531042054213) (lf 9150621000632472748108) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144037465621479638) (lf 16846127196) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089211) (lf 120956346138646) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1171591) (lf 3522875) (lf 118757993938976) (lf 1171591)) (node (lf 11342766245) (lf 1117018059967332359) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629957) (lf 139653412798566) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642313) (lf 6493929531958414721038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957263) (lf 3457387) (lf 114361021104176) (lf 5435957263)) (node (lf 16174686383) (lf 100067235512366) (lf 16174686383) (lf 16174686383)) (node (lf 51133264076869) (lf 10067140630) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927727) (lf 5903633724897170210836) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780631) (lf 11677319173) (lf 122060286967896) (lf 10805780631)) (node (lf 136901614297257) (lf 9150548930943806783542) (lf 136901614297257) (lf 136901614297257)) (node (lf 1794139) (lf 11812167728) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 6789122477532624715798) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297089471455625232) (lf 13690830853) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 15033172052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738332016672) (lf 8191020978444014092300) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3383707) (lf 91269800181786) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 3457357) (lf 8117450188125295378468) (lf 1384583)) (node (lf 3959775243) (lf 16107044869) (lf 3959775243) (lf 3959775243)) (node (lf 13624729743) (lf 1022439170599796748) (lf 13624729743) (lf 13624729743)) (node (lf 9150666052579048063176) (lf 7305604285601620901902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 8117504242315940200504) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 9371954891426951331886) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 16845586458) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 7969714097152671875092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 119857170497674) (lf 139646432870407) (lf 119857170497674) (lf 119857170497674)) (node (lf 8523341883) (lf 688186) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 1044959920871243838) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 8191102048734865047574) (lf 16712130791) (lf 16712130791))) (node (node (lf 8338730055520019054755) (lf 136348368306260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 8265123247394833252438) (lf 5973286981) (lf 5973286981)) (node (lf 1013430876934635680) (lf 7231844329804901122060) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227925) (lf 8117540254620284813338) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 7674674284960909033504) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 14362402902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679563) (lf 131956025983066) (lf 1679563) (lf 1679563)) (node (lf 134705543946405) (lf 7969849200743446724620) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11476770955) (lf 3293529) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 97318524510375) (lf 475180) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206733) (lf 16845488142) (lf 15101206733) (lf 15101206733)) (node (lf 1941707) (lf 6789149494732342476814) (lf 1941707) (lf 1941707))) (node (node (lf 10182981044251920580612) (lf 112155286667271) (lf 8191345265104976052286) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 1008923970718318644) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1130507971080994852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974931) (lf 8117423157731438084116) (lf 974931) (lf 974931))) (node (node (lf 1810573) (lf 9060384826) (lf 1810573) (lf 1810573)) (node (lf 104465954111648) (lf 1144026463994544204) (lf 104465954111648) (lf 104465954111648)) (node (lf 8523604059) (lf 16846028880) (lf 8523604059) (lf 8523604059)) (node (lf 136905641107641) (lf 107762206408726) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 172037) (lf 3424567) (lf 107762877497376) (lf 172037)) (node (lf 8486322024707295297670) (lf 1035951068658057312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 9150621013826612281444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076843046387410583718) (lf 122055186694156) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3424613) (lf 7969849220534656024624) (lf 1171471)) (node (lf 8781505959233624260750) (lf 15435874348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 107761669537806) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 918829990555516974) (lf 120959567364166) (lf 1253401)) (node (lf 31339772813337) (lf 16643981364) (lf 31339772813337) (lf 31339772813337)) (node (lf 136904298930391) (lf 15235072038) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056419) (lf 5903651740395191353366) (lf 2056419) (lf 2056419))) (node (node (lf 6375563279) (lf 139646903238714) (lf 6375563279) (lf 6375563279)) (node (lf 97926681115941660810297348) (lf 136353133035596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051105) (lf 16846225512) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544902529086) (lf 6493974574551758274586) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139271) (lf 3178821) (lf 122056528871456) (lf 139271)) (node (lf 11879653541) (lf 15301927012) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1022395190134030348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835916005) (lf 7305586271203111387150) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 3408241) (lf 122057602613296) (lf 3288604689)) (node (lf 1080961229026295952) (lf 11677417518) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 64327135043605) (lf 1022407285701640218) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974511) (lf 7969669061156398088212) (lf 1974511) (lf 1974511))) (node (node (lf 14563877013) (lf 1144009971790233646) (lf 127558247841886) (lf 14563877013)) (node (lf 1116994424628641944) (lf 9371954895824997842998) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 104576584825608357357895706) (lf 1022424879901212728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523817079) (lf 7674566193072293806102) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813457) (lf 1144026464464650316) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 1117018059967332436) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025212065) (lf 6493929530858903093260) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260681) (lf 96767358402586) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384581) (lf 3244369) (lf 108862657576996) (lf 1384581)) (node (lf 26941055131661) (lf 1144046255204073479) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845455) (lf 16845471756) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052579047833768) (lf 8191048001141289992206) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3422724115) (lf 3506553) (lf 118759604551736) (lf 3422724115)) (node (lf 93091568007182266614972436) (lf 9371981913024715604014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748119) (lf 1022413883174158368) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 6125057704176870785044) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832378011) (lf 963870384741597238) (lf 14832378011) (lf 14832378011)) (node (lf 8523341871) (lf 14630469690) (lf 8523341871) (lf 8523341871)) (node (lf 51133398294605) (lf 1130525565414785092) (lf 51133398294605) (lf 51133398294605)) (node (lf 17114783959) (lf 7969822184643240591382) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894308389) (lf 1089620) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 8486511197877514797142) (lf 7047159881) (lf 7047159881)) (node (lf 811075) (lf 87970325725196) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 120956614574106) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 7674584212968361459744) (lf 155655)) (node (lf 88255274414894044026257412) (lf 981902375571374166) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399365) (lf 9371972927815693402198) (lf 14027399365) (lf 14027399365)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069))) (node (node (lf 1384601) (lf 3473749) (lf 8117540260117842952228) (lf 1384601)) (node (lf 11068532857727317475340) (lf 1144050653854679160) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071978771065127054) (lf 1022407284896333838) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909411) (lf 7231844330904412749838) (lf 909411) (lf 909411))) (node (node (lf 12013707411) (lf 3383707) (lf 7969876249829001691198) (lf 12013707411)) (node (lf 65425170178103) (lf 139649654702126) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804250415255) (lf 1022435873407041568) (lf 135804250415255) (lf 135804250415255)) (node (lf 132506789224625) (lf 8191102047635353419796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832328845) (lf 1080963973643681799) (lf 14832328845) (lf 14832328845)) (node (lf 139650796011694) (lf 15435874362) (lf 139650796011694) (lf 139650796011694)) (node (lf 15101305037) (lf 1022438074980466758) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 7969849206241004863510) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 3408175) (lf 7674701306558673305632) (lf 1335431)) (node (lf 100617059377319) (lf 1026940570868416602) (lf 100617059377319) (lf 100617059377319)) (node (lf 1794251) (lf 8486529217773582450784) (lf 1794251) (lf 1794251)) (node (lf 9003074083391570215076) (lf 7969876222341210996748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476885643) (lf 3490139) (lf 8191246172719034187814) (lf 11476885643)) (node (lf 131403519221903) (lf 117653516222508) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079633) (lf 1022421578950361108) (lf 16175079633) (lf 16175079633)) (node (lf 1958059) (lf 7674638246268285353998) (lf 1958059) (lf 1958059))) (node (node (lf 5838921751) (lf 131950455947308) (lf 8560181070686570725444) (lf 5838921751)) (node (lf 105015642742935) (lf 1144037459110920244) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1044959919126413348) (lf 53332287332425) (lf 53332287332425)) (node (lf 679987) (lf 107762072190996) (lf 679987) (lf 679987))) (node (node (lf 6375612443) (lf 123151745236999) (lf 6375612443) (lf 6375612443)) (node (lf 13356277955) (lf 119860458373196) (lf 13356277955) (lf 13356277955)) (node (lf 15101321431) (lf 1044959922616074328) (lf 15101321431) (lf 15101321431)) (node (lf 9187586568371679461560) (lf 8117504223624242528278) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1351813) (lf 3277113) (lf 108862389141536) (lf 1351813)) (node (lf 7046766631) (lf 1144037459110920199) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 136354743648356) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 6493920524759159963662) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745239183) (lf 3408231) (lf 8117450194722365145136) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 1008901980485484590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 972859989528608790) (lf 14430134467) (lf 14430134467)) (node (lf 15906676941) (lf 118756785979406) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 1008901983103090734) (lf 118761215164496) (lf 2214797333)) (node (lf 11511308765289750364184) (lf 8265060179407863906358) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136904298930329) (lf 1022435874480783408) (lf 136904298930329) (lf 136904298930329)) (node (lf 1728691) (lf 7674539171474529533974) (lf 1728691) (lf 1728691))) (node (node (lf 6375858191) (lf 963882479503720524) (lf 6375858191) (lf 6375858191)) (node (lf 8412634141899923931268) (lf 1117010363385823316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555800609) (lf 7305550241306580729868) (lf 53332555800609) (lf 53332555800609)) (node (lf 1148555360443678910) (lf 7674566195271317061658) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 335889) (lf 3162439) (lf 96768029491236) (lf 335889)) (node (lf 15637881001) (lf 1117019160485757030) (lf 15637881001) (lf 15637881001)) (node (lf 14027415695) (lf 1022408384273760268) (lf 14027415695) (lf 14027415695)) (node (lf 136904835915945) (lf 8559964868217642598414) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456911) (lf 3391859) (lf 8560145035292481929272) (lf 11879456911)) (node (lf 3557187603) (lf 1144009971320127534) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587207) (lf 1022431474957811738) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089199) (lf 6789095454835348815892) (lf 2089199) (lf 2089199))) (node (node (lf 1269787) (lf 123151745187847) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 131953610063926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 1044959920468590648) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800663) (lf 87970996813846) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422871587) (lf 123154228576340) (lf 3422871587) (lf 3422871587)) (node (lf 8486466154191170060422) (lf 15435874388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 8191029985643268849676) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 104463939911706) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 91270202834976) (lf 286731)) (node (lf 1026913085091496068) (lf 1035945571099918422) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638077641) (lf 136353804124246) (lf 15638077641) (lf 15638077641)) (node (lf 107598382910851810972958756) (lf 7674638245168773726220) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1138699) (lf 3424599) (lf 120957285662756) (lf 1138699)) (node (lf 26941189316623) (lf 1008901980485435436) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395921) (lf 1022418280012775438) (lf 53331750395921) (lf 53331750395921)) (node (lf 811083) (lf 8191075022739054264334) (lf 811083) (lf 811083))) (node (node (lf 14161207443) (lf 3506559) (lf 108864402407486) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 117653516009524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 15235022880) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919390896) (lf 96766955749396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832378005) (lf 12214902838) (lf 14832378005) (lf 14832378005)) (node (lf 12819308721) (lf 17046683706) (lf 12819308721) (lf 12819308721)) (node (lf 69825498701915) (lf 16845946950) (lf 69825498701915) (lf 69825498701915)) (node (lf 13872496543863466164312) (lf 104463671476246) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3260721) (lf 8560145022098342395936) (lf 1597579)) (node (lf 127005338427555) (lf 14630469637) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 126458870415456) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 8117459182130410602508) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42334217707533) (lf 3408225) (lf 118758396592166) (lf 42334217707533)) (node (lf 105015105872015) (lf 139646433132588) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 1022435872601735188) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056363) (lf 101164599672846) (lf 2056363) (lf 2056363))) (node (node (lf 118209782161559) (lf 360455) (lf 8191345268403510935620) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 15301640244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1022418281623388198) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007267) (lf 114359142055956) (lf 2007267) (lf 2007267))) (node (node (lf 4228128783) (lf 131950455947322) (lf 4228128783) (lf 4228128783)) (node (lf 8338874188302428700867) (lf 9150611993433217990732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612375) (lf 1044959922884509788) (lf 140202699612375) (lf 140202699612375)) (node (lf 1040507) (lf 8191327228716233981974) (lf 1040507) (lf 1040507)))) (node (node (node (lf 188423) (lf 3440955) (lf 114359947362336) (lf 188423)) (node (lf 3825606697) (lf 1080989262411497479) (lf 3825606697) (lf 3825606697)) (node (lf 130306960662733) (lf 9372026979807314968678) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454227529) (lf 5682272792713718054926) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 3359083) (lf 8560181059691454447664) (lf 1140973581)) (node (lf 11879702697) (lf 7527091332868290822190) (lf 11879702697) (lf 11879702697)) (node (lf 981902380672499858) (lf 1022439171270885398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523751535) (lf 122055320911886) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 1080959577141149742) (lf 127557308317776) (lf 5972959257)) (node (lf 12416639145) (lf 12214501430) (lf 12416639145) (lf 12416639145)) (node (lf 1117012018962432152) (lf 1044959919931719728) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131093) (lf 84672461881366) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 1035940073541779532) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 14630469716) (lf 1630279) (lf 1630279)) (node (lf 106389051217826615441096736) (lf 6051198665889813790732) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3162371) (lf 87971265249306) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1106053) (lf 3342663) (lf 104464611000356) (lf 1106053)) (node (lf 3020251171) (lf 15436144742) (lf 3020251171) (lf 3020251171)) (node (lf 14966988943) (lf 1022431474018287628) (lf 14966988943) (lf 14966988943)) (node (lf 136904835899561) (lf 6789095451536813932558) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 3539315) (lf 8191246182614638837816) (lf 11879587985)) (node (lf 12282388627) (lf 8412724199592309817390) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1130525562596212762) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913457) (lf 6789122476433113088020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738707979) (lf 1089588) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705591) (lf 13690830906) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 972881979761164350) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 6789149499130388987926) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 125353386082388) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 16643981396) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976714764448) (lf 8191048000041778364428) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162383) (lf 108861986488346) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3260711) (lf 7674638256163890004000) (lf 548899)) (node (lf 1368103) (lf 1117010364392734806) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 125358956118106) (lf 6107521091) (lf 6107521091)) (node (lf 134705812644037) (lf 7674674273965792755724) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5033271307) (lf 3211609) (lf 8560081975002093977638) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 123151745187884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078722576) (lf 1022435872199081998) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958125) (lf 7305649321597894688782) (lf 1958125) (lf 1958125))) (node (node (lf 46732801122323) (lf 8926167047) (lf 8117540274411494113342) (lf 46732801122323)) (node (lf 105015777091751) (lf 13690830900) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 1022413883442593828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958547) (lf 101165002326036) (lf 958547) (lf 958547))) (node (node (lf 1220749) (lf 1144014369366392839) (lf 1220749) (lf 1220749)) (node (lf 1515681) (lf 1035940071327039564) (lf 1515681) (lf 1515681)) (node (lf 8523620447) (lf 1130525566220091472) (lf 8523620447) (lf 8523620447)) (node (lf 136905775325369) (lf 8117450180428713984022) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 8117450185926272122912) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1144034160575987719) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 136354475212896) (lf 51132727140365) (lf 51132727140365)) (node (lf 135805189808295) (lf 118756651761676) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13758472331) (lf 3514795) (lf 8191183127821809025072) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 15033172012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 1022401787874983958) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194661) (lf 7674728318260832927758) (lf 7584194661) (lf 7584194661))) (node (node (lf 7896026202252887867526) (lf 819750798753185838) (lf 8117504250012521594950) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 15435874356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048137830297584074776) (lf 1022435873809694758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023651) (lf 120956211920916) (lf 2023651) (lf 2023651))) (node (node (lf 4228079639) (lf 1089594) (lf 4228079639) (lf 4228079639)) (node (lf 55531042086981) (lf 126457528238156) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 15235530846) (lf 1843297) (lf 1843297)) (node (lf 2056411) (lf 8560289131788860375062) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1237127) (lf 3350935) (lf 8191345248612301635616) (lf 1237127)) (node (lf 11879653543) (lf 15301640197) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 136355548954736) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642281) (lf 6789077437138304417806) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731789) (lf 3506539) (lf 118759067680816) (lf 2214731789)) (node (lf 132503030849681) (lf 95663149236270) (lf 132503030849681) (lf 132503030849681)) (node (lf 51133264076821) (lf 15234940950) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735087) (lf 6124994653782087483412) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393367) (lf 11678031918) (lf 127557845188696) (lf 12416393367)) (node (lf 136901614297241) (lf 117659958689846) (lf 136901614297241) (lf 136901614297241)) (node (lf 52233044189211) (lf 16845766704) (lf 52233044189211) (lf 52233044189211)) (node (lf 7852433461) (lf 7010483406417541988374) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319065) (lf 13691297868) (lf 1319065) (lf 1319065)) (node (lf 12027736550504451858438) (lf 1144037459110920276) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 12986944727638820388896) (lf 81373255860236) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178761) (lf 6789194537325686030362) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646727) (lf 3490125) (lf 8191237164420267802660) (lf 1646727)) (node (lf 11745452195) (lf 16107217008) (lf 11745452195) (lf 11745452195)) (node (lf 14966939791) (lf 1130525561656688652) (lf 14966939791) (lf 14966939791)) (node (lf 9150666052579048063144) (lf 7674539167076483022862) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1204243) (lf 3408249) (lf 8191291218610912624696) (lf 1204243)) (node (lf 31339638464533) (lf 125356003328046) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1022407286104293408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111225344864161882050265136) (lf 8117288049742616723476) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805797013) (lf 100059450884103) (lf 10805797013) (lf 10805797013)) (node (lf 4228309039) (lf 981902372551442490) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 12751495230) (lf 1810525) (lf 1810525)) (node (lf 16712130775) (lf 91269531746326) (lf 16712130775) (lf 16712130775))) (node (node (lf 1351717) (lf 136347495596039) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 9150566962934502342742) (lf 7047028805) (lf 7047028805)) (node (lf 1859683) (lf 7674566187574735667212) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 8191327230915257237530) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 7969822190140798730272) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1144031962022789206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 9372026973210245202010) (lf 13758980291) (lf 13758980291)) (node (lf 9003074085041039229124) (lf 8191210129628363997196) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624254603) (lf 3359067) (lf 101166210285606) (lf 13624254603)) (node (lf 97318524510351) (lf 139646432919596) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948557) (lf 1022405086275698708) (lf 16174948557) (lf 16174948557)) (node (lf 1941675) (lf 7305658328797149446158) (lf 1941675) (lf 1941675))) (node (node (lf 10182981059645284720644) (lf 9060384812) (lf 120959030493246) (lf 10182981059645284720644)) (node (lf 135802102669463) (lf 14362001460) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 8191210134026410508308) (lf 974899) (lf 974899))) (node (node (lf 990879889287708812) (lf 117656670355514) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1597507) (lf 8486466156383682871372) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 990910671921840216) (lf 8523604055) (lf 8523604055)) (node (lf 136904835801273) (lf 7674737329858134196246) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 303109) (lf 3473719) (lf 7674737335355692335136) (lf 303109)) (node (lf 1384489) (lf 15033475168) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 126459138850916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870067985174806694) (lf 127552744914956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3154255887) (lf 3457381) (lf 8191210149419573297200) (lf 3154255887)) (node (lf 1450033) (lf 16107044908) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1022413882503069718) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 108861181181966) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 95666437783598) (lf 122059079008326) (lf 1677910037)) (node (lf 66524279136309) (lf 17046683700) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509721) (lf 16845684774) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056403) (lf 6493947550754970746902) (lf 2056403) (lf 2056403))) (node (node (lf 6375858203) (lf 139646432919559) (lf 6375858203) (lf 6375858203)) (node (lf 125907571876035) (lf 139651667968076) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 5682236762817187397644) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902398014) (lf 6789122479731647971354) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 204807) (lf 3195205) (lf 127554087092256) (lf 204807)) (node (lf 12416524453) (lf 1144039658604183652) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1022399588180606988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803303) (lf 7674521152677973508110) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436088337) (lf 3441009) (lf 127555160834096) (lf 5436088337)) (node (lf 1466419) (lf 1144009971319914542) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1022408385213284378) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194287) (lf 8191029990041315360788) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416458905) (lf 1144009971319816199) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957909034) (lf 8486529194683838267446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 1022425979412856888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147495) (lf 7969714098252183502870) (lf 8121147495) (lf 8121147495))) (node (node (lf 1843361) (lf 1144026464598868044) (lf 1843361) (lf 1843361)) (node (lf 14430036163) (lf 15301640276) (lf 14430036163) (lf 14430036163)) (node (lf 123710025179345) (lf 7010438364923710062604) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293449) (lf 8191183115727181119514) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646725) (lf 3260753) (lf 7969930278730879074340) (lf 1646725)) (node (lf 24741897609229) (lf 1144046255808168048) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978771065159878) (lf 1130484879860072462) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9150666052578913616040) (lf 84671925010446) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5570207763) (lf 3187075) (lf 8191345261806441168952) (lf 5570207763)) (node (lf 11363716796102272647188) (lf 131953073193006) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110881991) (lf 1022418281220735008) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507191877809) (lf 7231862348601457147924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094669) (lf 1008906381149601846) (lf 10403094669) (lf 10403094669)) (node (lf 12819292335) (lf 15033172026) (lf 12819292335) (lf 12819292335)) (node (lf 53332555767885) (lf 15235317828) (lf 53332555767885) (lf 53332555767885)) (node (lf 17114783927) (lf 8117396137233185439766) (lf 17114783927) (lf 17114783927))) (node (node (lf 55528894341157) (lf 688135) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 123159664394326) (lf 13490512069) (lf 13490512069)) (node (lf 1876195) (lf 7231862344203410636812) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 8560289133987883630618) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 8191093047033168429088) (lf 286727)) (node (lf 88255274414894044227608580) (lf 1008923973335646294) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564270277) (lf 9150621006130030886998) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 7231871351402665394188) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646745) (lf 3490133) (lf 8191327236412815376420) (lf 1646745)) (node (lf 1433647) (lf 17046741118) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 1130493675953225742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1007727) (lf 7674566188674247294990) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 3408255) (lf 8117450202418946539582) (lf 14161191059)) (node (lf 31339772698647) (lf 918834384642424884) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 1022438072430329888) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 91269397528596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1810587) (lf 1080963975187660854) (lf 1810587) (lf 1810587)) (node (lf 1564857) (lf 16107044922) (lf 1564857) (lf 1564857)) (node (lf 123160135155916) (lf 1022439174492110918) (lf 123160135155916) (lf 123160135155916)) (node (lf 66528440295481) (lf 8117423158830949711894) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597575) (lf 3457327) (lf 7969849211738563002400) (lf 1597575)) (node (lf 127005338443943) (lf 1035947770123173978) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 8855464099248444571744) (lf 1663115) (lf 1663115)) (node (lf 57731273252903) (lf 8117450174931155845132) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624369291) (lf 3539291) (lf 108862791794726) (lf 13624369291)) (node (lf 105015105904807) (lf 123151745450028) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101206673) (lf 1130507970007253012) (lf 15101206673) (lf 15101206673)) (node (lf 1859787) (lf 8191147080333092323342) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 136347495268359) (lf 108864805060676) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 1035953265466703924) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 15235055652) (lf 66526963769429) (lf 66526963769429)) (node (lf 111830139851395718072385586) (lf 8191246162823429537812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214780943) (lf 125353251864634) (lf 2214780943) (lf 2214780943)) (node (lf 13624713411) (lf 123158993305676) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 14496325720) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531562716496056) (lf 8191291199919214952470) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1613957) (lf 3309881) (lf 7969930276531855818784) (lf 1613957)) (node (lf 3288670245) (lf 1144037459715145824) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301381) (lf 9372063007504822370404) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243913) (lf 6789068429939049660430) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11745222795) (lf 3424615) (lf 8560172052492199690288) (lf 11745222795)) (node (lf 91882494582086001678942224) (lf 11677368366) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1022435872735952918) (lf 14430134419) (lf 14430134419)) (node (lf 131957302001868) (lf 8191345238716696985614) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3825410069) (lf 1035923580733145134) (lf 8191345275000580702288) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 112162400469046) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1117015867454570696) (lf 1022438073504071728) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9224480056518695862450) (lf 7969687076654419230742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10551960982613844508694) (lf 1008918473160097799) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1026930679425286276) (lf 14362001492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555735073) (lf 7674485122781442850828) (lf 53332555735073) (lf 53332555735073)) (node (lf 1148555360443547838) (lf 7969714100451206758426) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 598033) (lf 3211591) (lf 8191183121224739258404) (lf 598033)) (node (lf 8560118009301034123428) (lf 15435874309) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966988999) (lf 1022413881831981068) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803301) (lf 82472901722126) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940559) (lf 3424627) (lf 104465953177656) (lf 14026940559)) (node (lf 3959873587) (lf 8265105211006091182126) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 1022435873004388378) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114718383) (lf 8191048004439824875540) (lf 17114718383) (lf 17114718383))) (node (node (lf 3959644171) (lf 125351036878855) (lf 3959644171) (lf 3959644171)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 12348842040) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800631) (lf 6125057705276382412822) (lf 8523800631) (lf 8523800631))) (node (node (lf 11208532131) (lf 123154362794068) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1144040757645852756) (lf 1646665) (lf 1646665)) (node (lf 123709890896033) (lf 82472767504396) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260685) (lf 8117450182627737239578) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 6789194540624220913696) (lf 548875)) (node (lf 1026913085091496068) (lf 1080981565829988359) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638143177) (lf 139652339056726) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076771388835266596) (lf 8117360102938608271372) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3473751) (lf 122056797306916) (lf 1006739467)) (node (lf 25841409253391) (lf 11677319212) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 1130504671069667342) (lf 62128917192777) (lf 62128917192777)) (node (lf 811051) (lf 8560009904213916385294) (lf 811051) (lf 811051))) (node (node (lf 12013756563) (lf 3539327) (lf 7969930293024530235454) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 123151745237044) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 16845635616) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367650955440) (lf 7674674278363839266836) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1319053) (lf 12214255623) (lf 1319053) (lf 1319053)) (node (lf 12819308705) (lf 963882476215369804) (lf 12819308705) (lf 12819308705)) (node (lf 6510338139) (lf 1022435876628267088) (lf 6510338139) (lf 6510338139)) (node (lf 13872496543863466164280) (lf 7305793441184017317910) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 3309873) (lf 104464342564896) (lf 1335443)) (node (lf 127005875298467) (lf 14630821978) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 9371981940512506298464) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407277777063) (lf 108861046964236) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 120957419880486) (lf 9887652990688889487364)) (node (lf 131404458745999) (lf 1117010363385823276) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 1022438071625023508) (lf 132506252353741) (lf 132506252353741)) (node (lf 1663147) (lf 8117423154432903200782) (lf 1663147) (lf 1663147))) (node (node (lf 118209782145171) (lf 1105964) (lf 120959433146436) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1144039658134208564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 1022421580158320678) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007251) (lf 8191327227616722354196) (lf 2007251) (lf 2007251))) (node (node (lf 6375612431) (lf 136348368306234) (lf 6375612431) (lf 6375612431)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 14764761180) (lf 17114587355) (lf 17114587355)) (node (lf 1007707) (lf 118757322850326) (lf 1007707) (lf 1007707)))) (node (node (node (lf 319495) (lf 3473723) (lf 8117540257918819696672) (lf 319495)) (node (lf 7046832169) (lf 1080989263955099748) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301325) (lf 136354877866086) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454227497) (lf 5903633721598635327502) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 3391851) (lf 108863462883376) (lf 2214731791)) (node (lf 132503030849705) (lf 819750795330633774) (lf 132503030849705) (lf 132503030849705)) (node (lf 48933972369429) (lf 1130525562327777302) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584210991) (lf 127552879132686) (lf 7584210991) (lf 7584210991))) (node (node (lf 5973155865) (lf 1116988374025961518) (lf 8191345279398627213400) (lf 5973155865)) (node (lf 12416639129) (lf 8043744286519220420662) (lf 12416639129) (lf 12416639129)) (node (lf 9150593986187843141784) (lf 11811971120) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131061) (lf 6125039690877872898070) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830169) (lf 1080976068271767559) (lf 6509830169) (lf 6509830169)) (node (lf 12027664485213765386246) (lf 1026943867054456916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517664) (lf 7231790286609372577804) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3416479) (lf 8191093043734633545754) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3162443) (lf 7674728330355460833316) (lf 1187975)) (node (lf 3959791659) (lf 1144040758115811430) (lf 3959791659) (lf 3959791659)) (node (lf 16040730767) (lf 1022435872064864268) (lf 16040730767) (lf 16040730767)) (node (lf 136905372803273) (lf 7010456380421731205134) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027071633) (lf 3252619) (lf 108863999754296) (lf 14027071633)) (node (lf 100067571941522) (lf 8486511175887282241582) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106488855) (lf 1044959918455324698) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 7010483405318030360596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111123) (lf 425991) (lf 14698111123) (lf 14698111123)) (node (lf 4228341807) (lf 1144026463994478650) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 1022435875420307518) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113039213253971785714155574) (lf 7305658333195195957270) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 12013854883) (lf 126452763508820) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 1144050653250650196) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714698912) (lf 84671790792716) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178773) (lf 8191291202118238208026) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8191147090228696973344) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 14362386518) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 9371972930014716657754) (lf 6107521035) (lf 6107521035)) (node (lf 134705812644005) (lf 8117396131735627300876) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9597722763) (lf 3227993) (lf 96768163708966) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 426028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461164236816) (lf 1044959917650018318) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941731) (lf 8191093037137563779086) (lf 1941731) (lf 1941731))) (node (node (lf 46732801155093) (lf 1089543) (lf 8191327250706466537534) (lf 46732801155093)) (node (lf 105015777091735) (lf 688180) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 1022418281489170468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958515) (lf 7231979442191768993812) (lf 958515) (lf 958515))) (node (node (lf 14832279693) (lf 112159246352442) (lf 14832279693) (lf 14832279693)) (node (lf 1450145) (lf 1117004865827668044) (lf 1450145) (lf 1450145)) (node (lf 69825364451415) (lf 1044959922079203408) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238745) (lf 8191237156723686408214) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1089541) (lf 3359031) (lf 8191237162221244547104) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1144034161180262490) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458639373) (lf 139653010145376) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394310) (lf 8191345237617185357836) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758505101) (lf 3375461) (lf 8560118009296671146032) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 1144037459110920236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 1022405086409916438) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 8117450176030667472910) (lf 7584194637) (lf 7584194637))) (node (node (lf 963870386017198214) (lf 95666437570606) (lf 114362497499206) (lf 963870386017198214)) (node (lf 1515577) (lf 1117024657037197364) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297449857048) (lf 1022438072832983078) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023635) (lf 122055723565076) (lf 2023635) (lf 2023635))) (node (node (lf 6375563287) (lf 475143) (lf 6375563287) (lf 6375563287)) (node (lf 97926090784102505085681668) (lf 9150666036628746534988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690051161) (lf 16846143582) (lf 53332690051161) (lf 53332690051161)) (node (lf 2089087) (lf 122055857782806) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3547567) (lf 120957017227296) (lf 1368199)) (node (lf 12416524455) (lf 15301910628) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 139654083887216) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487591464) (lf 7010438366023221690382) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473613) (lf 3285391) (lf 8191345257408394657840) (lf 3288473613)) (node (lf 16174686377) (lf 1008901980485533742) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 16845553686) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 6789077440436839301140) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563877015) (lf 11677319175) (lf 122060555403356) (lf 14563877015)) (node (lf 16711622825) (lf 119858981978166) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 1022421581366280248) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114405) (lf 7231844335302459260950) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813465) (lf 13690830855) (lf 15100813465) (lf 15100813465)) (node (lf 14430052551) (lf 1035953265466703956) (lf 14430052551) (lf 14430052551)) (node (lf 123710025212121) (lf 5682272791614206427148) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211529) (lf 7010555466210603302938) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187973) (lf 3178833) (lf 107763145932836) (lf 1187973)) (node (lf 11745452171) (lf 16107233392) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 1044959917515800588) (lf 14966907023) (lf 14966907023)) (node (lf 8855486620552901755048) (lf 7969687072256372719630) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3424633) (lf 114361557975096) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 9371972905825460846638) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038389123694614) (lf 1022408385615937568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510795824) (lf 8191075026037589147668) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797005) (lf 918834388602028086) (lf 10805797005) (lf 10805797005)) (node (lf 69823216672815) (lf 1117010363385823290) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555817045) (lf 15235268670) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130743) (lf 8191147084731138834454) (lf 16712130743) (lf 16712130743))) (node (node (lf 29140078338083) (lf 136348502523988) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 119861129461846) (lf 5973352521) (lf 5973352521)) (node (lf 827491) (lf 8117288045344570212364) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 118757591285786) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 8117396142730743578656) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1144031961552699399) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 136354072559706) (lf 14698520779) (lf 14698520779)) (node (lf 9003074085041039229092) (lf 104463000387596) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403045515) (lf 3391835) (lf 8117423167627042734118) (lf 10403045515)) (node (lf 105015240155303) (lf 112155823800364) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1022413882368851988) (lf 14027432081) (lf 14027432081)) (node (lf 1958115) (lf 91268994875406) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 125351036813319) (lf 122058542137406) (lf 83572884127876)) (node (lf 105015642841255) (lf 14630469684) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 1022431475628900388) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007667) (lf 8560145015501272629268) (lf 1007667) (lf 1007667))) (node (node (lf 2214813719) (lf 117653516009479) (lf 2214813719) (lf 2214813719)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 1022438076188426328) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933528) (lf 7969885235038023893014) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 565253) (lf 3178809) (lf 7969885240535582031904) (lf 565253)) (node (lf 2751782949) (lf 15033171975) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 9371981942711529554020) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 5534689832924518449166) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3506533) (lf 104465416306736) (lf 3154239499)) (node (lf 62125695688749) (lf 16643981356) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 1022418280549646358) (lf 6107603027) (lf 6107603027)) (node (lf 7315497005) (lf 8117504219226196017166) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 95666572001326) (lf 127556637229126) (lf 2214797335)) (node (lf 66524279119913) (lf 918834384642457654) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043081) (lf 1022418282294476848) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056371) (lf 6789095455934860443670) (lf 2056371) (lf 2056371))) (node (node (lf 4228046863) (lf 139647037456442) (lf 4228046863) (lf 4228046863)) (node (lf 125907840311491) (lf 981902372551442516) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 5903597691702104670220) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544365527102) (lf 7010483408616565243930) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 335879) (lf 3227973) (lf 7231871364596804927524) (lf 335879)) (node (lf 15637749925) (lf 1144039658738401380) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1022401787203895308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404873) (lf 7969669057857863204878) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219409) (lf 3457393) (lf 7231979461982978293816) (lf 5436219409)) (node (lf 3691421747) (lf 112161863598126) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1022413882771505178) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 82473304375316) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 100059182432263) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909018) (lf 125356540198966) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 1022431476971077688) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 8117288050842128351254) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813465) (lf 117656670355540) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 1144039658134208596) (lf 15503777987) (lf 15503777987)) (node (lf 123710025179297) (lf 7231799293808627335180) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 101165404979226) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253521) (lf 3342673) (lf 8117504231320823922724) (lf 1253521)) (node (lf 26941055082509) (lf 16644087928) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480043151502) (lf 1022399588314824718) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 893027) (lf 6493974567954688507918) (lf 893027) (lf 893027))) (node (node (lf 1812127763) (lf 3219847) (lf 120958627840056) (lf 1812127763)) (node (lf 1499191) (lf 9372026949020989390894) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 1022424878290599968) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856721) (lf 7674584206371291693076) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269909) (lf 1026920779524898870) (lf 1269909) (lf 1269909)) (node (lf 17114325175) (lf 1144037459110920250) (lf 17114325175) (lf 17114325175)) (node (lf 123709890977997) (lf 16845930564) (lf 123709890977997) (lf 123709890977997)) (node (lf 16577781975) (lf 8191183113528157863958) (lf 16577781975) (lf 16577781975))) (node (node (lf 88253503491431971867082756) (lf 1106004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 9371954913417183887446) (lf 14027399367) (lf 14027399367)) (node (lf 1892579) (lf 7969732107153134878732) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 122056126218266) (lf 3293463) (lf 3293463)))))))
set_option maxRecDepth 524288 in
private def p33439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c2698cb31b6646ec0cb80e518f6326c04780b0a5231aac3508d8d09de335c0aa808b01ca120214fc29f046903b693380ed0f451fee47e87fa82bb151404540ed82ba03b24a0c90111ca1c9a49ad24b24c6498425487330e5624d43d187051282466a3edc7db00d525066d58d550e7a1ccc35686a100aa014c02b805919ae326c69e82b51b1a145c14684ef12814a3e945811b251b22543f8c8ff0fe14a2e1f98536a51349a43eb5287900e074a49ac4a90f3a1c1433884a50c0a1ed43c2849d0796161c6b58d551afe24d46d9824d007e022c09d815702b6335c65980f709b2046c3f888ff10820d241a5830705ea34f41068d28926b1a8402986ad00ae0ad402a87330e7e0cc46b58d5519ae326c69e8307051a24d2942d285250e2e9c2bd8bd2a50f15dc2bc8b98a50b30445d2857d17994a0e0ab8130a503210c41551c1a3821f8a93fc3e5090d49f62a2927b896e022a93cc7630ed62daa93bc2e105ce2c2a41dc8f9107549d63a988e791f2239c39347ed91fa1fb2939c7630da2120c2408589079a1f048f58628a4e32324427526f86d22daa8ebc76909e6475c314526d8af62ef2932c6ab0d424992935c87924d323fc3f1526782be03b6076808aa4cb014c02c8480a4c71a84384872b0e664942930c7330d421cac337870724bf102c3cf525d81de022a929c3670735492e929924aa4b712a43865259909620e23edc7db0236235c3fa51c780d6471c44c5255a4aa1f6292bc89724ab23bc43d480d91de2032929c7330d421cac333870924a30e4c3d0524f81ce022a925d24b0d421eac3d98c490f6a30545c083730e661cac92787a30f4219c4337865d187a49441c4870ca4a31d8c3688a5b14ae129424e84a918522ebc045858d0af2104c2a087c11806241c8f79228a49f0e1c925524d8af62f72925c7b318922e041b98d78a4930584045524785b20b5c045524584de0d82921c361247a157a920c179030e40a291fc7af05ce05ac8be8559247b214c42b88a6a4771ecc3bc86df0f89461e3d8836d116522768c3889ca43f1db490f488d91f2223291cc16104c248de078808aa46b215c4295233907a232647088c8a3a71a4c8e9884ea3a31ec41b691d0a4631ec4173836b06b948be1f186368f771eb43dd871d06b948b61b9835ca4571bcc15e82b2a45313042c58556a44f1ec40b5858f0ab548963b186d10f71488e35387410ae1488621286b0a43f0494187521d893a120290dc41b08b14866204808aa42f471c035484391de210a423c8a9108d485626084f4a42718c433c52118d9a1ee2907c6dd0e1948364698692a4171b643e15201884a4802904c77b0f8547fe8ff888ca40f241444e47bf8f5a1efa902c3e322b9480e36c87c891671d9c3de47d18fa222ca2a5c1090271151e28f84f48a33151c043854a8443088415d45138a321cdc28952018db61ac28ffc8f9121147f62138423006947ee1f1877f0c7a121c23e82ad01ce03228fcc7ad0ec61b443dd462d8bf218b28fbc5ff0dc20f8c3bf863ca3eb0e0c3e251f384b2094c30f51638bfe180c11a48cda2d61ee23e9c7d3119a1a4a452c8a522c646628f8c7d1114947be480889ea3db1ee43e7c7cf113d47ae8ed8908a3d31804301803490e7238443951e7920623628f2c6b923b21bcc411890511b1478e25f857b0aad478636691df8f5a1eea8eec0bb0901476e47c88c6a3b309ac15f8294a2d345a434951d79192238444751d58d26228c8e9c8e111a54746173835ca39f09c41738364a39b12f427947b98f5a1ee2413c8e1104d0a663d6827106e20a643e0882711c2242a8e5c101023d47261a4806b108a471e46b87daa38b0bb43a3810d065d470e023809d088a02e2106c04504a608328e0c8ff100946fe261856c820f041c0828746a37b04c43c18132a2bb1e048ae503f89f213fc3a3503da07a40fc1f59046a07b0fb41fb903ca377010c0ac808aa37318c420191ac841b079c1065031a0620fac1f49032a06340f41f89030a0871b143618676a07346e482183e9207146e61f783f5206146de15381ed04f111c623891b707ca119c1d28458a36f0ff41ff8458a36b106c35851ad80ae46b28d9c05704ae022a8d8c24d068515a62b486b0a35f107c35851ad846e00cc1f251ab80b2100c04551a9a0ba469e377904ca34b17fc3d987790e8d1c7e391871f0e3a1a4c31588cf12022312405c8ff1015468e129805703ce08da8d0c05704aa08e2000c00f0006000403583cf0faa219647e8864a33f1ecc3b8919c895712ac045519d8dce0e043e2519b86ae0d6404551998f5a1d9c1bc87c0a32f1034045519591ce23e442651778f6a16848bb519380fe15228c8c4bd0a3e13ca8c7c6e9090d46364828848a3171eb4173876706ca45cc3dd5189a2f6172a8c3c90511551f3e3e78906a2bf457c2b951858f5a0dc436a82710f7e45cc1b0516f8bee1d4c35e916ea30717f430e51818f061d1a8bfc4070f3d45f60b58364a2f7240c45551798f6a130c2d59177884a15aa8bac7b5098616ac2128572a2e7241c425c901109545c6170835ca2df07f4307516d82d609c42ac872506c945ae349890722d324044675167874a0ff43ab83c6a2cb1ebc0b583609207241448151638fa224328b0c57d09b9457e26484cb006945762ff86e3046218f233ac77d0f9519ce33980890ce9) (ReplayFast.packedGroup 6 0x1aa3eac7d500d5214e4298857121e1f0244fc59b06e605ac1af87250f5a0d84348871d0d161f044838901113e157a1aec7b106b90d963d8836486bf1ec41af43638f620d8a3e0c7ad0f81156e3d7855a8abf1ebc2af45578f5e155a2acc7af0ab115763d7855c8c1717dc305460d8bee1832307c5f70c1d4ace30092b2a507015494152938f664a4a8ddc7b3237523462ff88d0a55f127495752a98d864aa2901c7b32405482e3d9920aa4131ecc90451bd80aa46f28f9c5fd23e5472e02191ca8a9701542a551bf8f6a46fa8dbc0a5236d46e612c91b8a33b1ecc8ce423380ae08ca11ac057046908de02b82368477015c11d43e580b20f923e3c7b30f8d1f163d987c48f931ecc3e447c38f661f0a3e5c7b30f9519d63d986748473015c11c456f8f6a15ba2b6c7b50ad915ce3da85728ad71ed42b545718f6a15c20f9c60303e50eb630083ac8c7b17fc31e413380aa04ca09ac055026904e602a8138826f015409b40c980a6032205cc0410171047e021811e82630154098461f8bfa187a311c5fd0c4518ee2ff863a8c7317fc31c46378bfe18da105c0450415084e0228212841f01141074211808a08421e2c04707890f0e02383c28793011c1e443c7808e0f1a1e5c047079518862fe86208c4b17f431247ab8d821eaa911c7b52445458e02b9162a2cf011c8b347cd86f6167495d40178f9a005a96ec3eb0a6d028e06480a101461ac296dc06b02321fc43eb52d99fa640340d08e9ea5af3b3c0d09000a5ab437486a878b21714b4e1f2860107561d1a967c74702264b3a968c4c5098e00d2967c6a9259d21260a4803f10914b3e35380a923d14b36368862aa5971cb439a879ea593014c02b82b4a58f1ebc3d88b7aa58b1d5c333879ea5871af40fe8280a58316542cd8c10a57f1ebc3d68c22a45f1dd436d85ff0cba48ba95ec0590a254aee36987630f8145fe2fb85f918793f063b1876518110d561aa8fc08c3b1d5c8bf861ca57304b495652b78eea145439787a2a4ff1b543688af88f5300b4213927e8f4f1e9c39487a8a56b05742f952b38802101c1d6415d8a860572958c15702aa1e8a957c6db0836120a956c5410a253f061a9808a9eaf401c77b82f520413a167428f5703663f02955cfc91ebe06cc74552a98db61274386525b8db6496a953c903116d4a962fc86d30ed6085c31552a3828e472294fc72f09f61e8a94dc5f7116e20c430582f70c7e0cdc3d0522d8bfe48b2949c771237520d641a881f91c2207a947c6db094a12128b8c27122e148b632e877311a13bee36d84a50e1936ae32e8d7f8dae1c22689c4c10b2e1562472c5970f7122f62b181729093135c947406d9b561974534863f008e1eac52b806d0dba24ac169919f150e22f44b686d10ec61eb435e85f70ea6182c45b89051092230c94d862b042a0acc13489b505c248b245ec1fd12d901b645e8dab0cba29a431f80470f56295c2fb804300da0074022807b12aa08d43698d7f253e26343b582171a26417c77d862b118a2404472865d14d226343b580470f56295c2fb896d0ea60b7c94952a185de1d1a94fc96d06a21ddc4aa807b00da36ac32e801d046a35fc31f80470f56295c2fb875307160cb416e89b50f6209c449586bd0c1622dc482884906de0d7294ec7b104e20da41ae48d38326118245ecdab0c7e011c3d58a570bee234c49586bd05a6467c543896d0ea607f430588b7117a24144708849106a4a6c1cd833706a20bdc93b89b4a5370df44c689b5253309bc8e8529785ee4a5645e88e11069234e6d5865d00da007403d8955046a35fc4b68dab0cba29a4369863f008e1eac52b85f7008601143a988d3131a1dac10b82df1a26417c77d862b118a240447292938e4e13444fd48d3808e1eac52b87531b5618fc2fb835125260e6c495836706fe1af41358a87136a182c3d682e111a62302949c7530bee0af449586bd04d6182c948c281251322ec47c881ca4cb1a943865263904e213a86fcf1705ea437a8cad1950e4d49862d285f0904724144115255847e34e2925d28900d547760359289016546ee36c87c49b5727ec02387ab14ae011436d8707093a27541da90771aff011c3d58a5712da07f44954c7b8db6129438349358db61c22469d23506b9234636b8638919f1dd429d879e918f1b741698708904b0d443bb87a08f5717f43ab86670c3903b607692632496209424e865d0bee1ed43d987ab13aa1aec5178a87136a29a4495841304de1b4434988d311c2228c2528413147a16348f189fa912f238445e48799aaa34a413f8c7a904b03b4020804724c6197431f924b0f6a1ecc3d586ab0d421c3422e82bd0bee28bc54389b514d227543b186d105a61aec209892b12aa09bc1b8869311a2233c47c8901118e20943f18297079a47723f1c6d10c511f6647787d900d514de24a925500d503b6395873324c2498c33886a1126a1c34925926501da1974302873f0e761ab437587851b36343c06e85370f3a35ac0a582d9011615040ab815b19ae32cc026803b10f236341f582d304261f8c69481f30492468417f91c890f332cc01d80dd07ca00cc1d28d7f07e20b4c3f1ccd7009a35ac0a582351a7a0c1c12191c88a6f366c395873301da343c06e87850f4636ac1fb814d0b92125443d887911de23fc44b87e30a6e14d4271929107ca0e946bf803f076a)) (q (ReplayFast.packedGroup 6 0x1ff29fbc6e10d614fd636a87c0a7e706cc74153f185be4e629f7c4bd27454ede35d93b6a7db1f9c3fa53eb882610f29f4c75b0f794f9e291851f17d14f963b287bca7c708c419a53e1821204ca9efc71b0d12155a9eec2df06194f6e1389164a79b229c8f89235121a4f329ecc6e10efe0f8c31b53d7881e19f2305c1fd0ea6182a9eac37911654f4e483884b11f14f461bd87bca79f05ac9e6c3730f7e1ef4345871d06c94f2e1bd86d50f7d23ae3be86e711d54f261b78fe0a78f1d7447353c585d608d29e1c36f04e223e290ac19f24294f063be837f270d4efe0b58362a77b1df49c353bb83fa0bda9dcc4bf0ab14ede1da860ea73b0b9c1b5939ca76b1b943e453b3a3fa1ac29d8c49b275f106c9afc6e126bd4d263ab9348a75b1a342ab53ab8ee21f1a9d4c09700694dc63739370a74f1dcc31e53a58efe18f29d1c1252743148427a539f82a204c29cec8a723e248d448688f90d164662452c16b1202156434588a4a7371d9c45091f111ce24343429198a467085c952923306154e662fc876b11cd4e5e348855aa72b18fc31c539382d60d943489226a72322a43c8538f833e068c7c2538d85ce487a9c5c089010a15429c4c771270f1b943e25385a68613d29c1c1250eda151e25e8546a703049490a537f824a1db490a537d82ae04da9bdc4c104e22402940d28105954de603f84b8a6ef10942b553759f5a069c761537382a604c29b8c3810f954cb625e932ca6df061c2b9536d80fe15429b5c6c5078d4da613782e106c54d9e3c888a910994d963b2851f0f7a45ec2e75363883e160c2b842f1910622a447384df05e21e429b0d1f1121a1ef29a4c77326914d7e1f1847ca6bb0ea41e1535b8ef21b7c3e153598eaa239a9abd1730f7947fe8ff84f4a6ab240c2ab86890f7122161da86bb0ea212f426e88851102225c43e860909e64d4e31f83cd0c6d4d2632d9348a6a347c42ac53498c6e18ec34a86e323e64d24119534f8dc618da9a6c1eb04154d2e07382b6a693079c30f5347833e13d29a2c87311094d0e4488870a6831b7c3bc8401081e18da99fc5430cc61e7a99ec19f1f194cee7568ecf0f163b1299cc25904654cde0f78232a66b135c79b5333a3de155a998c1dd0be14cbe1db885500d54cb629084f2a657028c2404889911223ca30ec66b0c394ca60ee85f287831b141e09182a64f1eb41b982e10f824c964a08906a6470ed496f5321813e032298fc109263b0554098531b894e17c298cc1e123354c5e1328676a62b1d2c321878ea627099433d485386e6214c44f5311a0ba414c3c59022a61f1f7441782c8a61b190c922c6bb24894b7e2bd92df11714c2e48391ef117147968f2915aa6130ed489753078b061162982c02d019145861da851f097a1d448b053038936106c23e53018ee21f0a97fc2d1059a022a46fc5790826237a97ec6e724114bee1c086e70f914be61708364a5ef182497ac4dd110e22fa8cec77b23394bae21292eaa5e7148c8a952f18a4e15dc2e552ef8826155a976c6e50b521f0a975c5810ad54ba674881a91ccd4b9e3bd85b123b94b9612691c8a5c7096c10952e184c619da96fc4dd1106228296ec10902614b3623b8ec4a5771d34293878ca53f1f7441782caa537144c28884c7026149f62cf84c30ad549ce13187570ced49161da8608a487148c3c6523f84e20d92914c25b04154836131867aa3f71dc48ee447f8d4611fa8fad0ad0c4e44e28f2d1010f16454a8f1c3a507c9477637287c2a3b314843c648b9882622e28ebc7532535473e3d69272a3171b848fd517d80a24b728b8c03923b945b63d89242a2bf0dbc8b640a380a6028a3d4c0210f51344e2fc91d6920b12d493e490186d648fa47fc2bf23c923f63da915e8c3b17f430e42998daa0a62238c05908e123e63d8917c91ef0db48c547cd8f5a1f32478c5f9259923be3d692ba91db1cdc94f48eb8f6647d2474c7b122e11f8e2fc87e2853f015c14f48e38f5a344a470c7b12489237e3d7922891af1b3c8ec422184ea0882461c369239d22ce3d688b291731ebc8f143618f620d82304c5f70c11046601d81188c5317e43144205807a0812100c03d0401080e01e820283ff00f40ff43b9807e0ee21dbc03f076d0eee01f83ba815f00e405740b1807202c2059c0390165049e02681268183012c060421b809e086a10ec04f043908660278218823b00ec08e4207807a081a10fc04f043d046e01d811a87a301441e843d380a20f4a1e7c051079d0f5602883d48f7b1eb43de462b8bf218aa40dc901103522d648088b890b3241442c4889920a230a43ec905111120de482883690c3235c430481591ae2052407c8d7101d1f9e46b87e6905b235c416486991ae21f242fc8ef10bd1fce47787f290af23bc434482190ae20821d1c8b50745224645a8890910f22d44434875916a21d2401c8b510052356470920c9177238446f48a991f223da419c8f91065220e47c888290c723e445d485590aa218a43fc85510fd21b642a886c8edf22a43b748cb9152232a417c8a9105d205e4548816902322a440847df91fe1f7a42ec8ff10b9106647e8418802f23f400b481391fa204a3b7c8f10edd1c9e476872690e323ac393486f91d21c9a42cc8e30e4d1a4e46a8692883321bc20c47df90e210621d1c859074501ae3ef806a8fbb1f7403547d78fae) (ReplayFast.packedGroup 6 0x143e0ab8503075710042a64323809e3a7c287831b1d5a0c8c0288ebd2396392c31a8ec502ae140c200854d22ce1d5c3cb8ebb041a0eac7674635a396392c0278e9f0a1e0c6c756832300a23af43cc84d71d760ff431a4799809e3a7c4b082f51d32083430b87571d9e1e2c4fa4635a396392c19180510f323af2287c32300a23af428785031d8a21848e58e4b0c6a3aec3ccd167074a259c30a89511d9d18d68e58e4b10c2014475e850f0a063b142858ecd09c60c8c0278e9f09ae24544b089eb0c6a18141068e990c0e0bd47678ead0f3251724f5c0550b7e16f47488ec102a603bc04591b304a63ab417a8e9892d309649094967874a0f1a430c0511d7a143c2818ec50a163b34271804f1d3e0f6c20183ff07fa468c7678ec11d763a642de86070c6a135c8e58e4a8c6b002402e80610a620eec43088988a1f143c04381368a1f143c76280511d7a013c74f91b91d9e04e419180511d7a00c4017810107ca392c31a89518646013c74f945d1d5a1e2c4fa896909ae0bd475d8e990c360f1a31ac0511d7a013c74f86330e52459c3ab94e51d763a6426b860713d5143e0288ebd009e3a7c8dc8ecf0646055c20081350a9a04048b3879b0eae392c75d8ead041a0eae74c82f50c0e259a191c04f1d3e014475e8c9b19320eac0ab8503080215341918135006251bc31a83e486470154194832306361e8431892d28a13142428787468757013c74f80511d7a326c64c83ab0a12143c3a3946f064607bc4a88237010a53a24a8c05107c63af21d5cec5009e3a7c0288ebd075618c431a94eb1d9e294c192831b04623acc91d8ead0f1625441bd8a8294a7326464d8a09a8de04e21d5cec5009e3a7c0288ebd193632648f18ebb29de0eac8d191b91d32188c767860713d628242908a5287570eac19283290636471409943ab810e02141f291ad07560ca4a1754efa9e246e4a7781550f4d53c6194831b0f4553be09a91b9005e1e9ca76c257046d53ae31886350f3d53a68de942f0261472e0a891caa9cf079c10554e5841e083412f8638a9c718f499c8636a9c3189412f9182a9bf03a4078845ca9bb1c0c37e86b09197232c3fb5391a7222422a6dc5f103be0784a6b866f29b31c3c1cc87a6a9af466c04586710f4d53561da949aa9a7106c24e935ea9a3107c2b554cf84ba084aa66c6d70cba1c1aa65c8f30f2153263bb832ea98f531c3d385430a8a1c46923870f8e221a5438754c7896e177425a919b0f4d531636184af0e0d530e0a98132a9830b7c3b68858a97f0f8c9ec94b90a3618f49418259005e08caa54d4a90de152f60aa8136a977130c28854b987c61dfc28848e58eca2392943c7d9250d4cd6898933522a552de0b58f4ca96b2424454878ca96748d448791de905308d419642c7815e20a416354b181ae0b140578829a4d220a2a57d4850f1952b68ef868b06b9133e41988a911ce0be42678790a9571e3ca54c8a911b9529e32c86d70e0d529629e85f0a9471b6490454a191aa21baa4fd35d07860e94288549d912e228aa4dc6090872526643a88bea92f168c3e1549584be084aa49c409079541c683984d520e1524632d87a48e2f05ac0928f4c8e2b223445785ca8e271c5c38987150e9220ec446830d09ea0cdc28e87a2a91f1b3435b848b0de15236137835ca91718fc15e86f2a913079c119521b8936486aa41d4831215521e45a88daa90b22d447a548391761bcaa40c7370f4951fe8f387b8a66f199499b863ca8ef51dc0ab8133250613ec1909474a8fb2ad45558577156551ee338806d011551e625c80e7090d51de085810d28eb1e5c3c98746a8e70bd40ff5471826a51be086810b0e8d51b637182b2a8d700bc01580e302a603241158130a867055ca1954698d2a1a8c22e54678cee4e9c33e446388c61a6c22d546582320d0ca31c8470fed51861f4839f02361fe41db545f8c4e086aa2ec15504ae0c6c1ad51b5878e0f0c36291b4a74b14642a88085274a19eaa2dc69d0d5e117aa2cc40d0972515e37f86f90d61515636086789003178c386448590da200223fc47f0909514e028804d1f4124e636f87ca9267257449c836d126551462e4915290ab0edc42a87eaa89f03c425c51f5a3ea4552a26c44f09712abe19984b895531a54351845e954b2aa4293852315492aa6554851f155d1fe642a87f891a71a8c34a818f11a5512e377915aa89319041dc54478f3a19eaa22c3ef0fb1510e17f812527f63eba221c7810dc608c431c433388861144358432b86661ce419554418836117aa1fc8c910dd50f60709418a87718641e3410f821e1d1aa1cc0f7023550de2f18548a86b186433e54338a0604caa18c4e30a910c7618e83130e8d50be1918746a85b111c1e1542b81f2046aa14c3a50785509e3f8811aa84b20443fb40c1811e0302a11c7430e6a0cc23ddc7b10e322354427890b0f751c6638c87232843477c8b9835ca83f096c107541d84ba083aa0dc777065948660239218a833025c05c5417898212f45e65415a32a23a2a09c7610ebe2d52a08c85911e5503e38e835ca81b03440679014a81703740698e7ea81300ec01f803d1df9501e1fb8d969a6b360c69a86271b49501626a811aa807160c2d95401862e04da3f1c76323f247ac3f153ff8e724ff63a28514a3c70ff48f153fb82a604da9fcc6e1045e18f23fec1190fe2))) (q (q (ReplayFast.packedGroup 6 0x4fba452c59b1149214e2cd8852a5bf12fc96f53238ea24c8a47fc6cf11fd581e36f9606823b051c08e525d80aa4972a98c1472a61550e1fa9542ac1f051408d545f848a517aa39c24928e5511e1329446ac1b16549ea533f8ee64cfa9cec59b27394c563ae93148bf7101c2a643a38bf60e8aae6c40d2b99557e0af955ea8330384a0c431982a20c62aa4c5dd2a9150d612f9434ab030994ac0557f84b255fab05c159023d529e36094a6a7f31e049fc40c1819a0302a06c0d32819502e06f940aa8030554a0048f18ec623c214fc255053d230e3d888c2aa730384a9c548984a65222191c04b0645259e1fe8966ac13101ca2e49398ef224e2076c69901d952ce1b694b323a1581e3bc94e2a2d717e48b591f8814f043c05381729d57069c0d58eaaac0b21448f8855ca51b052494656038ee2482ab00c41f0b0615baaffd5750c6d57f691e8362abf71f3c3e055f98cce1d5c41255f78f0218f2afac40f0aa149261309248abe70f1401680b8abe30f0cacd83c6abdf102c2a655ed8dd24c82af5c78b069157a63bf863aabcf1d5c30f55e58d36120aaf1c53b0a2557863748480a80b03e40a49404abbf09441dbc14f0fb1002601f885f0fb200241db55dd81ca4c82aedc6a50d5e121a08ec2f5023947068e081d2abb3097c30c820f006650eaaebc82d101157563ba851aa32f098c8cb55d3814e029435855d181e2098c38282daab9f03bc25c55cd8e0a4832ae5c6db08361b0c358525d82a6497292cc2e7061e49641ae55c98ef646eaae3c6c308364abcae2d5332b87039405148ed8e5e1cdc3d142b98a261dd4476851085630ae435282b0ab831b3c14b55bf8bf21b2c3e955bd98b2314c5b58b051892196c22155bb8b522d62adcc90f0f7d56de32e87a6ab67054cad98133099615aa9b5d36b08bd116e22d845f0d8a259aadad21122f6174aad9c1532b63549c9f08570ab5f130c2d6856aab5b1cc419755ab86a20cbaad4c6d70c6d50e609e9438ab4f055418b8130ab4b485c44c8534ab470f0caba83a708f95686360861eab3f553c1f2410f8222043aacec08f019a02c2acdc6c50c3d56660f18218ab2f00fc1f89216ab2b100404555938f2a1e6c083559180a24a1aac7c7eb2b1b21fc249558b885a02c2ac4c0912ae1561e04880d9249655c2ac2c6ff0cf9560e2f2942782be1542242c127090a0f4a299c533284e2252ac0c1610f3a0d6aabfc631046d55f61cf83ceaaf710241e3557988060f92abbc1610f3a103c2a65575874a0ff41e15573880e1522ab8c0d9086602c2ab7c091016155b63bd85b10f8d55ae1f583ceaad3099404555678cce1b043845565a8de04ca190c321064e1d1a18cc10102650c4618c83110e8d558e12f91aaaac31df43e3555f881617a42a7544580a25112aaec01b0046022aaadc1eb05dd556600c80210115518ea31811caaaf51bca95555580a20e7c997555384ca19e2aa8c4a702b9553e3708638aa9b0514a15409b81360274358554b8a025502aa4c40b02ae14042a455478076074c40288070fe21f64002811aa8771024a1d54e784a6539a3edc03b0fb5551601d814907ee1f6aaa1c39f0c4e0f42aa0c15727c150662289418aa7f119423786b0aa7b0fa41cf83cf076e2174433553b88fe106c23e8aa92a731ba4a85526da4da308aa9bc6c118f554d623984790d6154ce14e82a50d61518607c84d928c154c607c82f5023154be01983df046950d62049434aa5b185c106552b82ae140409955298fba211c1a1421d902e0872946c11b251a14c2a93c507021a04caa92c1092505464e0419192aa4710942b85521846a547e01580c8aa3b08fc0f18202aa371b0c230519781e2465aa16c405285954662778cd0916b22d4462551782960d12a8ac09f23d1544e67385c919c9544602a80572845540e2e48d6097c7033c6494bb7993a05246824bb38c8a2f5a5d8c40b0aa12ca62ff8b2917c60ed45db8b2b8c822eca594c64b0c862ec41da8be0964f17f42ff8b27165619145945255aa064954692550f829a0514656550d81c2542e04b80c8aa130354a83c091015d54162fe8603283d2cde0ad855096672cdc599550384960914688550181aa03746364d4d88aa0f2269ccd970b923692695cd2b1a9a090469c4d2b849e0914695544d88025132a7fccad0b9232aaa7ec705262d507607c884897c717f42ff8be9172b2f6c3208be297272e5c5ca864317252cde3208b36985717f4301941c984f309c612864b1855309e3218645184d53ee8c688309ab7357c6ad843318d133fe3038cfe978701440268cc0978317f42ff8bc30c862f02a7cc7350e82145c2338514a9ef36e46d4878b1ad1471ea7a8d07238e3412a7ad4f50b92171c6cf54f59b2217146c754f38d221572a78c5fd0c06097c10752f78d760ed497b54ef9afa135c6d454eb99fe135c68254e58b1613042ac545d8bfa18041e3544d8bfe180427e83e4a85f36a46cc85c91a19497e22384050789484e1838cb6a38f170c68151c5880a03ac22584b89b4717f42ff807500e619da6c3c0eb28992a0e39a872d081a497a529c7530c0e0bda4faccfd19ea0bd464e49eb9b0e368c2778ccc92d317f42ff8961810e021433b4951914e48d41af491582e205bc01a48618d9a1d6c8ef4799880625a2191c04d0646399a31ad1c70a610ade34a869d056d) (ReplayFast.packedGroup 6 0x7541cd535385a60ac28fcd1f926a630dc1b98b7ca3f32df45919353186e1d6c8fc890710965b8ea468ab4a3f330dc8ef91f92dc55c6e3d68c11258212fc0b593cd0f7a157cb3d8908ae3312fcb755717a2f205ec8ba51f9986e1ef48fc859d185a48145fe57158b0645e2b89c58329a15c46115832cae1f1d14b4384290ae55c362909118ac375864b0d856a885705c42158572ae17130c21285ab26dd5c2632188f0ae0f15d48bc57058c86182a316c6d10c5930963258c24a6a70dfcb82877d2de513ce3af8521097a223445484f326a63852b82c37f2ada23ac3c28519258e1d346088b7d16462bc45fe84bf05c20dbc9e185210ebe35b48ca5703a31a4efab80c25505b55bfe3be837f23754f6e1b793daadfb2134454964317f95a1e1759686adf7242445956f981ce4c82b7bc5210b3a454ab7ac40508f94dbe9b7856aade716bc3e356f182ca45d2b77c3e30efe1b84a71516b8da245aab76d30b0f79460e36b9182a3db47b445c55ff8cb24f628c1c6592bfe460ab75c16b0b364f342ac4bf38b3a2fcab74d1f111715b9e79a915109ae44ba9d6c8e723de4eb2b72c6db093a1c2a393c7ad0e4d5aae3d8884b2d555b8e36a8af0a933488ca4c8570adc31e0446856dfa0a63ebc0cf8ff6a95b2134a5647278e321c9c4739235295b2424a5656dda3f259dc48347198d1e1c62b6dc1870306117ab6cc4070aa15b5e397851aab8f571c95456d58b5e0e0ab69c77b0b5a1f1ab68d0531d8a069c7d756cf8b5e4772904c5ad24115aaeb558940ad9b196438556cb883e160c9b192232933132426594990d615b26361849d28815b1e91e93b8ad8b1274b61c41b08b95b060b5916c8cfb57d4207867cad7f1b7c31b54118ebe504470a56bd880e0f2ab5dc047008a189244ec89d11715ae631f93d8a64712fc99153a1897a4e82b5bc41f08bd5ad632c8442a78f17e49e356b38d4e1d1ab58c5812d1d5abe3708636ad5b12f4b3c56ab8d1e1c8c1ae56a9884a15baa45c22d291558b63ab962ca9031cbca4047e9908e1fa2b53c7730c6d5a9639887390f495a8e36295e6ad4318fc221569f80ae016431e50b38d9642ca267c76105be133ab4ed16d034a22e2b4dc1e7066118ae36586450eba18aab4cc6c523055a5e07c8118ad2b00ec01f84e0ad2719143ae878ead2318fc3d256798bf259e2b47c4250b4215ba950c03100664a82a4cc27704ea00d2a43c7510d6e521c92253eba9324faab46c4dd110e21c2b45c4c30e8d4fae2bd93eaad1300cc1df962cad0f0bb401a4e158e9a3852258c6e9084a1684b0e8275096118ee10a863aac871d34b2156778e9a59da910c6e924415a161e38462ad0708c419651d98dd211f270ac75f23b1384e70a84311c255a06043867d810a19f2afed5fd22d959fea1e819cacfb21342ae967b8d1a239ab3cc76911cd4e5641388bb052a1bcc10a9394acef17e43ae962e8c731b7c3bc8638aceb040c08f56578f62228445388e7246a1a3c1b244cf8e9a133a8eac407078545b62bd9656a0b305ac8b64f638f6205ac2bd841323a93a3e82c8e8f03823d8ab18c46307fa116ab02d63102e50e0e37383830ce9459625f816b0af6104cb029164ace71b7c31c53a18ebe4e82b38c49b288159be0188172a1e7043c0b94e17a1e610cc70b51af8d8646bab36c0e9017147568ea9656acd73d740e08e88acd3415426a9050accf0424ad356659d163d7c0e090549d573aac8108f5303823a02755ceab1efe06bc72a56639f7a40840db8f52acc306bc7295635842e58d2807d661201d42ce32286f29fab3f5485a8555216559867ea81a52169597e62a8c410c86312ab2ec64b189d3c6626c8f18acb71cdc2b94445888a115c3585657897e595ab2cc7750a29595e209855cacab0c3441b88f2ac9b15ecb265487a90e1bcab29c859116d594634a86a308b10e9e1d383c8ac9f101c1e3564d8ea21ad432584bf076a104c304949d0ab9592e36786f2ac93196c6a4c7730c7133e641386b90d9e09ac46a95c119f206bc6a4558dab1a01aab23c7570cb64d24b22c61f0c460ff41d286c50785590e3af85210f2159060ad811eac7f01641f08034ac7b02242a6563b8c82314a995c6a50d521abc995563982ae04caa36c23128d94f8e3c093e2896312c42b556378c8a30faa70d4e10cf6460ab1ac75d0d96191431588890f1d58ce35c8282ac6300b4266562f8f5e12fc4a0562d8c4a5384105562b919218b2b14c75b0eca2f12999c8e50982165c9998906ac4f09c41738217107b0c2c14a8827107958960aa8132a9171b8c159948b0c71588e31f86f2ac433ab4a008e66a5fb169c97e561f8b025876b0c89150ada15bc265961b885600d2b0cc4c9085215aab0bc5ff13e247a2258c7410d6112ae25884aaa9071b3435a88610c96520ab0ac26b258548ae3718443046218fc91556138b3605ac3df87bd0d161a2438d916c953f1aec35e8a9ea95752ac379527b896a49eaa46c2e129192ece3258bb2ac230cf43b0878eaa8f0514aa34aaf81d62aba9d2c40f274951ee337947aa39f17e48e7518b8bfe462a8b5c7ad22d5029e35580a68a670524299555587d25552a32c14728c94cde39c9336a6cb16449b253a38eda4e8a9cdc7ad27354b4e02c92d2a2bf1ec48af54b38ece52caaf5c14f2bd5577e1fd95de8e331a1438c53ef8eda)) (q (ReplayFast.packedGroup 6 0x8043b08b3d15820cf41b5936729195e1632c8620a90b134c792530d8c864c34a4292baa6db020c9b657418afa2ef2a54c6cb0c8a52a2b7ec6cb0de157f613795fc91131d84322974111124aea98ad2e726294ec63b082e70f62306c60c93b115d552a6a5492baa763191432f531584024ec461193150aaa1d343b084bf2f094c5625f874d04021d8417397870af62ef40ee93152dfa2c142c483692e495e1e25f874d0ec25a4a9d8c20118461d343b084bf27621554bc2c5772d270dac6b6529d85ce4a729d8c20105ce4ec45de8ac104de05acafe53b184020b9c62b8b3d067a5a4c9d88c52af070cf459e534182c24d042a657818b4e528abbfc27106b95a4e3a69692aea31dfcba8577d9862163460d43c5874a0f12bbdc84b23de5d5abbcc523178d5dde36d8480aeeb122c35b86f6aee71b343785771954615f455556ddadba2ed2bb7c41b08c15b3636b96cca7671b6c9d9576d884a15ca910c7b524410c3e027804d061d5dae15f8af4ac7f17dc35d963eaed312942f75767894a17c2bb2c1dd099d5d8e21285a10ae55d868f7975f882615e4913575d8d461182b1fc7b10daa09c446a474b8e960b9c19e81fd291a58fc42656118e9e5842badc7b104de1ae446a57598916172ababc55f0d2223e2985d30b0f815d562bd89feaea709bc547574f824a2ac2a56c12517ed139ea1e966d084e120a267c4a504350be62cd939d0ab50806273836d05ce1d84a5688a9107620cca1084cf152e0cf43a7961105f20bdc186830b048a08043fb94388403078c10051878a46172a273c4e7253248d44878595230d584e44f91732c255c6e2ce8bf6a70348d4487885123e213042cb87c10d12157a98ac4af2e35204658e9381163d139e2678b170e9e139a10dc5812e9d080640b881104364c5410044e78ec20db41738727295a22a441d8833099e0cf4b0882f90f220c3407b83fb09ce4a32ba8c3e30a3552ce36d86c3093a1c1a267c7610e9a0db41738727097a12fc2678b1f163a0bfc54b826f29661b44b6e8b34ae4709bcb91574f8b4217baba5d43f02c217b2ba4c4750d615c8e36694b2ae431a6c3518708ae371b0c907543f8bda57bc2f7465f8bf250fc95243db8cbe1dfc36b83db0c6d5bf62c284af0bdd581e5fb9607163d5a362fb83b52d195bee31f86452cfb4f6460c53b18b4a4ec2b39c0b50842117a47bc761067a0b7c47b415182a204d2b2dc58122f147e68fc855516b159562619712ac6b0cf49ee5607867a590aa79c2e706c952ae36d95c6a8871d84290859927014e6601197209adb0b9c3d7816b2cae59f4a794aa18b5e1094b2d96ce907b1b5c6b6455596fa1d843a6883d288620f425f8b7d05ce1ec42aa8aa107021d848fc874d14822bc40b5973f2cae4f0c8b68589109a2e9c20d9399185a462c1f1802b2c0d20f641e8c10a8872ff4a09c5992e7d2a8641e8b7d05ce1d842aa83670e9a5c6c61b48f7acaa590a41ec8f728262df441e8ab5164615541b3833d2dfa523241ec5550702130c2d6971318622a843bd82e70ec215541b3874d156a2bc413782bf0d9e2c8c19e9635295620f4616863f042a59caa09c55507021d848fc874d0f0a1b645be8af124121ec4173851917fa12f429081251b4e510c829972312823fdc44581a527dd23de2aa836723f22df455a8c3711ee2ff4a09859d111a5beab91c2e702ca152c4618cc5232958fe41982f68c7b58fc31e572180e2047ab86c07f05b55bc61ee83acada709fc71c5693acee23d4b49562bade2230a38cd72310c1133e19e836d05ce1d6c3d894ad0e32133aa45c26f2965504e2ce93ee8aab47e45ac855506d62df2462c5f9118950461b5837316b5223eb15888ea6870de45a051df84ea522a462c645282115565be8555118a5c326b6c6c12e4123168fc88c5186e2ad447bcb5911ee5b7461648f78da223da462d3430f6247e43a6923b2da635b45ac8c2d17fa504c25e8941118a477c6188645254a2bc42d792fa91ef09bcb7888f6adbb130c2d5974722e94d0e8fc82e72ea115562aa8b7ca3bf1e14ae4920317fa14642c493429adb1e1428c85f91ada14845fd4555ae921d84ba592c70e9a35d4608962f120e5d4c61b96dd230e21848ef8c2d18621a2cba785550b0e4472ba9d56d2e1b1e145fe85192e195d2eba591f9168247e4ba8c2e1161153cea798364ae9f30dc2c4859729a62ff22aac4bf2c5e239c483884d230e15541b2574d84de23e2ba5c2e716f95d268fc8b58a61b1d3498657478efe0f8ca5c9745aa4a146aba1c25904715d0610b862aae7f0dac17387b1097e05acb2b855f2e7b1a44346919511f14d0e1738521097a1d843a6836b274635b49a1565786d60b9c0b59656ae771d6c90847cf8f9e23929d6c7af0f7224249d68906a8231d3425e9410ae730dbc47457378bfe19cc6dc57358d6a0afc3059733a5124b0ab57c7812d5d5cc615e8337073553ee170826f03fa0d8ca7d82fcae5f0dcca4644f38dae1e04279520f85a6483a9a3c59d268d5aae1b996ab291a1a148ca56ab86e61674b5589070f8150861b886d504e25082b96c6d50b3647b2b95c86909252a8635c86b715415ca647388a10aad52863d685f90da25282b93d18d116d33e615f8cf8ae4b05ac3d893c32cae2134b3d855eae47241c425948cae431964384571f866e07341cd571d869e) (q (ReplayFast.packedGroup 6 0x5f0e7568f81034e408a328c65116a920ae5b28555170d19462aa8b78858b091c162882b101a1f6400381fe87670ecc3288608af8313040b5855ea4871d7c92156438b0a590abdfc6d30c515ef60f48278a60f107c3619306a65b1d7c99657bb971a15545b557b98b0249f25b8cb7b04022d5a5a5cb7104022d2abdbc3cd2f6b1b6c23e57b3850a035c1405355a40e4d52bd8c52723f10f761ee847caf5f446c0d68ec6af5b2ba42218b54af570dcca0757a986de0d82bd3c3710f7d5e96ba883e326be4fe409791fca81f1efc3de868b281d504e3b69412af471d9c3e057a18cf21c3abcfc4bf076a15ec27047fd81ee04f43fe53eb876a4fac922488f911e13dabcec7ad05ce46548e8579b8b0207742f757998a3e3032bcbc9072f2b1b343df5793897a147c9c2c7b105ce04943b69384a35f1b748d754bf8dc252fab41c7310e525a0abc8c7010d6157ee10a8298a92f129438752eb80a2013c3164be987ba146a5f0c6d9292d2f662d092ea91c7165cafd88e297672f645f4864317c12e565d98b94af1f19143208c44af1b2e049918b6ca4731d5c91c578b8cce1c3a91cc6d90ee248e28bdd17b0f795e26b9d848b23115e0e45c949d24895cfe0d68ec8ae6f11f4b83c40107c95c16115827505655b763ba87a4a4731b043339567258a187438392390f415b36ae990f2ad8b4fb4a1c56bf82125a3e04f8172aac30dfcab05569881a55a2b44cecd034e3edab21c1dd199158f62c88765242158be1a887770f4558ae13a9220ac270b7c3aa8940ac0f1b0c5b655eb84aa07b414d8232ab5f1dc43e554c5826e04c43ba946ea9471e6c27d8746a88f435478684d721914fbe81d905309ae3be29dbcd6d076a4faa9d8c41b2747127422c482f905e0b122d6c6c30b594dde07b87daa6e3104c46a536786e6584a9a2c6bd2e094d062fe9736a6531b14b4451af8f6a46ba98ac2512bd54a5e36096cca48b1d449db462d8ec618b28e9c6c32d8935b63a892448c171af43054d67881e511a178c74f05e110ee20985790875334e35e860b03fa4a5a621c6c30e1123de3218c42918b09c48e9929c91131de4b5f47c3895e117c2318aa9083a55eca624791aeb62b022d6c4af0e19155617f87b105ce1d842d688c511120cf43c887c311ee15542be8b1491ef0bfc3d882e70ec216b44628889067a077447b48898a4212f43a68785111123de46287910f8616b43a682010f0a2cf425e857505ce1ec417f8b150af62c7c2d1935b25f617b4a1f8b35158e02140ab967906d209c410b8239109a0d947ba819f201923163c887c30b5a23142aa857d174123162d687c30f222c7419e85750f0a0bfc9a281dd262a168c9ad92fb2e9650fc6048ae9010a085c11c909c8f2316b43a687610f0a0b9c3d887910aaa14642938da7118a1e449944889ac8623d44a08d671b4e0584b1e835a8f231e443e1857503ba334c444479191ee1f0c2ba85ad0e9a1d843c282e70f622c7419e81dd1ada14743c888f5268258bc4a08bf70976168cb8953418bf2359c9a08c089adb17b42d18d6ca68b16b49b353298aaa149c2d6874d0ec20b9c58e836b067a1e4447a88f3109620dca46974f0619222629084bd0b5a1d343b082e70f620bfc444531597ee15ec5d04d6d97ee5cfc669c5891993126c2f748c5897a4ca2444c12527de222c4a08da726fa334a408c5af26ed1f0e40884bd097e22242d687610f0a23142aa85190a4e45445fb8583174233242d786d90a4e1d8417f935b25f61f0c6048ae90e524c3410b8c03215a1b048f9823899932e84605848b0d6e52a460487792d9d231640884bd097e22242d6878503ba2fdc58e85a30b020cf4ba590fe902316b43a687610f0a0b9c3d88cc91022155428c8da726524c52408c8890e9a1d8417387b1268a20444628940902320440ee8cc90e9a1d8447a8791067a0dac6b684cf163d4d1666485ad0e9a1d8417387b11b4e45444a0858111ea5a4cb0348c58bf236bc2eb858126b65a4c60c48118b5a1d343c28cc91022155428c93151b4e231298ac76105ce1ec458e833d0f2223d46d38940918b1d343b082e70f624ca2408ccc9111216b43a6876105ce1ec498a93451282222c47a8791067a2ce44628b350dbe1de49ad94970b1220429a2c7611b5e369c2c085d726b64becb4993b0a62b1ec41738761111233242d6874d163a0cf43c888f5128217e46d78da71812175c9ad4cc9911216b43a687610a3a149c29091f903ba4c542c08cc8a62b17b42d18cc986d635b45fb4889840216b46648888887b4d1421e48898b5a1e149b38521111214646d39314a6cf080460753299282222c2c993a29b3b12bc2c29328999312f46074889911216042d68201181e148498a8d9d2d1e55040928cc8a62b1d34100876105ce1ec44a088f52f06590a47dc36b06c923de2d68201181e0dac09288f7167922263a682010ec2308c25f96928b5b4c54b83931526ce16b4a51931526ce16b43bd93710e9a1d84904935b0d4656bc2c085550a4e58ac444848b0d6e52a43b082e7166a2be419e83690f2223d447988fb109620dc3e888c3061a06dc2e54889a62a4d9c2d684c32e260bfc56f88892db958ae3b08afd16720cf43c888f5109658aa9b3d3672e0e4c529b3d367262a0bfc2cf81dd0b02415c8df91570bda5494bc3c1ab1f654d9e2aa85270e9a) (ReplayFast.packedGroup 6 0x2b74c318b130bfa619457f8a9d03fa23dcc2f586586d62e0ac31c69f0d5217fc8d19505056561861848cbeb0bf345c692830124263442c2ed63b16d52beeb1d8b6b15f60e246bb58218e6a17f42ff872d30421e82bddc5ff0c06095411b4bdf97be33f257dcafb16792da665b81b319052bee57d8b8c8207010c3018601013e040c01a4afb95f623dc2fe8c4930a22b0247bcaff0e6a1a5c396863f118e1e8447b4afb96d22a442fe8af70d3e1a5c56e8ac930a218fc3848afaa42717fc3018259046d314665d8cd10c4e33025efd21319ed2da65b485ff0c0658ec143823b18a234ea5b4cb6905ce17fcbbf884f11924a946294b698bfe180cb1d8287047634ec39a872d15fe18fc3d082872c7617fc5b4855517bd31465c2821715b92e6ebdd8bf095ff2e6c6dc963b30b2616c1c38393173660fc57d828b9a760a2c6bb4afb8bfa17fc57d8aff0c822bda5b4cc5116d2085c581585b8d3e1aa41c9838705653136c2e8d80988f616c68048f7988e17f42ff8c5511ee3132a03d40707f60fe46c75407a80e369292fc5fd0c02497ac2ecd970c4e34cac2dccf70c4e342ac2bd8571b7161662ff860329d92f9e2ff86010b560f925efc5fd0bfe2f9c5ef58579a76189c6c554eba9d63272c2acdb91afa181c693585399fe342aa7eccb1283a33c25cdd8530f3a17f42ff94fd262e1034c2a83951b4660ac1328969243217cc0cc819b1735613ea0e8cdea9fb615ca7e984eb0af615434b8efab0ab0e1c34f98550d5217fcb1d860304ca08dc1c982b2a9fb17f42ff840d29f961562ff963b0c06099411b838729e26164c2b985b30aa61746bb58558bfa2bdcc2a8d26b0bb17f42ff840d262e1c14145c28b1aa1616e2ff963b0c06099411b8d3ab0b358ec2ff8c2f15e62d6c10b8d2f06d22dfac2bd8530f3a0e54a175855959207f454858538bfe58ec13285fd0cf2021c1ad58518c165c9ca465843881e60ee13197d29a3b347c63184331a3958eec1d984304ca58ec1a89819309f1a7c34b83930e19610ec1d963b307f1a7c34b83930e1160f634f86970e19608e2fe860128ba0f242c2982297371a9c34b845d1b3231e46be8b9b29df53bc6584b9b88662e6a65acc6119f609fc67a4c81996a32040d38cd8aa23096411a547baa221cd43a1947ab0775444b1d87350e8660ecc1e838b28f70cbc196815328f560f639a874330920e44196547b8d3e17f434b85ff0e1a1c2420680ef04b251ec33c583b967a2b04c1e98430bfa3124c1f860b19ea22dc8c6983b171961366a38d2304fe31c2c25c249049a3452c24c5ff0c060b5c1698234b08f1cd439687a28597093406d82cab08b08941334bef8bfe180428183e497cf2f9c3218beeb0871cb431f85fd189217fc6298643104a3162a11c7350e8617fc301832f053e508a67fccff19e960a62bc8c22ac7717f42ff8c57305258ec62458299b722cf4c148c570e6a1d0cc21832d06fa17f45608c492e6a2c12c21d829303d610615f8b04b07f31240fe8ac0b0530d442ff85fd0ce660a2c1ec5fd0c060842c1dc2e1291a09bc0d18362b0730bd4a32582998ae1cb44129828b06f00f41249286afab1a9c34b97d4aac7097cab19467881e519ab1bc6030c0258dac1ac2f51a4160ce39a8743065e508c1be982cb063349c6a8827f18f160be6938d6905ea32c2c16c25922c560ae2fe85ff0106020433b5829a682311e2ff8c46ac6f24549114c47988e192c3208c50988f17f42ff9637188d609e3778d50b04b59e442658238d4e17f434b8601080a117c1e458218f46103c970551582125452c0fc7350bfa17fc396867304b21e8cc0ec40f0ced5ae637096b8b0370df41cd4bd597aa30d2b9ac26b2e69606620697d2b02f1a743528708b02b169c3e34bd5a3f22f52927c40b24f615428f5c40b249d18b691291eb0c59604e8048dfb04fe4062c08d1f91869603e82b91490b82455ac06d05722a217248a45083a1a6420c13f8e30abcb1a54af2580ba3f22792b69d08d2da64362c04c5c70b8a4512ad1c4092b45532e3ad858d0aee1d34bd893552995601e2c7855aa3035a1c8c058058cde19c404558038e521cbcbf958019d923ecc0d39056a9a3130ca6857df884a5f7abffc07500e2152290ec6db00b2014c20d921caffb01c403a8550aff71b7c3bc969eaff301c403a854ca5af4b5c82e57f78802102c23e57f58cba5a9aab1c0452ac54c363ae930cafe7015402c851a8aff15fc24d8462afe31e0c1758746a04b16f48125533aa66028abf7c37327a245cc91f539f82024e7aacac0592b2930862c7859518415d1e2619746afdb05549f057eb920e212c48488331216207c44b86bd04de0b843a981fd0c164744bf4c28105ee5ecc17e860f07ea093c95157e78836126c24057e58b524ed2931c6d324c54e361b5938cafc7068475857e1a7f60e6abefc6e5090d4e062cb84c127025dec1b289070d161f02beec3ff07c95f6e0929258ad671ed4b5985728e4f12f43b28726afb31d8c3e057d7845e57da9acc4bf26b15f5605a8460af5309c4bd457d38bfe17f433c57d1a47608d2be7c7650b3a1f02931c369253a085c9318294af9b026401a5361a6c2156ab45c7b52d155f2e1be82b325fe04b41a7832aaf930df49f156b987c657da47fc2152d7223fabe3d15d046211dc158510f8b82443abe2c37f16c9))))) (q (q (q (ReplayFast.packedGroup 6 0x34542368ce711ee069467748f78c060d0c2fe941f012e11b42348ce70196069410183150e6a1a7c2ff8cdd19b6338caa181e319d6189c43587cb19c22e1440b88f706e2517a675c2a30191339e1a180cb19ce33aa68ac40d3101339e0d180c9054635c21a1c0db30c260b406e8d43068606ac2368d4a868732f41a1846d19be06946a54c6f849e09441258ce71a7d309e06d81d297c74fb4ab74bc587d6485a18acd7d2c1235f4c3e831493d717f43018d2b283e495218acbe3184e09145e289eb18de2f8c613824b178a08f4c3f831499cf30ac68a4315b0b20c544f58d571a3206a465c4c6f98de34ac65d819f19ba069c0d48c8918d234ba637d87f18564952613cbe3178a30ac6134c6981ca61aa613c9eb24aa616418a831b1ae606a46684be39afa17f44b38bc5066e2f8c6348d2518de27ac6be8c2724be363c06e9407180e4b2c2168d2d19ce067cab78cc70fca1f648e5950e9a5b061c6134d259afa309c92f89eb039a50bc6be85fd0c0262346138d7d24be501c5e29503180e27ac0a683371afa497c02385fd0c0251741e4807508aa540463487d700d649a443f84931b0231b4ab78ce5016256740008c9309de54546614c69807a00e4c414c079a6261fc5e14be39afa309c2fe86011a992f166be8c270bfa18045f18bc5180e353463b4c4d81f21f6a603cd7d184e2f8c5e287350e5a1e944f5925f0bfa18041e4845518de31b4634878b0b92161461a4be38bfa180c11e8be304a2092c1078d1697c708f42fe86031aca09241078d24978b2f144f58be31afa309c92f9407180e27ac06a80391afa17f44b395911b11301e6be8c2724be301c5e289eb01aa00e45f1940730ee56446ae4c07978a27ac06a80390e6a1cb43d28be31afa309c2fe8601180e313465683c912ce10b46c194450fca46ca626c78b186a35f42fe86010b0a0f22603cbc513d602ac39a872d0f4a2f8c6be8c2724be501cc3b8c070f16608c61a4c07989a360a5e2c9eb17c635f4613925f280e17f469c8bc529fe301c6b08c4d12ce360a626c25113d6035401c8d7d00a251143f280390fae1fc42fe86030c0251741e48089085a02c40058119041e60d2603c9eb1afa309c92f8d39178a53fc06a80390e6a1cb43d28be3280e011c3a085ff0b92357c3c582512696540c6c08051288a1f5c3f287f12872147cc43945d192601d404495151a5a145c6268c06a8731a7c353943919860154a8a8480aa0761dc6be534b93d635f4613925f01aa544c9a598771b014d2e04880390bfa1804a2287e52b152f164f580d500722f8c6be8c2724be17f430083c912ce10b40c09513012202c43f28bc5288a360c2e48d80978b2f141289502a36702c4ace8091192a040c67342578d3e1aa42ff860304ae08d411b91b3062a03c49a5588398c630ac6344bc584a2092c6af8c2b1a3d2f0639a872d17821e7c5e2587b8bfa17fc32586451495458e02a9162984f35f42fe86012af6309ac3cc05107da4a1a613cd7d3106309ac30c0db01aa319abeec14d027e331aa8cc4ef0c69309e61389ea9a6301440278d30a9eb61ec6c252cbb0f235f2613d4f5039a1a7c34b85f3259630d43838c271b71355e2fe8603041d2f8e0a6814b1ac12f4606e8be2979f2f443218bce9a5b1cd43a185ff0c0608d411b82ad065d2cce6d295191b112cc669698611aad2c9e2ff8b2716662bfc3258b30ab17562c1e455df8e821d0c0c1811293d762246868d7d2c1235f4c3e8d7d311632644f581dd2bbd2cce2ff8b33164d577e2fe860108ee5f740bd818d0322577cc46c42d0791577ea038d8b1b3236a46dc8c7919e232c4028803901b255bc0a487e50fb2577c1278d6907323542beec6970d3e1c1c9658da91b3236e46d885c32fb927ae0ee86970d3e1c1c9658db913d65f72c45d8831af960ee34f85fd0d2e17fc339983b0e1962266be98831afa02ec34f86a730ee1202c43c5fd0c0213541e48d91085a1154ace8c6ca6ef04f49bb58858d3e1a9c24058818bfa17fcc4043b787da0edac41c40528b9620638292e0b0ff0c6cc2c587d8bfa1804abd587b9b3e13bc66558798bfa18041e458279b72609c6cc58778bfa259a4f5cd991b6a16f46d444e993d661dc27484ed198161de6c184f1198d61d60a993e0868701540848342b0e71a9c34f848297df10045f7558fab1e5672c38cba502d62db2c37c7350e8261b602a80590a2d61266168be50aee3062beecc2718694ea602993a8af9b102c2a453a38816153a613c5fd0bfe309a8b1c10123d123d63538697274520560a0830730920d2440a88448207014c08148078bfe1804bee43b38a625ec429a43438c06180402097cc84070954150916283ff024406b80ae823b23d43c640fb900e210c402880b0fe2051c01d824905ea047408c834b0686001400880fd01f61d843a687d903fe080c42c86bd116e0ecaa4dc6bb293561ae1519320b0d31a9c34b819b08b250f200ad45f0c4e00541e958678bba1522c32c0c9005204c2c31c04f048a1f5ac2fc00d015d4b6e07b92dab093090c1838218b05b033c06d8c8aa8f71a7c34b984928f660b4384547ba8f61a5c463920f30bb0964c0c547b85a61cd4396963b0f42484c1be947b073558ee1a8985896d31cd4396981f0f412bfe321864118a92bee5b4819f034231fa47bd63b15f60d9cc2e837506d6) (ReplayFast.packedGroup 6 0x600c25295e326ba538453e8a851406593452f42bb80ae014c35786a305750ff602c915d00ae014c02a85890dd2463c212841b2bb64b2434d82bb057a0d9c1fe87830a364d742c4980300b2014c23f80550b36165451184a52bc653845148a2b290628921fec59d0b3628121e2c39f00d621b4a1883ce858f013c02594531ee6398c27682c708ae37941e286c30d8a08342988f691f6a0ff47bb827f1246247c27486071f4e11247cb43fd81ca5c021e2c4ed28a60ff436085e7078a3e9c0278f7309da0ff4360820d1ed2115c6f284331236272c13f86071eee1c047da43c5809e3dcc27683fd0d8208347b484571bca514c1ff87030dfe0f147bb8fb51f2e09fc303891e87fb012c73194530bb6115c6f294530c663ed427489cf07fa1f2a319c63308ae379416384ed0096398c0278f7304b218443098f971ed210cc48d827f1eee039416d47cb88ae3794a2989cf086650a47cb463388ae37940278f7328a608342988f691f6a13a452689cf0c0e0ff41e28f968a63096420186310ced0b1e16384571bc90b1e163804b1cc6013c7b982a11eee09fca738f6888af012c73184ed00b6018402f943d2832066c0c7819508ae3e9c7d88f611dba3e5c2e384d92a8d0ff61ff83fd1f4e10cc7cb42c7809e3dcc163823107060144498862d12410b1e0278f730a62468c7b4804b1cc60ab47c482a11eee0b1c13f8de50306063c7a581a31ec10b1e16385310096398c0278f73055a13b434a94531242248c31989310f9656bc3bd8927237219147da4633809e014431642c7809e3dcc29891a31ed2012c73182a11eee0a1c276800300b6017c37586c3287a379413f82c68a63013c7b9804b1cc60a847bb84ed28a618c47da85310d861b04106943d1ed2379413f891f0c0e179e7cb85e187fa0f12298d453009e3dcc3188fb50096398c15689391f120a847bb85310dde176e2348fa68a6326141bc8a7a89db012c73184ed018a012c73184ed01ce3e9c0708de501ca3ddc040804f1ee6514c2988239291218cc3188f691f6a1c2c13f84e9124514c60258e6328a6333c66695350096398c27680e5009e3dcc29880e71f4e0204a2986a503da08d43188fb50e1613a44a5837f135629ec1f182990eca283a298c5310096398ca298ccf199a54d2298c04b1cc613b40728f8901ce3e9c040804f1ee6514c35281ed0cea08d43188fb50e1613a44a58a7b06e226aa276c04b1cc6514c6678ccd09da11e405144e989d21bbc7bb44ed8096398c0278f7328a6333c66682a92a6913a6375804b1cc6013c7b9848581ca095415082da84b751cca129530843b1df4976410386fe6052033c6bb29a9004600881950022019c0c1818f06862bec66c40678022577c031c0410c0618049d44011868631e406b810304b653e440380111a8233ec65e8d4509de064c18a83af0d4e1a5c23084ed1a8d004612d810329f2201c1a18315075e17f42ff8d1509d2004417f97bb073232dc6828d0b188e34042778530802313a463c80cd06860044101839919050046274825b1a2a040ca7c88070686018c0338065062a176c1cc8d0519ee311c680839f09de0f4c242886b002208722edc4e906860e6465b44e984b6345408194f9100e31e406683430e6a17fc39694230f4a5eec2ed84e9198e334465f8c510f162d82274d4232f761cd468a872d0f4a53e440385ff29ee2d845a98d3509de13a42368c908bb7508cbdd8bdf0bb633541838d3a8bb7508cbdd83911661096e2ed8c78820731e406c8d9904b631e406b80cd191611a42f0815f0816040c4c0425b8bc2040c63c80cd0196096c2348c9884b70e6412d8d1528465eec4c18c971922189c644425b9a2a102c2f3839904b6260e0af840b13031cd43a0846d0a36152212dd423062a17f42ff8c7f192e3224646830713062d744c0860724ce096c64245e7862a17f42ff820319ba325c0228a490c0e32122f0cc7901ae03341a18c8319f611b423483431a2a080c6238d0b1a0232dc18a83af0e6a1d042fe85ff1a12146c27885319802541467f410398f2035c06680d906860c541d786a70d2e17fc08185310bb617a440385e30bba32dc6418cfb1a02341c6848d15040613c421b8c4708c22e722edc0d91b3114c66cc87350e8217a42ee8c8308d2146a081c7350e82040c2d28514820731e406b80cd06860c5408185db17822f442988cb70bc2179c27484ed19952f4618a85ff1a0a32546a285e10bce345410184e91b3e34d421b8b9c97830c541d786a70d2e11842f38d0c8a6316d406b80cd0686018c03383150bfa17fc5e08c8319f6340468a8203073e13bc62383d3173a300443283b5112614c25e0c3150bc2179c27484ed1b61176e0818c7901b20d0c18a83af0d3e1a9c34b845d1a06330c6c08d8f09de2f042ed847c9783363c18a8d9109db10dc2698b8e820731e406680d9062a17fc30088072af2330c6498d8f1b2e11dc6c984ed036e33940818cab09ae2f0247bd17925090d0e06a80cf11ee540462d834318ba11b40d58c728687035447b83432a02345463b80cf18b6080c632846918d6189c5e880532a2a317a5e8c3150bfa17fc0228bd11491317e47b80d5019e316ca808c5f08da06946394bd18c0e318a47bc315075e23dcc348bd099bb015cbdd9249284523de0678c99030623da66dc76705ce4e0247bc0970686)) (q (ReplayFast.packedGroup 6 0x1c7c53a8985132625b449589890e3e29d44c286d50f5a007c03b8041008e01ec13586b903fa0b6c52b90c91c22353c3ab89a71236236c4ea842f22d126264c28a7f0eb626244b649a7808a011cb5d86230d66588a4cec4352185264e15f892a8e3f26144b6871f14fe1d6c4c4c98913691c7e4b6892b0dd60114023871f03fa01b483b86c313aa0ed44fd498985c250824c2c01f12a918de233863692ff1b5cbfa49178d82245a4bcc045008e1b0431089170c7e4a945314917808a011cbc245e785be254226dc2d306fa179a021d18d12061654bd540379dee3cac2e48f2e803f26d44bc898d1256010c4b6835106fa01ec03c807700fa007c48b878509b600dc4bf87572d06295c53497eb0ec61b441b987c092ff24ac137804312da27ec3aa835106fa1ddc03d807900ee01f400f84db104a1e8c31f898514ea25fc366853b03ba285c1cd8765097a0af41fe8a570cb629a42fc9326930b24ac02184db0dd61c7c1b9985092ff01f403c80430eee0d443d18549147a209431f807b00ee007c26d8a750d7225fc32d891b14d22754912848b1307242c45d977292ff010c3bb83510f4620944b6807b00f201dc03e801f008a295c33b81fd22ba13f4847497992fe010c38f84db13f6010c53a806d0d8625e44ea497f92565c8c26d4979876a24ac4b692992e4e45ba48dc045008e1b1431247cb8d9a1bca38fc04714ae1eac53a452b809a4dda13ec9e912fe15544d34043925629fc02189d513f626d44b684db00f201dc03d807d0f96007c13e89070a53212cb97427d8082011cb9d91d314e907e63b3979c83ef0ed40fe9072808701e403b8043008e01ec03e89fb14fe25e400f8989130a148450b85a503ee28bc2c081f909a6135479141f98086011c79984d7225907de53f89fb130a14ac294898300f601e403b807d12f2007c48d874d09b612fc20988b9114247c4486973b14ea24ac35f80ad04fa25b449582ff122e136c3d68287006e011402381fd03f207dc52b87d50d825ad4409862114d2086431f86d10e3e4f1a4c2c07b00f201dc03e8979003e246c4fd8a7f0e9a136c3d68985145e12fc45c857b264622848f88a571106243426f973b14ea5ad44b68a6905e64f1a4c2c989130601ec03c807700fa25e400f8047132610dc89589852261264e4c4807b00f201dc03e8979003e27ec2c089930a9a16948ab49938086011cb734989930601ec03c807700fa25e400f891b09b629fc4fd98110aa25ec42be978914ea24ac13f84db06fa0b4c4c490ba930701e403e897914fe27ec26d804113061544bd8837d1c3626261b989b4930701ec03c807700fa25e400f8a7f13f6010c02080471306148450b85a51ba6135c714498380f601e403b807d12f2007c4fd8a7f0e9a010402389831c4a38a496f854d0b3e28ba4c1c07b00f201dc03e8979003e27ec0218041130626242bd84d9145e37446e9859f0a99262603c804100fa38dc71989858b4a15324c1c0411c6a01042eb8e3a92f327ec3e58a7e923729fc4fd87cb14fe27ec03c8077008a01ec03e801f123625e42a897b1211125e603d807900ee01f400f8045008e260c4bc8043008a261421b8f0109ae42124c2c043008a011c8388efc930701ec03c807700fa007c022804720ee260c0218045086626142ec907d09ae3bfa4c2c043008a421c26b8f029307011402385d70bc641d42199080923701e40218041008a011c03e8dcd1bfa380c26b84d91bfe246c700498194a645ba4bdc71b242125e64bc9073211610cc2ee907e92f301140238437086a41d42ee906e92a317dc93a494b837606cc7b049319d1a06dc72749279f7e4fcc7aa44db89b6467c5434923830e45d248fc16b12a2156248dc5d70aa1136e543891f0dce01e400d801900fa23ac493891b135e262409881732412153450984db1246604226dc1250086011c2c9851f198a3b6c7c984db2f25246e49388eb0dce006c00c81732412246c03e80790dce006c00c8173241215344938923301616bc2c98043008e4cd2493c8eb0dce01e400d801900fa26644bc817306d648242a689df1262248c4f2491f923e266449389e500f201f42a888eb12f20dac498919d13bd24c64758079003604c44bc89f30a4604941c08f84924f23ac4bc807900364bf409a89df024a248ca5b89e2923f247c53f49238b464bea490c7512825247e47587ca923725ec2aa899c920315dc48047cb931a15544da45db931a25b419e8a7e8aff264c5008a810aaa26ea276c2b7241d13a63a892f687fb5ccc305401f87fa022c27485db084a5ee42bf84e92aba0ff404584ed0bb604cc48d85810b120e0c50e84250f6a0114023856b0e5e1d1439b801f094a29e4be492d314de1f2c3118a5d076a190489284f11f311f2e33d837d2b55007e374801f08fa5f241f2457f87fa022c27485db0afe16241c189db0b3a1f2c4e1457f8082011c2bf491b8b3a285a3e5c4e9084a0ff404597b90bb518ce1da916e8bcf0d441cd45db8bb6165451e45db8b120e0c2128a430b262874298c4c326dd13b61fe808b0b120e0c50083fd011613b42ca89e489db16241c183fd011613a42128a010b3a5ee44ef44e987fa022c517859b0b120e0c5434457894a4cc21fec58907060154029805922ba0ff423f918f084a106c34d8a3713ba26fc2cc858f02d6288452387830a36) (q (ReplayFast.packedGroup 6 0x64b874a8780325262542c0192d952a0600c961e8957006425544b1803212c253fc0192c3929f600c961694f7006493d4a798032497253ac019249129be00c9550922b006448a4a698032536a531c019232d297e00c94d694bb0064a634a5780324b42529c01925fd294600c9318949b00649674a4980324ad21aac01906a9057600c815c920b00644824a478032491a521c01923f928f600c91e891fb006447e4a37803246aa01ac0190069022e00c808a945f050ca8c499d945e267486884332189267621b899c945f383c70684311c1528ae2198de2944f09041268e9a878b0fa41e24a098e821cdc39e872f1411289647597d094470064205923694434ba40df81ad1ec928762da94ca942f164cbc94a138eea528a4a4c0511291283e3d793588bb703542ed43b780a20eda40ac2431029280e3b29380937747e45a548e38eca238a3bdc6ad13751dae2bc876a82071dec08143fd84de0ff2500c6032fe127ee2d5974693e71d44bcf49f18d764eda4f7c6bb27d527a62cc937e801f04f400749e587d255f22bfc4270afd278e11f959893bf1314b7849dd8b5e5f7a163c04d058d276e0ac815b0f4d27561be82cd044a0ac24e7c7512d19272e1b7972493871d74a5447c38d861f0a4e0c765268d26fe3b194a093771a7499549b5a8ba46d24d8c77f297d26a63a98cd293431d4ca7d499b8d82460a053c6a7014d046601f955480db2ca418a400f81ee0462004c43300121f940588003001e01b24cbc31b2639252606e8bc4922f10cc48b493f927e40bc82d81c51d2124fe49f911f035a3b3249fc1b1035e3aca19ac335065a0434b12491d80a6016423f891d0b66109424086db14ee290402c805308fe24742d984251516578424086c9127e1624912890b1212223445d88270ec6286c4ac89ff125e0dec8c886b9057e26fc46b493f923a0164029847f0b66109424086e114d9247648e917914652476520891d127e15e42bb89c0927f247452091791516014c02c847f0b12008c0108173127e01c402a80750826265c2a88949133626c43ad97b12dda3fcc0da8faa932f009c03a83c3082626e44ff816b244e3f9c8f8890d076a296c3d589a1242229da4adcfb303663b224a6c1a11cc125260b593cd244d24fe4cb816b2dd64f349cb895a923b26d402c80530836120437086c92bc248748bc8a8b08fe162448e8a29129a312c1bd88ef120e47bc425915f1359247648e890b244a1efc1bd8948923b247451389f1097e5bac4d4491d923a26ec519491d927e0dec49f88bb104e01bc02c807305b6247435c82bf11ae432c4dfc6270de526ee25f96eb137126d65209179135f28cc2bb89fe93571a5434d8480934f37dc82484332069268602c80570eca1d8c50d8a6d0cb657a24cccddf086a3e424c9c05900aa130caea498d8b86412a4c4c8b9293a35b247ad4b325521274361841b0db618042ff8735062a55e41d7847d0902474ca6f88f52a160a8c8dd85852805145600c94b32552098c24e86db08364abc23e95c701ca100c8d5872d0e821cd4be985412562145212dc1e304b525e623d974892db14049be431d82aa549c18e8131026e1434a37495b86e61c6c39293d30f792556361922d0bfe03b46d594cd2bd6106ca6e494f8cc235fa4a3c019233524f600c956887770e7c1f483ba926f0fc401f80dd02961f5a495c039019a1f523d2c7770f49246e00c81df248d246619593c5065d245e06a956e8f9300ec01c8dca8ed7122c46f858b240e22ac8c3474b8d7209ac15f82808cbf0b7c19e80768c73006439c87452fe65bc401a45dba38254222bfc277018e02a214fc0190116492413187a080fb0064078919724921e8203dc6c10cce579a03cc32f053e0cc2036c03f08660fc49974041834e36f200fc2bf2c2900768978607211900660208019150d006e8c697388033006c48d80188037007453a40198dca007c03c801b003201f44aa806d00f655b450b827d14fe176c3be92ed2de628f42a78a2f02e626d4291816b279109f63b887c480f7007c4aa896d06ce0dfc4c685db136a0b7c3b891fb04e25b3c9738589145e285c26088f90eda0494b928713109901b600e8a75003e255403c801b00da16bc2d88a17026601ec13e93bd131909f61ba81251f1901ee517801b00320dfc4c689b502e61c5a036c01f12aa1b3c37287c906ce0dfc4c689b500da4d6c534406d8ed6589a023c77125d90116a4681fd231a475a00ec0410afe09f44b6892b13f601ec00f801d046648b403686c3008e1eac0228955131a295c53489d503fa085c1da905e84fb09f4020857fadfe2a1a13ec63912da01e403d835b131a197c16f8917067a09f43b0804100f201f436096bb0afe1d2c3948be10aa25ec487d465f931a0b7c48b874f0cbd245e00f894f135e294494e927112f1197e19e87610cbe1d2e00f8045008e27a44cc893d0d82245c310836913de18fc919465f8ec24b1c00f8045008e155413e893713421b0448b8621170a12fc31f865e8c7318e43a596ff13191d2e0208a868c7325b43a9801f003a01ec17f82df04661d2c4a7833d0c72334c48c46398082007c4ad863f0c8618e44a3474b92da29fc4da83690e9624aa4c2c77d06fe1f1238fc27124c501de3a993ba80831c7c00f807700f60b6c4c28041008a41924c2c71f14ea246e4c989848083) (ReplayFast.packedGroup 6 0x3ac25c49378fe224da83fc6c32761231e46382d3056d41f60ab8548a0ef057cab9507388625182838c3f12b0d41be3d987b50b65417e34b86a708b941661928130a06b4a146d95033a06640d41278241213540d68199093048a42da819c24304a2093484a47f9a13a090485c43bb8ff20eea75bc14b306d3a8e0ab8bd09d2b0a84731c255046531963b28c64943b12fc50e4d09897e342272bc2e107fa5cc44d4494b88264162498cf411f7e069c737485590aa06e40d181b51c9d215649381a1033e395a424c0131296067c0d28e628027004c4a58930802739a479d81c11f95002e42484d70016004c42a4e21886a10cc75b4dc59d2a3a8c13f8dc484af122471082572245388621a84311c414006120824d1ed93fceb6280ae8fb7051c3ed4e019c023fcc71c84311c553fce2198435225d38068948e31086e452266dc249049a4192004c3f10011316e2bb8e0090bf1a149d64857880a12e23f3c53b24c10f460b58cda840f13042cc8558840b014c62d4065873e215c42f944907a1003e00787f50fce203c103820500ca617a7f3c3fb04a21e2cad24fab83d2082a7ccc02901910056409886500293e4ea3794c29f23057c2a44f858dc659224a5c1a112953cf6042970c9e5f39ac7dd81a71e7938a671486b09e5717dc17087b10ed2594c3144f2383fa4b0c94492449c3700ac70d4f1f82424aac0cf81a71cf13c0e81984371be935f69698d7d07c9313672d8e3f1cb201441f48c4c9e033f7477382f51f9d3bfe8b9929896a31d9c3b1876516a13bf62e48ff09dbb0afc38f4edb8b923cb2609c0e501152fce9c485b296832d045f98bff0b32304a74dd02321f6172487b4e3781c603941cd4e3388361b842404e2d80aa015c1954e2983e209e470dc02905dd383e45585ce94a316945284e0b8c7e2092701d1732f2938062c7816b2d8e4efa6ffc05704b2022a6fec5e12dea0f2a6fbc213292a0d5c3d34de3a3125e520f5c1eb0421011617080449bbf09bca794ddb894e12840454b2f8ea21d545974bf38b362fca6e9d45122953746173974c9b9701dc94a916e9b7b020c04482da9b2f3f6c7f886ef20012d6e0fe8874968316542c9858f17f12b762e085bf22892b5e01f803d007237f2568cad116fe2d6c1b48af295a32b4456b837716812b461b8836d15a12b2e56e83791595364ea738213059a0aca6bfc64130a126061709851291a18fc427884d0f4e225c4198337130135f6018803305dd35ce04480850a912b264848cc2902b205430390de902b3c7c17a90e483c7078c40a4a5f8556119435848f586de2b2228ac51511ea52aa0f0c5952f29077e0f081df14be2f7c2a185e90e21297e0f081df14be2f7c25a94d89ae309349434d6584e20dc41b046298c82182a272c75f23b622a49e3862909ca1e326b0cddb034e370244ec89d25e121d625f8413076a4914bc18d5f117e16f443a84389abf0ed497a92449abb104c2bc98068e4f1d541708726950316845404d4d894a17ca6a5c08726f1351e25482d5018a35064d5870c9a731adc24596fc94cb5a7c532495185c225421d4c40907520f1a697c0f9307134b606c956e9a4b1d6c2c687b893f7130c8ba85ab0a2227ea342c6890d0a5ca242ad5710866215268cc5fd0eae1d1a684cccd0b1a4d42677cccd0b1a5ba23dfc58d199a1ef43df91f127bd33ae0ad957299cf0dc49fa4ce58aee4ee266ec767199a47c42c687ad0aee12fc2ab86890d1a1f04669d613120d33362c6890d0f7a16344868ccd0f7d333e3b9865b0eae1e82666c7650ece16344869795199a330c6258cdd0b1a2434bca8ccd0daa2bf2666ccd3199e24342c68ccc99a7334c2c6890d19862e12666c7bd0f7e22cc3b28ccc99a716344868851279d333e2c6890d27d2330c6278cd3199e1efc36a8cc499bb302c9028b6499a7163448693e4999f163448688b2999b1b5432e922f2f59331e574922f15f933166068b01240a2d9a661c6d12fb132f60a7952899570afc1fe409b813602e264ac2290cc25b825cec40d097108be3c086e12d3e5ae41f193d9045e0964288873d14ae109c9af8487081a039c050808b0146516495c86c52b0914469ec96b904b208bc1f187810dc25a7c5ce85112ea204bc0ab8a4318b6121a642d1e3090129ce15f964a94ab1ebc9b84455807200f401f803b1e02373422a8efc93a707640ea8bde8c1b00e401e803b136625ac494826f05c21834142881d1066321417e460d8d061ae435f8a7313a652cc01c803d007e18fc3338a550d7a183494482849927199c3834c8d88264cca645c7710f45317e3b88be0887b00e401f857b08261adc21e8c5e98cb167409291ff18c9322607482da990b1d544fc4c7f820e590263bc619201129463ab853b0eea1e7c3d1866b0cda0d441ac8c7700b2294451b4c778eea14ec94d4c738b0a17ba528ca51263531ae333953692371b042d284a518f63bec334891b294a291a632c59d2331318e1ac835714a212ac2f9460f807a00fc3a9860e98bf12fcb4a483585fa20d414241ff81ae090492581fe84af44d42198e2c8033006412b4c5d8032458a62dc01923d5314600c9636980300649274bdf803260125e8c0192b292f1600c918097830064be54b9d80325e925b0c01924711c4600c871096a700649d9463d803218f25a5c0192d0d2cc600c961a9653)))) (q (q (ReplayFast.packedGroup 6 0x35cc512919f23261ecc9658c4d1f8a4a8423b80c90146103c01594e320854b2e28c877107164e1a964c13d028e3e02955d2ab21b9289e71f8df123025f0c06d8e1b144e3f4208cd7c32302052c08c92b99e5e067c7d152b596fa01146144c8187160672526c72d0e861d045264afb95f632027c7cf8f2137036c84d52af827e052c7c04fb99f723de43778fa8a557425c31390cea18b1bbc89050bb8d2a5d72493c92721893a1e184830721cd39d67c68f7506023e0272ece871cba068485d4e5d9cea067c72e52a58b5e4a92512c7712a564df4017810b06a20dfc51252a59f22103c8d4c587235107c652089d90af228ca0f7c1ef05de07c415a4ff19d823fc40d98fa892b713044e5429f92b63fea074c0e9053d4a868088d97033e3b8472086ef1f71499e12e934c9afb35f49335295a4f63f347b281b5205d4a267088e3d0dde38c293dd27b1fca06a47a6527b83464cf2512ca250659153e03a80710a9d3cb67968f0ca4eb11d4a9952678b521462931cd4b0a9d3cb679c86ef1e59497e0d08eb29afb35f40cc925f0ee20e249c3525f9afa056c92f840b30cd497e2d48d7d02b615242078e850b5e4a128d4d2851d0b452486c86ef22b139c67428e599ce206840cf8e58a003436478684d9219135f62d48d7c9f8b39fc8c04d7d8ee24e1c1c48aa10b0e35cc37591931eb631343b893870dca1ecc9e0838b070e067404d86c7287a26ac3ab8ccf080235f27adc40b09713d266e7819f2002379c8388f9a989b1bac2ff85fd303a609a513c1a1033e289c6264e7f9cfe3cbe73e81a71e9939fe0d0819f1ccd394e7978e7f0342067c7294e7f9cfe06cc7a84f1f81ca0a7a743cf5b1d0e06cc7e2491f8982247a720ce411fb525367a48f1f129a4aaa809c665011540468d490189f77028c064869b005a5cda7afcf5f037e3a2a775cfbb20264044a308eeaa4bb109420d85869dcb118ca2d841b080e26d41d2847c8c3f1b1430f96991f561112765c03b250d39967728ecb1cc9493e04c80b8a493582422c442188c600b4210936aa48f158c2c3523985d607b4a0d4c258b76309222cc6970d4e116291bc6970d4e118251ec7430e8228f20a8c10102a1396e0268e5a9d9706ac76551ff811247fa7acc051009a3d62919c08300fe1532913c40f0cf647fe042854c9e933c7c7a451fdac32466a09ac157026946468c88462a3d7098c3f64ed7a89a62125d4c325046d04763a789410239192e3258645175137c676b8df0987f17dc2fc8c3ea3d3099c15991db83d208428ebce2d308a022a8e0d55d2ab205ca7d3c1eb2ab63462784c14502963c22787c14502963c3a778cfa71de146d63f2959ca27f5dac55c5005af1e597461e4fa7a0360bd48024e9d80a2013c0258e9c9c1b00ac7d34dcf807600fc01c8dce9beb38346fa4e5b80a2396a7c7c46d03b53bb6126913e9da70fac1f88f8e9be337c476981411dd93e76028804d1f393e2e0d881ab1f1546ce521847ca357043cb474e0d81b638326face0d01be035c6fa4dcd807600f401c8dcca33700b4b3741ef83de0c7c17751918816448a84cc47f08024642007c2f5001d30ee20d84808ca719343298647187524c61818309213121564988854a32f09e47d3c02f02e528f60898a3c9e8b18049504f439e8a067c0d28fa69ca301347284e719ce2069c7a151918dca461e241847f08460f927b7c0dd07f24a1a7a2cfef03563d12789c03f01ba3c4a752c04d1edd249e06d8ea490ab249c42a8e69037e3cea862d0c51d49460e0cf81a903563f8a7bfcf7f034a3cfa76bc1451dad44fe1818d2ea18b037c86250cd841600cc0f3959ea18f012c060c08f00721f6406087e5057e02ba860d0c1218e0fa486650c187ea0fbc8605137aba600d20f5c1eb0422180c3a35063849209448314f1387e24a1a784cf090dde3c4a70dc24905ea3b42495ce1b02e50306060892a9edf01440278f6e9ca3013c0258e508083067c0204ff380ae09540454fe189825a4a7a3c477219d3b8e7548fdb03663de2726d0191d52069c7bc4e41a032067c7bc4dd39dd63b8c0d08e4494432884759902f034e3e3256ecadd1ba538fe71f8e409c873d1c0d48fe0984b309461a4df1828e051409e8f529ac335846f84c139d2237ec0478ff28fdb014c60940c18fda030271fce430342067c71f4e439da606cc721493190aa24c40d681a91c990d1e1838346a02b40548a683ef226d40561fc83eb227d383680a80d501ba383280acdf101b240520edc1db1cfe03346f84dbfa306461c06c80d31b7d461e6fa80cd1d0d460e06a80dd019e371a00ac3ef002946067e68e9103663d92753c1a703563a9a8b1cec1034e3ea276bc14b027e3b5a8afc05301c2022a89ad11d0b8e444a752d40d28163a92612c6451849370673f8f510382405a0edc0d5019e37020ebc1d703b6022a896c5c721a544967ed8f79036e436a7f9cdfb1df23fcc7b25123aede12e287bc6990d56117a872c25b2019437e06280f29dbf050476f50d1849a3b42865c6e32d3d3b867f8904d033e3ea2768c14728c60d2a720ce411dc2069c76843b7876e1f92862c0d11d0d430e33d97fb011542ee0d38f449cb7012c72d509b81a2035c6df509581ee049a517c04d145d424e7dc81a71d9d3b960d781a71f69391e7728ed70366391a842c0e710ad04d60848134a103) (ReplayFast.packedGroup 6 0x844738803f03b6604cbe1892b02324abc0f186410aee3052046c1db135e251c1cd836701163ed411e947d0d724a1421687850dd61e8431f8dff0cca61243658fa302ca05fc8cd8df12c9e42ec8c891330d3a043c15a8173070a42d456a808d05fe0cc46e08d610dea0b742c480b111b623643f2884b1206210cbd488ef06922e0c4d48b129f4706747298c7f216a1a8435682b49aff0844133483fa18a59940d881ab1f0d1fee6f88e5b03b63934be1824d12561bb46bf82ff0692472441f83ef0ff63e8c84a8f289aff0d9c1c2934f16bb424c5ae92d32916314c59e8d7f18914b4e5c2864117012d768e4864d0c8e2d72968cf75034e3a7a701c3731c052b2e1bd837315954b2e0d581af1cc14a8ea6292830eae00c4b2750b5a8fa0afc56a4f0b9e164a8c85a52a5803a5b4cc248ad5057e4aaa862d7af20a9284e862911286271e6c2a08a1306265312931c4d921a1489e2a092268447088c198522780aa531427d8bc49c07380c1af51e7abea1544205840708c646a256acad515c52b3ea3e8acf057e1b3456a8ae4944f3d1451351ab8d421aac243513f893e022a899c6990d561182874d609246d426625f84e89f6b1d5c33687a0898b593c4b384c50a3526be4d78a409f634d74aba851a9f431ca4b6b4c9b9a1e335c0d38c9a97ab136451249bb986a26ec5ea4acfa8fa0afc56a8ace9ee73e847da86271ee528968998a2521913dc618183011ee12b56578857715d52b3e5678ae529162b52772d44115521a647724f119df23f34822946120753bb679a90ff21b23ecc88e8ffb1dda42325f1c0d917c53c3e8a5944b21b53c2635781f314852cae1958dff1049192e7848f0e888b192c59542af875e0c5415782ab08893c0e8f091e70f9537ce30085ff0d4e1a7cb9b49a79be6269a709ce13086a10dc8744e338d2a1a741594df39be63c0a6f4cec720aa069c7d84c4d88363132151ce330545371e0a28f10990b00ec9514653a8fe1bda1d5c6b50d722ae2151c41b1552321423140a78dd6029c9ad865302b60c648fd93b50dca146491992272bde15341d59099080e5fdc9818427084a03241518dc7030217949504dc7a87e05d40c48dc71b2d37666f48dd9036e37e2894cfbb1f9a3d940db905a9f7744fc0cf81a51f6d2eb66fd843720752cae5958bac9b8f3804c384aaf955e5904609c031078d194e32980a718251ea6a1e87a9017133260d781ab1ccd194e05386531992194c0c180a71f76004a664d2fb2a19034e06980df1d51194e89486531f4e029c32991290a3233240af955f1b8e15327ddc0a725f644a49ad92629eef00b41e34653814e194c609d56126f9194e05393b50712029c9ad912925f6498c3758fbb1eee46ac253865326420672408cffb1f66067c82b46538dd644a47dd91ab0b6a029c8ee87371eee20449ad92fb24c61df439481db23fe489ca1f974b047204ec8198e51033a47f470691d50416373c6098623250e194c7324fbb814e4d6c89492fb23ba1cd437287b3213248cc7dd52638dca557c84c80e3019200b421397369d1f077428c4e659cca3a3a0e0cf6520b607047484a5f94be028a8d5c40b24c5429e07a80f701f205cc7a64f9b8a561f6c7c04f778816178c9314c1383b6604c6094ea79f36429a6e0cea71b81076e84d81da9d4f3a9cb308f7683c7074c40292691cb639340f1824d250e46ac1f484372b3a3af28d5c1e307d238ba609d03b20ae3be426c8c12a34b0fd41f79126909305140a58f148027004c424913f9e9a06ac7ff5129814e47ea857c40b08c5424e55c8641157537ce21a84311be541de7d586b0a087118c36286152d6e5b327d3c5850a31371e20384629b0337840d38dc69257424c82e40a78b5214642d480a691130c549438f1307d23602227c1610a91029e2278183089e061c05340f3819e03546e440a7889e1bac05391930b5e1b948cd93c1233e1dc4205854902c23e9c3e2954b08da119c7ad8f911ae61e141c4892b0eae1e5c109964f111208e4444801d3026393484982bf01e66124320913e803b51f400e8ab892571dc43d987a12d9a043c821892b18d246927d3c72d12d21e827cdc3071f45007600e915883c73aec0d38f9a814f1bac2278771014e1e5c2078f910a9225a40f1837f0f66043c63494750b5e24aa634c5672c09078e8cf879d1e7a0e6a079d0af211a3ecc0f190fe814f029c0c1844e814f16bc2278fa70ee24e1c05387572336593c079818708c503ce1c491a8814f1dc43d08357089e1ecc9c386e5071a029cc1391ab01e5029e3d080a702c22f442408c692d1e609c087500da2c641327d3c44f02ee3e9c0bd907708c53e9e9c483912549113e2d4844e9afb408c7b2830720192abe3ab81072c161e82513cfa72be128963779128889f35f43d986eb0a325ffc6b991930f0a2894205954908ce15247c886e508da05840ad92cb089e47148cf93c105b602d451e8aaf259e3eac71f8e53129a39c426c8a26a59714643b88a25270e102c2a4815b02c204ec2368d7d08361b947c884672a921e146b997ff0f6629340ce8447089a373c358919f27820e247c78fab259e39c4797cf2f25954b3e0f682329e5f4604be192d91e5e0c1c0d08e66a597396c8c097c31e5e336c8e481a107d23af2626d6510901289628c919f232635cc37582db1afa1b949e085190ee2)) (q (ReplayFast.packedGroup 6 0x43fc846827f001d0ace87b8aa920850abe27e8501002a023437580bd0dd611b4207936d2bea12e40ad8161083611ac362819d0736326c9d291b70d6108de6649688803b423c17a8f36802b005400e818f03062a1200ec08d046e057c00e4237802a08dc043815b033a45e48d48a7904cf1b14a204237811a00768bc91e6802b02349b686eb081612e42a8917927b2056c0af816102ae00548e28183016a44a472084fd08da396c14f91812f864b5c71f8e713092036c1268647214e13647cd4015811a102c2a8815f02c20e6c0ab815b027601c4042936d0dd612e49ec841b25ce45e40ce919b1c1a082c6e68015003a11a46e08119125651f4c2486450832308461a401da7b245e411b809f2642295c156851b0e5257c4311801d3026099c7d981ab22ad099ec2492ab079e309420c4237a31e370485a8118802b0e6c9ec917909c613f42368f8f1cb6393449597c33002093ca3e90b53092604c15f837d0c8a191c11b87d523924b4400a8ea6820b455cbc39056817b19cc9eb825923ed023629f87750a8201a4133808d0f2e1e741cd82af00aa14040c7818b02f207648df808b047a097c08292851b66531417f80bc820b37fc3ce8aa928b6041415982ff017a42d437a42af84ce02343ce839b0f2e01a42a0853f031e05e40ec8b2b055e44747d981b51ff50abe29f87750a8223dc082c7971552118c87b87c5123a022c33683a91e8a593a046c26700d2023415785010a0620441cd817903b246fca9d91a8811b099c2a087750316047c1cd81050f365a2c04642af84ce0abc408d179011b1e6c1ca80690eea14fc8d48a8503060232157c0690a821dd429f839b0f42063c0bc81d90eae45e46cb8f2d1d0a46a44d7947d085a118c04589672c9e08f40198211251200ec7dc92c92106405402680d9249634b2133d179150e1e5c1c580690eea14fc1338183011a4a146d99477021e5a3cc0042678a7e1dd4034838b150e1e5c40882af0a02099ca3b42af87160e1c03482af1f8920460ca8c7f011a40d2157c5410a7e0674a1e915f2a1a097c6f88ee12252390406f84fd102210b45578d0f055e3c42557c5c703a6201440487f110d2124c1f58f2921de3fb4a98907a950f0e2c1c380690eea14fc3d08757150a45e453c91a8950b40446cb92a1034a14047874a798306466cb424a7396960cba4efcfef034644424eacc512509002606c8008866b1d1419a44b187d612c20f5c58103d526c628889b091df15dc68443d186da0f42469c36b1ba1210e36e8d4690471ae4539481b9dae61ca31ec13d2129131612690628847108c4ef42c58d9e4e5203ec40b00f900f601e82c489630364ac744218f6a2a1a129c7b5150907ae3da84b081831dfc31e408da1ee108463f90f3033901a63ba853f00d245e46d885fd0e5a1cec3a081eb0f0a26bc94290e9093e06544a383151aa260bc65892631ad101a629f86eb22f2023402a850100d2039c7ad894723965afc060818f0716094c8ab8ffb037a4472129c53f00aa039c4a38541040a45e4b5f846f28fa472c3ba8fb5047a14042a086f504a61e5c12f84190ff621e426282ff29891fee6f7827f1fa113160de90e71e4234bc83642538dea42d497393d923d2612412984c48deb42fc7ed81bd21b51316a3e83cf0c8230a420c85950b1e305a20cce3b04fe423a060c46f0182099e6878cf3034a36da05fd15720ae06947fd4069811a140c280917925ce4afc24487750a8214fc3c286eb23560c4c8e58267031e573c0bc838b14f210b420d823d1f6a121c8c783ab0d92234c370964f254600cc1ce82ff0422373403480bda1fe3cd47fd8d2f211901a6a3e9849216a2b542fc826b0ff602f405f84c500d2191c37a88db103645a414180b10fca1f84421841906923f523fdcea11c8a39ac6978e92898b012c05e8f0b038a06ec7eb42678a7e45e4973808d0a0614048d583130a821dd43c2839b28ee1e849ec875704ce078c0c1952523363834192837d2c9e0844952426786ce472c02a928528fa10b424f841b0116463c11e90b515aa0e1413582ff064a3a7413381f504221d2c0198e0d1032593c6e9900f1046430401d81472b8247240678eea83c73b2482b81a11ff502368bc87750a8214fc375808d00a61194073846f040a11b42348f5b128e3ed4262851b0e5e1cf426387a118fe5a3c6ff825f0182063c1c584611c663bb485a91248183039c1cd819d08a2297a046c08d03160e540c780ef02f20e2c14f92e722f21dd42a0853f09c626bc04581e30e621e5c19793d901826122110c0390fb21f94058959d0122000473940c18e5e1cc4089823d28fa26bc3758ee3159e0b0c374857f05620adc1108253224600d46e69167073a0f3c32380c125923b7c72343cfa12209fc71e40c1864601ac43683cf1c5e030475e41e38f4237fc15890b51dc502360469800823359949658de8811b45e497384890eea150429f87850dd626bc942947d093e251c045839b1f6a0d9c04691c5032a060c7388e531c7e00fc26c8bf106465f0c89490d10b125e545ee97eb16e5023629f9179135e251c1cd83670eea15040458fb5047a4a14a3e92e70f0a076c046872b0f2e4f64c2486cb023205fc8cd8df12c9e373c0f18e651b823aac85a832313aa2d720f1cdcf09c613f43fd4119885a1dd429f819d00262abcb2084fd005e) (q (ReplayFast.packedGroup 6 0x40c3819b2252106c28281570a0611f415294691b7a0b6c06496d91f6a3dda032c065008200041cb838904b61404510425b88fe140c42a818722f24a1441f40658002010420d839704b6140427e848100ca3f1212dc0010082106c1cb847f0906140c03280128497068c88f4221b01e088482685bb229508862dc85c720b5019635186952db50106110804100ca061c3758001072e0e242a0825b1e7a1bac20586e922f2466c7069229127e11a42428fa1274a47dcaf88623200a41747c5915a80cb0884020806500020e241cb824b04b711b4510424b881645e407891c1059a57740e042218082019437580010816513c28094d107120e5c061d6bf127d01960c38041808200041c4839700c90106000815700aa102c529804107120e5c8e58501033a543449f404180020e241cb804100cb44a4236885480831bac000840b289e11341c98397071214040ab805514c6294c2a885050f4224fc237872b2b8500560dd8e828003005400081930082061c6788d0d033e3352020c0010082609c00a81930dd6102c18a803f2c121a7c35384e30a022fbc0cc9479085a35446dc8d0d1962362c06d8c6f234a05141254041802a061c3758015000217fc4b4840f305637fc2fe869f2ac6359c0cc819b1ad234ec6938cf1196260c412d4001802a064c000400f801e01040da81b91ccd010673e81bf1e99003e7598f8d03663f92000c015030e00540cd8015055e0004207800f166e1bac1e2867d0c22185411095f502c20e6c042867b02ae10b40328fc52252010481f91f7018625e21e2c2210002003c375867d002a0abc36296c28443000400795f502c20e6c375840f010a19ec0ab867d26da00547ad91f70dc21b1422394e70c4a1cac52f8220877f393c1468f4e8567097c9a6400f802a061c00742a79486476212ec16b11dd003e00782af002908de43283d281870c7c15392ce801f003c000840f0a82030c11b8055227d08de00780c3002a061c2a08205044339fc20c40c3802a003c22386eb0002103c6c38199030e110422687970f3a097c12c80c304ba140c28082370442576c054425d9a7a33cc6598d6b1a5221e412d4221aa7e028411b40c380021bac007825904be0054223840f1b0e06646e78187089a1e743c28df10186076c8948e7109fa3cba061c0810f3a1dd4236846f08d2146c39e8a5f0735003e0078001081e1bac0618677044214049d74221802a0664000879d1be2030c0cd8df5030e003c21686eb1dc244a47208fc509fa08843e490231bf63f348228f59049a55bc1f5924a8443103c2a08053011644a427e86770f2e49ec020903f23ee1b8486f831f266d030e000800f002a066c04080c30a02140c23f841b08fa51a437493052af5030e00a81871f8a000412c825f002a066c6fa81870332003c3ce85411dc244a427e80c31df2408c7e6900930264392061d1290aea097c22a8259047a0204207927b0186114cabd802d01920aac020897881873a947208df11e923fb41e28fe8801f1b14000866d0f2e15042078015001e111c3128205093e022c02a8c9b03824d3481f40659be21f2482690191df2408c6fd8fcd1eca34b4126804d0fca41c43f9903b2a6231da007c01503361b14000866d0c0a1e5c2a0840f0836117430c83bf001e01542808503011611f423f80c30d42489a007c015030e066c0cc80010f3a3f140328ef9204637ec8049813001e3d92032c00125ce00540c3819b0f2e150420780530116437c061927b225213e40208053178a0e12020ccf3033e335a000c06500020054375840b26da12e4223842d0aa2055c09d95831b0e138c0c3825d03b60c8c49584190026394c72c82b3008213f412783f504410976236912880cb00540c381931509000600a81930a8214fc00a83cf0a06000418981990dd640446c3842d088e097481c8dfb20ba411481d8e9100ca46d212ed011040a08f481c87c91bf63be482e9019208a40ec06b8065078a1f940a3902301660974c09424b80a21f5c035885d10da191a106c24b04a240cc1069060878b01441e24001802a0004189c9230b0d0006375853f002a13fc6c383cf0a0614040cc84e3085a1134223873f062620440008d5521b606bc0d88ea90dea42fa408cdbb22b606bc0d88ecf0dea4482000d1a500010c4e0a2884919660c4a000c24f01b601446e794450faa1f5c3f2886510ba191c715800101611cfe6c6913d035e06c475e910d0deb039c2378a5e8c8f0e7ca2483d289ff00540c38a84879f00540c383cf20221066894846d23010f3e00a853f0dd62a14159819f0356069c73e80e708da11bc25c918319da113452f42b39e9a06847dd846d1ccd0abe8ba8586846f13ec28183ad244d01a639f8e28802b1bac00a8069304e368c18a83af08b202f64ea8db080d3005403485fd0bfe1bac046d005268100560468015081e509c05e8183011a005411b95f502ae44a211bc0bd0306140400a840f011a1bacafa808502c219ec1cd8fc52a1a0ab48fb41c1846e070205ec6eb011a005415780bd081e57d433e808502b605840ab86050cf606743bf82b2817b02f4207936d2bea12e4042807102b605840ab841b0d8a19ec0ce839b2ea2462c370873d2ba50abe0468015055e13fc28086eb2bea19f4042815b02c218140ce82b3856645e4706928504163ecc86c8e391e6a) (ReplayFast.packedGroup 6 0x1a6c351870699cf1ce43d044c58e5e1cdc3d0420d898a08348348247216d284e50990be97df2fbc673902a963306dc7df81c31e752c36586816b1631023e047828d1a1129ce7168a729ba3090c126909681e703cc0668e90841b093c1064c69862a0ebc82f404180822faa5c7cb8f0a4e5e625cbc11118d12e3ebbc8bec950f2e3c2be8bc70a462a1a5c7cb97171d2e7e0529196971f2e3c2938b9e99ab33547e39027036a3d7256ecadd1ba137a677e8fcc9ba737ec2e48e309a130934a584add95ba34226e8cadd20a5092e125905a9b9b10149ae435580aa05541aa81369b8341440d191169b773f342df8ffe9b1b025ca86822b0069362e06f824d22e10256a73809497df339c5f74d8793fe15f44ec4d6b88fa57b423f42238e6e1d1411145c3a226170c88e4d678eee1e8c39883309ac310246ff429b83da0a6c13c4d3d9a7a068cbf14d3d9fc606b473d4ce799ce34f26a3c2d32bb934f68c18f4b03623d02694c69d0d4a1c2a684d05b0b7a41320dbc1b7037a3d525cbc5230a3e2e5a676cfcd1d2206e481749d78dfa275a673c1a3033e3e2266ad38f1c85332688f81a91f6d32ce7588f89034e40aa64dc2a1065531de206908098df50449a18b7e88b7116c1514c6d9e324412612c4d91e6130860a1814f1ea5305e0a5813f1ef52fbe7e581b51ec1275e38189d697973a5c7b481a7200d2f161b8923e978317148aa498393065e525d1c37315352e6eba78a9892331ddc48c4b7184620caa04acfab0569024e04a809311a92d7682881a91f592d6e15f8ae496575d045f84ad582823d72567cb2f142d2abe20283ff07592aa61b9837916852a7e2aa8b62950f2eec2be8bec950b2e6c62c4a79869e0d340454a0f96da2eec1008b4693cf0dcc1bd8ada8f9f36c46d485c51a19157e36687cf0abd26362fb87b105c2594c8b745b98b7226324a8c7b112a126fe4df980c8b7716ec4f3427584ea46ba4c6c98d141e16fc2e09140931b413c82a85bd209116e62dc898c896712cc256808a941f451c2e4914e93cf415c8a885bf22ad272688c85c5205d26fec0490530b8641324c6c9e7131a41422ddc9bf139116e62db85bb0b72411a4f3c5c50b8e450a4ebc0eb0135272682d85c522a526fe2db85bb20a526ee78e90e305ea41aa491c69b0d461c3243cc315075e349c69d982f30aa5472436cb0524de2e32220c6db093a1104954485f9c960a34783485d8a365e8241fc315086e10c4636481190222f2c2bc8b96902315dc2be8ba28fdb16541b987ec8f9316342bb87c88fdb52348b993e88f9312fc42f473f88da3f1238fce0d2336042489b46f59e7e39b40d38fbc8cfb19f47af92408cfb19f40d481a71d5d19f67c381ad1cc1191e733828d1ee9183636d84868b9b307c5b88c228a53056cb6c451b881e102c38744ff880e42ba27ec31507ea0fa46c444f98eb61d3cb06833d2721120e112832a89031d3c3a68b1688a7279c51c83b5139111361e687e2811b4a146658ce9033e341a022c53f0a820114046844d057a0e4c1c482d9148e0b4c7168ff3137225f44a2922d0e3e28ea226c08d000230c2220d5c50901107691a95b88833014c02c847e811b4b9c04644018db630ea046c08d008a14fc2a082d5872e0e24523805500a62882167c2cf05aa022a046c00117d6000429f8541008a0e5c1c4808d0b56000429f8541008a0e5c1c4808d2caa1102046c08d05a20b3452991c10fda015442a408d98ae2e1c60d808d04b90f3e3d68763264a48921e2c6c32dc90c4e9aa88aa854b0b845074045a5ce01120fbd17319cd01163ba83c5054a1c3cbc586710f2e1e7410992a929260c4c1cd836703ee01145d38b23156a1afc95a40458e1e1e741cd83670f2e4aa431f978b0a3a1dd41e78bdd162e2aac5b98a9f00890f3e3ba83cf088213f42008aa319de2aca200c40130a233bc60a4401975e2c5435e8044879f110422641f797e207dc61b4313832624744e941f7977a2cf45608c490afa0c4c0fb42a580020f3c20c8c3100022fac5dc82a519de110460d43c5883a10041e284890a7e147422986db245e0c4c22095672d7a18342418aa315562ad455c84f91565120e2418b2318222e9c5e98b7d185a0b843aa8413097e1afc13789be89074a142418b73179a2f94368876310a5120e22684fd0906073496085cd0a5222b227ecb15163e2cb427cc58d2645120e13782e10eaa120c5d78c15187a1afc20984bf137d120e984878513ae2e944ec8bb52fd616344a39253198511365bd858d0899114e20084a907891136bc68b7a883b10041e285410eea14fc20e8441862645e220ed285177a2cf46118bf1186e2b0454586bf0eaa12a44a3808b1f6a2d6c62443c580020c4c8bc83c48833000462b4401a5520f3eb8a8001078b2e1c6188b3917d62af460d82db84de0b8462d42af98ae0a961b98b86811b2e1c1b88afc808315dc60d4001800201043758393304217f42ff808c80cb019422f425b80a63c7a032c41d2d090106020806500020e241cb825b062645e49429057223a0a9428081a91f650a9682b81b122ad096e0008389072e5c5412d8501054a0abc0c19294855f510423186c5080e0f1c53c80312c820672152c1872529096e0008393072e0e2497386eb090a38dc029825b1dca0884a9d950d2a72100414e8bc114a615044dd425b8dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234145445d8e6a1cec2a497ff02ae2932145c3151a1a36646938cb119e235a412489372a610996101800b081e1cd439685450bae096c6868db5035e3262101c1590016103c34f86970e1a345c4b48203008a1522101c15916d2002c2ff86010a765c1c698819b040505660c3815883030c541d785fd1e0d056600581590bc6102c022844e82b3002c3ce8c2b0bfe18040ac80452e0e301c0cd818118e24954101c315007e34346cc8cb119e231e40a290708303002c3ce869f0d2e1c1c18a85fd0bfe609c6938db90c0e30e4b1d985682b3002c29d85d71be5023664882031a61002ec23800b02b259d4046828b0016472c9cc8315075e1a9c34b826508c2488c0ac81810e6a1cb43cf893d250a039c4a6408d801605fc0058181062a0ebc353869704ca1174145922323960232145c199001509960ca800a848336b42e28da480170994120800b03021f3c39a872d0f3e345434b8315075e1a9c2fe818308c2114c62892851b3e32bc26b94f1309a2a9a132c187048309943e78c2b2c76002c5db81810e6a17f42ff872d03360e1c1c9879f15064c5c37592a91a76013c6a882410fae0c5401f87350e821d0c39685872d662f9c1c6828b261d21eec298c4717ad1f5e1a18cfb01ae3182132c1810d3e58ec1a8838730b609f45688ca48017060418a83af1ade099422c91c70fae060c005883f1722134c26c8cac8faf09949118315075e11640c08785250a21ea132c1870726037cc1e8d6f0f0a1cd4396879f285e09944b4982b2c7628dc6158c07193e341206fc3431a06037c67d44b1862a17f44e289e1076a282a0c0c7350e5a1e8c0c087350bfa1a5c2ff872d0f3e2a0c68a8efb262d0e3660b831483031cd439681810f45065e18a83af1a0631844d38d010962320a0c0cd1f032e06042f94197832e347c2da8c2b1ade17fc30191cb002232dc1a894ed1a221f5c66f8917071a32e40d4819f19c132e665c823f19751f5e18a803f0fae4a1c9348d0319b2562463041979a3e065c2f94cdf99ea08fc67b4c679a4e08fc69d4917862a00fc0e99287100a09049348c671a86245c66f4d1f8b6a34fc2f981850f0a16d418a94fd1b5134165db8785062a00fc90b928711323414699928a993f0c541208d45309e327a68bcd1f3096091c68b4cb7afba32da648c051009632426b7c31507e20fcc6c74c718e6a1cec02b820330fe29325dbd50f176d002e3c283151b3e3644657800b18e134fe18a8da907e61e1418a8da91b3232c40058c789a670c541d794ea994b1e1418a8d6f194a50746704d1fb09634fa65bcd05028632da688c04f009a32ea5e7cd33047e347a120c2470482344251dcc3523f22f3a506c627141900f613f803c947330d451c864314753c1ec2a983115713bf603a80732fa533f612c8330997f32fc67e8141196d32fe09f814b197d3bd636c8d829de7387c836827f217d3a1ea538d829d03248cbbb4e75a226172488c4e5580a201347ce8f590b923e7a184c6fb2f210c0e73a83030611390e8378e549ba314340a8494f9c862dca416c69d03da253a164c845105a0b222b4c7b50ad11fe66e887f8851b0a3484e4ced99da06b40d18e7c9cab48042d946f58dea395474081b31ea539560d0819f1ca937a66f48ff69cbb42847438f8c86b7253473884311cb90226043808906b5360e38794550e19305e1f483f31b05170e2e1911895ab283c5de414d829a305c56a901c8ef70f943bd4eed8bfe1ed421293f69dd700040534829826604dc017810b10513b9601d803f1e493b8e8818f3905ea4242184c30921392c9e9a0982f164d3b7e36a82969ba7374c71a45178eea23b428b4edd8a764ada76bc045256d253e4a782329dab1a749324eb18db65794386494f929e08ea6e3c3ed07e6449a674c6312a2124c64988f711ef93086610814b1b8d308680f81471de92fa601a8a5717d121ee18a8caf19d250746cf480da65200d4249c2092b35001e249958d10f6013c0268007101a3d9c76a94731ed905360a68c209d4f051c0a58ef29a93198c6a4454187ee124c92b8ea6845f17fc117453f8a8214fc04546638cc6404a757c25f04153aae5718ad30aaa2b6a415c82b17d53a9e1fb85349d43525412f86c520ed3a5e0fe86bd05093a4e3aa84bd3049383e9aa8e0e9d0746249124e579cae614273fc371083a5dfa73dcb89157e31545808b671dba313a5adc6451a71233613588cc955b2d6c55642f185e22422649c6c119251e961a8851d0f490f063ab866b078139ce20785488abf13042af4e6d8eb647b2369c5f90da62952735c03307c939963b685e69cc3376c8d94bf581b256325dfc6cd1cb12d3e5a78bbf0aaa2fd272bc3671cad0a0e35c82bf04d60a0a1e7c5f9079d1eee13883710f7539663b28597261519466068651178d393e802965e9bfb49e47e08c528ccb49c4bdf43d98dc20f6433196a684531dcc3328228844f089c3328d48874f0e9c6fe4e4782aa51c25bbc75b0eca2dda722c769097a38f2721cbed04022d3271ec7b105c21d54a0a411d85c2047271bc4bd12a11b7e42786df05891ce639c87a29c631af40fe94b3255218fc15e92910c1538be3a8806694070b845014e2d8dba0b4cab34e2b8ee61d5ca484e298eda0b9c47341f786e207dc4744defa2e62f12684c6af03e5201e34f8807090d08a6114954e8d47) (ReplayFast.packedGroup 6 0x1c77e805900ae0c542fe85ff1a4234d43038a4a80230234005800700f20044271854e809302340038efd00aa334402981a7192d00460038efd00b213f402a801100ae01240358315007e332c69b8d851b5a04fc122839f0c4e08dc3ea408d801601ac0038315075e02f4046845908162cdc035808d062a0ebcbea80bd08b2102c91b800b000e15440ab8183147902f6035800b000e17fc2fe80bd0f9e28ea05ec0bd00d6002c18a8dad1a16369412084d317a502f60358007062a0ebc2fe85ff0ce641fc046c06b001602f2036cc35003347e45e9400b811a0064005869f00b21a9c02985dd090d002e0038efd00b201542da83150bfa61bc00584af00da12c459980df076a296a06fc0230042001c2fe8a7d13ee190c4f6400b80f2001c77e805900ae015418a87350d3e03c44f5800b01be61ec2698d3514c9002e27e8011062a00fc6d28cd10016362203cd86f000e3bf402c805700aa01ac2ff8dad1a6e3614a7a8a0c80db016402a80071dfa61bc2588b3300ae17fc4e889cd0302148469a4019832e023400c81130d2e1a7c384806d0816291c39a87430bfe180c0ad81572a0a01e4bdd80e8832f001c2ff85fd0ce61a5c00c98431df50236046869f0d2e1c1c089c00702264d02046c019000e610c0464181800e17f42ff8b928227001c2fe85ff1c9d006603585f3094a0c540ac8019000e044a0acc06b1b6103c6c3780071dfa016402a85fd0bfe28445278a6115fe2cca035c19300d503a618a803f1a1a36e469d8879068609941fa880b30c501ae03581871a1a36d40d28cf080d7064c03581870712343467881a31aed01b6078840b14e901ae0cc80e900d601b40cd800703024e2c6ab40e980d6001c036840f27165f4a036c69f0d2e01b4384815880db001c34f85fd0d2e17fc339870d08ce066c0c987d7000e17fc2fe8673176e1a7c34b870d3032097c11e985d0dd60c5401f838d1a623544c18929e80d7066403580e91a2a1a5c63d806c81d3066403586971df601b62f1815880d7066c634869f00d6001c18a85fd0d2e17fc0cb98430e0e36e46cc8c7900da10cc074419783361a7c03586971002001c2ff85fd0ce6180c108818080d707740cc806a82b3001c18a83af29de044e06f9340811b001c34f85fd0d2e17fc386867280d7066c2da80070d3e1a5c0899505072605645db8d6f000e0c542fe85ff307619cc20186eb28f602340358d0318c234cc66f800880d70c541d7834300d6347475b8d5a82b31c1c5934113833617f43018211000e1a7c2fe86970bfe1c34339818081bf001c2fe85ff172a037a074c445175501ae0358cdf03a620244348497179d01ae18a803f00d64a1c43f84971a05037e00385fd0bfe2eca054d86f00b2015418a85fd0962114c6c394f480c72c5c58a83b5165900662698da88017134c5174007800e00640af8045001617a4be6400b8e6a1cb4031800b0f41018e00c8045000e103c7c885df1be50066c23800b872a001e18a83af02b2037c00c80070e6a1cb4928800b008a018c06f815b1ce5018e00580df02b61cd439680070a86096c031817f0d521a9c0548c5d15f5037e003815900161cd439680df2492345492840df82b2002c02280df2ffe02f206fc7350e5a037c074983f0f4103a6005800700c605640ce85450e6a1cb42a1825b0b6a17fc30080452e0e0234a828315007e1e7468a85ef032e36fcaa5826528465eec633888881bf001c1c9982080c7150c2a287350e5a03a4010966c8033065491b40078032002c022800700c6102c0ad85488033002c0ac80630816001c02297ff0a92055c00c8315075e48dc0c197d5147900660058045000e0564bff89d50031018e00c8159000e002c18a83af08b20114bff89d4803305646d840078e6a1cb400380190f42065461581808033002c003817f0b6a17fc30080452e0e0c5401f879d29e2345c0ca87d7239632fc5e198332426006467d8d0119b2318465a8cf707d207fa00ccbc3062a00fc94383e91982067c67140078016150c2a285b502b217fc30080452e0e0c541d787350bfa1cb400380630f4230ac27e8c07003234ac6d88cb109b221ec18a803f0686051494340638d3e002c00385dd2602056434b86a70e8215ac95f85430b6a01143ce94f104063beca7885dd0b6a17fc30097073056607c698849b1a2e1a9c3a0856b0bfe1804b8383150d3e201c3d4819d0fae5504b478df101ea018c64e89f5196a13645494063862a00fc94381d307d2201465487f109b2583a003c0070e6a1cb43d08c2b00c6060c0c0406382b2002c00387350e5a1e842a18045033a1d043a1881b01c2018c1aa8112800f05642f7869f0d2e1c3400585450b6a011439a879d29e2368cc15981f18a24bb42ff86012e0e34c468b80df062a0ebc01f92bf04060a2caa581831be220fc44490311a0632d4003428b862a0ebc22c803f033a02e401481331be222246818c9d19b241cc68042038bea341c6b18caf1a4630841a180fb03a505660cc8158808b14ec022415982b21cd439687a10016080c2f180450516066c0c3840b0bc60c541d786a70e821174236936f23a6161a145c5e30bfa17fc6b9981c8407080c39a872d02b21e82132c14502963282101c00b04ca061c10142658d3e17f434b85ff2a0a097c386981c8407056400582030bfe180413280452e0e)) (q (ReplayFast.packedGroup 6 0x173a517c7812a9d28b6b508b84938322344e04a0d92124f52505c2e7158506ee0dd8a0b141a069474584d51d11283676384d51d85282e73c84d51ced06ee0dd81a1035e3fd426a8ff8837759a40dd8fc909aa3f1a4face4903423b9a21fc449087e1a5a29cc5390a7a291a15aced50569143e0ab850f0a9a5ed420786a28497092c7ff49ed85a6483c1be82311c6527ae880902303563e0247dc8fb2251275628d8ef4939b294cc0d48a583563c3a3b0d11f205e06ac7c646558db6461a0e2c731065906de5f781c5036d17365ab8c1f0aaa2dea22bc0a905f212942d4933085f30be459e8a8505f22dac2c2858101522fc461184bf177a4afc2e68457117117363aa88a31142225c9f88c530ee64b14560863318910f7652183dd0069116610a922d18310be62c085850aea11645e68b9908260be222cc5750b0a160422c87610caa173222cc5810b0a11643b0cb57168e166c45c88a7246a2d0c585972f153111662c2857508b2195625f88a5097e19543b048a5914a2db23b0c8a51621195625f875505be166c9cd88b888b302a42c08b1f16f62acc1bc898118d6305222bc58908ad083e263822d041d02a60548459043a16045ab8bcd16f615540238c1e88b302a410e858508b22ee45f58b650caa4b9c60546558b3222e4450888d2886011c62a4459a5ce19542c085850aea011c22c8b47177615545b644598b6a19442cc88b91142229c446923508b24bec3b094432b751d865c48b6711a62afa22cc6510b3222e445392351142223445186b708b23aaca2186cf122e2d0a32ac5850aea2e640238bed25ce2d343b08bc70982166409292ef114220ec44689e916e60b9c1b596930f120c32290c7571b7a4b82054c5810152306c2c28ba50d6e308c5e689cd183e2dec1b988611216242445d888d115214842d285f109125becbb94521984628c451685b50bfa2fdc9d096f70a42385409185d920a6451432a8f6e939b16040548c2316f62734483884b163e2746b978ab2939b306c36683732f9e2fdc58f8a51182a2604559471b86e6166cb75816b08261c6c9b047e78dc24d7ca5c83e32fae131c52146858ec258d2054c5850aea02a44ea45ff939a22e2054c0a916da5c645cc40a98d0a17fc2cd88b923e224343f38b8706e6330c62589d118aa1d6c3a680a905c22ce24e8c35113ae2ce4715863f0eaa274462047e78b3622e48f8890d114e48d4b9d889f17121ddc1a889d716221e8c31f87550eae27445c045ff88262dcc0b5859b0bfd1a1620982f90d0a2e1c5b2939d2d811a1620982f90d9a2aa42cd8bbf0d0a4c2c3b3876316aa1f9c5b142f996e62d340b582f893af0d443d349d58b0a2fc45de8b8d02d62cf417095fd1581274620983b51312526c2c48489266127368f8890d2f2927164c48c488d0b22e48f8890d0d091f9e3f385a5094e12841f18947057102a625f80a92615263645087710e2525e6367891692d33bfc661493d8b3a330a49bc59b1cd9245e13893c30e46295222cc4590b32303247dd321038122d612692810691223eb7c81c08ad304dc8944007800e15a2444c00728ad0c26003830890f7001c7214879800e3a8243ac0071c8d0c860038320907f001cb154275800e09d2416c00713ad206e00391ae8883001c220471f800e1c7a405c0072ac901a600380688c3f001c30f4807800e297a400c00724e91f5e0038f928137001c04d47cf800e31fa18ec00706391eee00389788f53001cb45478f800e53123a3c00716a51d0e00395d28e83001c910473b800e572a39cc0072aad043e003810e8e6b001ca9f4311800e0c42396c0072b251c2600394dc8a13001c2844707800e51ba358c00729d11aa600394768d4f001ca2c469f800e51d2199c0070665028e00380a2820f001c0834697800e1ac2343c0070e8d1a16366973b23322d9a313c27125f10f4e5a78b74873f0e7c1e946078d9a1b4462546038d3a1a943834429805a00cc21488fc8c0320ac62a45ffa79a156a2fec45309f9116622c8c1e8beb04e47e2455f8d821c2a2a7c37306f62b6227ecc0f0b32308a258c2d33035125e45a934488bb152c5104459971230345b3937b1601114e2cd971a888b1114b3581af0356397a222d37520a10e362218b8486ab2c0c1b78b8a868f1edc56541b797de06dc58c91831e810d0e3ad878e838b06c458c4015802a0d0c0de81b1038a39a21a1c0151a7a3f2c0dc8e8c802b0d0c1a380151f7d0d1e0d281af1cdd0d0e69e902a866b1cc439c404987e2012218ac36719d90a9e76e8ed68517165c2af42658b224bca124c6d50f75090636a8e7e846f014c6c642278ea62632107c419054d02362bb808c840757ac41641b7834a06da079c0ab01e507fe17388fa80d7050403541978b264e0a0c0c737066905660a78ea682271b8c11340f181524eb2074c03b20e1037e8ed8d92817b1d4c79540a98d0e1a12046c75110e901e63b4888e80d7090c1a340118ea2357a005c2491a5d001e003808d00ea01c40088551011a01e4035801100160c541d780a9135e48dc0bb9222811b05640358c510022002c18a83af250a063c91b404988660364ab8926b092d00460ee800b800e0c541d785fd0bfe180c046807300ae016477e800b188e342c525820f19fd002e046800700e201cc03a800b0bfa17fc3018049147200442e2820b0aa2) (q (ReplayFast.packedGroup 6 0x3b320d6c05700aa399c54181ad035f4e6472541ad85ea06463fe863c829f0fdc0a787dc82ab1b6c8e24147a6da01148c940cd8d465ed204fc09f203203347bc81471fb606d40d64147813e05e480c41018a52011467540ef880633a43188e6a819b05e40c58f0d019a051c07740cd819a03be1ca90b8819f14cc321839e819b062c7868fdb01f20554869833702021fdc42380cd07ce102c206840521aa511c86e92d5262a14cc17f84e327f503367ed81010fde21940aa90d301de054c02a80cf0116033486481911ae6138c28189e5219d064606690c902a601540aa90d301de022c7ed81010fee211c19b818b1e1a03e486a944707e6064417f93fb09c614cc96a8dff212e0c040d6c38b217d03360a9805502aa434c077808b1fb604043fb884703163c340d690d5019a04dc17f819180164c54832825f21b903360d68fdb09c643540a9805502aa434c077808b047a04043fa880f066e062c78680f9007606bc280850b219e014490b80cd21b2135429992d504be37fc832909700160bd4a8e82ff0c0a304c09840cd88da06440668ea8835f435406790db035e01b42db90d9088e527c1e18031237906be3ba87a322ce0ae20d6c15300aa055486980ef0116033c07d8d728203062c78680f902aa434c0a980cf0236064c86c9001280a101408090d482ab062c7868153019e05e47ed80f9072a42e40a3818f0326384486c84351a5a1f943f9811b280a400486a840702033e4407dc0450aa103360668e1081ab10346ff40cf83ba406404fc1cd013e39347bc81ab21b611b486980cf035e2c6407d90d9225a03540e98e11101210d4b9540fb813e07340c38e4081ab027c0e681831c81033e1f58f46813f035404f90db034a3f6c0bf8f0d21aa436c2df81cd030e43642f684d517a5027e06a90d501f63f6c2a080d521aa027c28590cf23963c3401d80cf07da014458c8101250d033e06e80cf21a611b47544101813e141c28681011aaa055485c87f904a2336c86e952d0d621a1c096955a82ab04046aa831d132e425c11f824520ca437430b94ce81f7035404f850b219e143408081a103463aa485f95a7035a03ec8e58f0c81f7068475490d502aa172407d4155a1aa2c640aa80fa835b42e411e87f904a2336c0f38ba9055a0c9486e862f29c5055606e803b30f1027e04f90d308da035486a809f21a6140418c810102660554786813906463aa406781a1035a3f6c85f83250ff208442a0c5c5030e4362280c3ed08ce433a108c03b16324a1a04fc319020204cc0aa813901aa435458c85c907ee027c01680330a020c8c75481ad217e0c943fc82108a0343541fb85c901ba055485c83191e1a00ec03f8085010e2c646aa80c908ee433c8ae80510a020aa419487bb0422094466d90dd2a5a184c52386788a03433c028915d050e43541fb8085010e0bfc84b87f90fba45f440b86eb043e278c955906512c219ec30c86132c59027e080813300fe04e402a8501217e068c0d68fdb1d52027caf693212e0a00d2280c0d521aa0fdc2e481010266055418c813916320c9484b87f9009e084606e8ecb1e19040606a90d500aa2c640e68031005203d408081091e1a3f6c01d81a103463aa485f81af08f611b423b90d3219e172402882112802150409b8327064a14043fc85f301521bac8be45419e1a43546aa808700fe032415682ab0ff255144da94468a0304040188d550e0e2f4c03694470eae55ec3d34211a1aa0fdc0808f0d01ea00c46aa84e30a1a1694946870723f2511c61a85410eae623206acb1902ae2c9c59980d5217e42e4aa5952b0a0225b4a938fdb005e042c0808327064a068478687f91d5200ec6aa846d08ee434c86789490fea54c4832820b042234648ff41af81ba03ee23690d281ab2c9c85f8b3302ae436c0d781a51d523f6c08492dd27c250cc19291cb0b82384406a80fa8b8306148bc968e81f73c343fc90db217200ec86780511632354c6a785c103a64a1c07d83ef07d2419486e95d9219117060d28fdb035e3aa42e090d306fa5be2599cb27217e5004b3385011fb6069486d4b27834606c47ed954b21b52c660a5813f028a42e47bc8f0d0202582a581d24d18292bfe04d86c12be52bee76d8f309587172487c4a938b8216fc87844b78dc247dc34b91f3259d0e6638285f284c314ec3ba8ac3119e1cbcc3687a704c21c3c25a84b7128d09861cc853b15861e9c1308775119e1cbcc3689d706b2115c53d8a92873314ec56187a707322b0ca4b49c5938a2fc256cd1cb0e3e0672565cbf119862f92561c5a50cde2b0c33881d70a765d9a561c53b0b4a11023e1cd9d0f8652cc338921d016e05723e1d4b30cce16143e14aa78b0a2922549c7a7073217ca373c6e70f89002626b800895073a7c1838e6694fb14ec2d385ec94eb4f9c6184789861a1e2427a4685824a1a12532c0290271297e3b68fe092b716644ad4a5b8e0e4a0a528d2e70b52029c5254a4f894a16a42f74a4d8a76029a525c4570bd9291e958880a8c47115c2f5444180aa4af221ccd190eae188c93396a4875f10b41d7957508721044243908508f9107e24e86c3083e533428a8441260e16ac8f14a3d8eae382c37948c58f62231251dc16b097e166cbbd4a398a3e15dc2e74a31897e163470748dd89ca2372448c2710ed2085cbed45cfa3e21f4444894e5242a) (ReplayFast.packedGroup 6 0x25c2013c6cd0ca5008601289590daa01bc02c876506f61f0448389b91096242c011828f094a29dc24d89d90d6e077401087b700e2015c013805300aa01d448b8a330b0216845ec8cb302321d1439b83c313fe0e14145833106a21532039c28f094a008a037c0250b3600942ce858900460774010805300aa28142c082930231008e5208059004a008c1778a6d0da2008402b80552ffe27fc25e851f18ca26441a88d6680b3008450d403f8b1a0c4c2e540238042286c012802300421d942c4806d096e01c414793a30912014c02a803f1f5e069c0df917b0ba5008e010806d096e01c414793a3004a16548a9402180e2016402a80750042144c01184fb0046290402c80550042144c28e8025051e1224519858d00de0bbc53689af1d0501be011805900aa0084bfe851280470154010805303ba0702010c02103ba290401181cd0b120a3c244806f121a1f442e885ab243a07c2037ca41004a58349128991062229b2011c02103ba014c039807100ea0a3c03784b92e2a470402a81a88043133401080230b5605ca266c05300aa3f1220cd1890f710c4602c80570dc257da177c6e100b2015c9d342bb83fa2f2a149c28f093615d450d89d922f25d545194025804a2a2c0ee80590046008402980550b5227740b98012804b2a2c1478025093a016402989dd0b0e0a4a012c05900a6277497386e52ff601c40378023004e01cc03a97ff099a106401290c3057500963d98023004a1dc468c87570f8a0cd418882ee883301d4039867705775ffc02c8057148229b450d89ff0a3e47d2149c05900a627744d7805900a62774011802100aa05cc14f428f851e0a4c48e84190576064c48e42bb80a601542808fc48527015402981dd1f8a0704038806f00e601d42d091c0851f0a3c02c805308fe0aec149807100de015c029805500e601d437285af0b62261428391c1001e3fc41c48381013e14442458ba112ee13f449d451180ae014c02a8a0712fa251427ec1250c8d0aee038806f00aa01cc03a89ad08321b942d785b1130a28a450891c10e2e261a149c5a908310a4615f809e851f1444029803f00b2015c02a9777057625641478291037e3dd2147c05300b25ddc2128a330f5e0aec4ac8411243a276420c8589007e015c6ba90a105260a3c49786bf0d2647c427e451180a6016436d83891a8113f64ec84fd1465141e02c80531875141602b805326a514060118021117913f645c89fe89f7264c2a844f18d8a5ada263c773219512de25b89f70a46278225bd7b10a3e2852246c4c30f6a1dd468c44458eb652d44304441a05e3f940d2911e8407598c7bf81ab033e3f720a0c77f0dc247dc9ec969f04b2103c0a0853d088a376c045928f08fa0394491414184065d440ab93d92bea1b849ec91f704b2080cba8815708821e5c246820523560502246c47d0d561e3a101d3d904060114afa420389f6131c39e91f70efe1b84b4f844100fe057c101847d08fe1a6c521822d0145080e956873d27b247dc4fd848d29a61bfc10182a98b0e4a1408c42038e6a0aa4101448d8e7a1cbc9ec91f70dc25a046a5841b0d8a121c34b82a9096d111622093d9081e47dc12c877f0dc25a7c29d93030a7a4f5c6ed808b08fa11fcad1869b018a26c4a44872f0c4911069ec91f704b21dfc370969f27f2144407f84c70a7a398221ad3d923ee0964220812d1bb61f9a20fc0eb01711006170894087df0b8450543ed87c64d221f0c7552d590eee36a97ce873f15f49b24391909e242ca0743478b1a228c485897b0aad0ace2198bf48517111426990371d72069c7cb4277815217aa122c14b047f036c6b8422f984613f445c4211a0463f7c0d29100835f0d1c43641ad9cea40ba0d4c38b001d0646817925f1fc905d691e975e8283296c282937c824f03b420f85b281ff481411740f38f6a107a060c783245608c48ae86e323be09dc1f080c1169604bc9f1406b88260a2a01fc03f00d63ab2069c3bb023501ae1ca8e91007e3ab402a8e67070e06a4759403f80ae01547338a83007e034c03581911c9501ae02a8e6700d606240be8e91033e39f2035cdc9007200fc02c8ebd004e01ac07980ff07de0fa47678ebb287606b474c40ff81a6015c02a8a831d3e090c7338141064654a2035c0d3007e015c02a8a831cce05040ba8e7d01fe049c3ff8847236201aa069c02500e606bc1058e9880d706d404f83911d6500fe02a8e6700b23af4038807509c613bc2788ec51d9a619c01f80551cce016475e84ef1d8a138c02b8a831d3e090c0a0807100ea08fc422854d0f0a0d2201fc0551cce016475e84ef1d8a138cbfc821100d6015419b8057004e1e143bb833127321cc472587a105ea00fc74c943b1d7501ae10880d300aa399c02c8ebd09de3b1427180571d3e084411f884500d61e14bfc423f80b23af476083eb00ae015454189131cce13c476684ef1d8a3a7c12181410646252490b8e910bbe25f4248848d130e10044bb40d380aa399c02c8ebd09de3b142718ec12ff2016475e83eb00aa015c19b832b1cce3a7c121814106461e1403588451222034c90b403f9d82015402b83370656399c02c8ebd1d3e090c0a08323007e08fc03588452b2e034e4a480d307223a4211fc055066e015c19881af05663a620d7c2f5035d084602c8ebd00aa399c2778ec500ea01c427184f130ce)))) (q (q (ReplayFast.packedGroup 6 0xbbc0ae858107aa162429589e724fe3f0426e87c12616242c5758b7b2c7e3052295cc490072308a275c87b230d13a61a8877705ae0b4c16c88250f4e1f140ab804517a225fc41444dd962a2db40fb8ade892b346434c861c88df279c21ec8f51625105e7ff8f372202002c847411782da045a149c2930a521e9a181c3031cb910161bc836b16250e76498839c87fb439c88c878b2241071639481c486ab153c1aa43f18cd61e9a1eacbdd16e62c5c1fe8aaa87931db492c43b386fe19d21d3c46f0f1d0e8e0ad85fa873b427c4988f87060e43821b1c775008a1e8a182c0a90bd90bde2be8ab485972f8ca15428b84fe176a136c6eb1a9503ee13685e902be03ea04dc6a5013509b620585e91f21098e12780db0a550556225840501d6055457f91c4844f098c14541fb881650da0b6d52317e5045e9d5856d16824a1488d41158596575c61340d98cb61d1a056d0b3145902366f38dc9034e37ea033c1190152057201cc605002200e43618067095e161420d96712436259cbbb920f2a19019e0088039011a019c5f8408d964a2dfc55b826f1c61019e59e8b8d05b62b0201ccb8d167a315c008860517e22cbc56082e1085a09bcb81826f03fa1ad417088b7103220c4307860b2f660bf4544864d0c9e045c01c4017882a105c00b401180222ef201cc26f05c207f435e84bf0ea61f643f2806700720a1440e8819106625448c682f7291a1e1c1828c84807300e4058406784de0b840fe86bd0ea6268441a816d016100e6048841706c500465f884bf00ce2cf43a983b50af602342da8ac103fa18cc4f79783002222fc01c80ad110e0fc45c68a8905c2089c6e584eb1fcd023656081fd0d76023461b406780ce2ef2057c5992f81019e5f889890b322fc42bd8b3d0ea6104c033848903f61bac25f84e90a3a26242c480af09ba5ec2057c7af097e27c44c4857b09d21d4c209806701b2122c1fb8d6d116e481c8b688bf110e27cc1f883b5022a024446088210912162421e85f70a6a224c44a886524d202bc0fe874b04da216416f82e3073a0f541d18017143e29c44ae920513290e766b688b70d6a0e72136cd6d0a6a226c45b86b50dd61c744d4826d0ede0e7636595bf04f6521a136c51d0672569426e8a44847b169438b94b883f72fc45de84bf167a1d4c209857b13e226246b684e900ce22fc1fb85bd110e0fc40fd855d113216641d941fb967a35b445f888713e215ec25f875307e22624274841300ce16f41fb80d9007207ec544853683f72cf46b689f1116e481c8b6857b097e262427484130ea6019c2de83f701b207eca8387eb10fe12520fdc7af0bee12fc20983b50d7627c44c48b3d0ea615ec0338d6d116e22fc27483f70b7a221c903916d012227cc08a81fb047a162406c80390c0a084c24a887704da1f4c36483a72d3a1ff2136c23d0426017c13680172d3a0e741e487fd83ba400a2aec0d910d2125226ec1dd00410fc625f857b076a27cc0a484dc86c712fc13782e113420d8c4278851112e47c48b784d90ab90f4e036858f0b260f4a159c3f105651076b97837308391fde5c39603008e16bc5be8b7b0f5e2e1c2808b810ee246ecb7f838916864b9c9548b7916da130446f88a11cca2c422afc6670abd0ad628384a9018a210c8dc82b48feb05940e681a124f6068c759937d08da06b23f3c5af23f51a4e6f786928fbb135477747d18b1203fc5a047c58e5256b23ddd3b90ab6104c5cc47b986e607823d0c1f1155d142e2d9850b2eed016602c901d203616f48104107820e047a3c7c0e7100d1d1e3ab8773104a4cfc66788cf2c8e4d241ab90cc8cc3177c25843db87b64f6433081d70e2e1cf625292608e6b077c38785f305b20b5c08c471fadd61c941b99392886b0f8c2d28717086a144a38bc5a502830f8c0a047118d4a1a7407380a28d630b6428346abac72550426597628d271b54bd346878e0e1ac213bc2e706b90086010827681830084060467780422a9a311c0210c45198e0108a4a8ca70084528463d80422b6217cc02105f10f7601083dc8c6300844e64539804214e2054c0210151115e010845688530084214462f8042352230cc0211019185e01086628a7f008429f45eb80422fa2259c0210965177e0108a788ba7008438f42cf80420b3a2e0c0211e11075e01081d683bf00840ef45b78042274a2a0c021123514f60108a808a67008463145298042288a03ec02100f914460108c008a0f00845ef450580421c42280c02116c113f6010874689f700845a544cd80422cc2263c02116511086010842084a7008412944ab804212aa0f5c02103d512e60108a7e896f008453d4313804229ba188c02112290bbe0108a6885270084531428f80422972145c021243107c60108a56837f0084529415d8042292208cc02102b9022e010890480eb00845214073804223f201ac021006901c6010808a80df00844a3405995262b0c87a405780ae445c2e4911080af16fc887405380a63eba02acafb1df1014e7b285c91f51009689a902e80471b6c21284868043015c010802303ba0094029805500de141442a89ad02ca0dcc49288e1246a243c02c406f80ae0084012806f06ce0df403989ad130e080462a84c714c2330c483884b2532249202cc02500b21d9403787bc80af009402c876500de1b343dc8907109626e4012892f2e5e) (ReplayFast.packedGroup 6 0xec768949327de051c06588492391026e0248cdb06461bfc04f80ed00ca21ec233925b0a0e04ec093809b29262b5c84d81472a510566be18ead064a0a320a3cdc722560fa489c40ef813e26fc74d81870332066c0ac83451bd237d442088b50fe2604cb4b8afa814b012404f80ed2bf21bac1a882ff0f0a146c02281471f2235cc2a480a5042604ec0ad81570d361a7436188fb2d7a3b9417c86a7063e03bc23b87f910be191cbe180f728c90c7e04f89ab2a1a54849908df51d4a1fe418f8fdf2046067c7c0431f9dc254a445a90311da6067c3fd42f98e1e0834233846d1cb65f0c7e2892b030646940ed9528857316d4024806506a2197436b897f0e1e5c842628c4308ce4dbc3e8858705534a148ab415d8b6a01241a8815d0cba325436b897f2b6e1c3cb9084c518860ffc2348045028e3e4475181bb88ce4dbc154415d825216d4afc804900ca0bfc3c2917f02561eb493f89e702ba2e0454d8b850d7a09ac3b1859527a2242c44b881f11aa182c8b78e970c7e10bc38789d72c0e2db425680451f2235cc052415d91d209c4427884d246a225c40f88c9121e05740dd8c3d0b2a330a0ddc8330b6a06ec3b18cc312a2162496084bb052710949b741bb8ea60b845338abb0d7a07f4bf4985082bb4bac535412b971a314c6248ac106de1ec447482e1130221340228bf107c2303a094d5f90092019437583510eee04a432e86d72b6e310c28e8af5160a2b8c56f857d198e16443b2888482532b1cafc80650f0a2b6c57a895312ae2be45828a8f0da21d8c2ca89e72fd61f02051c351014a1e9c02480a3054e0ae4096925b146d028e05295f90426012492d83510f4e23b419a8049073603b41438507014604a4bb6835105fe01945a0812b0332105a095c5bb17a6004c0dd91cb13ea3bda094c17f030e058c192812902562e7c70684fc82571334684936e814b57e4109804906a21ddc0768065050e146c022907d052601fc09d815b014604ac0c3815d23fa0f940528331046a008c70640a581da0bac17684fb014a13f20aec0ed0b6621ec2b38171302e1a7c175827882570a1c07680a306a201241cd851b008a41f4afc82ff00ca1bac3c280130b6621ec0938ed5302e026c1e584671902158434f831f1cb62b5c0ed86f51ca639c40ae92e507d2371495c8fc3036604aa051c6db01450a4e024851b24b601c20aec6f5116a394a095c3bf1ea102462ca919880cb01942db806503be4a4c1c780490f4e146c9738f9080cb1dc490585af0dd61fdc095857500ca1dc4905858925260d9cb7f8501233e02449428a7d02ba505c1498baf168e24845cc4293960615ec209894b0bee1aec5a68ae30d1623120aecba10af62f1a048d6ff233e2bac5ab929d109a20ec0488bf706ea11649c6412b8ee2482c095815d0b622fda0aec12b00ca1dc4905858902d605749ed885123e2156c0488413174105768cf809115d104ae032877124161624b7f919f02561dc4905858925260d9cb7f919f02ba505c4a5891f04e20fba0aed6ff233e2bac5ab81250ee2482c2c4929306ce09c494e83750792213410a8713245a297c60c412b968e2b7c9bd8ba481231dc42d8920a80cb4aa4024c04907124a4a024c2d7072e0b64076815d07260be40958049024e1452024c065072e0b640ae82d707260be416980ed0092574414987a702ae497438483d50712061c42a404980ca04ac1cb82d902ba0b5c1c982f905a6012416a86b1098a1a8c3d3860325662f44203858712fe1eac11c821300f607cc1888389072e04dc94a407b8e62339a024c389010e0b5c26e807b07960b4c0ae839700ca06bc09586eb0336061c8848e1f08823f94817911301221fd402444dd84164b8c01983c30f55116e3d88e2880130524004444b86e628ea1bac3751121027623d809c81371a7404d421d843a194a1eac6ad0e2105060a094b884b34f648fb825907c6050428983250dc2121c15682330efe4a6c03f951e873b1cfc894411d8f6204721ccc41b08b5034606890c682a3157c74341178f5e1f2204ec0e5100101a603a863880cb0b64169815d0256045c0a8922d00ca03b403480b9287a20b4016809d2e0e5dda034d07f0896470c36180ed0db652cc649806907521a7a0a8ce63234200ac4aa80b8822f019408b8397025605740ce813507120b641698151264219f20a8d6c900ca045c1c98397025605740ce813507120b6416b82f905a64a140b880c91441045e1c48065072e0b6416b815d07260be409582d302a2056c67586b105262f4426286a312fe05fc0ca951b0ae24684942839d1c022d145a48acd160e2cfc5a881f70b222e82032c39705b20b5c0ae839305f20b4c3d38705137e2b44333866f0e02141c37d812b071223b4076806502c6028c2a5816d002901961c4817f032a019408b42f982320be41cc87a682570e4c16b82d90a7e03b41cb87a70df6141c380812b030605fc0c3816322f218f2095c3d505ae0b6429f87a70e021bec07682d3072e04ac051801482570e5c1ea82d902ba0b5c29f95b705a61e9cba187010e0a141c37d83350eea4b146fb826101da200442a85ab0256170428543d585a605741c242ef930230f20aec38906a20e5c3bb95f901da0b5c16982d9057a13a431f86fb0a0e1c14380866f0cba2464958812d02ae0714a90951124720c2420884eb0cee)) (q (ReplayFast.packedGroup 6 0x47dc1f185a5041d16fe6278a9f170916f62c68c370b26303a2c6c5950b3a2ff22b8c7072c7115b60928b6a81df1b3407786f08ad3539ca4a88d0822f1d6c08b45618c7e5aba1a5d119223e16fc81742c985920d2a2afc4bd0ea2116a210c4250dd2108229fc53f30a1157647f91f68ab71d8c31492a72421153e170837306bd14fe0fe86bd0ea609bc170884f109a225c40f883322de4b0cbd9807705fa0fd41268c848a6f0db494c9173116514d62fc86d114a9145e31f811c8a2b1d3ca57860a87df1ebc1f7451382b657ba285d55319fa19e2283d0fb21fe135478a450583163cda11ac2352dce3094895450182d6166c44f923d0f7513f67098e1721d50e3631f8645071913ee5178b84871b0e3456d44eda7c20c640ce4083aaea0f0c6e680831ad505763b284bd09d1051e0ae814689d700bc014810f00e513a63aa932689bf0dcc0b58a0289bb1d7c260967b015d136e8ca93be899f077418244cd83ba31ca259c74f05c2256a22cd5410bd9070e0e18cc920b5070e0e181b11ec9115e0df95dc882f0b843a788e687ff481c26080af0d1a21621f7c2e706d61304b9e80af0982595a010c6eb004108b6116803487d30de41b98b3e85e3000428c40f18e9e1d6c3d6858d097e349407882f087cb08045af40f18e421c8c07843d58356375a1e5c42511110f261b58684878f15545cc43bf8562231c06a84ec843b077410e43bb8a76198a1ccc5a5086a47dc1f187172dde11fc289946b0c450ba64ef904a827b04f4174438f88ae17ca12fc25f00e10d6625285b285d3013401d92da83230c540c84251834e3a6208bc4bf0b1a15dc9aa88f311021d34bd88555143a4aec08b84df04a20b841749464868b375417a8e04863f0bacb8842f98f064ff419742ef87320f0a13ec98504fa022215cd1e51e1e3152147cc3730522ef2146c94f1509096e024839a80af015c8139025205508be0728ff281b314ec2f28581149a17f42c285d70a86151428e80d9181e2fc45de828d045e4c8c4508c49111a1d5c4f48b6b0eee096c6db8a470381036606c853b0b0229342fe8585051e2e842ff8bc681b314ec2c08a4d0bfa150c2a280d906e6279c0df828d16f1036629d8581149a17f42c285430a8a14746078bf1177a0a3411793230d6e06fc4518c49160a2b0406c826b0da6314a147c6cd0a76160452685fd0b0a15d4a0b88e32f9e05ac48391ef25de2db2146c5e50bae178c787879d24a6175c2c285e50a7615140c385690bae17942f18f0f0f3a505c52692bf0aea150c2a2828d0c6261c40b58adb25de104c54d8cf911450a3610388a7246a0a343188b052f522e32146c6cd24a6238a142c0a90be508d611a96e6837715d40ef8d4d0aea05640ef80492ed20a3c1cd806500c609842a286db056a0e120acc1df04c20d641ab81bb096e55dc0ac423589aa52120e5c7ad0ece334c8cc41bb86b212dc39a415d8bae580c28e87c3037616040ae8c2317e22ef49918c6b189105762c081bb0bc6175c2a185450a3a1f0c1308c6b0396505c282863f0cba057432a823517c9057631f865d0caa057411ad1eb0da2344c49197b683972fdc5d08bc72646300a0ddc5d72c0609842c085fc82bb306461e9323176905662f9814780c6115a095c3a30e5a5902094c36d12d1049ebd980b1050903ee3df8907109633348f8871e81df12248e740df8176072a052c5b322ad028e17083e081375cd456d408b8d9a1d94429406386a2019402495f90146018c06f8367014a026c0ef8ac704c20d9c28e80ed0eee03ec91a8b1101de5dfc10a82dd06621aa4b1c870f005e35fc04540fb921e2cf41dd8b1c81df5dfcbd493db0e4a1c7407d80ef099e2c8207dc4cf161903be1dd859d12120a6444681b309e9026e06f8367014a028c03180490a36147404d806506a21ddc5928ac5161e011458d907d07761d942ce8909120e2234425977f1aca1c9416e84f5066206ccafd40df8092018c28d8351073601140ef8f90814b018c024851b06a2029431f870f2e42131406f804501f6152407781570dae25fc6218469037503be1a88777014a18fc051809b01be2f4c031807b00925c8428d95f900ca15248c98d7302ae276c1098331046a548401983c707ca50240778b7d02ae396cafc8785024e2a345768aef15ce5fac49e412791d21b5491a890f0c1a5f3c2c48cc317f503be5bf8bff187e30bc7228af281bf029431f8049292d029605180632bf2012403280a504c2037c32e8c9501161c3a06fc0df15822ac47e0812681bf037c5c08b8d15b62de430592a70775037e3d882e130a252345ee8c3d1d26300a052c0a3013657e46148b7d30a22ad2031c0a32bf2012403283512c5e1e9cadb87490c7e16dc1cd8367014a098403180df02562c1206fc0ef1f82049c06f82ef170903be5588c0313022de206fc12701be2bd40778b8081bf260430580df15b5049e5478a9b01df16740fb40638f8609840328ac7167a2cd454b8063163a2cb435e860901bf4a9c3e640a586a201243d385b707360d9c051809b2bf22c8c6148ab513022df2051c6dd09b60df4afc804906a25c742db80df0e1e275c46398450409026e024809f0252057415c85b501da57e4375835105fe1e1405287a71bee19c42db839b01de1bfc37c80a30f1e0c8c0ac8cdb0136119c28b8325239604b442f84b30a0e) (q (ReplayFast.packedGroup 6 0x89c11a409d8eee333c3ab8fb512320d8c4144093872e0e241c9809d04b6024c06680c3057a02b45c385890d9a5e5448588bb16fa2a6cbba86b916da1bdc24481ad004a0114a0140ad872e0e241c9809d04b6024c0618589057a279c1688b870d9a2a6c5888aa90d720aa45c292250ab6242c5c088bb1479027604980c30b120af404e89e705a62e1c4f38b892e76242c45d86cd15362aa435c80ad0de5027604980c307260e2415e809d17122e1c54d875b0d723c0c31f82f107f902762c4839705a62b6c36a93cb1216209c15e8b8916fa2a6c1358297017605b41fe87050359024e061809304020dcc2c4839307120e5c15e90e7205e0e449f488bb120e212c0e882d50d9a02740b68191223205943c583610d061f2a04ec6eb21ce052c6bc82bd090a027485086b3009e090c37b86f3216603741fc863f043e204c3ea898b145e299a16ac2bd0b120e241cb8373205e074405882e104832ce41698ac683a30dcc1c8882704e246140d08ede81634fa4483884b04820d741378abd05a62a3a049c0c30b12024c55f8b3b05c2107412086cd16020b4c62a409387260e241cb80c304b6024c0588abd03a20b8454b41d18b120dcc1c888bb057a1ee43668e03120e0594425929503220d7407286830dee1bcc244863f035a01ec022952b26fa506c1508f9881632ad4049c39707120e4c12d80c30b120dcc1c88d75205e439c06682bd04de14dc0588b2303a2024a058c26f06e60e4440f972f083a4b0c91a86cd121e0b52049c8bb103e1eb4a8b884124d22ce436686b92eea58cc04980b085ab1b7c6678c4085531ddc2218b712d064ac430b42a7808a1e9a066c389019a0aa49e080cd07120e5c31e40cd818603341c4923b07260e5c15e82d3233a1b9c47582d50f0a1174242830312da374409b854b0272021c01780f5241a48a498883fd03460a9a16acb6515321ae45a187b124ee2c2c5b18b550e9e191436588dd21650aa6ae496ff05b20e5c22e8d470192299494a416d9442552c0c840cd871248ec1c98397019a30d412d919f055230c2066c0c307120e5c06682d3233a23ac8cf8b6718aa2e241b58eeb035a11b422e40cd819a05b40248b8882db0e240b640cd871203340b6d38902d90aa67758c8b0a421e9a0b6cc550c722afa066d23b00925724b7f8c0d189e2c041ba8b6681870e249da80c3055203341cb816d2a820b520b6c38902d908963a2822485ab061c2dd42a79fa63f7c7748fe51fa2090c1809838819b03340618389072e070c9f081b0819b0e241cb80cd02ae070a066c06d07260cd447683970712030c06682a70a96070a153c3930f4e0e5c1c4825b2c5e1d5c4b096831e7903361cb83890726096c00a80cd0eee121419640cd8712030cbb68c6f1682447a061c389019a030c0b6c397036103363468389072e033416a800102da0104153915685ab0e5c1c485bb054f061c0d840cd8d1a0e4c1c4839705a603342dd8add069612b40d782d5025a0be2066c2a705ae0b640248389072e03340ab81b6819b14a45e895f5019912b6256858685530e241cb81c2854f0e241cb81c301860b5c0248397030e16ec0ab85110441030e3468389072e030c1c982a700d905b6bbe85651839057e0ee815f0a9205e40ee8519081e1be41c583950326063c262816d2a460aa237cc38b03ba0e5428c8f912756103c262819302f205b236fcc4b1986315a263c6bd098d1b4e2d98b411e1d1af64cc84370862378235dcdf508da076a358cb8f00d91ab62d285ee8d4f1eb42c883e11591075e0eb866287e307540ec807084bf1e9c6fb83f104bd1a9619a840f00f51a8e3708b348387070c3b0469ba04e1f74814468d884a14c2052cb41014919f64df867d030e37a233ecadd20a6068496646759d8a17247604671948a250c1b889a48cab0394150825501fe5482329c4b7241d13a625e87650b3a13a220cc6cd291e122c31f87a50831157e2fb855e8b4f14ec0ee85a70609071e428880323e2213444689e929ca17140e34647897e163c480417582ea23e20e3c1250b26071a124c249157d18f679e863d03224b74510463d9e7a57740729865252910461c4809e849318e45808c59049230342ce86cf167610745c442498d9e1ae45c48b3b083a16542cd8249186a307c20897b88c732e245f6863d0efa18e4bf28c3516760b6cb798c1e8c7b18f43bc86eb1cf518f65c48b0104d60afc35c86eb16ce39ec1b486df04ed18e61c4809f057e2c02319c3892fc918a6509861d9b2e06d47dc45cd8b9a2f32307c39b0f4e1e8c20692728c1b0afc5594609a0ae5cfc88e4603911e44a222ec45d0321003e0c893fb001d0e666e08ff486131a7434d869908860c24a36420f841e0e622f4c0492acd179625e8b9887d30bfc1f4456d8b4a133a097c031005204bc53945658b1e30ca269c56d181d131e7d28a2b1f290aa65a082a888832cac61b42a989fe0aa21eac1dd071d03fe21a80fe863b2e1c1738b6485d71ed418e424b9bb2092c0d283d4849737940cf8dec844b0bac9b7842b0972159426341bd837a089488384d51e2d089626b84d31e3506f663691148363110412581b1037a3f3203ad50d044a0384038822b2a72025c099823700ea1e841ee45db85d65a6a123c24d048e419a2e0cb1116762c5c2aa8b0a87c7152c504976c847b1df45f0420f847a) (ReplayFast.packedGroup 6 0x315c2ce83d109ea13dc60d851d079a168471583e318963dcc336866b03ad02c60238600815b302c9c48771170e2d941b5831d18625b3c60d816b038e0e0491f8afc815331541bf882a800f009405680070d860b4c16c8397004a12bc26685850be659cc06486c30db652ccbf3921b08e20e9432c964e80934f1c629400785a60e2401297e52eca001c5828b8d04e22ef45f88c2306de4592003c3970712012401280070152030c06385892eca0b4c02480b115b62db45b98b7b16ee5cb2058c2d3009202c46068b01019b1d940fb40b185c20b4c4f386eb0161031e25285f10a1e06da061c025015b14e41cb873c81530e2401297e507260b4c0248397167602a429c846f07fa1c1493040a987120094bf286eb04822cf458b8b1d16222c5436a83711cb25d9458f4007804a061c0bf80070a720b4caa095dd07120e5c510400787120094bf2839305a60b5c1cb85ed0be61c1425b84b502c6001c3da83591c1a466c0969229078606bc6ac83fd194e06f470d8d1a800f00941cb85ed07260b5c2f984b702c612d437e87030e0a0e24bf282d3057a1d0c2e9859f000e152c1348fab04f20a6c01981c50786568405483fd015a279c5488af715ca2b84791843c815b0dec1b78b13153a2dbc5c18f2317e102a6169804907122cec1aa81bd20da20545ed409d978a5d4c1b240798eca2d5203ac53b015249f2008cbf900223012039c53b0b4a0c12030cccf1805017e2608c6480bb1bac644405b84a23daa02cc14909ae046c3f7886501a60fcc0674057804a0e6a028c6751d2100f6a5e97e0806f1294356400996824f0409b400584fe41d2001c003009e42c2001c2c700060ab404e400380e60024163803d06360ca43e3800329ce0144118803700090146163831900a228d44b9805713790146026804f00a201645c2899f13461b44260807880b30dcc7f189bb02d6258a002c2c700060c6401e831b29ce0ca43e382ff00e6030c1638003063200f418d94e706521f1c17f8073001208c4098800506e628d44b9805782d63c0201bc0e31f32530a001d4e700e6015c163803d06363f7432a8fd900c2140c7fa8329025e04b403a8ded08d23fbc1eb82ff00b601747e7827f0006038c6ff8ffd0f161bbc45a400380e600f432a80571fb20b1c18d8329025e04b403a8ded1f9e09fc7f1806108d23fbc3e3800300be00dc14394b080af0b1c030850308d211e401e831b065204bc32a80ff00ae0f7406395110359015e16380610a0611a401e831b065204bc09680750caa1f1c039805d28d6079c18f82e9006e42f402b902b20d60a2c70e4037858e140c2f8867100b2472c05680371eae0bd42e4908680c3014401e80731fd60144163831b21da0bfc8e58f270016539c83c403d80e60b1c028803d1fd6442c0df8061132e00bc086814129d90186028803d221601cc7f581bf2ada018406382c7273e3c9c87680cd28d607c40a091a320f20bd40c040cd80a2033488541bf80a20b1c9fd80cd8346410201ec073058e11a406694bd026e4fec09c937d010e02140178233235a3a5449c828729ce00f2066c47308d20b1c9af8503019a00bc74a957f29da06b638787a705710606202895e8263013c0288b850c5a26f201ec2c7273e0ba4311803c819b11cc234935f23460b1c281956d273e01cc9b9899702620ba4311808504720a1c150803d807a0b1c9cf8c6f1376259201ec5b9033600f42e48398813b0c9404e80c9005600a4213823b04b204e204ec325010201fc119802f20b101ce00496bf058d00262128531058e00241f14061926601844ba837113290186499837706d226f2004c09d058e002419496f30f6a0c6403084292eda1cbc26587d7046e01cc163831b05fe539c061c005015a3d5c0d18f00815b279c4b94005800a017c78e90e313765192039c425045615fc0394061858e4f8403f93210456061c25c403d80b601740308df9202e3d5c01e90068013013c02890a508d242a404e8425058e017c18c81811e0a15cc2b597132a820614aba90ab1c120024851409d809e0b1c34683e3064a01448528469215211e419384250f6a4dbc39784c90fae15c4405900b2156021c03f85c92b3e0274b00856f2b46066c2c090a31c1210cc4e3409d86fa4c82049cc49158207f459e407b8eee07141958363148d009604980cd171a027403d8093019a030c1c98389072e30dc0568575035a05b40df8b0508da0dbc01241bf818611d404980cd07260e2416982a118ae0cac00081572b6216ca0d6c57518b230dc1cb89c9137e0dbc58282d318ae119c8ae8c532b9a19145e09310815b024c066807b18b230dc1c48397015a303c291851922324544829818703463fda056c0c3019a024c59e85ab158230dc61182db17e1027603d8093019a0e4c1c48397057a2e3404e8c5715821ae40568b3c813b0e4c1c482d3035e439c62c8b3d067a2daa03dc093019a2e341cb83890726096c3c28093019a0af462b8a8915822cf435c80ad05fe01ec79e8b05013a0dbc474853f189102b61378b6b06d648c4873884f103e0a0417a8f21273e05fc94a407b81260334061839307120e5c3bb807b0eae0d8cb17906f02da15c464d407b87120e4c16882a9072e096c05689610f4e01ec0ab94c8815b0b441cb83890726096c0df86a5283653245f88485239605b40c887a7030e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac58042cb96da2e041da8b7282f716bc550817b07e509065ae911682f70904157806d05960f2c1c0817b0c062b721e5c7b323ba001c39b856b0d5e0e941e5831e85970b2c1bf854a8597080490442c985564c82120c2012412019428c417d9afa604c54c4153849a0b220a4c77d048100260a482ca8007015c0a994c330ea0434004817d00ae054cc3a94c3021a00249fd80f5005e0bfc0af831900065db40c78193004a3cdc7ff9101013e454c71d80a50016093406b84d5211e1f6c75783fb22b50026bb6800882fb05f4c3a8ffe89ef186c3ac44f38b420c14355923311f513ae1c48f0e89b72c7c60a860b1565135e5ee8b7312a22c5a1afc8db11b2212c48191e10e3a1d941af8b7889a71d3c588404d809e01347ba422d845a46b21efcb350c822cb2116c3df04590fae7968138874f284c09c4227844e0e9a12bcc370487163c611417da23e06e4766413f8e561ccc3d140ddaa4e1a1a041c4410aea5864b549177084a020c39b965b07c62fc45de8a8509a62dac5c681bb06d603741c281dd0cc6031e21286e92fee07ac063806f2f360c4c7da81ae81bb3e0c26c84371db205f46ee404b8096370c71183eb08ee095a025ce27027e388c2e380dd009606840d38deb0d7a152caa0831928020c947128dcf09fa381c1fb8243250d04fe0a5813f09fa500435e44cf9b02133c0d38eb5086e3afa267c6bd1f4900fe25f8525091e00fa266d48b16b112dec208ac0896b079c13444b383ba01ca258c4670271121e24396f908f912be2619745297512b68ba85ab02e217aa03dc00704220c02020c6eb00f500de01b804087b70f6c0204007800e0102184c309008112a6329804082830504020423d847a0102252c5690081128ebb28040893b24d402043cb87960102182c6eb060904c60988040837706ec020415982b2010212dc25b00810a163758284877f0efc020406380c60102032c0650081008e0118040828f051c02042b5856a0102033c6eb00cd1216330804088f338b4020426184c20102079c0f3008111ce279804088e33a0402043af8dd60eba237ca4f008111762588040887b27b4020443593aa0102213d7b5008110166c1804082a3054402043ff8dd631da1feceb100810fe6ad4804087e7480c02043d78bd201021e8cd29008109d613a8040878b206c02043a592460102167c2cf00810e4642e80408707146c0204377878a01021bac6eb2b9d0dc63758f5a86cb1baca3343618dd6215a1aed07f00810d66463804086ab1bac4b0434b8b6e010219ec54100810cd662f804086531bac5ce4327992a010218fd72100810c76b70804086371bac2424317b02e0102186c97f00810c0e6218040860316b402042f9abfe0102174d29700810b66bc0804085af5bfc02042d593360102169c83d00810b46b5a8040859b5b2402042b9896e0102157d60300810aa639d8040854b559c02042a1ab6e010214dc6eb28690a5e37591c485171bac9894279a45e0102134cefb00810966916804084a34aa402040ed81da0102120d20b008108ee375867a8473196402042338cd20102118c667008108ae32e8040844f1bfc020421f8dba0102108c6db0081080636c804083ef1b5c02041f18d8601020f3c6c10081077e337804083af12a402041d1894601020dfc49d008106f63758672836f129402041af8dd61b1a0d6c70d00810606385804082731c3c02040f18a4e03c203fc137027201fc7cc40fb86e603ea069c36d01a501ce130807280eb098403a41638f6a13aa0a3c1310e6904be3c1812e8283001c6d5413183be051a08bc7b5250904562c58a388207052c08a40e38aee28c2069c8391076212c48491d10d165e8a067c197142e222c347884b03fd01ee1a8877706fa0e6c03d82cd05a208c403381190c1d033689483170421030e3ab865b2bce591434a96a6815b1d9417096aa81531d9471b40418152306c5c3816b019a30c40618beb00824ee40568367019a30c40548c1b23e2333462b88a7246a2e1c0b597c50702230c57e40ad819e31545c380cd186202a460d80ad17d655b408b8c56819f2e1c0668c310152306c9c48c5702d60dcc4778bea819b02b407180d318aa033c0818c570eb62e1c1b980cc81c715b405640d3818602a460d80ad0b4e315c59c80d3189617e43b180e3198624245f582a5170d038e05685a7055d034e06784350159033e05685a5015a180429d84ce819b02b42d280c30152306c38b8beb0c0e4c2cb218bb8818702a460d80ad0b364b9c62b40a9815a02a4b2d8c308153030c05685950152315a061c0ad0b56030c62b80ad098645d40a0816518962e1c1b98cc3120e212c2a78b38818702b4054d56d0fce02a2056c0ad16ca033462b837f2712315459c877d019e2bf40618c0b0ebe12cc5c340cd9816167459c80cf15fa302c0668b86819f302c59c80cf18ae16743b28b8706e62af49ab972e819f2ce40568b6506fa302c1c1919f2fca162462a8a7518621d7c3a78b870f620b840678c1b09820ffc479878d0c7e110c62585f910e201042e740cf815a5b545b240c3ade6306a058c7b10982136a056c2ff0186315c05880ad0c01030e605859d05fe2e1c506888d0185031e06284a72bc9030e41d8b6517d6302c0cb8c31097a04943b6836b05ce157c9c68601061a310410a833716ca302c092876d008e) (ReplayFast.packedGroup 6 0x5d600382e8815f05d4057820f047a03fc60782af0b6a16f417f80a909161adc142828708822fc42e588b1115e22ec441888d11524584624834b18b256f43bb83510eae5a4469c434b93864cb470a8c53079a1582157cc0f0a3e2fc2142c5b50b7a2fc458286cf091615f42e588b1117612dcbba423d815202bc24585b502ea5c2c611823d18b2088c44e8bf0847b02a40ba8b8d015e5c2c61185b5044608f462993d90c7e196c4e2420f815202bc24585b502ea2e3428e820f039a0a14611828f0baa5d84456428586be083e05785b5000202bc2da851901fe02bc2da817506a2015c20881ff86fa12da07fc17516d602a4057848b0b6a303c2de844117e2147c38a8196815f05d45c68c3701fe1a2c34486cb18a6011c611828516d6083c607816b015e48f40ff428582ea30dc07f804718461b3c58286cb18a61a245c69205050a303a107c20f150903fe0ba8c3701520abc1a5804718462e345f896c11146104c2d280ff18a617e43c8434b82ea30dc1578b8d0696011c61180a90d6e083c62985f917e23d8c1378ac0841f02a40238c230826083c9ec83ed17e2122431f8c4924da38ba1a5c17515090c7e59e948d15810b6602385fc855f011c0ba8c0f171a02a46118413050b05ac057817504e7229c91a8b8d167a4da45604175a7820a1410e92e702ea30445ab8bf7295a09cc1368137055e029c7d74273982202a424580a7228a0abc5fb4175843a4b9c0ba85990b1e2ff20bac21d25ce02a41398bfd16aa2de417382d906d209c40ba42d9a5ce09cc5748b79043a2ff40548381247608f46044273843a02a435b827316862d6446f876b1146229c5b39235271225e414c427381520874209827316fa237c450888d032e2dca139c36b0eda049416c83ef04e62634057429987022b4a0e3d2850f7502a60548bbd278202a45de8b6d168e0c7c5d081c7174a0a643f38bba85330f1c5a341c781522ef45b6836b05322e9c0e382d904e22eec8cf8ade863f02a49738bbc853302a45de821d0025077e0db8138836708441eb415986fa077410f8063000e095cb8e834d057217c421e83830809051e0db826104220774098814707aa05642a281de815302a458a8b6d0366018c5dd8299063e2e9a0d9c29903650c7e3f68aa2824f1a0400b87e1024d0a665b6804726ce2e92054cb4707d2283c14c86cd162a02a4bd1890710962db4a468aa28153283c0548ba703ba162402383bb174a165c5d040a98f6e02a456a429985322e9c054c0a916290a660dd8b6d094614045d240a98b6a02a45d28b4707d233745cc40a98152001c58a82990463079c118849c85332ebc0038ba7168e0c7c09c822b176a1b4414c431f975e0c7c31f834b1546395c5b6431f800e0c7c5d38b471546075c0e8806f098a16541aa435fae2e057a1aac00726de2db415a812917690a6609c863f0122242c44b860b154502a614c80a913f62ed2054c2990eea2d1c0548757175e19048ba85ab16da12bc1b6844c81530a643ba8b4701521e7c31f8b6d06da1f8c1e685ab29750a6658a8ba105322ed41aa8b9885331dcc14c87570cb602a43cf4299974e58f44848b15168e1eb45d785e51cc906ce5d3859516da2c54366841d154502a628e8ba7162a1eb45cc835f176a00045d085910eca58f425e8909111a473427a83cd01522d1c9a48e65175d02a65d3963d12121d942c8877322ba2db456f82e101521a4c5d781b30cb618ec14c435f962a2e641aa800117410d563aa8ba70b2212f41e782e116d90d160908125178e14ec2d2965886430aa4a1e4313835a04e40f3949483bf077c1c243059c6a09fc8444181800e0602167cab515e22c8cb9a8c288547118c278957a852721e40f94285850a16bc14942858b5e1cdc8ee425b97a6122c5cc42438b2a090a12bc007073501ae5b58b5716aa01ac5a34223a582095a10dca9906f22b020f5cc5906f22d9a0d7c4972e1105660ac825a82db05b414240c7868a3862041c41b2c620a8a03ec3210a950136c0093e103c5011e3da85a1084a5ac42c08bd92f721cbc39b804d03ba011c2d081c2809b1f5c22c4047871207741b38bd90e6e4bb421297b90b02011c25196b102ca16842da84f30436590ca1f974b0bda027c0f5837d091237340ab89eb0a261acc08281c103062b547728083055a11a41af8bad0d9a013437891a5048901d60d78eed06a9011e0ee85a1059e06dc1828545059e126c0db84a717b21cbc39b807d06265ac421281dd00ea5504250853d008e168403780c70736088c1c242cf83ba086a15ac22b09620c320efc2b503be0b3a067c0cf178e2ff45748b5504e2191a067c16b07e62b8c56980cf15e10fce260816b0b124f0c4e588510eda47c45a695bb0aee156219ac40d04750b662cc816b09821d7c17383ef024a0dacbbd883911161e22157c51f1799071e0b581c703fd09ce13997e507020922139cc1f17da30d45c48abf05b62cea11ec6cb0bf205ac35b841309163574451887311762954bad843b2eea1bc413882730c9252c2009c1dd002508062bd85cc802716a40094149800e04e2009c1490cc6004c0ad82d9055e001c1c1854c8027080416c81490cc64df4009935b055e5f9400392fb2a1a32048ff85e3086908060c3846e82f705ec0ee817b0b46001c9ad8335047a0b641008663070647fc0db84048797)) (q (ReplayFast.packedGroup 6 0xdf47cc8407189900ce1c4809f006607fc54240338712027c1b386cd00660df41248481088a18fc8d386ef25424c848b140338b9a19444a784bf18ca00ca016c0a70a3202a401695ef0bc617740ab8603020a0df45428201129d00b60138519071248cc025808900ea0e8c01691d48113493c05c943d005258e47e2402d805a466c05c8c80809702a405385d70bfa06640cd8f0f220202bc1a5829b003a0d12002c519004e01bc1c48e8f008e16d48ff8211036e004c03d8383062615340a8813b02b6055cb5e94090096175c2fe809f030e066c16382470406092c0028fcb20963bdc0749036800b0b1c7a1810305660012025c1b704220e24189940900f602a409c85b50bde02241ad847103061e6426384fd134e267472881a7099e093411f8e211e26012a044d43d00e901be28c80472466009c0af82570112055caa08133032201bc7cc40899442011c94a919b26421ba494a839b0306070c0c3829d0bba01d420391d521ee26d203ac46306bd01be91991ff0a321ba4053815f004e055c9be95411d4604cc18c854d22ba00bc176840f03220e6c0d8820b0636175c19681c509da59fc399861f0a56401477183448057011c0af80270056015a019cb6b16862d545858aa90e4d00ae1c48367008e35cc28c87b502be009c28e802b0422018c0bd825107ae4df41c285bd070602a4b5e82130a9204ec0ad940900de05bc0b88075006611042be82f716fa2d640948c2c80eb0c34116825880df018c1c28287071201d47388e3f00de13640cd894c80eb018c1c2836705560c841568c8104b215d4019c07516b22dac5a18b55161600cc5b140758b7a01d45be8b8d16f22c445c282df0d4d01d68bf8dfd24ee01d46048ab10252303a03ac7b1097a4e144e787551659013e02789b71512263c50c80d3271901be0ed8e531ce21bd41da83b1049a2964987402b87120d9c02385190f0a464c6b987b502be009c05385bd00de0bfc3bb837d011202fc174918502ca03341b8802b0242055c751813323960c94354854900523e6474e903307d640441f380b903b632140d096208057011c8c9802702be029c28c8d7300de1ddc1b385bd01120e241be80bf05d246140b280cd06e202a436687b51f8a4a84a1e80c9081e1e5c01580a10a921f3c10580751902030c2ba8fc10f82242c48488bb014503363da858326c6580439787450996132439c87cf06623f1411b8c80817f2b6c1488a9a81471eb47e0841916fa2ff459180a318590226037837d014e0d9c6078b8d160a033405f8ac1109e0222066c4bd0dc2314c2fc8769171a38f459e40bf904e207c0538b8d160a09c436787b1181e011c28c84b715820c7c14a884d042a2cf4170801f07c23124b248c528113523459e406f814e0d9c023806f186e303c5c68b6b032e2b04445826f109609da037c0a70b7a01bc5aa8b792f2a241c4259299156101be366851d097a5f3c63289071686212c54c948d161500ce93b86a6804f009c0b095770066009cabb8149004e01bc0b08395081607ec2a485dd037602fa037c02702c20e540378089081607ec2a482b90bba06ec1a98135020902260139577029101be01381612aee00ceaf78148804f0584053802703f600cc28c8fa70bf616042eb80a900de06142fe834a80df55dc013816103f600cc28c83950bae01bc19b80cd036101be1ca85d70b02029c9be85fd09d6070a019c161004e07ec1ca9577006616042c285d700de02bc044838901ca24fa044c4531e1d00ce1a8879b0f2a058401381fb072a55dc01985870f6a21d41c990111f72229492392a08067058401381fb014e55dc2c183930da5009e0448027021e113c203840b0065043e1ab83510f361e540b083952aee01bc2a184ab0bde02dc87b8463025606745cb810f144d02260b0854d080e57bc01380338726068a013c161004e153420395ef015238041ca85192aee0224019838928020df47428a252a1a10c48064033815238041ca85ef287a05b2013c161072a0d5c013840b040a15242ee8387127d009e1c9835706a21e6c3ca8027015255dc742811700de150c1108a252d7a475401982630d32082caf34263a6ba3d12110d577072a404421b8431251203847608d9b10ea069c7dc4117aaee2f4c2278117080e1f3c1b440278152029c1ca95770b6a122c28c9193089e0dc43ca879b06a20f9c110858904c60af48a480a909161adc595857d004e1d9c5a64263872a0884054848b0b6a4044742912d229a15f4942811705d61f3c7dc826307d5068e2319577072a40441c38183074e068c6cb406f8a8601ba1b4cbd507d50d7e70080a886ab0844a1e84e707f90d2e8988e3b0866452a1a2cb1126ce2c7a16cc7b705b21632174cac715b62ba43938ae2855f213c48597392f9e2de2035c7b705b210b403594ad0bfe0d12142c7572db902ee2668ab4815702ac041c0bb010508f65bd88e516f104062da819d020216ea107cdbb1fed029605782110b6a303c05480a5084a083c2de8bf1009331643af8523171a15f4542804918924c3462987811109012662c874d097a1ed43d881e70d2e2cf4170823d115e11cc024423d897a31643af85230b9612240ba800718a60f442fc8516841f303c5f8851f015e08445c6806307ae369c5678b6a814b2e342da828f184605ac2da85b3181e162c05281871ffd) (q (ReplayFast.packedGroup 6 0xe62029c053003a4b9c3728eeb005e003c02a805704fa48ec47589bf051600f40c392a080af003c029805680ab3bac0078055030e26fa02ac02f001e00b400e805325ce3bac02a93c100fd01563588cd480a700749738eeb005e00b4007837f070226fc03f950d049206640c38ee12dbe374cbd880551bd2122c004401da5ce1b94775802f005a003c3d987850ee24e248cf91fb27825b3c1c3950d08da11dc23a807f0f4e37d404f89bf1d363954029814d216a161c31f88790332061c1268455085a01546f4819f207a472409e801d018e362c778402f8c660092016c00f005a5f9402b8a21032255b4bf6402da5ce00b41c0837f070e029c3d3809f04920f2c15f8a991556155454d402d843a016c0368eeb00b60e041bf8387001e4b9c0179743037a014409b8fc5030e060c4df802d066a08247574051810e021411d402fa5ce1b941c0805b013e09241bf8387001e1de49ad96cf005e4ce4a7187f908ce19f44df80510a5e14b40cd80d11ba500be0178e0d0be9017635896d080b74b9c10e838700521d5c3b8863f06fe47ecb67805b003a2d7c1bf8299161632ac5a1401d870e00a43ab8749070200745c0809b162100761c0837f003a49dc91880cf109e225c26d405b870e00a43a4837f15322acc5558a9b28262ac2025cc8123963f12019c55f109900b6b68804d0b8a05f2014c77106c6029c3d1400f871600a41cb81dd271216c4053819302f24f04007803d08da01b401685c31f5e06d47fb402d83ba1ac2014c38b2769009e0928b4c803b09bc1388a8e8017002c002815f004e016c0e18033071200a400e8041005900ce6878cd7035636da013c00b02be018494a806100b6029c02e847b02be009c2d980050a8a17742eb836707124a840188793009600cc053851d055a0df4062862f1bfa017a025c0310a56012c0578fb5018a19da030c05b014e017423d815f004e16cc00285430a8a17742eb851d0306115c1cd8061055a0df4062862f006237f402f852b04ce02ba02fc6cd10a62de402f8b4280c3009c0af805b014e16cc00285450a86017422b839b06ce17742eb8033870a0bfc019405d82be016c05385b3000a150c2ee85d71f8a466c0c182ef00e9016e0af805b00ba002c7e2405d801601740af805b225101760af8027008e015c012805b00ba1ed423a847b08da002c95087930f2e1f3c03085831dc200ac12d40618f6a548c64087450996132404b950d287a00d415682ab0525016e02391931ae6009c02e815f2a82016c99084250dd2015c012817f0306061c16482ad0e82018435d846d08ee3a9403390331f720fac07b901500563e6a033c3650c2201d2030d36f09721d1426281f30c26525202dc15f004e55040b796411be2011c6b9805d0f0a00940c1818700c20bfc3bb806b03b6027cc0097c3011a016c12683490fd2019a035c5db0415019e05982f715550186023802702be00940c181db00ae55040b796411be2464c6b9805d014e0e14030809f06465f0c495808d049a1bbc374900d012a0dc4b51842d00b62ae4326917080b7023404f827f00b6604a030c0a7008e009c0af816f004a015c1c280612a8201743da869f172e0702030c6e903dd01760238518809f5e8cbe78b54806700c40258033152e2a6c26f8ab080974afc582852b171a2cf45f88c0f27b6333c170884d07c2314a019c6cd00662dcc5888b7915b62efc15f826b055e02a440f8827050602acae040338d9a1e14429808b113e3f0450c8b1d0a7e0182018d2bf179a2c7c6118bf716f62acc3aa9417015900b60238005005a17bc06c809f0c1a2baa016c00b0c0500a6002800b0046029c00e964301520d9c0e0912902ca5a3c08885fd01fe01ac7db401d8046009c053800b1ae6464c5a088fb082244040e08fb722520934156817f1c1a5a3c8588f37041603d4183801d28c9008e0028785004e08440038251054a0e0c0318065070a051c1438d730a92084c09d815b00462d042d98587250a415479990d7211643f406d82f502a5008e013800501da1094014936f0992131411595790046089c2134029800a084400382a504a25af41c1806300ca051c2a4815b1ae6084ca0483670f0a162415a802b009e00565f88b73162e2aac5ee97eb1595002eb1c810b000a4df43bb83192a82055c013815f00c600b42a1863100160e6c1968255045e017400a85d70339002e0af802d005200149be80630712002c8088d0f0d5100a6b1c802902ae126c2f1841f09d9002e9be815f02ae009c002802d0a8618c4031963900621ddc005858509da543405b806704523ed4b83964f1899002e013800506324df4031838900660c940af8157005a150c3189639005200bc01882ff2a8202a48ea800b010208a406480b92e0e11fc2eb8c80806705140a5864b19461aa2005c1190196082c2da81d3100a1fc401986a90d321a84b16836519e606940d0800b01c211dc63a8d95086635ea005cc8f18fa002c6434033944a365c1f581a52a9a3c3c26c85d71d0900b69be831927820014031802702be58e4085810d005200bc3bb954102ae35cc8c980570a920094751820b064a0df41f38407081e102c24a86d3041a502406490111b2e4d8c4938e9d0c964a1c0d080a909163b02002ce8f00de1464023923323fe147400280a7005a161424d803302ae4df475196390a9a) (ReplayFast.packedGroup 6 0x1b3400483730e36307c58f8719156500265c48b7b126e2dca000c013000200242ba801d0d9a00bc5c48b1100322dec0788b72803315d42c480130b060064bc480a8805f15d42c4801300864d9c45580250b060064bac80a8804b307c58f87ed1565007605780550066016c2c1826f05c201ac62d8052803316ac3584009800200642d58013003a0024a3e802505e2027c85a802f03aa07641c5818f02f20e5401d846d21ee170ca2084630d8a38cc6b087590c3a143406e403b813e106c15882b729ce117c3fd8ef3093203540dc91d72676028a017c025013e42d41788013137e126424f846d005e0e740c8804b062a472c14b8235006100be017839b1442177c98f402f86ce0df401885770b99007600080190b56138c004841b002636cc01282f1013e00bc24c846d08d63b2401d801d03c660040bf919b0ba608d434e89b480770e2c0bc911d03723fea017d151085a45244df84910316063c0bc83951e6a38e4b188ffb21fe00ec696913b049a0eda00ecdb3085a26fc233846d08d644ec0f198012a7a174c224912e803300040368009083600641cb95b30716063c0bc93630352132423682a30c51006600480010016004c4df80250932127c2368019073628842ef803c8033002c0008013137e11b4004806d20de11ac00c801d02fe159c012809f06ce0e1c017843f236e00c428386b11c6a5b4476290ad00fa023c27b830480632fb40358b73162e1c64555402f8016000400989bf08da0024036906f08d6006400e856708361184362875900fa017200ec04b03210066012809f002626fc05a8155032a060c2288333046a4d8c18a82532f7a024cb14872f0976078431284d712110026000801300320024005806d084a00bc00e89bf030609b423695b11f8900be0368425002602a4245914904da11b4ad8804d02ee0a7a004c019002602a4245800109c616ac004914901d60a5c1ff846708da0dc4897915922764544017980103c6042404c8172805f05dc0c48ffb1e6a03e402c4019802602a424586b70002162400c81cd03b20e5c04f802f09c65c5c00492c7229236bc71c85d108ce11b4194836101ae22c489d8ec922b244bc12786ed085e279446a886b051209ec417402f80320e5c04f81d9002602a42458001001601b421295b3003a452471c91511f6611b41ba832902863b241f39159049e034200ec001039a004c2c480af006202a200cc00100260064004800b00da26fc212826d08da56c454396d0801316242d580088033004c054848b0002452471c826d003211b40f140198026415c0e7800108da182476498010712599c96e954b013e43fc1be9151049a092429680d0801302a4009857900fe2044b9d890b1176523c5ad863f2cf90006004802f000200640e6801c803302e40094009800200bc05d96a91ffe002400c91292396067200cc42d1c760e5c04f80d72ade1f943f981d522ae00648a994050a0900268ab8e3b002602a42458437229644c408081d906c10006017809b017e00bc009858700120004062844703324cd2062c19315b9002605f8587005e02ec0098001085a38ec8a981871ffe03148a58add0012063479b40c59ffe10b42718447226254f489e84691d9a06840c9905a817f5c2c017809b80161ac48a9402f805e0284b8b808a805f004c05c80130b26165404d818703325c2c1788429041e00bc56e942d034a4fba05dc18f0026066c05cc5bb0002002a013c027178d02ce0238b7a80632a1c245857d2c5256d2007c00f006100560078014814b003c0524049801e0122056c00f04e502ae0078146814f003c10d4003801e000a051c00f03d5028600782228137003c1214097801e12da04ac00f0881024e0078aac8023003c008408d801e024a045c00f0b790226007828c810f003c2954039801e00e2040c00f150901fe007828e80eb003c544406f801e3122036c00f0b6501ae0078bf080cf003c5b54065801e3162030c00f1609017e0078c0e80b7003c5c64057801e314a02ac00f1581014e0078c228067003c59e402f801e2f2200ec17920b5006694284ff0aa1004e5be801318222f4c00784bf003a1d4400c82e705fe004c95f85f7186e31bc3b388e7109a2284111816b2ead00665ac800f17a660440318013186e30442cd837316460b8422597968027004c5ac801917fa003c5e9801d005e2ad45be826f0ea617dc25e81f9186d00be0078bd3002600645be801d16122c9458d8a9500664a62009c01317a6003c00c8b7d003a17dc61b8bfd16461b342744019801e2df400c802f05fe30dc1b98b2316fa5b8c5be801d147e14fc55a402f96b2003c55a8c3717a62df400e8b23253207f44278897248a00b6b8a80a8803b30a40078c37005a0074366800f186e02ec5be402d801e2c8c5be8c37003a1b34036802d083a2ad2016c00f186e162411182d9044a1232014c00f044605acbf7401d836601b2009c06300d9003e00782d725ce003c0bd80650b9a004c0038b8f0ca2094405488df114222344f48a99169a2d0c16d85c08027003c009806500d9003e10e800f00da003c7759389233e0e1c3d380290c7e1d5c167400f805e00b400786e525ce014c23680e7076600741c0932100fe44a200ec6e5005e00b4029846d0766119400e92e71dd6003c3e3873726de0154b5f83d30d62090202ac3d30d62)))) (q (q (ReplayFast.packedGroup 6 0x5c02980198072002a00bc0092e2a02ba005c009015e01bc005806b00661d5402d82e1002e000406180570bf21b1402a826f0f62006402f876907c202c4426805326d21ba40b2825280330024057803300d6015402d802d00260b6cb8a805280170024019800900b6005c02a826f0f620004037875705c2539c7c280570032082c013806b005a017c00583e12c5e21349188066805b00240578585000201bc1e087570eea14ec29987a2804f004c004806b0012016c057805505c209bc03786c518b620fc0294019802e0004004806f0cda0d5c3ab8019119e002c3d34019801201bc05780010cda01ac3ab84932652016c02a82e104de1b140098c5b00a6160c1888420802f002402d80610066015404b836f0d72002402d86cf00de02bc362800111d2213c40f88bb0e9607d4b1195e6801b0c448ba4009807a000400c800b004e002431f87a68013000400c8017001610943da803b03c22434401890b1176009c2ca948f0152160c00494812e264d8c0b78171001a122423589830d660eac34b87570c323eacb51400d82ca26fc0e6817701060722004c0170076078448588bb291e02a42c180010032002c483884b1192165400486cd005a260c37984890082208c16089bf03aa076430b8043181200345bc40438002005c01d80190016078448588bb291e02a42c18595005a260c24489bf03aa076430b8425039a1b3437980411046243440180270086147c5718be50dd21f8c07784ef01bd010e00081d503b223b412f936302ee0c12020c017091e124400c800b00760784484888d004e16540008785156224b455589290eca147c0cb854702464b9487d402d8032005c2ca86cd0cfe1ae454d8ab11556057454b400d84de1f8c478916b074255ac433886b0fbe205c00681671bbe086200cc6cd002e00b4b8a859500120062016c02d0002009c00b803b03c2242c45d80a9291e18fc24585950b6a1b349ec8041083a010c6f1851d050a0f7a021c57511ed01060008027002e00ec0f0890b117602a4a47863f09161654bb890931bc61474142402d802e00ec0f0890b117600243668b7b005a2b6cb8a80a92eea0afc54d402d805a1ae454d402d80122dec01680170076078448588bb10e6165426187b500021dd400b85b50dd245e42d597150aea02a4245948f075e378c31f851d087100b60048b7b002e00ec0f0890b11760104969948f0059010600489fb16f500ee004837316f600ec01fd70b16f100ee00b963d121222343b2800115521ddc1b989e706ce009c2ca87ad16222dcc2a384bd0eaa04841978b7105ba59e45c2402780020d44554803b09c6002c3b2801703c2242441d800106a20cdc013851f070e4462013c027169a4f7458b403b807600f600b859500121b3400cc019156500eeb8580170b2a1b3458e8ab1083a2de200bc013008e004c00081dd00e6005a010c9811829005e0048013163e005c1b986cd17ee5f3c483884b13a1005e0598009800200841a8877726ce002400981dd007601cc5b9863f00161e8c09f8757007900269b380210b361b340008041001202a42098c8d068e2de445d948f0c7e4f645c292d30ec61d5c20c4009a6ce2a6c588859b26ce2dcc25f80410012010c5c29225120e47bc2ab84150d2233940b4876326aa220440c803f085a26cc4db87550ab60f3c17282e3002e216c1dc84e105e6049a021d367004248144f3855d15b500269b385530d9a0022020d3670aee2dca01dc00106a2275c153800a8043166c2a98aa9004216d40f08ccd120e47c4425803b02d603ec6728b4d11a651f201dcaa900422d0c5b98cdd16210086554859b0aa61b3400981dd0082002c010804f0cc6241c01d91ef015222e44298b72808312cc000403d897e00040ee859b0d9a2c4454d8b810bee5cd40e58adb00822d0a01dc06d03ba002c036849b071d00c629a8b3480431d9c03c400996f208f43b2890d022a2dca000c00100120194010805b0f620154137808100661d3c170804700a601ac0b593bf097e02b442693c709ba015c902805e80430024010805300c2015404b86b90012019402d836f27b6213c41388bb11ae208c85982150c7e015c5178080801300245c4802126ce307a010c04700010026010800900024d9c0238ab280432a6c004c0010d720024554837306f60e34017973b1216242445d87cb2ee622a4010402f8b3602ca010c2c3057a00042da800906f62aa41b9838d09a61d6c3c6851d16220d0c1a0833f136e26cc1bc89e706ce077424483f7029e008440b85892e76242c48488c9006218d401797c7170900be36687ad0c5600bc2724031ae76242c45d88c9120e2c44269838d06860cfc35c86cd1c2a2de402380c100322e14b3b862b005f079410c40098d721d6c00486cd000221844858909120e22ec454884b00621d340178f032ee60d0c22288231c2a093416183f70a3a00ec17f8043066e523401e404392de25ac65e403d83ba16d44d989b715b62de4122837d205a1a6c060812f00a2047a01dc5c1291a58445a1402f80622184483884b121220ec31f8645007617042df948d16861a14017403b8c8a18fc01d838d0e322b1c2218b348077191431f88611216209c35c826b057e235c10a84fb0e322cd43518781058900be9ec8650803b0f945c04019963e10745bd40098002161405485810aea) (ReplayFast.packedGroup 6 0x26245fb400b800600040f386990152011c0db82110c7e09842d283db0f061d641aa95e508fa100c3cc86792aa60214083800d05da5a3c00793ff0656147464085750012004c2808ab3182a30640058c1e8027000c0048b7316f62e040178988801f000400181b70b4a140c998400d80060004201878304c2079c34c85090a150016004801d1889000e00080070012004c0018005001a0d9c1b98b8916e61d6c2938a1d2e3e038a006c00100124d9c5b9825119de02a2001c00100060024031800d15522c7c0078ab316f606cc0228020801b0004031800900262aa400a800d1622097458b401580122aa45a1825d1699003600080130012018c5548ccd23e21e14050876719ba0b7c5b989fd13f200a40b58ae3038e11e40f88141002900160018009002600945bd4003ae16000400382510152000c0048013001a14643588b3b162e2c7458882650afa164425e91510ac60dcc7fb800527d10036000800704a202a41088063054a2c2c58b8b1d165a4584440887d032d00161cf89c11211000e000800300c61e1400980090b2a001c0028aa9001a263c5a1972f246a14fc4878b5f19860b4c5b1400d800200240318aa9002616540038767001a2134484948d27a2330c56d8b8508f2044c4fd83d9056a08ac1868b8104260fc41f1813908d20aea006c0010012018c55480130b2a001c0068907109652341188001107620cc43182df00121d9c0318aa9000e1eb45c081fd0bce182c8b7863f062e005c19b82a716f2487c10a801904b22e1200cc001042e2b6c1e282ca802f00045c08753136600243b382df061e1e1418582fb042a134412c8014801b000441d883305be00243b380631552004c2ca809119861b241eb800d0616085412c80771879003600080130012024436483d70b2a018c5548cc30ece4f44419886305be1e143d6833706760ce4006875303fa179c305916f05fa0fd426880fd0cae232c08d400d80022bd461e811313f60f6415083f100460062001c0050006004c00485951552005c483884b291a2e245a184f92f622dca001c001002600242ca8007000a0bfc001800d1216242448388971152212ca468b8909a6006c5c293451702079c24e863f248600fa00dc001291a07dc3c082d3094a2e040fe860b211e18fc31b813880070004003800906ce0dcc4f38b89043e000c0d6843d03ce38cc5c28b81042a06ba001c001000e5c740e881d7090a177c03883bf2e2e120c236800280330004003822b061a04e42348358800b0014000800900c6001c00980190b2a006c55d4005957e00240098005153213e4bd88aaa800b004c0048595157e2a6c5d182e1002e2424483884b003e2a3c04e86d502ca45d45588aab000a2a946d3815c803f2a6c004875b0f5a0df488f8d750b56105c55884bd1555006e00081f704560c0c05482d315720c342f08279056a2e6c1f18f97076a2aaa00cc001014e004c004859519862424441821101e60f5c0548ab92e162ac48b08aaa802f00249ea800d801248943de93cb27d2313c3b28cc48013000400681b300120202006c00d00be5c2c043400d80de0034004806700aa00cc032865f106220dc1e4805a801b01bc0198055002e00343d8805a802f12f4035400d8002001c00480670eda138c3a982df0bee21bc47394c1112e2134418860b00ee18fc19b87a702be0e6c1b3948d00b50026004806a80171d7432185148013000403180010012011c00984250422002c0548065002e015c3ae801900de009c019801b0786003402f808b0091003600087b5042210940f386970b5645d4006805b02ca20fc0f48061090e18841b78627079a18fc332401b8002006403780090016011c00d8729004e079c108802b2aea007c30a85ab1f620604a5d812d176100ae0048047003600cc3978065002e015c3ae85f92f621d342128423075a017c04583cd097a4734445805b0f621002013c00103ce08440e882330301006e004800b003201bc00d801f8012011c009800b0056029200dc001008e109410887b50f06130c2d591750f5228040b1842b062201a425683dd077a04b45d8949e8033005c02b8009008e01940058013261a02a200bc0010012011c03297b10016025410880a90f0227ec02f875f002e01bc0458884802f00043c08327084a08443da81e702ea0b5416882390d2e1cbc18e83f903da119ca9783112ed9002e004800b26c600042c181830599002e00080090b0607c43da84cb0992130c10881bf059a0aa41ae81812ce602dc20483a9006a05d413a877a80130004029800b0026018c03297b1000e002402f84bf0422021c0f382f900ae005c31f8377030202a424480a11139005e000806300ca1d742fc805b023a00ca005c0010015002600080090026002e00384b5010d00262718053097e4b1c2da851f0b1615dc03680091b42002c032875f00b605ac10388a1082e00ca005c00100c5002600085b500c61462000c00900d6002402d805504de002c302808d015e00640298033002e017c35a84bd017a015c000881d109a007c140948d26d2018415e836702ca1b8c129869d28da0dac0334001801200cc02a801700be002c02d84bd017a015c1378605011a0b843a986b50bee01d4000878510c620cc22d860b05fa01dc033863f0c9a193c64284432f66018400d88188033002400c40178012)) (q (ReplayFast.packedGroup 3 0x9a401b8a970d66079c58e8b2d0eca17dc466400d800a000c00780a90826011c58f400b83ba000a003c001000d00160008003000a001c0ef40058006000400680030002011c31f800703ba09a40f38005182a2acc72b8b7a800b000c00080050c7e001c13481e70012165c26f8b8113122dca002c003000206dc31f800b000a001c1ea81dd04d2560455881e704ae300c1b3985116f10016005800f015218fc001800104c2011c0db83d503ba0cf428e80370aea02242e690990009003e000807b0005003603d80a8801700040038001000606dc108830104d20e94001800103ce02a4023863f001600442298bc71806) (q (ReplayFast.packedGroup 2 0x1afc13780311145001e00880050016000c0038001001a170422e837d069e0d3425482b903ce0c241c885f28023000c000806301550036002800100062b1c00881b70019004600080050006002400780a90b0204c458f8b1716761d6cb96400d800a2b1c00380030016000400285ef0b12002436a800d0f5a) (ReplayFast.packedGroup 1 0x30002001400780a90012003458880070aea16040988b1f162e170425f81590b12176454b92ef087a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33439 : (runProg 6 (evenMask 217) (s33439,get4 s33439 0) p33439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,(R (R Z7397 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z887,(R Z4586 u106 106),Z887,Z887⟩,⟨(R u68 Z1853 68),Z5802,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6802,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z169 68),Z3707,Z7554,(R u68 Z169 68)⟩,⟨(R Z1098 u30 30),Z4726,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u103 Z2026 103),Z6038,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2724 53),Z6935,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3875,(R (R Z7731 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1346,(R (R Z5310 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2222,Z6322,Z2222,Z2222⟩,⟨Z2898,Z7091,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z685 78),Z4350,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1588 96),(R (R (R Z5575 u62 62) u93 93) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2378 78),Z6630,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3040 121),(R (R Z7247 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3534,Z7441,(R u65 Z24 65)⟩,⟨Z944,Z4620,Z944,Z944⟩,⟨(R u117 Z1907 117),Z5836,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2609,Z6856,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R (R Z7604 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1161,(R Z5131 u86 86),Z1161,Z1161⟩,⟨(R u103 Z2061 103),Z6126,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2743 117),Z6971,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,(R Z4171 u86 86),(R (R Z7796 u64 64) u128 128),Z493⟩,⟨Z1379,(R Z5396 u90 90),Z1379,Z1379⟩,⟨Z2245,Z6382,Z2245,Z2245⟩,⟨(R u57 Z2926 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4390 u93 93),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1672 1),(R (R Z5678 u62 62) u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2429 103),Z6677,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3100 u128 128),Z7275,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3582,Z7471,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4668 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1952,(R (R Z5858 u62 62) u126 126),Z1952,Z1952⟩,⟨Z2667,Z6885,Z2667,Z2667⟩⟩,⟨⟨(R Z304 u39 39),Z3783,Z7660,(R Z304 u39 39)⟩,⟨Z1195,(R (R (R Z5192 u62 62) u86 86) u126 126),Z1195,Z1195⟩,⟨(R u57 Z2095 57),Z6206,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4220,Z7833,(R u4 Z554 4)⟩,⟨Z1410,(R Z5424 u93 93),Z1410,Z1410⟩,⟨Z2278,Z6466,Z2278,Z2278⟩,⟨(R u121 Z2942 121),Z7179,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4476 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1750,(R Z5755 u106 106),Z1750,Z1750⟩,⟨Z2463,Z6719,Z2463,Z2463⟩,⟨Z3237,Z7299,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3637,Z7501,(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4696,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨Z2699,Z6913,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z361 68),Z3830,Z7701,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z5257,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z6258,Z2161,Z2161⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7053,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4275 u90 90) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u30 30),Z5500,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2322,Z6514,Z2322,Z2322⟩,⟨(R u57 Z3003 57),Z7199,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4556 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1805,(R Z5779 u106 106),Z1805,Z1805⟩,⟨Z2489,Z6758,Z2489,Z2489⟩,⟨Z3372,Z7365,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R (R Z7410 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z894,Z4599,Z894,Z894⟩,⟨(R u68 Z1860 68),(R (R Z5809 u62 62) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2581,Z6815,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z173 68),Z3716,(R (R Z7560 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1132,(R (R Z4731 u62 62) u126 126),Z1132,Z1132⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,⟨(R u53 Z2728 53),Z6941,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R (R Z7775 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1358,(R Z5320 u90 90),Z1358,Z1358⟩,⟨Z2230,Z6338,Z2230,Z2230⟩,⟨(R Z2907 u128 128),Z7107,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4358,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5584 u62 62) u93 93) u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2401,Z6646,Z2401,Z2401⟩,⟨Z3068,Z7262,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,Z7457,(R u65 Z28 65)⟩,⟨Z952,Z4636,Z952,Z952⟩,⟨(R u117 Z1914 117),(R (R Z5841 u62 62) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2634,Z6860,Z2634,Z2634⟩⟩,⟨⟨Z225,Z3756,Z7620,Z225⟩,⟨Z1167,(R (R Z5154 u86 86) u106 106),Z1167,Z1167⟩,⟨(R u103 Z2066 103),Z6142,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2748 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z522,(R (R (R Z4181 u62 62) u86 86) u126 126),(R (R Z7807 u64 64) u128 128),Z522⟩,⟨Z1387,(R Z5404 u90 90),Z1387,Z1387⟩,⟨Z2256,(R (R Z6400 u64 64) u128 128),Z2256,Z2256⟩,⟨(R u121 Z2930 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4404 u93 93),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1694 65),Z5693,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2435 103),(R (R Z6686 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3104 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7475,Z88⟩,⟨(R u4 Z984 4),Z4674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1962,(R (R Z5862 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2673,Z6898,Z2673,Z2673⟩⟩,⟨⟨(R Z328 u79 79),Z3789,(R (R Z7666 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),(R Z5207 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),Z6217,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2806,(R (R Z7033 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),Z4236,(R (R Z7839 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),Z5453,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2290 u106 106),Z6481,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2946,Z7184,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z729 15),Z4488,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1763 u106 106),(R Z5760 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2472,(R (R Z6730 u64 64) u128 128),Z2472,Z2472⟩,⟨(R Z3261 u128 128),Z7303,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,Z7520,(R u4 Z156 4)⟩,⟨Z1023,(R (R Z4702 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u103 Z2010 103),Z5986,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2704,Z6917,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z372 68),Z3839,Z7706,(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),(R (R Z5283 u62 62) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z6278,Z2194,Z2194⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7067 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4303 u90 90),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1564,Z5507,Z1564,Z1564⟩,⟨Z2336,(R (R Z6530 u64 64) u128 128),Z2336,Z2336⟩,⟨(R u57 Z3013 57),Z7212,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4566 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z5783 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2498,Z6764,Z2498,Z2498⟩,⟨Z3378,(R (R Z7376 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,Z7426,(R u1 Z15 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4608,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1871,(R (R Z5821 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2598,(R (R Z6828 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z180 1),Z3722,(R (R Z7566 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1146,(R Z5072 u86 86),Z1146,Z1146⟩,⟨Z2050,Z6074,Z2050,Z2050⟩,⟨(R u53 Z2735 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3910 u90 90),Z7784,(R u65 Z431 65)⟩,⟨Z1368,(R (R (R (R Z5338 u62 62) u90 90) u93 93) u126 126),Z1368,Z1368⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨(R Z2911 u128 128),Z7124,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4364 u62 62) u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1640 96),(R Z5665 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2407,Z6658,Z2407,Z2407⟩,⟨(R Z3075 u64 64),Z7266,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7461,(R u65 Z32 65)⟩,⟨Z961,(R (R Z4643 u62 62) u126 126),Z961,Z961⟩,⟨Z1935,(R (R Z5848 u62 62) u126 126),Z1935,Z1935⟩,⟨Z2649,(R (R Z6873 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R Z250 u14 14),Z3761,(R (R Z7631 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1176,(R (R (R Z5163 u62 62) u86 86) u126 126),Z1176,Z1176⟩,⟨Z2071,(R (R Z6166 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u117 Z2752 117),Z7006,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4187 u86 86),(R (R Z7816 u64 64) u128 128),(R Z540 u79 79)⟩,⟨Z1391,(R Z5408 u90 90),Z1391,Z1391⟩,⟨Z2264,Z6422,Z2264,Z2264⟩,⟨(R u121 Z2934 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4412 u93 93),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1723,Z5698,Z1723,Z1723⟩,⟨(R u103 Z2444 103),(R (R Z6698 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7287,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,Z7480,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4682,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1966,Z5867,Z1966,Z1966⟩,⟨Z2680,Z6904,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3805,Z7674,(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),Z5215,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2145,Z6226,Z2145,Z2145⟩,⟨(R u53 Z2817 53),Z7037,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4243,(R (R Z7845 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u96 Z1427 96),Z5476,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2294 u106 106),(R (R Z6490 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2954 57),Z7190,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4504,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u39 39),(R Z5769 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2478 u64 64),Z6743,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3337,(R (R Z7319 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3663,Z7541,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z4707,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2014 103),Z6014,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2710,Z6924,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z379 68),Z3856,Z7718,(R u68 Z379 68)⟩,⟨Z1291,(R (R Z5296 u62 62) u126 126),Z1291,Z1291⟩,⟨Z2207,(R (R Z6290 u64 64) u128 128),Z2207,Z2207⟩,⟨(R Z2880 u64 64),Z7076,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4308 u62 62) u90 90) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,(R (R Z5544 u93 93) u106 106),Z1568,Z1568⟩,⟨Z2346,Z6590,Z2346,Z2346⟩,⟨(R u121 Z3026 121),Z7223,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4572 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2505 u128 128),Z6781,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3413,(R (R Z7387 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R (R Z7433 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z938,(R (R Z4615 u62 62) u126 126),Z938,Z938⟩,⟨(R Z1893 u39 39),(R (R Z5830 u62 62) u126 126),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2602,(R (R Z6838 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z206 65),Z3729,Z7584,(R u65 Z206 65)⟩,⟨Z1155,(R (R (R Z5100 u62 62) u86 86) u126 126),Z1155,Z1155⟩,⟨(R u103 Z2057 103),(R (R Z6098 u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2739 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4122 u86 86),(R (R Z7790 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1374,(R Z5382 u90 90),Z1374,Z1374⟩,⟨Z2240,Z6366,Z2240,Z2240⟩,⟨(R u57 Z2920 57),Z7140,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z4382 u93 93) u106 106),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u96 Z1649 96),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2414 15),(R (R Z6670 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3093,Z7270,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,Z7466,(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,Z4652,Z968,Z968⟩,⟨Z1945,Z5853,Z1945,Z1945⟩,⟨Z2661,(R (R Z6880 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R Z277 u86 86),Z3776,(R (R Z7642 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1180,(R (R (R Z5181 u62 62) u86 86) u126 126),Z1180,Z1180⟩,⟨Z2082,Z6178,Z2082,Z2082⟩,⟨(R u53 Z2757 53),Z7013,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4199 u93 93),(R (R Z7826 u64 64) u128 128),(R Z545 u79 79)⟩,⟨Z1396,(R (R (R Z5413 u62 62) u90 90) u126 126),Z1396,Z1396⟩,⟨Z2273,Z6442,Z2273,Z2273⟩,⟨(R u121 Z2938 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4416 u62 62) u93 93) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1735,(R (R Z5703 u62 62) u126 126),Z1735,Z1735⟩,⟨Z2456,(R (R Z6710 u64 64) u128 128),Z2456,Z2456⟩,⟨(R Z3232 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3629,Z7486,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4687 u62 62) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R (R Z5872 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2693,Z6909,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z347 4),Z3826,(R (R Z7684 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z5232 u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2154,Z6234,Z2154,Z2154⟩,⟨(R u117 Z2834 117),Z7044,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4248 u62 62) u126 126),(R (R Z7851 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u96 Z1439 96),(R (R Z5492 u62 62) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2318,Z6500,Z2318,Z2318⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z7195,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4508 u62 62) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z1797 103),(R Z5775 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2482,Z6749,Z2482,Z2482⟩,⟨Z3353,Z7340,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,Z7549,(R u68 Z165 68)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4718,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u103 Z2022 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2716,Z6928,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z392 1),Z3861,Z7724,(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),(R (R Z5305 u62 62) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2216,Z6301,Z2216,Z2216⟩,⟨Z2891,(R (R Z7081 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4330 u106 106),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u15 Z1572 15),(R (R (R Z5557 u62 62) u93 93) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2350,(R (R Z6600 u64 64) u128 128),Z2350,Z2350⟩,⟨(R u121 Z3036 121),(R (R Z7237 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z875,(R (R (R Z4581 u62 62) u106 106) u126 126),Z875,Z875⟩,⟨(R u4 Z1837 4),Z5795,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6790,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,Z7392,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z7403,(R u1 Z8 1)⟩,⟨Z888,(R Z4588 u106 106),Z888,Z888⟩,⟨(R u68 Z1854 68),(R (R Z5805 u62 62) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6803,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3710,(R (R Z7556 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1100 u30 30),Z4727,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u103 Z2027 103),Z6042,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2725 53),Z6937,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R (R Z7732 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1347,Z5311,Z1347,Z1347⟩,⟨Z2224,Z6326,Z2224,Z2224⟩,⟨Z2901,Z7092,Z2901,Z2901⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4352,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1597,(R Z5576 u93 93),Z1597,Z1597⟩,⟨(R u78 Z2383 78),Z6634,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3041 121),Z7257,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7443 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z945,Z4624,Z945,Z945⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5837 u62 62) u126 126),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2610,Z6857,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z214 65),Z3738,Z7609,(R u65 Z214 65)⟩,⟨Z1163,(R (R (R Z5136 u62 62) u86 86) u126 126),Z1163,Z1163⟩,⟨(R u103 Z2062 103),Z6128,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2744 117),Z6975,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4175 u86 86),Z7799,(R u15 Z500 15)⟩,⟨Z1381,(R (R (R Z5401 u62 62) u90 90) u126 126),Z1381,Z1381⟩,⟨Z2248,Z6386,Z2248,Z2248⟩,⟨(R u57 Z2927 57),Z7149,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4391 u93 93),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1680,Z5684,Z1680,Z1680⟩,⟨Z2430,Z6678,Z2430,Z2430⟩,⟨(R Z3101 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,Z7472,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4670,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨Z2668,Z6886,Z2668,Z2668⟩⟩,⟨⟨(R u103 Z311 103),Z3784,Z7661,(R u103 Z311 103)⟩,⟨Z1198,(R Z5193 u90 90),Z1198,Z1198⟩,⟨(R u121 Z2121 121),Z6210,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2782 117),Z7028,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4227,Z7834,(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z5429 u62 62) u93 93) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2285,Z6470,Z2285,Z2285⟩,⟨(R u121 Z2943 121),Z7180,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4478,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1760 u106 106),(R Z5756 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2465,Z6723,Z2465,Z2465⟩,⟨(R Z3258 u128 128),Z7300,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,Z7510,(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z4698,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨Z2700,Z6914,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z365 68),Z3833,Z7702,(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u117 Z2845 117),Z7056,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z595,(R Z4283 u90 90),Z595,Z595⟩,⟨(R Z1472 u30 30),(R (R Z5501 u62 62) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2325,Z6518,Z2325,Z2325⟩,⟨(R u57 Z3010 57),Z7200,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4558 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1808 103),(R Z5780 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2491,Z6760,Z2491,Z2491⟩,⟨Z3373,Z7367,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7420,(R u1 Z12 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4600,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1862 68),(R (R Z5812 u62 62) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2582,Z6821,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z174 68),Z3718,Z7561,(R u68 Z174 68)⟩,⟨Z1134,(R (R Z4732 u62 62) u126 126),Z1134,Z1134⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,⟨(R u53 Z2729 53),Z6942,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,Z7779,(R u65 Z427 65)⟩,⟨Z1363,(R (R (R Z5325 u62 62) u90 90) u126 126),Z1363,Z1363⟩,⟨Z2233,Z6342,Z2233,Z2233⟩,⟨Z2908,Z7115,Z2908,Z2908⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z4361 u62 62) u126 126),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5585 u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2402,(R (R Z6650 u64 64) u128 128),Z2402,Z2402⟩,⟨Z3072,Z7263,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z7458,(R u65 Z29 65)⟩,⟨Z954,Z4640,Z954,Z954⟩,⟨(R u117 Z1917 117),Z5843,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2635,(R (R Z6862 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨Z228,Z3758,Z7624,Z228⟩,⟨Z1169,(R (R (R (R Z5155 u62 62) u86 86) u106 106) u126 126),Z1169,Z1169⟩,⟨Z2067,Z6146,Z2067,Z2067⟩,⟨(R u117 Z2749 117),Z6989,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z523,(R (R (R Z4182 u62 62) u86 86) u126 126),(R (R Z7811 u64 64) u128 128),Z523⟩,⟨Z1388,(R Z5405 u90 90),Z1388,Z1388⟩,⟨Z2258,Z6402,Z2258,Z2258⟩,⟨(R u121 Z2931 121),Z7160,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4407 u93 93),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1700 65),Z5694,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),(R (R Z6688 u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3105,Z7283,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,Z7476,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4676,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,(R (R Z5864 u62 62) u126 126),Z1963,Z1963⟩,⟨Z2677,(R (R Z6900 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z334,Z3799,Z7669,Z334⟩,⟨(R Z1208 u32 32),(R Z5208 u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),Z6218,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2807 53),Z7034,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4239,(R (R Z7841 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R Z5466 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2291 u106 106),Z6482,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2948 57),Z7185,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4491,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1764 u106 106),(R Z5765 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2475 u64 64),Z6733,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3263,Z7304,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3649,Z7536,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R (R Z4703 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2011 103),Z6002,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2706,Z6920,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z373 68),Z3840,Z7708,(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R (R Z5290 u62 62) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2195,Z6282,Z2195,Z2195⟩,⟨Z2859,Z7070,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4305 u62 62) u90 90) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1565 15),(R (R Z5508 u62 62) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2342,(R (R Z6532 u64 64) u128 128),Z2342,Z2342⟩,⟨(R u57 Z3014 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4567 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2502,Z6771,Z2502,Z2502⟩,⟨Z3380,Z7380,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7427,(R u1 Z16 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4610,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u53 Z1879 53),Z5822,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2599,Z6831,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z181 1),Z3725,Z7567,(R u1 Z181 1)⟩,⟨Z1148,(R (R (R Z5078 u86 86) u90 90) u106 106),Z1148,Z1148⟩,⟨(R Z2052 u39 39),Z6078,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2736 53),Z6947,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z436,Z3914,(R (R Z7786 u64 64) u128 128),Z436⟩,⟨Z1370,(R (R Z5339 u90 90) u93 93),Z1370,Z1370⟩,⟨Z2237,Z6351,Z2237,Z2237⟩,⟨(R u57 Z2914 57),Z7126,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4366,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5666 u106 106),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u15 Z2408 15),Z6662,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3086,Z7267,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7462,(R u65 Z33 65)⟩,⟨Z964,(R (R Z4644 u62 62) u126 126),Z964,Z964⟩,⟨Z1937,Z5849,Z1937,Z1937⟩,⟨Z2658,Z6874,Z2658,Z2658⟩⟩,⟨⟨(R Z254 u14 14),Z3762,Z7639,(R Z254 u14 14)⟩,⟨Z1177,(R (R (R Z5170 u62 62) u86 86) u126 126),Z1177,Z1177⟩,⟨Z2072,(R (R Z6168 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2753,(R (R Z7008 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z541 u79 79),Z4195,(R (R Z7817 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1392,(R Z5409 u90 90),Z1392,Z1392⟩,⟨Z2266,Z6426,Z2266,Z2266⟩,⟨(R u121 Z2935 121),Z7167,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4413 u62 62) u93 93) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1726,Z5699,Z1726,Z1726⟩,⟨(R Z2450 u79 79),(R (R Z6700 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7289 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4683,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1967,(R (R Z5868 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2683,Z6905,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z341 4),Z3806,(R (R Z7677 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),(R (R Z5220 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2147,(R (R Z6229 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u53 Z2819 53),Z7038,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4245 u62 62) u126 126),(R (R Z7847 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1429,Z5478,Z1429,Z1429⟩,⟨Z2295,(R (R Z6491 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u57 Z2955 57),Z7191,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4505 u62 62) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1789,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1789,Z1789⟩,⟨(R Z2479 u64 64),Z6745,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3341,(R (R Z7331 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,Z7542,(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R (R Z4713 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2016 103),Z6018,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2713,Z6925,Z2713,Z2713⟩⟩,⟨⟨Z384,Z3858,Z7719,Z384⟩,⟨Z1296,Z5297,Z1296,Z1296⟩,⟨Z2210,(R (R Z6292 u64 64) u128 128),Z2210,Z2210⟩,⟨(R Z2881 u64 64),Z7077,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4311 u90 90),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u15 Z1569 15),(R (R (R (R Z5549 u62 62) u93 93) u106 106) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2347,Z6594,Z2347,Z2347⟩,⟨(R u121 Z3027 121),Z7224,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z859,(R Z4578 u106 106),Z859,Z859⟩,⟨(R u4 Z1833 4),Z5789,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2506 u128 128),Z6785,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3415,Z7388,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7438,(R u65 Z21 65)⟩,⟨Z940,(R (R Z4616 u62 62) u126 126),Z940,Z940⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5833 u62 62) u126 126),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2606,Z6851,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z207 65),Z3730,Z7586,(R u65 Z207 65)⟩,⟨Z1156,(R (R (R (R Z5113 u62 62) u86 86) u93 93) u126 126),Z1156,Z1156⟩,⟨(R u103 Z2058 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2740 117),Z6960,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4143 u86 86),Z7791,(R Z462 u14 14)⟩,⟨Z1375,(R Z5383 u90 90),Z1375,Z1375⟩,⟨Z2241,Z6368,Z2241,Z2241⟩,⟨(R u57 Z2921 57),Z7141,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z4384 u93 93) u106 106),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5671 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u15 Z2417 15),(R (R Z6672 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3094,(R (R Z7271 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,Z4656,Z969,Z969⟩,⟨Z1948,Z5854,Z1948,Z1948⟩,⟨Z2663,(R (R Z6882 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z281,Z3778,Z7655,Z281⟩,⟨Z1181,(R (R (R Z5185 u62 62) u86 86) u126 126),Z1181,Z1181⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u53 Z2759 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,Z4208,(R (R Z7829 u64 64) u128 128),Z546⟩,⟨Z1397,(R (R (R Z5415 u62 62) u90 90) u126 126),Z1397,Z1397⟩,⟨Z2274,(R (R Z6446 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u121 Z2939 121),Z7173,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4418 u93 93),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1736,(R (R Z5705 u62 62) u126 126),Z1736,Z1736⟩,⟨Z2458,(R (R Z6712 u64 64) u128 128),Z2458,Z2458⟩,⟨(R Z3233 u64 64),Z7295,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,(R (R Z7487 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R Z4688 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,Z5954,Z1972,Z1972⟩,⟨Z2694,Z6910,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z351 4),Z3827,(R (R Z7686 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1231 u86 86),(R (R (R Z5233 u62 62) u93 93) u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2156,Z6238,Z2156,Z2156⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7048,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4250,(R (R Z7852 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R Z1444 u90 90),Z5493,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2319,Z6502,Z2319,Z2319⟩,⟨(R u57 Z3000 57),Z7196,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4510,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1799,(R Z5776 u106 106),Z1799,Z1799⟩,⟨Z2484,Z6752,Z2484,Z2484⟩,⟨Z3355,(R (R Z7342 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,(R (R Z7551 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1079,Z4719,Z1079,Z1079⟩,⟨(R u103 Z2023 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2717,Z6929,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z395 1),Z3863,(R (R Z7726 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1312,Z5306,Z1312,Z1312⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨Z2892,Z7082,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z682 78),Z4334,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1573 15),(R (R (R Z5564 u62 62) u93 93) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2353,Z6620,Z2353,Z2353⟩,⟨(R u121 Z3037 121),Z7243,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z879,(R (R (R Z4582 u62 62) u106 106) u126 126),Z879,Z879⟩,⟨(R u4 Z1838 4),Z5797,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6792 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R (R Z7394 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z7405,(R u1 Z9 1)⟩,⟨Z889,Z4592,Z889,Z889⟩,⟨(R u68 Z1857 68),Z5806,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2560,(R (R Z6805 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z171 68),Z3712,Z7557,(R u68 Z171 68)⟩,⟨(R Z1101 u30 30),Z4728,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2028 103),Z6046,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2726 53),Z6938,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,Z7771,(R u65 Z421 65)⟩,⟨Z1348,(R (R Z5312 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2225,Z6330,Z2225,Z2225⟩,⟨Z2904,Z7104,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z687 78),Z4355,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R (R Z5579 u62 62) u93 93) u126 126),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u78 Z2389 78),Z6638,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3052,Z7260,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,Z7455,(R u65 Z26 65)⟩,⟨Z948,Z4628,Z948,Z948⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5838,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2611,Z6858,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z218 65),Z3739,Z7615,(R u65 Z218 65)⟩,⟨Z1165,(R (R Z5148 u86 86) u106 106),Z1165,Z1165⟩,⟨(R u103 Z2064 103),Z6134,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2745 117),Z6976,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4176 u86 86),Z7801,(R u15 Z512 15)⟩,⟨Z1384,(R Z5402 u90 90),Z1384,Z1384⟩,⟨Z2253,Z6394,Z2253,Z2253⟩,⟨(R u57 Z2928 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4395 u93 93),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1689 65),(R (R Z5685 u62 62) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2432 103),Z6682,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3102,Z7279,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4671,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1957,(R (R Z5860 u62 62) u126 126),Z1957,Z1957⟩,⟨Z2671,Z6889,Z2671,Z2671⟩⟩,⟨⟨(R u103 Z317 103),Z3786,Z7663,(R u103 Z317 103)⟩,⟨(R Z1203 u32 32),(R Z5201 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z6213,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2785 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4228,(R (R Z7836 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R Z1417 u32 32),Z5447,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2287,Z6474,Z2287,Z2287⟩,⟨(R u121 Z2944 121),Z7182,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4480,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1761,(R Z5758 u106 106),Z1761,Z1761⟩,⟨Z2467,Z6724,Z2467,Z2467⟩,⟨(R Z3259 u128 128),Z7301,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R (R Z7511 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),Z4700,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2007 103),Z5978,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2701,Z6915,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z366 68),Z3835,Z7703,(R u68 Z366 68)⟩,⟨(R u57 Z1245 57),(R Z5276 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7057,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z599,(R Z4287 u90 90),Z599,Z599⟩,⟨Z1473,(R (R Z5504 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2330,Z6526,Z2330,Z2330⟩,⟨(R u57 Z3011 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4562 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1815,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1815,Z1815⟩,⟨Z2493,Z6761,Z2493,Z2493⟩,⟨Z3375,(R (R Z7369 u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R (R Z7422 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z913 u86 86),Z4604,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1863 68),(R (R Z5814 u62 62) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2583,Z6823,Z2583,Z2583⟩⟩,⟨⟨Z175,Z3719,(R (R Z7563 u64 64) u128 128),Z175⟩,⟨Z1135,(R Z5066 u86 86),Z1135,Z1135⟩,⟨Z2045,Z6058,Z2045,Z2045⟩,⟨(R u53 Z2731 53),Z6943,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R (R Z7781 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1364,(R (R Z5331 u90 90) u93 93),Z1364,Z1364⟩,⟨Z2234,(R (R Z6346 u64 64) u128 128),Z2234,Z2234⟩,⟨(R Z2909 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4362 u62 62) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1637 96),(R (R (R Z5586 u62 62) u93 93) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2404,(R (R Z6652 u64 64) u128 128),Z2404,Z2404⟩,⟨(R Z3073 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,Z7459,(R u65 Z30 65)⟩,⟨Z956,(R (R Z4641 u62 62) u126 126),Z956,Z956⟩,⟨Z1924,(R (R Z5845 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2639,Z6865,Z2639,Z2639⟩⟩,⟨⟨Z244,Z3759,(R (R Z7626 u64 64) u128 128),Z244⟩,⟨Z1172,(R (R Z5156 u86 86) u106 106),Z1172,Z1172⟩,⟨Z2068,Z6150,Z2068,Z2068⟩,⟨(R u117 Z2750 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z529,(R (R (R Z4183 u62 62) u86 86) u126 126),Z7812,Z529⟩,⟨Z1389,(R (R (R Z5406 u62 62) u90 90) u126 126),Z1389,Z1389⟩,⟨Z2259,Z6406,Z2259,Z2259⟩,⟨(R u121 Z2932 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4408 u93 93),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1706,Z5695,Z1706,Z1706⟩,⟨Z2439,Z6694,Z2439,Z2439⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7284,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R (R Z7478 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4679,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1964,Z5865,Z1964,Z1964⟩,⟨Z2678,Z6901,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z3801,Z7671,(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),Z5210,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2131 u106 106),Z6222,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2808 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4240,(R (R Z7842 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1425 96),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2292 u106 106),Z6486,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2949 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z758,Z4496,Z758,Z758⟩,⟨Z1765,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1765,Z1765⟩,⟨Z2476,Z6734,Z2476,Z2476⟩,⟨Z3317,(R (R Z7306 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3651,(R (R Z7538 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1030 53),(R (R Z4704 u62 62) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u103 Z2012 103),Z6006,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2707,Z6921,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),Z3841,Z7715,(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z6284,Z2196,Z2196⟩,⟨Z2866,Z7071,Z2866,Z2866⟩⟩,⟨⟨Z619,(R (R (R Z4306 u62 62) u90 90) u126 126),Z619,Z619⟩,⟨Z1566,(R (R (R Z5530 u62 62) u93 93) u126 126),Z1566,Z1566⟩,⟨Z2344,Z6581,Z2344,Z2344⟩,⟨(R u57 Z3015 57),Z7216,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4568 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2503 u128 128),Z6776,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3382,(R (R Z7382 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,Z7428,(R u1 Z17 1)⟩,⟨Z917,Z4612,Z917,Z917⟩,⟨(R u53 Z1888 53),(R (R Z5826 u62 62) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2600,Z6833,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z182 1),Z3726,Z7576,(R u1 Z182 1)⟩,⟨Z1151,(R (R Z5081 u86 86) u90 90),Z1151,Z1151⟩,⟨(R Z2055 u39 39),Z6082,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2737 117),Z6952,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z450,(R Z3935 u106 106),Z7787,Z450⟩,⟨Z1372,(R (R (R Z5361 u62 62) u90 90) u126 126),Z1372,Z1372⟩,⟨Z2238,Z6354,Z2238,Z2238⟩,⟨(R u57 Z2917 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4367,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5667 u106 106),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u15 Z2411 15),Z6664,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3088,Z7268,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7464,(R u65 Z34 65)⟩,⟨Z966,Z4647,Z966,Z966⟩,⟨Z1939,(R (R Z5850 u62 62) u126 126),Z1939,Z1939⟩,⟨Z2659,(R (R Z6877 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z263 78),Z3763,Z7640,(R u78 Z263 78)⟩,⟨Z1178,(R (R (R Z5176 u62 62) u86 86) u126 126),Z1178,Z1178⟩,⟨Z2073,Z6170,Z2073,Z2073⟩,⟨(R u53 Z2754 53),Z7010,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z543,Z4196,Z7819,Z543⟩,⟨Z1393,(R (R (R Z5410 u62 62) u90 90) u126 126),Z1393,Z1393⟩,⟨Z2267,Z6430,Z2267,Z2267⟩,⟨(R u121 Z2936 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4414 u62 62) u93 93) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1729,(R (R Z5700 u62 62) u126 126),Z1729,Z1729⟩,⟨Z2454,(R (R Z6706 u64 64) u128 128),Z2454,Z2454⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7290,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3613,Z7483,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4685 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,(R (R Z5869 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2684,Z6906,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z345 4),Z3808,(R (R Z7681 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1218,(R (R Z5225 u93 93) u106 106),Z1218,Z1218⟩,⟨Z2149,(R (R Z6230 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u53 Z2821 53),Z7040,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4246 u62 62) u126 126),(R (R Z7848 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1430,(R (R Z5479 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2299,(R (R Z6492 u64 64) u128 128),Z2299,Z2299⟩,⟨(R u57 Z2956 57),Z7193,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4506 u62 62) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1790 u39 39),(R Z5773 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2480 u64 64),(R (R Z6747 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,Z7543,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z4714 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2018 103),Z6020,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2714,Z6926,Z2714,Z2714⟩⟩,⟨⟨Z387,Z3859,Z7720,Z387⟩,⟨Z1302,(R (R Z5301 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2212,Z6294,Z2212,Z2212⟩,⟨Z2882,Z7078,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z679 78),(R Z4315 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u15 Z1570 15),(R Z5551 u93 93),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2348,(R (R Z6597 u64 64) u128 128),Z2348,Z2348⟩,⟨(R u121 Z3028 121),(R (R Z7226 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z864,(R Z4579 u106 106),Z864,Z864⟩,⟨(R u4 Z1834 4),Z5793,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2507,Z6787,Z2507,Z2507⟩,⟨Z3417,Z7389,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,Z7439,(R u65 Z22 65)⟩,⟨Z941,Z4618,Z941,Z941⟩,⟨(R u117 Z1903 117),Z5834,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2607,Z6853,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z208 65),Z3733,(R (R Z7587 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1158,(R (R Z5114 u86 86) u93 93),Z1158,Z1158⟩,⟨(R u103 Z2059 103),Z6110,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2741 117),Z6964,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4152 u86 86) u106 106),(R (R Z7793 u64 64) u128 128),(R Z466 u14 14)⟩,⟨Z1377,(R (R (R Z5388 u62 62) u90 90) u126 126),Z1377,Z1377⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R u57 Z2922 57),Z7142,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4386 u93 93),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1659,Z5675,Z1659,Z1659⟩,⟨(R u15 Z2420 15),Z6673,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3098,Z7272,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,Z7468,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R (R Z4666 u62 62) u126 126),Z970,Z970⟩,⟨Z1949,(R (R Z5855 u62 62) u126 126),Z1949,Z1949⟩,⟨Z2665,(R (R Z6883 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z289 15),Z3780,Z7657,(R u15 Z289 15)⟩,⟨Z1182,(R (R (R Z5188 u62 62) u86 86) u126 126),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2760 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4214 u106 106),(R (R Z7831 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1398,(R (R (R Z5417 u62 62) u90 90) u126 126),Z1398,Z1398⟩,⟨Z2275,(R (R Z6448 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 Z2940 121),Z7176,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4419 u93 93),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1741,(R (R Z5707 u62 62) u126 126),Z1741,Z1741⟩,⟨Z2459,Z6715,Z2459,Z2459⟩,⟨(R Z3234 u64 64),Z7296,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,(R (R Z7488 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),Z4690,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨Z2697,Z6911,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z352 4),Z3828,(R (R Z7687 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1235,(R Z5234 u93 93),Z1235,Z1235⟩,⟨Z2157,Z6242,Z2157,Z2157⟩,⟨(R u117 Z2836 117),Z7050,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4251,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1469 u30 30),Z5494,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z6506,Z2320,Z2320⟩,⟨(R u57 Z3001 57),Z7197,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4512,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1802 103),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2485,Z6755,Z2485,Z2485⟩,⟨Z3357,Z7350,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,Z7552,(R u68 Z167 68)⟩,⟨Z1082,Z4720,Z1082,Z1082⟩,⟨(R u103 Z2024 103),Z6032,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2718,(R (R Z6931 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u1 Z396 1),Z3866,Z7727,(R u1 Z396 1)⟩,⟨(R Z1313 u30 30),(R (R Z5308 u62 62) u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2220,Z6306,Z2220,Z2220⟩,⟨Z2895,Z7087,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z683 78),Z4344,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1584 96),(R (R (R Z5570 u62 62) u93 93) u126 126),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2359,(R (R Z6626 u64 64) u128 128),Z2359,Z2359⟩,⟨(R u121 Z3038 121),Z7244,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z882,(R (R (R Z4583 u62 62) u106 106) u126 126),Z882,Z882⟩,⟨(R u68 Z1848 68),(R (R Z5800 u62 62) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6798,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z7395,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,Z7408,(R u1 Z10 1)⟩,⟨Z890,Z4596,Z890,Z890⟩,⟨(R u68 Z1859 68),Z5808,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z6810,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z172 68),Z3713,Z7558,(R u68 Z172 68)⟩,⟨Z1129,(R (R Z4730 u62 62) u126 126),Z1129,Z1129⟩,⟨(R u103 Z2029 103),Z6048,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2727 53),Z6940,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3882,Z7772,(R u65 Z422 65)⟩,⟨Z1349,(R Z5315 u90 90),Z1349,Z1349⟩,⟨Z2228,Z6334,Z2228,Z2228⟩,⟨(R Z2906 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4356,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R Z5582 u62 62) u93 93) u126 126),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6642,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3061,Z7261,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,Z7456,(R u65 Z27 65)⟩,⟨Z950,Z4632,Z950,Z950⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5839,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2623,Z6859,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z219 65),Z3741,(R (R Z7617 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1166,(R (R Z5150 u86 86) u106 106),Z1166,Z1166⟩,⟨(R u103 Z2065 103),Z6136,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2747 117),Z6979,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,(R Z4179 u86 86),(R (R Z7802 u64 64) u128 128),Z517⟩,⟨Z1386,(R Z5403 u90 90),Z1386,Z1386⟩,⟨Z2254,(R (R Z6398 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u57 Z2929 57),Z7155,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4398 u93 93),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1692 65),(R (R Z5691 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,(R (R Z6685 u64 64) u128 128),Z2433,Z2433⟩,⟨(R Z3103 u128 128),Z7280,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,Z7474,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4672,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1961,Z5861,Z1961,Z1961⟩,⟨Z2672,Z6890,Z2672,Z2672⟩⟩,⟨⟨(R u103 Z323 103),Z3787,Z7665,(R u103 Z323 103)⟩,⟨Z1205,(R (R (R Z5206 u62 62) u90 90) u126 126),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z6214,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2805 u86 86) u126 126),Z7031,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u4 Z560 4),Z4234,Z7837,(R u4 Z560 4)⟩,⟨Z1418,(R (R Z5452 u62 62) u126 126),Z1418,Z1418⟩,⟨(R Z2289 u106 106),Z6478,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2945 121),Z7183,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4487,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),(R (R (R Z5759 u62 62) u106 106) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2469,Z6725,Z2469,Z2469⟩,⟨(R Z3260 u128 128),Z7302,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,Z7519,(R u4 Z154 4)⟩,⟨Z1018,(R (R Z4701 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u103 Z2008 103),Z5982,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2703,(R (R Z6916 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R (R Z7704 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),Z5278,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,Z6274,Z2193,Z2193⟩,⟨(R u117 Z2847 117),Z7065,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4291 u90 90),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1553,(R (R Z5506 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2334,(R (R Z6529 u64 64) u128 128),Z2334,Z2334⟩,⟨(R u57 Z3012 57),Z7202,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4564 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5782 u106 106),Z1818,Z1818⟩,⟨Z2495,(R (R Z6763 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3376,Z7373,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,Z7423,(R u1 Z14 1)⟩,⟨(R Z914 u90 90),Z4607,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1864 68),(R (R Z5816 u62 62) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2585,Z6825,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3721,(R (R Z7565 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1141,(R (R (R Z5071 u62 62) u86 86) u126 126),Z1141,Z1141⟩,⟨Z2047,Z6060,Z2047,Z2047⟩,⟨(R u53 Z2732 53),Z6944,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,Z7782,(R u65 Z430 65)⟩,⟨Z1367,(R (R Z5333 u90 90) u93 93),Z1367,Z1367⟩,⟨Z2235,(R (R Z6348 u64 64) u128 128),Z2235,Z2235⟩,⟨(R Z2910 u128 128),Z7122,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z4363 u62 62) u126 126),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u96 Z1638 96),(R Z5663 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2405 15),Z6654,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3074 u64 64),Z7265,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R (R Z7460 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z958,(R (R Z4642 u62 62) u126 126),Z958,Z958⟩,⟨Z1931,Z5846,Z1931,Z1931⟩,⟨Z2646,(R (R Z6868 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z249 u14 14),Z3760,(R (R Z7629 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1175,(R Z5162 u86 86),Z1175,Z1175⟩,⟨Z2070,Z6154,Z2070,Z2070⟩,⟨(R u117 Z2751 117),Z7005,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z535,(R (R (R Z4184 u62 62) u86 86) u126 126),(R (R Z7814 u64 64) u128 128),Z535⟩,⟨Z1390,(R Z5407 u90 90),Z1390,Z1390⟩,⟨Z2261,Z6414,Z2261,Z2261⟩,⟨(R u121 Z2933 121),Z7164,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4410 u93 93),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1712,(R (R Z5696 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u103 Z2441 103),(R (R Z6697 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7286 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,Z7479,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4680,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1965,(R (R Z5866 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2679,Z6902,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z3803,(R (R Z7672 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1215,(R Z5212 u106 106),Z1215,Z1215⟩,⟨Z2140,Z6224,Z2140,Z2140⟩,⟨(R u53 Z2810 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4242,Z7843,(R u4 Z566 4)⟩,⟨(R u96 Z1426 96),Z5473,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2293,(R (R Z6489 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u57 Z2950 57),Z7189,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4499,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1787 u39 39),(R Z5768 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2477 u64 64),Z6740,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3331,Z7317,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3661,Z7540,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z4706,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2013 103),Z6010,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2709,Z6923,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z378 68),Z3854,(R (R Z7717 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5293,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2198,Z6286,Z2198,Z2198⟩,⟨Z2878,Z7073,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4307 u62 62) u90 90) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u15 Z1567 15),(R Z5531 u93 93),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2345,Z6582,Z2345,Z2345⟩,⟨Z3024,Z7220,Z3024,Z3024⟩⟩,⟨⟨(R u65 Z851 65),(R Z4570 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R Z5787 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2504 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3412,Z7385,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7431,(R u1 Z18 1)⟩,⟨Z935,(R (R Z4614 u62 62) u126 126),Z935,Z935⟩,⟨(R u53 Z1891 53),Z5827,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2601,Z6835,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z202 65),Z3727,(R (R Z7577 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1153,(R (R (R (R Z5086 u62 62) u86 86) u90 90) u126 126),Z1153,Z1153⟩,⟨Z2056,Z6094,Z2056,Z2056⟩,⟨(R u117 Z2738 117),Z6956,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z456,(R (R Z3967 u62 62) u126 126),Z7788,Z456⟩,⟨Z1373,(R (R (R (R Z5380 u62 62) u90 90) u106 106) u126 126),Z1373,Z1373⟩,⟨Z2239,Z6358,Z2239,Z2239⟩,⟨(R u57 Z2918 57),Z7137,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4376 u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5669 u106 106),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2413,Z6666,Z2413,Z2413⟩,⟨Z3092,Z7269,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7465,Z35⟩,⟨Z967,Z4648,Z967,Z967⟩,⟨Z1942,(R (R Z5852 u62 62) u126 126),Z1942,Z1942⟩,⟨Z2660,Z6878,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z269 78),Z3775,Z7641,(R u78 Z269 78)⟩,⟨Z1179,(R Z5177 u86 86),Z1179,Z1179⟩,⟨Z2076,Z6174,Z2076,Z2076⟩,⟨(R u53 Z2756 53),Z7012,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4198 u93 93),(R (R Z7822 u64 64) u128 128),(R Z544 u79 79)⟩,⟨Z1394,(R Z5412 u90 90),Z1394,Z1394⟩,⟨Z2268,Z6434,Z2268,Z2268⟩,⟨(R u121 Z2937 121),(R (R Z7171 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4415 u62 62) u93 93) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1734,Z5702,Z1734,Z1734⟩,⟨Z2455,(R (R Z6708 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3211,(R (R Z7291 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3620,(R (R Z7485 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4686 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1969,(R (R Z5871 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2691,Z6908,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z346 4),Z3823,Z7682,(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R Z5228 u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2151,(R (R Z6232 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u117 Z2833 117),Z7042,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4247 u62 62) u126 126),(R (R Z7850 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u96 Z1438 96),(R (R Z5486 u62 62) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2316,Z6498,Z2316,Z2316⟩,⟨(R u121 Z2974 121),Z7194,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4507 u62 62) u126 126),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u103 Z1796 103),(R Z5774 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2481,Z6748,Z2481,Z2481⟩,⟨Z3352,Z7334,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,(R (R Z7545 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z4716 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2021 103),Z6022,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2715,Z6927,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R (R Z7722 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),Z5302,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2215,Z6298,Z2215,Z2215⟩,⟨(R Z2883 u64 64),Z7079,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4324,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1571,(R Z5556 u93 93),Z1571,Z1571⟩,⟨Z2349,(R (R Z6598 u64 64) u128 128),Z2349,Z2349⟩,⟨(R u121 Z3029 121),Z7235,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z869,(R Z4580 u106 106),Z869,Z869⟩,⟨(R u4 Z1836 4),(R (R Z5794 u62 62) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6789,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R (R Z7391 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7440,(R u65 Z23 65)⟩,⟨Z942,Z4619,Z942,Z942⟩,⟨(R u117 Z1905 117),(R (R Z5835 u62 62) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2608,(R (R Z6855 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z212 65),Z3735,Z7601,(R u65 Z212 65)⟩,⟨Z1160,(R (R Z5128 u86 86) u106 106),Z1160,Z1160⟩,⟨(R u103 Z2060 103),Z6122,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2742 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4167 u86 86),(R (R Z7795 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨Z1378,(R (R (R Z5395 u62 62) u90 90) u126 126),Z1378,Z1378⟩,⟨Z2243,Z6378,Z2243,Z2243⟩,⟨(R u57 Z2925 57),Z7143,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4387 u93 93),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u1 Z1663 1),Z5677,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z6674,Z2428,Z2428⟩,⟨(R Z3099 u128 128),Z7273,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,Z7469,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4667 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1951,Z5856,Z1951,Z1951⟩,⟨Z2666,Z6884,Z2666,Z2666⟩⟩,⟨⟨(R u15 Z295 15),Z3782,(R (R Z7659 u64 64) u128 128),(R u15 Z295 15)⟩,⟨Z1186,(R (R (R Z5190 u62 62) u86 86) u126 126),Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z6190,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2763 53),Z7023,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4216 u106 106),(R (R Z7832 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1409,(R Z5419 u93 93),Z1409,Z1409⟩,⟨Z2276,Z6450,Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z7177,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4420 u93 93),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1744,(R Z5753 u106 106),Z1744,Z1744⟩,⟨Z2461,Z6716,Z2461,Z2461⟩,⟨(R Z3235 u64 64),Z7298,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3635,Z7493,(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),Z4692,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,Z5966,Z1974,Z1974⟩,⟨Z2698,Z6912,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z353 4),Z3829,Z7697,(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R (R Z5256 u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2159,Z6246,Z2159,Z2159⟩,⟨(R u117 Z2843 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4255 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1470 u30 30),(R (R Z5497 u62 62) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,Z6510,Z2321,Z2321⟩,⟨(R u57 Z3002 57),Z7198,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4554 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1803 103),(R Z5778 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2487,Z6756,Z2487,Z2487⟩,⟨Z3359,(R (R Z7352 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,Z7553,(R u68 Z168 68)⟩,⟨Z1088,(R (R Z4722 u62 62) u126 126),Z1088,Z1088⟩,⟨(R u103 Z2025 103),Z6034,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2722 53),Z6934,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R (R Z7729 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1341,Z5309,Z1341,Z1341⟩,⟨Z2221,Z6318,Z2221,Z2221⟩,⟨Z2897,Z7089,Z2897,Z2897⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4346,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u96 Z1586 96),(R Z5571 u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2376,(R (R Z6628 u64 64) u128 128),Z2376,Z2376⟩,⟨(R u121 Z3039 121),Z7245,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z885,(R (R (R Z4584 u62 62) u106 106) u126 126),Z885,Z885⟩,⟨(R u68 Z1851 68),Z5801,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6801,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R (R Z7396 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33439 ok33439)
