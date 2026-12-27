import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s38248 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178765) (lf 7969885240535582031904) (lf 90117)) (node (lf 127004935774371) (lf 112159246368844) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758931139) (lf 1135033558256894004) (lf 13758931139) (lf 13758931139)) (node (lf 15906709701) (lf 7674566188674247294990) (lf 15906709701) (lf 15906709701))) (node (node (lf 1384593) (lf 3440955) (lf 8117504232420335550502) (lf 1384593)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 1130517865075179532) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056431) (lf 7969714097152671875092) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3482023) (lf 8560289150480558047288) (lf 14027202705)) (node (lf 11879686289) (lf 126458199326806) (lf 11879686289) (lf 11879686289)) (node (lf 14832787605) (lf 140749300326448) (lf 14832787605) (lf 14832787605)) (node (lf 9445818464107210014896) (lf 7674566193072293806102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1270064576834265098) (lf 16107233392) (lf 8560289163674697580624) (lf 1270064576834265098)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 8191029985643268849676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058409375531192) (lf 1153009475872096282) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1204359) (lf 3293461) (lf 8560289137286418513952) (lf 1204359)) (node (lf 3825606697) (lf 119855693643854) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1080983764853276726) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 7674692289463813898254) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624254603) (lf 3162439) (lf 1153024870511509552) (lf 13624254603)) (node (lf 26941189349415) (lf 138550143057966) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1130522263658627092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 7231916391796985692180) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 3391869) (lf 1153042463503122492) (lf 14161207443)) (node (lf 33538930286613) (lf 139654083887216) (lf 33538930286613) (lf 33538930286613)) (node (lf 65427317923927) (lf 1130517868296405052) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056439) (lf 8191102048734865047574) (lf 2056439) (lf 2056439))) (node (node (lf 14832328845) (lf 918828887084204039) (lf 14832328845) (lf 14832328845)) (node (lf 34638576148527) (lf 981880382318608430) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241869901) (lf 6936723446222775697420) (lf 6241869901) (lf 6241869901)) (node (lf 14020088513050675216444) (lf 1153042461221421082) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1351813) (lf 3178789) (lf 1153024869706203172) (lf 1351813)) (node (lf 3959791659) (lf 1080981567373705302) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 981896874993238092) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487591464) (lf 1153042460416114702) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758505101) (lf 3293529) (lf 1153035865627951152) (lf 13758505101)) (node (lf 131404458762415) (lf 14362001462) (lf 131404458762415) (lf 131404458762415)) (node (lf 7583965263) (lf 1130493677161185312) (lf 7583965263) (lf 7583965263)) (node (lf 8523735119) (lf 8191210134026410508308) (lf 8523735119) (lf 8523735119))) (node (node (lf 83573018345606) (lf 117656804573189) (lf 8560289153779092930622) (lf 83573018345606)) (node (lf 93696104703966975552176150) (lf 918828887084269612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 1130524466708447312) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 8560117995003019984918) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282450497676) (lf 981880385338818606) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17248542905) (lf 9298077843139431333934) (lf 17248542905) (lf 17248542905)) (node (lf 6376054863) (lf 1153025967607234572) (lf 6376054863) (lf 6376054863)) (node (lf 141304358953151) (lf 6789194540624220913696) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 335877) (lf 3244337) (lf 1153018272770555942) (lf 335877)) (node (lf 33538124898341) (lf 1135033558995271782) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698520779) (lf 1135026961187029070) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579047833768) (lf 1153003977911222292) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957263) (lf 3424615) (lf 7674728341350577111096) (lf 5435957263)) (node (lf 62125695688749) (lf 13690847308) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 140754333990944) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 1153042460818767892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 13691297868) (lf 8191327255104513048646) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 9150422824656682041388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 5903597691702104670220) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543862660726840) (lf 8117504223624242528278) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88253503491431971867082756) (lf 138547525812276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153025970829459616) (lf 112155421147188) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 6376103969) (lf 6124985643284297842702) (lf 6376103969) (lf 6376103969)) (node (lf 17249050873) (lf 7969840204539308245024) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 7969930276531855818784) (lf 286727)) (node (lf 8486285992611741450374) (lf 1080976069681348684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679557) (lf 981886979388424246) (lf 1679557) (lf 1679557)) (node (lf 15839592644) (lf 7674593210272011567118) (lf 15839592644) (lf 15839592644))) (node (node (lf 1646761) (lf 3195197) (lf 8191345251910836518950) (lf 1646761)) (node (lf 103915728511117) (lf 138550008840236) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 846754801915494414) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 6125057704176870785044) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 3424627) (lf 1153029269363392572) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 139652339056726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564237461) (lf 1130507972423172152) (lf 14564237461) (lf 14564237461)) (node (lf 9445818463007429755056) (lf 8560009908611962896406) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 16644104312) (lf 8560280160873489334360) (lf 12550627467)) (node (lf 68723570810925) (lf 9371927868729675431980) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 6493974566855176880140) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007675) (lf 1153018271965249562) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3227927) (lf 1153012775078117412) (lf 1335435)) (node (lf 11879653543) (lf 131950321729614) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789254) (lf 1135033558256894006) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1108016365787996358) (lf 8117423154432903200782) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11476885643) (lf 3342663) (lf 1153025970023153712) (lf 11476885643)) (node (lf 34637904994319) (lf 13690830900) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 846759199962005526) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941677) (lf 8560081965106489327636) (lf 1941677) (lf 1941677))) (node (node (lf 1243006692703223812) (lf 3506557) (lf 7674737351848366751806) (lf 1243006692703223812)) (node (lf 93091568025198314593337380) (lf 783720896652492844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 999902478013808700) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7231916392896497319958) (lf 1728691) (lf 1728691))) (node (node (lf 14832378005) (lf 981879285692973100) (lf 14832378005) (lf 14832378005)) (node (lf 1432213954964668462) (lf 837765192095285294) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 14832853197) (lf 8191147079233580695564) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606910140) (lf 6789140497428692369440) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 188423) (lf 3309861) (lf 8560226089090658467876) (lf 188423)) (node (lf 11745468587) (lf 1144031962022789206) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 8855419052257054507084) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 5682272796012252938260) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43433863553039) (lf 3473755) (lf 8191345257408394657840) (lf 43433863553039)) (node (lf 105015105872015) (lf 16643981366) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 846764697520144416) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 1153029266679037972) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 425989) (lf 8191291225207982391364) (lf 1253401)) (node (lf 66524279136309) (lf 1035922479140732972) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571270) (lf 1130531063778312272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 8191201127926667378710) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319065) (lf 9060139060) (lf 1319065) (lf 1319065)) (node (lf 12685090993) (lf 1135002771931119662) (lf 12685090993) (lf 12685090993)) (node (lf 69825364451415) (lf 8117504218126684389388) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310257855) (lf 8117360113933724549152) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 598041) (lf 3473717) (lf 8560118003799113007142) (lf 598041)) (node (lf 26941055082509) (lf 1135043454465704056) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 8855419057754612645974) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 892971) (lf 8191048004439824875540) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3260777) (lf 8191246182614638837816) (lf 3288604689)) (node (lf 62125695672337) (lf 131955086458956) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761491) (lf 140748495020068) (lf 1761491) (lf 1761491)) (node (lf 141303419363505) (lf 5903651740395191353366) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393365) (lf 1089614) (lf 8560280150977884684358) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 8043699245025388494892) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043081) (lf 5903624713299868942348) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956299961) (lf 8191327228716233981974) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 95119098552483) (lf 117656670355510) (lf 95119098552483) (lf 95119098552483)) (node (lf 1597507) (lf 119852807864372) (lf 1597507) (lf 1597507)) (node (lf 6241853521) (lf 1153002877996924942) (lf 6241853521) (lf 6241853521)) (node (lf 3162371) (lf 7674701306558673305632) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 1153035864554209312) (lf 548875)) (node (lf 1384489) (lf 1117004866834595916) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 1135019264605519926) (lf 56630687899719) (lf 56630687899719)) (node (lf 15839297700) (lf 7674638246268285353998) (lf 15839297700) (lf 15839297700))) (node (node (lf 1812045835) (lf 3244351) (lf 6936804530807277813808) (lf 1812045835)) (node (lf 130303739076749) (lf 102266258800686) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 140747018821646) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 1153011674492731412) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570224147) (lf 3375481) (lf 8117504244514963456060) (lf 5570224147)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (node (lf 118761350267028) (lf 999900278990553144) (lf 118761350267028) (lf 118761350267028)) (node (lf 958547) (lf 6936714444521079078934) (lf 958547) (lf 958547))) (node (node (lf 10805797013) (lf 16912539772) (lf 8560289170271767347292) (lf 10805797013)) (node (lf 12685107373) (lf 9298239971626505338924) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 8191075021639542636556) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056379) (lf 7305766421785276301338) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597603) (lf 3162395) (lf 8191147092427720228900) (lf 1597603)) (node (lf 12416524453) (lf 138547391594574) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 981886979388588090) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720617126) (lf 8117459183229922230286) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 1153029268558086192) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 15435874356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 140754333909014) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 7969822183543728963604) (lf 1957999) (lf 1957999))) (node (node (lf 1253525) (lf 3408255) (lf 8117504245614475083838) (lf 1253525)) (node (lf 93091568025198314593222676) (lf 7895990184446622285868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110882003) (lf 140754334220348) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 8191147084731138834454) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684796045) (lf 1116987274514333740) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866543) (lf 1035923578652377134) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980353243) (lf 7674674273965792755724) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 8560027928508030550048) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3260711) (lf 1153042461892509732) (lf 1237127)) (node (lf 11745452195) (lf 1080983766396960858) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 9298276018015710412876) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915945) (lf 6936651393026784149524) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 783705509597364358) (lf 3375457) (lf 7010609525898806263864) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 12482887738) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1130512368859136032) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 8117504222524730900500) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 442373) (lf 1153042464039993412) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 1144008871808237612) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076798002144061472918) (lf 999917871176597592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 8191210135125922136086) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 112159112134708) (lf 11208532131) (lf 11208532131)) (node (lf 17248526513) (lf 112155286749236) (lf 17248526513) (lf 17248526513)) (node (lf 139652943790294) (lf 8117540246923703418892) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445881521099733975230) (lf 7010591498306157215776) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1253511) (lf 3473719) (lf 1153024869840420902) (lf 1253511)) (node (lf 33538124849165) (lf 1144052852877934716) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 9372081016405773746266) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 6125039689778361270292) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 3391851) (lf 8191291218610912624696) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 14362001486) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 936839988602601510) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347153) (lf 8191048005539336503318) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14564139161) (lf 14630821978) (lf 1153049061244076102) (lf 14564139161)) (node (lf 105015911276699) (lf 9298077842039919706156) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117012018962432152) (lf 7674512144379207122956) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141303956185305) (lf 1153042460952985622) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 774711505958748292) (lf 918836587625283642) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 1035945568885194804) (lf 13624729795) (lf 13624729795)) (node (lf 1585318752055656528) (lf 7305586271203111387150) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3514795) (lf 8560145022098342395936) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1153040262600785952) (lf 1204357)) (node (lf 7046766631) (lf 1144026464598868044) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 981902372551442486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 7674674275065304383502) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2885902347) (lf 3195205) (lf 8560118009296671146032) (lf 2885902347)) (node (lf 8707709976289488486540) (lf 119858445107246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 1130506870495608852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 1153012774004375572) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 3473785) (lf 8117540273311982485564) (lf 12013707411)) (node (lf 12550824083) (lf 138553901154406) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 140754334187576) (lf 52232775721043) (lf 52232775721043)) (node (lf 974899) (lf 6936723451720333836310) (lf 974899) (lf 974899))) (node (node (lf 10403094669) (lf 17046757502) (lf 10403094669) (lf 10403094669)) (node (lf 1548461) (lf 837765192095268910) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029609626) (lf 7305649320498383061004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 8191291202118238208026) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 303109) (lf 3178785) (lf 8560118002699601379364) (lf 303109)) (node (lf 15637881001) (lf 139647037456462) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 9298140900131284402234) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 1153035863346249742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11610988683) (lf 3424599) (lf 7969930285327948841008) (lf 11610988683)) (node (lf 97318524510351) (lf 17046683700) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523156041) (lf 1130517866014703642) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 7674692292762348781588) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777027746147745798) (lf 3539327) (lf 8191327250706466537534) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 9297942734051098345516) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1130525565414785092) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 7674674279463350894614) (lf 8121147479) (lf 8121147479))) (node (node (lf 846764701211852940) (lf 1144008871808172039) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819341473) (lf 8043618181331607306286) (lf 12819341473) (lf 12819341473)) (node (lf 1826911) (lf 7674692288364302270476) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 7010510433512864399392) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 139271) (lf 3408175) (lf 7674638259462424887334) (lf 139271)) (node (lf 12550758539) (lf 1144034161046044762) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1135024762163740750) (lf 5302231115) (lf 5302231115)) (node (lf 16712016073) (lf 7969669061156398088212) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187857) (lf 3490145) (lf 7674701319752812838968) (lf 1187857)) (node (lf 8781505959233624260750) (lf 131953878499386) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757008) (lf 1130525562998865952) (lf 131955422757008) (lf 131955422757008)) (node (lf 62129722499121) (lf 8191327227616722354196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825475609) (lf 12483338298) (lf 8117504250012521594950) (lf 3825475609)) (node (lf 136351858360472) (lf 1144008871808253996) (lf 136351858360472) (lf 136351858360472)) (node (lf 8120901719) (lf 140754334482524) (lf 8120901719) (lf 8120901719)) (node (lf 66527500640313) (lf 7674737329858134196246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013854883) (lf 131950321729588) (lf 12013854883) (lf 12013854883)) (node (lf 17248493729) (lf 918836583665713204) (lf 17248493729) (lf 17248493729)) (node (lf 17047478486) (lf 1153042460281896972) (lf 17047478486) (lf 17047478486)) (node (lf 141304358969585) (lf 8191183119025716002848) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1253509) (lf 3277113) (lf 8560145025396877279270) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 102266124582956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458639373) (lf 9372081032898448162936) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 7010483405318030360596) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 3375473) (lf 8191327247407931654200) (lf 11879456909)) (node (lf 11879702697) (lf 16643981390) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 846773493613166640) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314353) (lf 6789122477532624715798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 50031738707979) (lf 15436144742) (lf 1153040265822011472) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 8043744281021662281772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278219) (lf 6051207673089068548108) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186392) (lf 6789122479731647971354) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88858040197222780681601030) (lf 1116994971229945914) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953832472922519257092) (lf 1080983764853276724) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585317652275527712) (lf 1153003977508569102) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3227913) (lf 7969876233336327274528) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 8191246169420499304480) (lf 155653)) (node (lf 127005338443943) (lf 963882479369502796) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 1135039055815114804) (lf 1614019) (lf 1614019)) (node (lf 15906709669) (lf 1153009475066789902) (lf 15906709669) (lf 15906709669))) (node (node (lf 1646737) (lf 3473723) (lf 8191291208715307974694) (lf 1646737)) (node (lf 103915728511141) (lf 126455380754476) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 1130525561656688652) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958091) (lf 8191075026037589147668) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 3506545) (lf 1153043562746331192) (lf 7674638256168252850316)) (node (lf 16174686381) (lf 131955757547606) (lf 16174686381) (lf 16174686381)) (node (lf 14161584277) (lf 140749300523056) (lf 14161584277) (lf 14161584277)) (node (lf 8892402629997261095088) (lf 7969714098252183502870) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404369013426299748362) (lf 16643981317) (lf 1153043564356943952) (lf 10404369013426299748362)) (node (lf 33539064504365) (lf 9371909854331165917228) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 1153003977374351372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1024123) (lf 1153011674895384602) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335431) (lf 3326229) (lf 1153043561135718432) (lf 1335431)) (node (lf 7046832169) (lf 119855827861582) (lf 7046832169) (lf 7046832169)) (node (lf 963880284776317062) (lf 1117012562409111606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608413863) (lf 1153024868229808142) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3211591) (lf 7674701315354766327856) (lf 10403045515)) (node (lf 26941189349391) (lf 139649654702126) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 1130525562193559572) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177901) (lf 7674638249566820237332) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 3416479) (lf 8560289152679581302844) (lf 12013756563)) (node (lf 31339638464533) (lf 138555109113976) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 972880880249536572) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 8560036930209727168534) (lf 2023635) (lf 2023635))) (node (node (lf 14832607387) (lf 94566926106668) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705591) (lf 1035923578652360750) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369947) (lf 7674593209172499939340) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050138345532) (lf 1153043560733065242) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1613957) (lf 3195173) (lf 1153025969217847332) (lf 1613957)) (node (lf 3154468899) (lf 1117010364258517078) (lf 3154468899) (lf 3154468899)) (node (lf 13490512069) (lf 1035940071326990412) (lf 13490512069) (lf 13490512069)) (node (lf 16175145191) (lf 8560289127390813863950) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758734477) (lf 3359067) (lf 8117540266714912718896) (lf 13758734477)) (node (lf 131403519221903) (lf 14630469686) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465169) (lf 1130494776672829472) (lf 5436465169) (lf 5436465169)) (node (lf 8523735087) (lf 8560145015501272629268) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 11543085061) (lf 1153043563148984382) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 94563234906156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 999913473130086480) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 1153022669743390742) (lf 7986798679) (lf 7986798679))) (node (node (lf 990895282853150860) (lf 1080959577006932014) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12819243169) (lf 9371864819434403758126) (lf 12819243169) (lf 12819243169)) (node (lf 8523604055) (lf 8191237151226128269324) (lf 8523604055) (lf 8523604055)) (node (lf 141304358887647) (lf 7010555469509138186272) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 204817) (lf 3260721) (lf 6936804525309719674918) (lf 204817)) (node (lf 24741897609229) (lf 1135039056419192944) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1144034160575987790) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 6493947549655459119124) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 3457383) (lf 8117450199120411656248) (lf 2214731789)) (node (lf 62125695688745) (lf 117661435084876) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839151123) (lf 846766896543399972) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074449) (lf 8560289130689348747284) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393367) (lf 13690830855) (lf 8560262136579375169606) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 9371783753541599313964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 6493893502061884063756) (lf 14564384969) (lf 14564384969)) (node (lf 13872496542763149099064) (lf 8191291199919214952470) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10773096719422698307588) (lf 139646903238708) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1153025970829394080) (lf 981896874993221684) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 6376071249) (lf 6789068429939049660430) (lf 6376071249) (lf 6376071249)) (node (lf 17249050865) (lf 8117414157129253093408) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 8117504229121800667168) (lf 548871)) (node (lf 1035920284480454790) (lf 1080976068271767559) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 1135009369000722486) (lf 1630279) (lf 1630279)) (node (lf 15839592612) (lf 8117315068041846112270) (lf 15839592612) (lf 15839592612))) (node (node (lf 7379454317793767374980) (lf 3244349) (lf 1153042462026727462) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 139649520484396) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 936826794463068174) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 6493992585651732906004) (lf 1663147) (lf 1663147))) (node (node (lf 3422724115) (lf 3473779) (lf 7674737350748855124028) (lf 3422724115)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 1130512370469748792) (lf 14832672917) (lf 14832672917)) (node (lf 974965) (lf 1153009475603660822) (lf 974965) (lf 974965))) (node (node (lf 14698111115) (lf 16912449541) (lf 1153042465382170712) (lf 14698111115)) (node (lf 1423171021246464044) (lf 8855473077860397006892) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 122610379350227) (lf 7231844329804901122060) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072827) (lf 8191183115727181119514) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3277079) (lf 6789194542823244169252) (lf 1597579)) (node (lf 12416524455) (lf 131950455947342) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 1144052852273938486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108016365787996326) (lf 8191210130727875624974) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 13624369291) (lf 3375437) (lf 7674728336952530599984) (lf 13624369291)) (node (lf 34637770743823) (lf 639028) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 1130506870629826582) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484301) (lf 1153018271562596372) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 8191246185913173721150) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 783720896786710572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1130525564877914172) (lf 65426780905495) (lf 65426780905495)) (node (lf 137455463973042) (lf 7305703369191469744150) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 12684894349) (lf 1035922479140667399) (lf 12684894349) (lf 12684894349)) (node (lf 12819325103) (lf 95662746550318) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 8560081960708442816524) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606779068) (lf 7010501426313609642016) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 319495) (lf 3162407) (lf 1153035864822644772) (lf 319495)) (node (lf 11611234467) (lf 1144031962157006934) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 8855473095452583051340) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 5903633724897170210836) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 1153042462697816112) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 16912449590) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 1130506871300915232) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 7674737328758622568468) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 1089588) (lf 1153035866970128452) (lf 1677910037)) (node (lf 66524279136297) (lf 1080958476085526572) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191327264458147414166) (lf 140751447810128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 1153024868766679062) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 102263507337268) (lf 1319057) (lf 1319057)) (node (lf 12685090977) (lf 9298140893534214635566) (lf 12685090977) (lf 12685090977)) (node (lf 69825364451407) (lf 8191291194421656813580) (lf 69825364451407) (lf 69825364451407)) (node (lf 140203773386943) (lf 8191147090228696973344) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598057) (lf 3522869) (lf 1153022670817132582) (lf 598057)) (node (lf 33538393350157) (lf 1135043454599921784) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 9298140915524447191126) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 8559982885914686996500) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 3309929) (lf 1153030368606601272) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 136353133035596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 140748495216676) (lf 1794259) (lf 1794259)) (node (lf 132507191877809) (lf 7010456384819777716246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 638983) (lf 1153042464174211142) (lf 14563877013)) (node (lf 105016045559987) (lf 8486421102795223040044) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043033) (lf 6051198665889813790732) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 1153040261929697302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11342749859) (lf 126452897726518) (lf 11342749859) (lf 11342749859)) (node (lf 4765294659) (lf 131948912164916) (lf 4765294659) (lf 4765294659)) (node (lf 6241853473) (lf 5903633721598635327502) (lf 6241853473) (lf 6241853473)) (node (lf 3195139) (lf 7969849211738563002400) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 8117540257918819696672) (lf 286739)) (node (lf 2751782949) (lf 1135019265209892940) (lf 2751782949) (lf 2751782949)) (node (lf 47834057990211) (lf 119852807864374) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892455) (lf 8117360104038119899150) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3350935) (lf 7674674293757002055728) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 112161863598126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 140754333843470) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 6789149498030877360148) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570256915) (lf 3408249) (lf 8191291220809935880252) (lf 5570256915)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (node (lf 120960373522580) (lf 1130525564609478712) (lf 120960373522580) (lf 120960373522580)) (node (lf 958515) (lf 7674584207470803320854) (lf 958515) (lf 958515))) (node (node (lf 10805797005) (lf 17046683653) (lf 1153043565162250332) (lf 10805797005)) (node (lf 1548475) (lf 9298276000423524368428) (lf 1548475) (lf 1548475)) (node (lf 122610245001371) (lf 8560009903114404757516) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 8560145018799807512602) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3195163) (lf 8560081973902582349860) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 138547525812302) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 1080966172667134010) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1153030365788028942) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3457359) (lf 7674737344151785357360) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 16107044916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364581849158054887438) (lf 1130491477735243802) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211047) (lf 8117396136133673811988) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 3441023) (lf 8191291221909447508030) (lf 1237015)) (node (lf 31339772796967) (lf 8043564137036567134252) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1130525565012131902) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1153018271696814102) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 1116987273641295879) (lf 14832279693) (lf 14832279693)) (node (lf 139650796044462) (lf 1116988373153005614) (lf 139650796044462) (lf 139650796044462)) (node (lf 1810637) (lf 8117396131735627300876) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529118) (lf 1153011675298037792) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1368199) (lf 3309863) (lf 1153043561404153892) (lf 1368199)) (node (lf 12550791339) (lf 1117012563281772634) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 9372081008709192351820) (lf 15638077641) (lf 15638077641)) (node (lf 16712081641) (lf 7010438369321756573716) (lf 16712081641) (lf 16712081641))) (node (node (lf 79174434898054) (lf 3408225) (lf 7674692312553558081592) (lf 79174434898054)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422757064) (lf 1130517866417356832) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788341934) (lf 8191291198819703324692) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214797333) (lf 1089590) (lf 1153043563551637572) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 837764092583657516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798001593970114710) (lf 1130525566756962392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1153025968278323222) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 112159246352436) (lf 11476967587) (lf 11476967587)) (node (lf 17248526497) (lf 117653515976756) (lf 17248526497) (lf 17248526497)) (node (lf 14967062742) (lf 8191327223218675843084) (lf 14967062742) (lf 14967062742)) (node (lf 9445881521099197104318) (lf 7231952427191074488352) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1384583) (lf 3178809) (lf 7674701309857208188966) (lf 1384583)) (node (lf 59927477723173) (lf 95669054717996) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132727140421) (lf 9150666050922397696102) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 6493974571253223391252) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3457387) (lf 8560226100085774745656) (lf 11879456911)) (node (lf 97318524526761) (lf 14630469710) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 1130517866820010022) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347121) (lf 1153006177068728342) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7969822190145161576596) (lf 14630838362) (lf 8117540284307098763344) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 1080958476085739564) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 8560289131788860375062) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1368103) (lf 102263641718842) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 1080981565829988404) (lf 14161600707) (lf 14161600707)) (node (lf 1585318752055656480) (lf 7674521152677973508110) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3383707) (lf 1153025968949411872) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 8191345248612301635616) (lf 1335429)) (node (lf 3288670245) (lf 117656670355534) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1035945568885194806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 8117396132835138928654) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3227973) (lf 1153022671488221232) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 126455514972206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 1130507970007253012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 6789194534027151147028) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 3187075) (lf 8191327249606954909756) (lf 14161191059)) (node (lf 102266595197074) (lf 139653412798566) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106587207) (lf 882808887701962812) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 7305658333195195957270) (lf 811091) (lf 811091))) (node (node (lf 12684845205) (lf 783720902088310828) (lf 12684845205) (lf 12684845205)) (node (lf 2072765) (lf 918829986595897390) (lf 2072765) (lf 2072765)) (node (lf 9224362949183415074970) (lf 7674584201973245181964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68726792364093) (lf 1153035864151556122) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 565253) (lf 3211553) (lf 1153022670682914852) (lf 565253)) (node (lf 8560118009301034123428) (lf 981902375437156438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 9298276008120105762874) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 8191327224318187470862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758472331) (lf 3490135) (lf 8117504237917893689392) (lf 13758472331)) (node (lf 105015240155303) (lf 12482723894) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465229) (lf 1130522264061280282) (lf 5436465229) (lf 5436465229)) (node (lf 8523735143) (lf 8191201126827155750932) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546404981246148614) (lf 1105925) (lf 1153040264614051902) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 9371729710346070769708) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1130517868967493702) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 7969822184643240591382) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889287708812) (lf 95666437734446) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17248542909) (lf 9297996778346138517550) (lf 17248542909) (lf 17248542909)) (node (lf 6376087639) (lf 8191201122429109239820) (lf 6376087639) (lf 6376087639)) (node (lf 115457101795695841518534718) (lf 7674593220167616217120) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 204807) (lf 3457327) (lf 8117360117232259432486) (lf 204807)) (node (lf 6862972516324592599178) (lf 1144034161180262490) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 1144031961552699470) (lf 6107537483) (lf 6107537483)) (node (lf 16712016041) (lf 8117243013746342936596) (lf 16712016041) (lf 16712016041))) (node (node (lf 1140973581) (lf 3514795) (lf 8117423177522647384120) (lf 1140973581)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 131955422724240) (lf 1130531060557086752) (lf 131955422724240) (lf 131955422724240)) (node (lf 62129454063665) (lf 1153040261795479572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 12482723847) (lf 8191291226307494019142) (lf 5972959257)) (node (lf 1531963) (lf 7527109346167288709164) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 1130531064717836382) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164312) (lf 8191246163922941165590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013887651) (lf 136348368306228) (lf 12013887651) (lf 12013887651)) (node (lf 17248428193) (lf 102259816349748) (lf 17248428193) (lf 17248428193)) (node (lf 139652943790294) (lf 1153043559793541132) (lf 139652943790294) (lf 139652943790294)) (node (lf 17249067257) (lf 8560118000500578123808) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1384581) (lf 3309881) (lf 1153025969352065062) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 112161729380396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 138001326563388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056429) (lf 7231844334202947633172) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 3408241) (lf 1153040264211398712) (lf 14026940557)) (node (lf 11879702673) (lf 16912449614) (lf 11879702673) (lf 11879702673)) (node (lf 14832836819) (lf 936845486160740400) (lf 14832836819) (lf 14832836819)) (node (lf 132506789224625) (lf 7010483406417541988374) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1270046982567772170) (lf 16107044869) (lf 8191345275000580702288) (lf 1270046982567772170)) (node (lf 9224227824150619963546) (lf 8486466138791496826924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278171) (lf 6493929530858903093260) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315186360) (lf 7231844337501482516506) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88859811084653856798556166) (lf 1135009369605242938) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459205866317692932) (lf 1135026961187029044) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 843875) (lf 1153006176531857422) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 8560172043696106668064) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 8560181050895361425440) (lf 90119)) (node (lf 127005338427555) (lf 981896877879017548) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758963909) (lf 1144050653250650164) (lf 13758963909) (lf 13758963909)) (node (lf 15637979301) (lf 1153011674090078222) (lf 15637979301) (lf 15637979301))) (node (node (lf 1384601) (lf 3506491) (lf 1153035864956862502) (lf 1384601)) (node (lf 97318390243469) (lf 131952938975276) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 140754333827084) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 8560009907512451268628) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3359091) (lf 1153049060304551992) (lf 1204243)) (node (lf 16174686377) (lf 136353804124246) (lf 16174686377) (lf 16174686377)) (node (lf 14832836805) (lf 140754334122032) (lf 14832836805) (lf 14832836805)) (node (lf 9445818464107209818288) (lf 8117288050842128351254) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627475) (lf 16644087928) (lf 1153049061915164752) (lf 12550627475)) (node (lf 68723570860085) (lf 8855419034664868462636) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 5903651734897633214476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040507) (lf 1153012774407028762) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597575) (lf 3162391) (lf 1153049058693939232) (lf 1597575)) (node (lf 7046897705) (lf 126452763508814) (lf 7046897705) (lf 7046897705)) (node (lf 1035937878814244998) (lf 1080990361923141686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 7305766415188206534670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3260743) (lf 8117423173124600873008) (lf 11476787339)) (node (lf 34637904994343) (lf 442420) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 140754333892628) (lf 52232238784583) (lf 52232238784583)) (node (lf 2072813) (lf 8117360107336654782484) (lf 2072813) (lf 2072813))) (node (node (lf 14161240211) (lf 3441021) (lf 1153043563014766652) (lf 14161240211)) (node (lf 64325255864341) (lf 139654620758136) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 990895278759051324) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1153012774138593302) (lf 2023603) (lf 2023603))) (node (node (lf 10805747853) (lf 94567060324396) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705583) (lf 1135002771930906670) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718605901) (lf 1153012773467504652) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 1153049058291286042) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3227941) (lf 7674728330355460833316) (lf 1105927)) (node (lf 3959808043) (lf 1117010364392734806) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 1117004865827618892) (lf 14027399367) (lf 14027399367)) (node (lf 16712016103) (lf 1153043559927758862) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 8191327243009885143088) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 15435874358) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 1130500274231050272) (lf 7583965261) (lf 7583965261)) (node (lf 7449731119) (lf 1153025968144105492) (lf 7449731119) (lf 7449731119))) (node (node (lf 117657945956486) (lf 11678031918) (lf 1153049060707205182) (lf 117657945956486)) (node (lf 1515577) (lf 963864884029063212) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 999913474740699216) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 7010609507207108591638) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 1135002772535476270) (lf 1318945) (lf 1318945)) (node (lf 17248542897) (lf 981880382318821422) (lf 17248542897) (lf 17248542897)) (node (lf 8523604047) (lf 1153029266142167052) (lf 8523604047) (lf 8523604047)) (node (lf 141304358887615) (lf 7231916398394055458848) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 335889) (lf 3309873) (lf 7674674288259443916838) (lf 335889)) (node (lf 33538124898317) (lf 1135039056553410672) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698504387) (lf 1080990361923141710) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 7305604288900155785236) (lf 893027) (lf 893027))) (node (node (lf 3288473613) (lf 3178857) (lf 8191237175415384080440) (lf 3288473613)) (node (lf 62125695688721) (lf 119860458373196) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107586627) (lf 936838889090973732) (lf 6107586627) (lf 6107586627)) (node (lf 132507192074417) (lf 1153043560330412052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877015) (lf 13691314252) (lf 1153040265150922822) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 918828887218683948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 7674485122781442850828) (lf 16711885015) (lf 16711885015)) (node (lf 141303956300009) (lf 8560226081394077073430) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10773132748219717271556) (lf 112159112134710) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1153025970560958624) (lf 1080976068271767604) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 6376071201) (lf 7674512145478718750734) (lf 6376071201) (lf 6376071201)) (node (lf 17249018097) (lf 8191201133424225517600) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 8191291205416773091360) (lf 155659)) (node (lf 1035923583082487942) (lf 1080976069815566412) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834058006599) (lf 1144016568389681206) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757942939812) (lf 8191102044336818536462) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1138699) (lf 3309885) (lf 1153043561538371622) (lf 1138699)) (node (lf 130304007577741) (lf 11677368366) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 1130517865209397262) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126030764565676202) (lf 6789140490831622602772) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1812127763) (lf 3506547) (lf 1153030368875036732) (lf 1812127763)) (node (lf 3691421747) (lf 131956025983066) (lf 3691421747) (lf 3691421747)) (node (lf 120960776290500) (lf 1130517868027969592) (lf 120960776290500) (lf 120960776290500)) (node (lf 1007733) (lf 6493992586751244533782) (lf 1007733) (lf 1007733))) (node (node (lf 14698373275) (lf 16912523388) (lf 8560289168072744091736) (lf 14698373275)) (node (lf 1423205656064114740) (lf 9150620983040286703660) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 122610379350219) (lf 7674566187574735667212) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089211) (lf 1153022670011826202) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3293463) (lf 6936768495413189017636) (lf 1335443)) (node (lf 15637749927) (lf 136348368306254) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 918836583800078394) (lf 1646665) (lf 1646665)) (node (lf 1071984270166769830) (lf 1153025967741452302) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1155085) (lf 3457357) (lf 8191237171017337569328) (lf 1155085)) (node (lf 34637770711055) (lf 14362001460) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1130517865746268182) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 7010591491709087449108) (lf 16980484269) (lf 16980484269))) (node (node (lf 1243022086067363844) (lf 3359103) (lf 1153030369009254462) (lf 1243022086067363844)) (node (lf 93091568007182266614972436) (lf 6862972516317008347180) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151174) (lf 1044938474623098940) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 7674638250666331865110) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832377997) (lf 1080958477495304236) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 963865983540707374) (lf 17114325179) (lf 17114325179)) (node (lf 1810651) (lf 1153018271025725452) (lf 1810651) (lf 1810651)) (node (lf 9445872513899808129212) (lf 7231862355198526914592) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 581639) (lf 3211559) (lf 1153040262869221412) (lf 581639)) (node (lf 12550774955) (lf 1035947770123173978) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 9298239989218691383372) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 6124994653782087483412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 1153043562209460272) (lf 9961593089371192508422)) (node (lf 131404458745999) (lf 17046683702) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901283135817486237712) (lf 1130507970812559392) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 8191246162823429537812) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 425991) (lf 8191327254005001420868) (lf 2214797335)) (node (lf 66524279136281) (lf 1116987273641361452) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571222) (lf 140751448006736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 7674701301061115166742) (lf 16712130775) (lf 16712130775))) (node (node (lf 1335331) (lf 102258474123271) (lf 1335331) (lf 1335331)) (node (lf 17248526521) (lf 9298194936729743179822) (lf 17248526521) (lf 17248526521)) (node (lf 69825364418639) (lf 8560226075896518934540) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099734106334) (lf 8560081971703559094304) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79791760605869320014184452) (lf 3408183) (lf 7010609516003201613862) (lf 79791760605869320014184452)) (node (lf 59927477755949) (lf 1144050653720461432) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535388921869) (lf 9371927891819419615318) (lf 44535388921869) (lf 44535388921869)) (node (lf 909387) (lf 1153006176934510612) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 3342697) (lf 7969930289725995352120) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 138552156323916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728707) (lf 140754334023716) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 7305604289999667413014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416458905) (lf 1105998) (lf 8560289158177139441734) (lf 12416458905)) (node (lf 105016045559963) (lf 8855355984270085161004) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885001) (lf 6493920523659648335884) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 8191345243114743496726) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11611185315) (lf 131950321729590) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 138546787237940) (lf 13356277955) (lf 13356277955)) (node (lf 6241787937) (lf 6051207674188580175886) (lf 6241787937) (lf 6241787937)) (node (lf 3260675) (lf 8117423164328507850784) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 8191327234213792120864) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1135019265344110668) (lf 3288670247) (lf 3288670247)) (node (lf 56630151012419) (lf 131948912164918) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 8191147080333092323342) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033271307) (lf 3547567) (lf 8117396151526836600880) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 11677581358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1130491477332590612) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 7010510426915794632724) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 3424633) (lf 8560226102284798001212) (lf 10134659219)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 120960776175764) (lf 140749837197368) (lf 120960776175764) (lf 120960776175764)) (node (lf 974947) (lf 8191093041535610290198) (lf 974947) (lf 974947))) (node (node (lf 12684894363) (lf 17046741118) (lf 1153049062720471132) (lf 12684894363)) (node (lf 12685107373) (lf 9372080991117006307372) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 1153009474932572172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 1153025968546758682) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 106501) (lf 3244315) (lf 1153018272636338212) (lf 106501)) (node (lf 12416589993) (lf 139646433083397) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 1116994970222968890) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 8117504219226196017166) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797121270329483268) (lf 3490127) (lf 8191246178216592326704) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 16643981364) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 846761398985261082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523751535) (lf 8191183112428646236180) (lf 8523751535) (lf 8523751535))) (node (node (lf 47832447000599) (lf 3473791) (lf 1153035866567475262) (lf 47832447000599)) (node (lf 34638441930791) (lf 8486285994806401679404) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 140754334236734) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 6936804516513626652694) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832607381) (lf 1135001673023848492) (lf 14832607381) (lf 14832607381)) (node (lf 12819341497) (lf 1135002771930923054) (lf 12819341497) (lf 12819341497)) (node (lf 2072797) (lf 8191183108030599725068) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529086) (lf 6494001599448057430048) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1630343) (lf 3457325) (lf 1153049058962374692) (lf 1630343)) (node (lf 11745452171) (lf 1117012563415990362) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 981902372551442510) (lf 15638143177) (lf 15638143177)) (node (lf 16175145161) (lf 7305586274501646270484) (lf 16175145161) (lf 16175145161))) (node (node (lf 95667176464518) (lf 3440993) (lf 8191201146618365050936) (lf 95667176464518)) (node (lf 8781505959783715651726) (lf 119859250413626) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912656949392) (lf 1130522264463933472) (lf 114912656949392) (lf 114912656949392)) (node (lf 1974385) (lf 8560226080294565445652) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 1105974) (lf 1153049061109858372) (lf 3825410069)) (node (lf 16711622825) (lf 918828887084285996) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1130525567025397852) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723990) (lf 8191237156723686408214) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12013838499) (lf 9060335668) (lf 12013838499) (lf 12013838499)) (node (lf 12416589985) (lf 126450682740788) (lf 12416589985) (lf 12416589985)) (node (lf 139652943790294) (lf 1153040261258608652) (lf 139652943790294) (lf 139652943790294)) (node (lf 9408965512754617893054) (lf 7674674284960909033504) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646727) (lf 3211577) (lf 8117423167627042734118) (lf 1646727)) (node (lf 59927477723149) (lf 11543150636) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 9298240003512342544486) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 6789122476433113088020) (lf 614443) (lf 614443))) (node (node (lf 14026940559) (lf 3539307) (lf 1153035866164822072) (lf 14026940559)) (node (lf 11879702701) (lf 15435874382) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1130525563401519142) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 6125039690877872898070) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 15435874309) (lf 8191327260602071187536) (lf 1269787)) (node (lf 102816351084699) (lf 1116987273641574444) (lf 102816351084699) (lf 102816351084699)) (node (lf 52233044189259) (lf 1153002877862707212) (lf 52233044189259) (lf 52233044189259)) (node (lf 141303956054201) (lf 1153043560464629782) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 30239724216359) (lf 963872583899070522) (lf 30239724216359) (lf 30239724216359)) (node (lf 945866985711370435) (lf 1135024762163740724) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1585318752055590944) (lf 8191029986742780477454) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 8560280130087163756576) (lf 1597573)) (node (lf 3825541157) (lf 117656804573262) (lf 3825541157) (lf 3825541157)) (node (lf 118210990497987) (lf 1080981565829988406) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 8191183109130111352846) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3260741) (lf 7674692308155511570480) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 131953073193006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1130512368053829652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974509) (lf 6936768486617095995412) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 3219847) (lf 1153040264479834172) (lf 10403111059)) (node (lf 31339638579221) (lf 136355548954736) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 891816086956720188) (lf 48934106587159) (lf 48934106587159)) (node (lf 679987) (lf 7674593214670058078230) (lf 679987) (lf 679987))) (node (node (lf 14832328853) (lf 94567060111404) (lf 14832328853) (lf 14832328853)) (node (lf 16980091053) (lf 95662746533934) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 8191093036038052151308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 1153040262198132762) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155205) (lf 3244321) (lf 7674692301558441803812) (lf 1155205)) (node (lf 1400875) (lf 981902375571374166) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 9372080998813587701818) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960348811304) (lf 1153040261392826382) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112711552835723) (lf 3211609) (lf 8191291214212866113584) (lf 112711552835723)) (node (lf 97318524477583) (lf 13690830902) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 1130525562596212762) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1153024868632461332) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777044238889312262) (lf 9060139013) (lf 8191345265104976052286) (lf 10256777044238889312262)) (node (lf 93696104730989123407855654) (lf 94561624293420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1130525565549002822) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 8117396137233185439766) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853200020) (lf 95666571952174) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819308721) (lf 918829986730311726) (lf 12819308721) (lf 12819308721)) (node (lf 6376087631) (lf 1153024868095590412) (lf 6376087631) (lf 6376087631)) (node (lf 141304358953199) (lf 8560036935707285307424) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 335879) (lf 3178801) (lf 8191147093527231856678) (lf 335879)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 1080983764853276750) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 8191029990041315360788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731791) (lf 3359079) (lf 8191210153817619808312) (lf 2214731791)) (node (lf 26941189365801) (lf 138550948364346) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080978823225868432) (lf 140748226584608) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992464) (lf 8191345242015231868948) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155865) (lf 12483354682) (lf 8560226107782356140102) (lf 5973155865)) (node (lf 34638710399003) (lf 8043618180232095678508) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901705) (lf 140752387334238) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 1153030366324899862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 801734203301724323) (lf 136347495333895) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 855787295642878112) (lf 1080966172666970164) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6376104025) (lf 1153049057351761932) (lf 6376104025) (lf 6376104025)) (node (lf 17249067249) (lf 1153022670414479392) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1646725) (lf 3359035) (lf 1153029267886997542) (lf 1646725)) (node (lf 97318390292645) (lf 11543363628) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 1130491476795719692) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941707) (lf 7305631310497920057364) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 3441009) (lf 8191345261806441168952) (lf 11879587985)) (node (lf 16174686383) (lf 17046683726) (lf 16174686383) (lf 16174686383)) (node (lf 14564352197) (lf 1130517867491098672) (lf 14564352197) (lf 14564352197)) (node (lf 141303419117745) (lf 7231844335302459260950) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1270064574753816586) (lf 16107217008) (lf 8560280156475442823248) (lf 1270064574753816586)) (node (lf 9224218816401005428890) (lf 8855401020266358947884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909905947) (lf 7305586270103599759372) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153058410315055288) (lf 7674566195271317061658) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 88859811120682653817520134) (lf 1135009369739460666) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459208065340948484) (lf 1144034160575987764) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 811075) (lf 6493974567954688507918) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 1153029267484344352) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 1153030366995988512) (lf 155655)) (node (lf 783718705347707014) (lf 981896878013235276) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646789) (lf 1144052852273938484) (lf 1646789) (lf 1646789)) (node (lf 15906414757) (lf 7305658328797149446158) (lf 15906414757) (lf 15906414757))) (node (node (lf 1646745) (lf 3522875) (lf 1153040263003439142) (lf 1646745)) (node (lf 130304007577765) (lf 136350985551916) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1130491476929937422) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 1153009475469443092) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3391859) (lf 8191210156016643063868) (lf 1543675923)) (node (lf 16174686353) (lf 138552827412566) (lf 16174686353) (lf 16174686353)) (node (lf 14832836757) (lf 846777891659677752) (lf 14832836757) (lf 14832836757)) (node (lf 9445818464106941382832) (lf 8191075027137100775446) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698111123) (lf 16643981319) (lf 8191345279398627213400) (lf 14698111123)) (node (lf 68723570860077) (lf 9298140892434703007788) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584816600607743361050) (lf 1153006176397639692) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 7674638252865355120666) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1204363) (lf 3211543) (lf 8560036937906308562980) (lf 1204363)) (node (lf 11342766245) (lf 126452897726542) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1117019159478976566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 7674701296663068655630) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3293511) (lf 8191210149419573297200) (lf 13624270987)) (node (lf 26941189316623) (lf 12482723892) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 1130491477466808342) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941709) (lf 8191147083631627206676) (lf 1941709) (lf 1941709))) (node (node (lf 1220629) (lf 3473789) (lf 1153049060572987452) (lf 1220629)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 1130524465366270012) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056403) (lf 6789194535126662774806) (lf 2056403) (lf 2056403))) (node (node (lf 12684894357) (lf 963864887183458348) (lf 12684894357) (lf 12684894357)) (node (lf 69823216672815) (lf 1144009971319865390) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369933) (lf 7674638245168773726220) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606910172) (lf 6493992592248802672672) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 122887) (lf 3260709) (lf 1153030367264423972) (lf 122887)) (node (lf 3959775243) (lf 1135024762902249558) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 1135019264605536332) (lf 14564270279) (lf 14564270279)) (node (lf 15638257833) (lf 1153049057485979662) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3440987) (lf 1153040263674527792) (lf 1171471)) (node (lf 105015105904783) (lf 16107044918) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 1130504672277626912) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 7674728321559367811092) (lf 16175194343) (lf 16175194343))) (node (node (lf 117657878806662) (lf 11678048302) (lf 8560181070686570725444) (lf 117657878806662)) (node (lf 31339772813353) (lf 981879282806980652) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1130525566220091472) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 7674692293861860409366) (lf 7986667575) (lf 7986667575))) (node (node (lf 158331889188880) (lf 1144009971790233646) (lf 158331889188880) (lf 158331889188880)) (node (lf 17248542881) (lf 1035923578652573742) (lf 17248542881) (lf 17248542881)) (node (lf 52232909938767) (lf 1153030365653811212) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358756543) (lf 7674638256163890004000) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 598033) (lf 3424565) (lf 8117396146029278461990) (lf 598033)) (node (lf 33538393350181) (lf 1144046255673950320) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 1144046255204073550) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 7674539170375017906196) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3211625) (lf 7969885253729721565240) (lf 5435957261)) (node (lf 62125695672361) (lf 126457528238156) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586579) (lf 1130525563267301412) (lf 6107586579) (lf 6107586579)) (node (lf 141303419363537) (lf 1153049057888632852) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805780629) (lf 638981) (lf 8191345269503022563398) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 7896125292435443646508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384921) (lf 1152999579327774732) (lf 14564384921) (lf 14564384921)) (node (lf 141303956299993) (lf 1153035863883120662) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10773132750418941878276) (lf 9060335670) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1153024871049330848) (lf 1135019264605519924) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 6376005665) (lf 8191020979543525720078) (lf 6376005665) (lf 6376005665)) (node (lf 1157564759124410608) (lf 1153024869437767712) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 286731) (lf 3211535) (lf 8560226086891635212320) (lf 286731)) (node (lf 1035923583015338118) (lf 1117004866700378188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151028807) (lf 1117004865827602486) (lf 56630151028807) (lf 56630151028807)) (node (lf 15570862244) (lf 1153012773601722382) (lf 15570862244) (lf 15570862244))) (node (node (lf 1006739467) (lf 3162431) (lf 1153049059096592422) (lf 1006739467)) (node (lf 103915460010125) (lf 11677384750) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 140747018625038) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 3252619) (lf 7969930291925018607676) (lf 3422740499)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (node (lf 120960776290452) (lf 1130522266074546232) (lf 120960776290452) (lf 120960776290452)) (node (lf 958563) (lf 6789140491931134230550) (lf 958563) (lf 958563))) (node (node (lf 981886983751221386) (lf 16912449543) (lf 1153043564893814872) (lf 981886983751221386)) (node (lf 1423205656064114732) (lf 9298194935630231552044) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 122610379350171) (lf 8117288045344570212364) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056411) (lf 1153024869035114522) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597587) (lf 3326231) (lf 7674638258362913259556) (lf 1597587)) (node (lf 11879653541) (lf 136348502523982) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 9298077849736501100602) (lf 4899528773) (lf 4899528773)) (node (lf 1108013067185733798) (lf 1153029266276384782) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 9887652990688889487364) (lf 3408207) (lf 8560172052492199690288) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 14630469684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 1130525562327777302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 7674674278363839266836) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220755) (lf 3383707) (lf 7969930293024530235454) (lf 1220755)) (node (lf 93091568025196665124454420) (lf 7527055302971760164908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 140750105632828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 8117360108436166410262) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607393) (lf 1080958476085460999) (lf 14832607393) (lf 14832607393)) (node (lf 17114325167) (lf 981880382318624814) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 7231952416195958210572) (lf 14832853197) (lf 14832853197)) (node (lf 1139548160517701820) (lf 7674584212968361459744) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1171591) (lf 3227943) (lf 8191345250811324891172) (lf 1171591)) (node (lf 11611234443) (lf 1080983766262743130) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 9372026965513663807564) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 6789077440436839301140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593105863934074886) (lf 3318163) (lf 1153049059767681072) (lf 9961593105863934074886)) (node (lf 7010555477762724118670) (lf 112162668904506) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 1130511269347491872) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911023) (lf 1153030366190682132) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 1105972) (lf 8191345268403510935620) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 1135001672419278892) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 140754334384208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 8117423158830949711894) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 112155286732805) (lf 2617548835) (lf 2617548835)) (node (lf 12685025441) (lf 9372080992216517935150) (lf 12685025441) (lf 12685025441)) (node (lf 140202699612375) (lf 1153035863212032012) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106302) (lf 1153018272367902752) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1187975) (lf 3424567) (lf 8560136018197622521894) (lf 1187975)) (node (lf 59926672416781) (lf 1144052852743716988) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458688581) (lf 9372026971011221946454) (lf 51132458688581) (lf 51132458688581)) (node (lf 909355) (lf 6051252713483388846100) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 3359083) (lf 8117504242315940200504) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 139651667968076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728659) (lf 846767996055027750) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 7674539171474529533974) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563942553) (lf 14362402902) (lf 1153043563685855302) (lf 14563942553)) (node (lf 103916399648923) (lf 9150503889449974857772) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 7231790286609372577804) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 8560280124589605617686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11611218085) (lf 139646903238710) (lf 11611218085) (lf 11611218085)) (node (lf 13624713411) (lf 981902372551442484) (lf 13624713411) (lf 13624713411)) (node (lf 5973352481) (lf 6124994650483552600078) (lf 5973352481) (lf 5973352481)) (node (lf 3416479) (lf 8191210140623480274976) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 8560262115688654241824) (lf 1138821)) (node (lf 3825541159) (lf 1144026464464650316) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 138546787237942) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 1153018271159943182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812062219) (lf 3178821) (lf 8191183127821809025072) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 117659421818926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 846758100450377748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 8560036929110215540756) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 3449251) (lf 1153035866433257532) (lf 10403094675)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 140749837393976) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 1153011674626949142) (lf 974931) (lf 974931))) (node (node (lf 14832378011) (lf 17046683655) (lf 1153049062854688862) (lf 14832378011)) (node (lf 16980091067) (lf 95661135921198) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 7231862344203410636812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 8117504225823265783834) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 172037) (lf 3277083) (lf 7674674287159932289060) (lf 172037)) (node (lf 15637815465) (lf 139646903238734) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 8855401027962940342330) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755017) (lf 8191291195521168441358) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940491) (lf 3244369) (lf 1153030368069730352) (lf 9731940491)) (node (lf 105015240155307) (lf 16912449588) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 1130506870898262042) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1153022669609173012) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256632912558071889926) (lf 3506559) (lf 8117540274411494113342) (lf 10256632912558071889926)) (node (lf 34638441930775) (lf 9150368781461153497132) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653084887) (lf 1130517868833275972) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147495) (lf 7305739397988488773654) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832607373) (lf 1144008872278605868) (lf 14832607373) (lf 14832607373)) (node (lf 12819341489) (lf 1144009971319881774) (lf 12819341489) (lf 12819341489)) (node (lf 16980353229) (lf 1153022669072302092) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 6789149504627947126816) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 57349) (lf 3522861) (lf 6789194543922755797030) (lf 57349)) (node (lf 12550758563) (lf 1135026961925505114) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1080981565829988430) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 7674521155976508391444) (lf 16175145129) (lf 16175145129))) (node (node (lf 95667109314694) (lf 3473761) (lf 1153024871048380472) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 126456320278586) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823225868432) (lf 1130524463487221792) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129722695761) (lf 1153035863748902932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972893717) (lf 12482723845) (lf 7969930297422576746566) (lf 5972893717)) (node (lf 16711622809) (lf 1116987273641377836) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 140752253116508) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 1153029266813255702) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 119855827861556) (lf 11476983971) (lf 11476983971)) (node (lf 17248493745) (lf 139646432886836) (lf 17248493745) (lf 17248493745)) (node (lf 17047478490) (lf 8191345237617185357836) (lf 17047478490) (lf 17047478490)) (node (lf 17249067261) (lf 7969822190140798730272) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1187973) (lf 3227961) (lf 8191210143922015158310) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 11543167020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 9372026979807314968678) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 6936696429023057936404) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715085) (lf 3285391) (lf 8117540271112959230008) (lf 10805715085)) (node (lf 132503030849709) (lf 16107044942) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 140754334040102) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314385) (lf 6493974572352735019030) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738707987) (lf 15435874311) (lf 8560262142076933308496) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 1135001672419491884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52233044189211) (lf 5903633720499123699724) (lf 52233044189211) (lf 52233044189211)) (node (lf 136904835801273) (lf 1153049058022850582) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 56628540203047) (lf 1080966174210916410) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1144031961552699444) (lf 1613893) (lf 1613893)) (node (lf 1585318751787155488) (lf 8559964868217642598414) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3211529) (lf 7674728328156437577760) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1153042461624074272) (lf 1138823)) (node (lf 7046766629) (lf 119852807864325) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 1035947767908483126) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 1153022669206519822) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3342661) (lf 8191201142220318539824) (lf 11476770955)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1130517865612050452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 7010555462912068419604) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013723795) (lf 3375485) (lf 8191345264005464424508) (lf 12013723795)) (node (lf 33538930286629) (lf 138554572243056) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 936852083230507068) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 8117315072439892623382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684845197) (lf 918828890909671468) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 963865983540690990) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1153011673955860492) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 8191345245313766752282) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3277089) (lf 8191201135623248773156) (lf 1220741)) (node (lf 3154485291) (lf 1035945571099918422) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 963882476215320652) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757367775272) (lf 8191345238716696985614) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11611021453) (lf 3277145) (lf 8560226095687728234544) (lf 11611021453)) (node (lf 105015240155279) (lf 639030) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 140754333941786) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 7674701299961603538964) (lf 7449927727) (lf 7449927727))) (node (node (lf 118207768879251) (lf 9060335621) (lf 1153042463637340222) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 837764092583641132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 1130522267685158992) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 8191183113528157863958) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282853200012) (lf 963865986695086126) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819308705) (lf 8043699246124900122670) (lf 12819308705) (lf 12819308705)) (node (lf 8523604059) (lf 8191210129628363997196) (lf 8523604059) (lf 8523604059)) (node (lf 141304358953183) (lf 1153012774809681952) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 598023) (lf 3211569) (lf 8560081975002093977638) (lf 598023)) (node (lf 26941055131661) (lf 1117019160485757030) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 1117012562409111630) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 8559964871516177481748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473615) (lf 3408231) (lf 1153025970560024632) (lf 3288473615)) (node (lf 26941189365777) (lf 139650460008506) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 140748226781216) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 8560280123490093989908) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893333) (lf 13690830853) (lf 1153035867104346182) (lf 10268893333)) (node (lf 33539064422427) (lf 8855274919476792344620) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901657) (lf 140754334498910) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466033208) (lf 7969930271034297679894) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 138546787024901) (lf 1351717) (lf 1351717)) (node (lf 1153025970829459632) (lf 1144016568389681204) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 6376104017) (lf 5903624714399380570126) (lf 6376104017) (lf 6376104017)) (node (lf 141304224751857) (lf 7674692299359418548256) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1253521) (lf 3391803) (lf 1153030367398641702) (lf 1253521)) (node (lf 97318390292621) (lf 117659287601196) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 846753702403866636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 7674566191972782178324) (lf 1941675) (lf 1941675))) (node (node (lf 14027071633) (lf 3457393) (lf 1153042463234687032) (lf 14027071633)) (node (lf 11879686313) (lf 119861129461846) (lf 11879686313) (lf 11879686313)) (node (lf 14564352149) (lf 1130525564072607792) (lf 14564352149) (lf 14564352149)) (node (lf 9445818464107210014928) (lf 7305631311597431685142) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064576834265106) (lf 16107044871) (lf 1153042464845299792) (lf 1270064576834265106)) (node (lf 9224227823600260169882) (lf 9150548925446248644652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 50033349713947) (lf 7674521151578461880332) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531562716496056) (lf 8560009910810986151962) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 96218610196643) (lf 112159112151116) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758931139) (lf 1080990361923141684) (lf 13758931139) (lf 13758931139)) (node (lf 811043) (lf 6789122473134578204686) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 7674737335355692335136) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p38248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bec32987010dfe18243bd860b046a0404021808b004608d418181f0a6031c84340865d0dfe11443bc52ff81fe022a97ec1c507cd4bee32987210ef205c43bd52f99006247441352f78092209c09c52f590861fda979c8e310d14bc68dd886c8ff71fec09488f7103d22de3fc890f116d21164878844a5df03d404552ed82e2022a975c2fd07c94ba6183830501154b9e17b92e58d960b52971c21b03c14b862cd868d09f213dc12792df849600ca96ec319062e118a96dc78d0e9e1b343e752d98f120e8c46c51b58f1646d2958d2b10f9d22e648b88b8a5af05c411a92d58202022a969c895110d4b4617a82d0a59f0bd416a524b90e2238e48088e2a48f19dc9258882925b1e241d192468f6b24b443e87850f6a1c641b052cda3ae247a965c4e10b761602964c92311a54b1e1c9818d25454b160c691caa4a317ec92852c387264a8a960c73d0d761eca936c4170c352316462926ca57f03cc06952818d3e4a0295ec44f011549d623084eb0b52166a8d0c791233e0df48d08317063249d295dc17b257320e4418c91b10614ade41f922fa45e01b28cfc7910d16095c12c919ea56b20f443bc90f10ed4ace11986609183230443dc8cf10f514be270852e91871ad446152b18e4a0dda957c6b50f654ab6365870491e723cc33b52ab8d921f32954c7510f9949ce3c88729062e0c64939859ca54f1e442cb872906fd1fbe3f78920a54b12f437052618f0e116c34b92608fe71fcc48f879ea5471e4412983ab06f54a86129868ca53f102424b48c38f0e2314461926ca53b1ca428752978d5e4a5a94dc5550a1d4a661268395252f030c14c48c391861ecc3f9870b123e1e7294ac92f118549b63c385850b0619b493647b98f0a1ee2949c8d30be94a4636087b8a51f1b243e948d98e821eda462c783125a24c43f987ef123e231494747f18fe22362947c5850b06199c388879ca51b04740a3528b8d6a1d043d95289868a0b6c1ee523d8d3248f43d9455189da13bc019454b8aa21c8c2a552878d861e143a083a70f694a163c2873d0d761ed230fc5fb0c3d48f692c87a291e346a43d948ab88fe48f4455871b11df1fcc477867690b319dc15788f112462162941c7a50cee247c49788eea5031f8c3d448cb8fe2232a93fc5a324f549f634b85a524f7172c3c292790f3a247c3f988c3125a471a93cc5cb08ba1b043c2870b0e221ecc8e88580a4ef248c462527588ce49ce232803288c7118c22f8032a3a34744462527189821b82937d255126549b638b87b2a4d71cfc2e687b2915b240445652698dbe499e490892311f549968d288f8a4c7116c3c2926192621fbc462892d0fe6247c2d2879d0e22160292fc6b524bb1e143da520f8d52483a92dc2e10dc1496691c892ca4af08b4113860aa4ab245c4705253848a0aba8d3d1a70ced494620b861ea49f1eec91bd237055d493633b88c924972404479524981860a6a923c31506c1491633486750dc20a8c25a5243848a0c541b452418cf2182a3d9c7850f6548fe274872aa47b160423f88c3125e22aa91dc8c3247324bc48f485b9202216a91bc85b120224d291ac2070d9e082a919c053040e1b3c8f4523186a201b443c922f91ee1fea916c3ed084948ae02180a1090e0312914c05304520aec10352279036489648e883a830313c42cb417f830200340bf411b81c6071a08cc11b02321caa030c06500c202440575223888a135a910c7250e52152290ec5310a6e1caa800d21d200210c4804521fa43e3f041128fcca43f08841118fdaa43b10cc21e8ffea43700fc0b4808aa433188c22491faa42f1894346521380aa484a908d2111ff610dc8074ff59fea10c42178ff69feb3ffc21b8ff4a42b4854802842f1ff5485621a843b1fe9484e1f88422a42310fc21d8ff6a41f1e44126868c8003004400083f8a41b08541118fbca3f7014c8fd520b8446087c7d3520980a608ac045520784420d3a73bc199033e39da902c00f000208740f052038b261a32900c2490d5e47fe230868ca3fb247442f51fb841600c421351f9888a136a8fbc0550892022a8fad0250db640428f9c3c1077a3f3a8f8ce870f8e3a0a8f7c78d0e9e1caa8f6c3bf07aa0f648544843923a210a8f2c05323c947a611391e8a3d70efc1ec907aa3d3014c0e8820aa3cf0aec8f151e58416006c04551e380a608a410648a1923622828f0c78d0e92477e36883af0f9d47763c586a50f51476e1aa835701154766229808aa3af24bc43e51d58f0a0c543a08369237a1ed28e9d1bf0be147463f7893089b345ec269c4d3010613628e7c4bb08b211fa8ced19d0b39473625d85f4a3971e44126839106f546ce1ce86ad0f1646ca8e4c78f08c2166a8e3c7850d8211743d987170b0147161cd91c38b6a1e2c35287aea38311343bc51bfa34a23428dcc4090c2121fe398869907121e7a1b2c78523721fcc48f836510fe1fbc49887b70f721c2c331879e86cb0d8c3898364a37b24c48ddc92310fd46e63c2887d125a0d8c38c87b6a36f0c3c1b051b58b6a1e9a8d9c5b50f5d46c625d85f086cb0d94334879ea35f1e1446188c50fe61fbc48f89310f3a198c3d951ad86921d7a8d5c7850d8608fc3da91a98cee24c48d3c92311e14696497892ca3471fc449b51a18b361ca41be519f8b36467627b84f90065466e1f8842aa333170422c8417095d) (ReplayFast.packedGroup 6 0x14b2970c0f301a94b2e11f88f2a563440c3ac918ea4db0fb421348dfa34e237a931c7e90fd9493e3c2930c91571e1c4555249806a4cc2922c78f25c1490e3629244a47b1e1492751f38f0648f28eac04f26ed471e3c19320a33b1e3c8ce51b78e8649b28d1c78d2561466634892629cfb172c8e34e7787464752497c6bd2331248e2fd91a2923b1c8c9a2491b8f1e39f248bc789236d24560249316921f17ec98f490d8d464d1a485c235124524163c392ca920300e497148ff8d5e492247bc3a1248523663c288d891eb114426a48e9832639da46ec3bf23e5186e2fd861a83c700e40f141e5807207920f0c03903c10ff601d83fc87f300ec1fc43fb80760fea059c035016502be01a80ae816300d405840b5806a02d209dc049027504e60248138827b012409e4137809204da095c0370255032e02380ca819b011c06640cf808e033a0fdc04b03f507f602581fc83f3012c0fc412d806e04b20f3c03903cd04a601b81288837013420d4419809a10623dbc7850f6d18762fd861c8ffb24bc3fe48db925e237200ac8f70029227647b889c90a323dc428484791ee211a403c8f7100d229647b88e890c723dc431481391ee204a44dc8f711492256487889a909f243c4274829921e20a240ec90f103921ae44a886a90af225442b48bb91b622ea479c90111e523b648088fe913f245c48a4867922e219a449c893113d23ae44988ec9153224c45448cf919e23aa446c8cf11192196467886490a7233c4294849919e21223f5c91d0fd5226648e8898911324744444833923a20ca3f4c91b0fd1223e48d888e9097246c425471f921a1c7a3ffc90b0e3d1ff6482871e8cef23d433b406d8ffe01b23fbc7fd00d91fd63fb806c8fdb1fd403640158fda00523f5c7eb0029221e443889512721eea948c78525210d863c4836086d31e241b443638f120d8a1b3c78906cd1e763c1879c8f4b1e0c3d247a38f061e8a3ddc7850f7516163c385848b131e1c2c445818f0e16022c1c7870b05161e3c38586a6cf01549b35365809e4d9298ac05126294d0e3c69342a65f1e3499752bf809e4afa94cc6af25314b9e12492e6a51f1e3494752818f164a02955c78d25554aa63c692a8a467089c919523580a648d2916c05524594a36028928ca4d71b0493541818f1e060290cc22d2431477e3c691de840f014c103420980a60822105c0530415083e029820e884f0154213442b80aa10aa212c0550849108e02a842288530154214519b80aa466a3e8c78d0fa11f3e3c687ce8fa71e343e947cd8f1a1f323eac78d0fa90836029820c8b331e3c2cc45978f1e165a1bfc79106fd16763c7859c8b2b1e3c2ca459b8f1e166a3d5c78b0f55035e02780d6828701440a1414780a2051a0a2c0510289035602780d481a3013c06840d3809e034a062c03d01890506028814083e301040f843778f220dda1bcc79106f10dee3c8837a86fb1e441be487f8f0621fa3d7c78b0f5d1eb63c587ac8f531e2c3d447a78f161e9a9b4c04f26d130e63c18c3898e31e0c63852758f1e49d2992c69d264947863ed91e0a6fb09ac1338d9ea6f70e4c1d95379882e45c23f4c7e900294dde06880a526eb029c3465373a11e1b6c8425371a19e431c3ac909aa6df13cc27a8032a6db3f9c88b85ef22394dae0e181bd013a03128d1c6bb0c3922d68d188b4a6d303d49b2536787e210929b2c0a701a54d8e027805305a530e63c3878918714d86329877898e31e1c3c28c70a6a74d4c9afc0550a954d7622c84bb09694d6e2b7877ca6b338b4153907a98b317142e18c58a383470430453578e9a15943be5355849a0e540c98298a6a71d342a5854d07e610929a8c4e90a2131862e285bf18c14d3e223844d07e94d360b281630ef939f6275872a9bbf39fc6ef84a71cf93b367698de7094e3b329a5ce2b2266129c89553498ada1de23f9c7830fe54b262fd86bf0e8a4d22490d2c912414d260fb861ca68f0c0c14e47b58f061ed29a2c5330ef91e7e3c1879ea6871d24997486f922e21bc19f4855920221529a0d0411d7a0c8c86b47a18f061e828dbc245236d4cfe324874b26594cf632492398d8e1c023dac79f24721ed2459c901116521f62e487b28fe71fcc43e533b8d16127a99cc31b0e554cde3c4824507420d8299ac6850e094cce42d8882a6374c6c036533180da4c6c05a532f8d921f3a996c6c70c554cae01f80430a22144c2aa859f0be14ca627585ad0a254c9e36582fd0e012386470891711614c963298608a64715942a453218b4616fc91e531f8d76186a3fcc90f0ff201b245bc8b700d94bd603692f503c14c160b1808a904b246c41248038f1e1e34401492382da4c12483c923120e1c7a987ccb1067233da4cec385070e26723fdc7fb00d947f698788289037247440d48038ba24c7a178c80323fa0bc298fcc631a794c765a8838516c54c6e98487f6a63321944678814a62f041c09c4c6d9abe318e3c68c6318b716ec2de85bf18b5318e3c7878d18ab315463685c118c531562e185c518a94c560b28140a603071c912d225100530ae1d38bba9817302c9808c2aa62724cc988c91710dd242648b89090e3d203648d880ca61f243c41e530d8e7a1aec2a7854d0b72102c3dd926f0c354c2e1d08c2aa6132474401530782de4c1607e808aa6070e8c980c3a517694bee98087210d02)) (q (ReplayFast.packedGroup 6 0x209409b5541806a039c3f6553f81c600d402481070ff51bb611c81710eee0d62371c6ed0dc61a32417c8a9105d54f602680491eb554ee36687d4aa0f17bc8c74841aa0e2102405c3f91126202aa9cc6612a6f02142b8553589f61caaa99c10109b954c603f8570aa5f124426e552d81f6136aa95c137002607e2a94c7490ef5549ea8f8128a85b16bca165525889210a29cfc461273d548e391850eaa4319e4341849caa3f224c411551d82de15c2a8dc6db232d5466044808109b5545e3bb8660a4d31a449345515886a1fe2a89c67d0d160a52a88c48509261a32a87c21d007201240a7922eaa1b073c032884903c9542e27e872aaa13238c3ff5507909607eaa82c0ef2995540e12e81f0aa03048c39554ff820e04a2a7ec06900ce01ac0f0884910422024a7dc12b001a02baa7ac06900ce003c00994f4a9f3212440454f7908a201405754f5815e53cea4b8128a9e3042409454ef8a86108aa76c82729d7206c09454e9801a02c2a73c10729cb04a440c88251229538e4248820a9b3023ca6c54e1a612203aa6fc6a90d1a0a0430554dd8ea21f3aa6cc0cd29b2203aa6dc10d02fa04e44148834a9b34c2405854d790622002a6ac09b01de034aa69d25d29a346f41b05269a4d21e72a67c14d2976043440888290271533607580e1190d4af602192bca997026c06254c989e21532a63c89f0eb950862e49420a98b1ce42ac85bb0a59530e88d910f0bce3f82a60c66324b91c6638c8360a97f043409b54bd81be03747e354bb812e0332a5cc0eb01c237f2a5bd36f0a99243e39e928524de243aa5ac7250e521532936c44324d952ce44f8932a963073c0f054af8b66143aa56c24d06f552ae92c87a2a95305840a254a781e20352a52c12b1036209aa51c6c30f755286433832aa93f087c917549d8e5a1e82a4dc3ad072652661bc837b0e4a1a143e75497900e207aa49d22f2925525639a87b6a3470ec48d15493917e1582a48c11d0285523e38b866d0b015236186833ea91724dc49494898f721edc331870b0f39521e342837ea90b1ab43d4523d8d8648f2a41c5730bad52061c28916a8470e44a11547f8e6e2422a3ec249053151ee12482d4a8f3038c05a54638d2e518aa3bcbe509762faaa3ad1d10b0951ce430887706a551c63989396a8df1e7492c87b6a8831f443e987252881517e3a9872a8ce319c42c053d78e621a64a2f53cfa6ae15949eb93cea8db1f6ca35c7490fa150d63689434a8d31a643ce4c738e8a1cec6395467861a1cc4a2e5449862a51228d7d1af118951960af8140a8c71a645b65461a4de4b22925c74503ee4b24925833ca8bf0e243d2545d8bf61d1448453d780fa4f5a965c6c52595516e12c837aa8b318cc31554578e621e82a2ac0c30d5e092417a8298a8a7222c40e812aa8a3051c946811f06f1513e3fe891ea56f4adc0e3544d86f605d42c2544b8e5a4e5aa24c30d17b9511e3458298a88b05940a2544384560832a20c68506ed468e3688253234550fe274850ea87b0ffc286543b8ea21f52a1cd3c90fa94f361ca93cca86f05840a05435875e1f52a19c81b0fe950c63548610a85f06348d0542d88c2504aa15c18d116d50a68df85f2a84f144ca12c16f089a15c2a11c24d06ed22de23085af0b35133621f8225116e1332a10c7350e5a5042a0fc9310fde1e72a0ec5b70f5d506e12b82590aa1495e3a59256a83319149c954178e9e1b343e6541587564f12a09c6af01861272a08d1af0b02199c336879d24b21ecaa07c8d311a21fbc8d2879d0cc61ecaa06c6330ef14ffe319840b0c51495e32286290c5e19e4367925727fe081aa05c5550eb55026275850ca80f49643cf54058d9e18a2a01c1d503e150060c6839323414ffe0e8860aa7fb0fb421153fb8b5213ac9db9393081211542b8816b0a254fe62d3939709764e1e9c3892886c71e7c96683628e3f22ec38f53f78d9a1d3c22384550c514fd6274850ca7e7153c0168140a7e340449f7d007094e380a9f6c22d040d4fae93b8580a7d30fe4449806ca7cf1a943d353e5a36e1d6c9f1c8db12214f8680c90070a4a3c2a8e0c65923814f5e3a685690112021c04184e9269247dc22793d6880b1a9c2028608a7bf232c38f53dd8d4a18229edc0a301a14f662b6877ca7af14442a7811502814f563f78912a7a704749e8c16302814f3e3a6935302c6050498f802f08494f36126837ca79715cc2e953c98d0a0dea9e3c2d505ae094410553c584a60dda9e1c0a301ad4f0633c8608a77f10242d9850ca77b409480c87591fb94ac69589196a7773d4c292913aa77322641fc4923844a085c49153b789d616a4204850ca76b1fac40753b382764ec641287eca75f1d342b5877ca53f1a9c94f53ad81464afa9d5c0a301a54ea636893a78e921f329d2c2fb05f2022a9d1c6a523694e862d0845b12094e7e2d4939d89d616529cdc6d125514e062d09380a7330ebc36887d2a72f169c9cac6970f394e4e35384090c114e463a891de925f12ec49753838e5a1a5c2d29383271f48ec3ce538d81ea03529c5c8b311914e2629a8570a70f1fc42f853858d5616dc3d3538389c216949c0c45b0b014dfe1109230a6ef11742c0534786020bfc0455345805e0502998c11d02814c8622d8584a63f152c2a484f502814c5e2ac875aa61b09141b452e3846e1982458c8b11172) (q (ReplayFast.packedGroup 6 0x22f2b1cc41b2c720feab53c62304155a96311844908495a8e2228422ad4327740f8569f8892108aaa1d543038d5a76b3b812aad3703c40695699891a1352b4bc6d125b6579c168569581ce11d40585693812202c2b48c43108315a3e11c808aad1b16b4b45c4eb0b355a269e5817cad0f053c1129685826e0d44b41c87b1059585e0a594ed2c2d5a0604780db019959fe329869d0e0159f62d685d2acf7041cb3c52b5838e4ad41a85679825259de40d883b038d4d0e3ec9342aceb111c211567388e60fe2b38c115028559be11991f6acdb13ac2cb499593322654045566b88a215c2a8ac04d2a29598e0729662acd30064010808aaccf075418d5665802e007c04554fba61253eab31c155044209ac19083512ab221d400695f0acc35554096565f88f202c2b2ec049256d58c6ab09630acb7114429a8422acb301341f593e8acaf01ac13494f503c621144238805103e02bc0068128acab054ca785653813e028434656518a725912b27c4a90199593607580e11bfd578611395e0ac9720f40e35649894e0332b23c08502891fee01b87faac8b0594a48564389d2154aa65c03d01ee022a249c4932995590622884dcac7f536c0be8063106e201c058563d885e0fac20c963b87f258e644c88a2ac6f1cb43cf42b985720b0c34656358a4a04e2242c0fb090a028406254f9816653e4a58563382120c8c09553678892188c9b3563182ca14e40a1562f8fee58b643d834eac5700e40a880490882527a29fc53f0242050ab14c11d2629589e10981cf03c9589611c82310c154f7e27485650a21161e0a594e6821f043408793df0b0d588e26d84d50d42127a9fec44327f9476608091d8ac430af4104961f80520342b0ec0970195586e1908155025558660a59617820e04dab0ac3272961584e40f8128ac2303bcb01560f808200f414d560da45e1d6443c8352ac17038cb04c091015d4bd60e792f4ac0b58143fa56078ff21fd440294fb903653eab02c81b0259580e04d80d0ac0320ac09c55ffabe220eaafec8f311060d9aafdc0db245d57e640680caaa87550c41c55f7829a04e2afac89d105557ce2dd84e10b0557c698480aeabdf112c07d848d09b957b610582d0aa5f03eca9755eb81f61352af4c1f305a5579622986fb2bc7040426d48c18316061c01948bf8d6a1cd492e4541809215046fc476f86a223042b046278cf219fc16a4541992601340258e331c1e15043118627117e1de43bd853b0edd22fe649804b1c1e013471985410c4e558445f955d1c7922fe0258e0f2a8e387c649804d1c66150431395610c46391c309805f00ba1d6431f88a5117e57a4af28142a3f7076418d49dd8d5218222a0c04b1c1e01347198c9313ba082c01681d90a8247ec0a149dd8096383c8f48e05009a38cc044808513ba38f429d8427005e050a4eec04b1c1e08ac70f822d1c8e02142aa87590f022774191831f1bd2388c08a81a72bc6380aaf2c16102ca380caf28e3cabd30134719805b00be145c29d85611c79151e44e88be8a8315042a3872aa3f7021c04291faabcf08ac10555e58096383c0268e33192617bc2f28e391c8a1114a778543242610a401780310c4618940a1808500fe081c8fc84d50d421c0415a95d2abc7013471981430a8614ec72285e51c7957860e881f0a98b1384a6255df862e095c1bb53ed8c624fb431455dd8c2208cc3044bbd898a13045de4dbb9b7640fc134909eabb71da439555d987c21bf41ee55d7831a16bc8d055d581e24f6aae9c6f50dd61a32ae8c5c51529190632088cf104149ce3949272a33b1a2c12b82592339573e8ed808b0cbe1e02ae6c3030e01572e3a0925caaf755ec48855c988c21652ae3c73f09c25042ae2c589119624dc93555c3a80e1ecaae0c4e12b8150462d194108e134ba4383c7090cf21c1a8dbc5fb236d162e394858b0b22467c1bf55c18b4648ee3ce923b26ed56fe3ed87ceab7b1ce42d185592b771e749ea875a8ffb0c343a387fcab73173c3ea53e58d6e17ec31a93e4ab6f058c0a255b591b6247aad9c92711da1b72ad8c3ad28d949ce2ce846724e556be278854890fb1cfc43e55ad8d520a6249cc459095d217e969893924b90bb6057885f05d956ae07282eb015e217e984885eab5349743378360ab4f1d4c31455a58c861b1c37f55a38d924aa23ffc8f30ffd52cea59925cab430c343fe559f8c8a1dfaacec41724d6173449a88b3095d566e2d19377119624a43d155998d6a1a4cacbc4c50db956561208360ab2718cc16d86deab231024992558f8c664e4aac6c1d1040d562e1ff83f4ab131d2c36954c7a98e24caac3c5b308124e4c28a851308aa56162748570ab07469492e51998d6a16fc8cc87b2ab031a9c24b849f0c1203ec32d8659011555fe286957d8e461dfaabdd1a50f6555e639883850f3d55de93287b2aaeb063493a55738c2a4652ab8c4c50b4e17c2ab7c17506d155b62048512aad713c445b556989b61924214476b8ed61caaab3c0dd038d559619181e08edf058c3b7956382865586090811f0e55205e4548816aabf094410286cf05a155760b2853b02851286083812a8933128433e8498aab70c5c12b837caab304acaabc34f2aab21ec4105553885e0fac094951f07f1554630a81faaa9f00a4062954d83da552e354860aaa930014058554782c655161158358aa87) (ReplayFast.packedGroup 6 0x5cb6365972c89e715342a584f308495f0e0d78d30af831e3436892a0af271d442e787d089f3173c95444f788c222dc27b84f92f261a32bcec10702965e729d8d3b102715efebac93eca78b5e0424f43b187624f12ad0c73b2b415ef63668628af1b5e3409c52f78fd6052c97b57bb8d4a1842bdcc04300821842bdbc7510a915ed6230849c88f722b423d547f8bf651fa435c86b125514862908908ab270814ac957b3887e1fe2bd8c3f72d415ebe3a58628af5b1c943bf57ab88b223cabd4c6c511e55e9e02980550c615e96345829690a307e4428882aaed71accbb557a381120822bd0c1d104115e7e35986350e6e1872306c6a90c19131e26380e30dc219b423f579da94a04dabcdc10902555e6631a87370eb95e5e353860caf2b00bc0189338af2709541288032af2312f4b6d578fae8e1b82bc6c01510555e2e2fd86bd11e55e26278872a9b631af4477440180621004ba44daf9b6211cc6d7545990b623b415786df03e65162bc3c6cd0e9e18aabc2d3ab05b15e0e0f68294af0319f4345829aaeff010401e8292aefb07cc315577b88da1b82bbcc02f031d5dde092818eaeeb43bc23a8db2a3ff1a848ff532d8ea64cb2bb9c0f901895dc634d88f2aedf0fbc23452a58d6e4a92bb6c1f727c55dae31a86dea4e7094c1bd519da33a49cc1be576996322b2c0fb8aa0892b121c24a868caecf19e43418496aecb1ae436f57638c8a5d863a5862aaebf070c07c936aaebb18ccbadc1df0c155d6602a84210065236e46d88f8a1cf4eac1674f3ba1f23cec29490e6aeaf4fb434183f4a54f4a9c3458598aeab0b4495f82d8aea7488498a8552aea31984305574fabba1984304574dae92022422781f10c154f8e39b86b30c6a18749f1875cae974674939837eae931844aee81f0a7d721f427085c927d624c2ba3c8ef11f15d1618197438d461c12ba0c245062a07dcb9fc33d055e216c438573da08609c46e055938d9e0b44ac9862aae774f0c06b80a506f95ce6337925cae6f5ccc46085970b3213e4b9ac46700655cce27b84650b295cc623080c30d5e127ab97c6a3049a0a52a63d4c7117d57f63c495fcae37247c337971aae5b0924351868cae57215c4955407a80e4972b94d579259a5202acac30f07065652b93c3490e761d723b7c15d0edd573e3f295ce821f139c087524f8bf6493a455c45b115546a63c291a8ae3f1a1cb8f541f8d22507a96fc69125bd22f60ab88bcacb310bcb2c54f9842653e2acdc5bd2b3555660aa9558a7cb1d0c9f2485f8e82217a2a3c4330a8d5c3e0ae970eade7036cb7956c78e6a5b1aa9fc14d2a7d559e0ac9566ab3b1b04ace553988aa54e2b92c44b09a94a163669284ab971ad4ae5571182c65c42b82c2372e095bd60aa96f4a5ff014497f563382aa58cab24c0e12c91593e070964eac6b0544b1a561584265852b10c0f32c415c8e0a98128a9b3036ca6c555184325542ab2c21d2ac9545e11c9516ae4305bcb35449381de124ab38c15f2ce15a9e11696a6a963084ca5851b78d7a46daafcc11f2629569634e95a4a9df1114a7754bd81c252f2a5cc0ed2971248e39e8922a8c71a44a3154558732515248ac14b122923de3c488f6ab1b037c17795f910b954ee113958c8a83011c2a0541d8e9e54ea355c6ab28394bee33d92faa4670744919522d888648b242fc3a310be24b2942c74f27d946a62fd91a925095c7e09280ab031d507ea0f95caa5bb118c96e818506f94b7ea0395caa48b030c2309245093e1a340c3818b08024b7aa3ec2f728f90e761ce87acae3b4b4c49587a0a5571d24955571ba3ae0d82b8cc4610b5e1662b8bc58523a21eeab8ac6630cd2534a976c23525d9158611781f08a8f05441f5852507f6151c2b05713888a10a2b88c3590e9a050a281c5030e555c3e3ac8350ae1b1d4c317570b805a050ab84c04902a21fe2b83c219039e078ab82c6ef050e0c22b81c06b00ca202c05a537584aa0b2c9ba570181ea4eaab7fc10902ae04a2b7ec15d0ff15bee3518702801700ec44a87f900160fe2b7cc0f327b55bde912811aa9eb53d4a7e56f5864604b2b79c47929b155a629a95690ae15bc6153961caddf19e43428294acaf01a40339656addb218c41f56eb82de03fc95e550181f654028ecc23723b15ba605580a90d195b9e08082370df60c22b72c0ff09b95b8e07a84d4adc31a8434656df8d2e116c2d2847aa5ff058497f52f1862a0d0c9788360a65f1d4499752ab8fb24aaab6ec2b923ab03cc8ea56db88b211eab6cd2670dc124762a5874d123a1522b6bc445084954c64068825019a003409b42d7810654c2167c2d70d0a0b3ab6ac6d10d9a2f1ab69c5990b3613c42ec51bfa55e46fc2fb56d181e24eaab67c53f2922166ab66c4f10b9e1652972c2fd25c95b2e1ed8702ad931a44abc56c78e5a570a73bc2451ced38ee71d9175094e4582b62c8311031585e0839616ad87052ca7f56c18a86050ab5fc7dd265d5af634e860aaa0312340624125824a5402b5dc4772d73023cb5c51b98d4e46e2b5cc0db01615a461f59690ad6f1294b4856b5807610dc91754cf812e03740a694cf0b7a536ab59c4470115592604b9648acbb0534b2e48a9915201b2b58c6d509a55abe07a80d2ad5b1d9cab056ab90420a7643d835285270a4c33f829cad5305bca6554eb805a081a45ec56129d6)))) (q (q (ReplayFast.packedGroup 6 0x127c24c863308a6517490986832e4e4fb4600457da5b2606c2df8bca86bf15f42d6831507461cec396835f309a0e14c388b690b6615f61af984d070a61c439683a30e7615f45a086970b4e51bc2e28b4296d32d04b9c8b468ccb168c2d38b688afb1d5c1ad857d0f1e49d49cf91b9276e4fec0c39667243915f61af984d070a61c439683a30e762d1c2df85a32822199426f8be286bf61341c2872d07461cec1af859f0afa1a5ca3785c51555199648989110fde4694a60457d86be61341c285b315510d7ec2683850e5a0e8c39d831506be1a5c2be85a7272e1994a37891f09be16e42e291a523ae4974337836902ea165c5f4435f97c20d7cc2683852f8e1cecb7684eb0d522f944e983032e622e6c1228e77301605d43459513053207b40f7960f025e144c0de84070392532ab98c3032dda1aa41248299052a02fcb7d56ed88125cc25f0d84d0e5a0e8c39d831517c2198c3cd925d0cca24cc26f889f17c661341c28aa8a8175bb40e34be3a7261024319940b0a192f861af984d070a1cb4be383a30e762f843548bf917c60c0c061840926774cec94b54c78b5a59b25f0c5bf0b4651ba1afc73b07461cb4a0f88bf126246ec49a88ed0b4e168c2cf87570f62470c36a87e70d221ad4c2683852f8e1e24c40817506be531c5f184eb0b36134c5f08457098261faa63c6a92f72030c20491b9298e49d424f81ed025e275c23158818d6a1b541d183151cee0da411e86a92f7262045f189d317360bd42698be1052a13040f686dd1f3618cc46084030c116206a2a84092e622e82a63c7572726561c31981c9298d61fe6a588f2b0fb1cbc5a7587b809601241a157b1897a1b7423e86332f615bee12486cb0d46535416991e90c861824b9296faaf571a5cbd55879874660ec92e58778e56049418d587582ea49d2b9cc6970afb1694a3793950cca15f448f91a523ae5ce2c39c457301561c61c3984cb0d718ec31c80e930d561be341849eb0db02b48e7582db05a22028e1d7c7238561ae2af92b6b0d31cbcb93578d82a25e32c33c34d06964ada2bfc71b0afe61963c482410d2a23cac31c4c517c161862e29290b0bf03a495b45ab8b561eaac2ec44d0a25616e225850cb0b35654601571786d219bc33a9716b0af2ddcaca8becb0a70c541b488f704822ce2c27c24905295f1ec29838107460c5439d97c7113e4c44433984d0736613c1a4872f2e4e0cac194833f067a0864c2488212d8561260e79848b0ab15642f85853870261341cd824110be61463608afab09f0e645a7584d8e761cb4496584b8b7e4e02420c1cf10820792c24c84903c54a6e3af8127253546c62e291b0b08f171426085f0b08b1b042e687bab0771b0cc1d492d862a0e8cb8a879f125a501ac21c67d0d061c02c20c7530d9e18aac1fc08100fe0d62c1ec27d050e1a32c1dc6c117915ce6b9c8368b0730f9c91483e08c5b1b1c3165837a7fa18b2a84c5fb2a124b22314c64b0ea61b1c20f8628b06b0bf41d954c7917e24d447686b5298e1b7c1a282db07cd60ce0ba8e76a35b46b45a74e778d8639dac18c40b095d56b612695aca5131acc944548d86925232a03d715280d24b648f866f23ae24b2c17c2452599569e36795a6b00f1b1c3a986430c5157a6af4861cada711842d796d2b003047c0a355838d420e64181982f0e014b361b092cd0f4919ae36398008ccb601c332866b2b061e72bf6c2d303e60cf2922d7ed24894b7e35a92deaefb1b343a7977cb05f16bc06197310c0a2432c16c86706515f763ee97dcb05319e4c1452cf8da24b3ac15c6910f3960a6a90849f0896136a926c5fb0d7e4932c13c18d0ba5609611a921ab04701fc184582186064a62c0fc33721f96076a508924b0370e9cbe557e384925f8ac05c3a3062a16542cd85b902ea602c3db58198482217ac0bc1f711024c4419e58158c6a1cec92a889f2f3e0cd43ae53ff88b21b749ff84ae8ce3249448f8909252a19c2ac9d561028d09461289592b0270e24a0358018d3a6002c08c45309a9507e35a941eb01f0914bff57cda5b25f34499866b121160363c482412ee31164bb8580ba37a0da2c04c1f72f3d601e3c18907121224c449294c0a3a31cd4957487da3a221f2be6c7870f6624ccbe68930a55b0bf495654d3874a1b0c12294d28b0747442c158058d3e1f8c3d65803ab721a0cb6658018c861c02bffc6c508b223ba27bc6cb0f1e1a8427b57a988ba5ea2bfec5d30fa15fee1cc97f986060f8abfbc2fd059d5fd61c99414a3fb47f409e57f38d0a0a62ae4c5af2b915cd634e8608ad8f1a64b6354c1a9821e72b99d7332e6a1652bf8c18b08ce1672bf7c6a305315f8e17a829929aa51ea973c3030d464b9c12497e29b6317ec6d857ed8d0a4a5a30fc6bb0c3d4a2631a979925121b7abf5c5af2e615c761c2971ca89f0c3ca279578afd31a64b945751837a070c04e818eae9b07c4ba69750ac4308a4b1057e784520c22bf2c1d50e555f8ea6a8298afc35b3434184f8afbf4474893875921ad583e345846508ce583c01957dd8b9e568abedc7510e555f662ca81a30b395f5e27885cf0b395f560c685b106fa1a2c2cd57d38da256e63a895b8afa324a49ca57cf83ee187abe6c90924ee19c2be5c6c324b9560eac1891eaf9311342a457c7910224ccad4571dae3a245abe2c1a3033e1272950c6cb2541) (q (ReplayFast.packedGroup 6 0x1f5c9c25845844a056495b583b89821a442f889210f39606e39a87b2b02f0e6c35547df8d3e1f7c3d3580b8b662f8ac03c74d0aca1f949b057ed8d3e46d2beac15b04464adabe8c4e90aca1532be6c7110f395f1e11481d7056a081abdec7490fa94bd610992f4aa5720a4427952aaf63023c065577f828a05043a69560aee30c641bf575b903e04aab9cd06b0c2a43aab98d39f27f648749db52dd802a20dc0bd48ff8d5e09341ca88ff018610240f692dd093d5c9e46597d0ae2f13842e39376ae1f235c2f856fb91da220ab78d2270259583e08387fa9083084c42055e9872e5f52950c791254148063c7920088031a9c20051ff8f1e47faae3c2252e1d568e06f96f0ab0716fcae355178e7e611230fc73d0c3d530622a9516a8df0bd4c27536388b6168423f53378d421c02993c1530ff5491e18a98170ce51ab612292470ce50e76356839ca54b1d3cbde51c38606470a5cac38317294a6e3649744a51f1f7494744c781d2131a92dc4c9256d49161d08a9ca4431a94bdc51cd8fba568a8e1d2970d0a560a8d4d77f0f1e16bc9224c6b89765b6a600c39903da544a5fdc8d30be12fd635b84c10db92fa61d08ba697cf025ca6d4b9b8f1a1d44395855324422e3e0b2956102812da658c8635163d19ce18a933686bf09141b041138d264a92063d1c306be031c5f483a3126246ec089959517f505de38d9380822705dc1af91c31266227c08993930c6661a45a7411382ee0d7c8e180c7170e16fc18a873b074624cc9888931237649dc44f886716e216849d093812e2e1c440898b69169d031e1af91c30e76031cc3c83a3126246ec8e1835f02ee19cc063987530a5277e260925a8daf131434986e08ce70d7c8e180c730760e8c49891bb0ce65654120817730a605d418a873b12664c44c3d89370fe2227c49a88b30f1216b42758b9b2cda16e436b8b8f17ce2f8425d935d17ea1c3c2578559081a17dc3af80dd13be619a5fac73b23860d7c0bb80c7126246ec5c783a330a605d42d684eb2cda16e45cd983b2b2a090449a88b30d3612ec8d484af08162fd4c038b18971f0e8cc2b46d78ce609040bb835f23861ec439d87570fce1b5a339c17706be470c54440c786be470c1d1873b18d61e3c39d8757018e1184339823d0d4e46e49db93930d1a08cc22a86cb0d9e1982339c4610b5e13acc0540c78e7619cc49a88b302ee0d7c8e197c726c60bf45c7823d04822dc42d691cd2536031a5c7c67326c61cec0bb835f23865f1c18a83a3126246ec1b4817505fa24d42d684eb2cda4c9cc0585b90d162f9c06389312376565449a87890c86615c60086c10bf65dc2063c6cb11c622cc5bb86430d824d745c780c72bd12f9e5b8959517cd4d8e39d893511da05dc1af91c30f621d5c3f386d70cd219bc1208b912b2e2dc26abc6b50db91b5e1d18931237624d42d68d568ce718cc9c9863302ee0d7c8e197c70e7619cc36b859f264f0bf43658931237624d445983a3062a13ac8e68369301605d433e868b0e064c9c24281bf078e4da416a51cd85fa1b2c3c7823d0cde09049b189b516e21a74381868d0c12182c232848516ee101c2e2935d09aa031c0e582d3037e47a410288c08daf19cc17e86cb0c6624dc3f88931237605dcbe383a3062a1b5c1b4817523994b6607192b6a53717145bb51cd8b5a13acb36859b0b7219f438184b7090a17d40e281be8daf0bf43658633126e1fc44999311126a22cc0bb835f23860e8c39d8315047a19bc1208b710d3a1c0c5bb84b70b8a4d742f880c70eb25fb2339c931237624d414f817706be470c1d187b10e761d5c3f386730dae167c6abcd570d6a13ac5cd84d3239a352c26284c1188d47363c488f330ca46b63498b709aaf61645c846d7a3860d7c0bb829f0ce61d5c3d887e7126a1cec3c485ad09d62e6c6ab86d697c31b04bb846d789a645fc58f86b50dae23ca339c933113e24d447688ad0e760c543c486690cde19cc33a824704822e445b8863b098a1b84ad5847f08fa167c1fb8be130fa24225f0c73b09be1c442868555235924e62e291cc82ef470c1af8be106be470c39d893902ee61e25cdc67530e505de0bb86a917362fee1af91c3156d2e6e499889f0e760c541a497270c665d6c5cd493982ee0d7c8e197c707461cec18a893917f624cc635d85124b92fee17a82490d520a540ef83490e762e6e2d684eb173524e617a945504920d7c8e197c707461cec3548939052a0a645f680bf0d82497449a88ad11da2fb422c80ad03da07bcb7d8c030d265ec20bbc35f238605dc5f0c72f156d24e6a2a8be68afb12ec49c417786be470c5f4857d04ba0d7c8e189331262219c988889f23763184588835f23860e8c39d83150f125c5cbe68ab702ee13845b4c73b06925c9c19f833d0ebe054409c8219105a209c40d812930920cb22becb6906be470c39d83150b3e1aa45f0929b0afa24cc5fd889f0e760d24b93875f0c6615643058c6b03be13a45cd529ba3860d7c5b48be114ae1aa4bdc859f2f8e1cec18a824905ea0a6414a8bfb0172077c0f683490aa22e6c4998be998c24b625cdc867113e2e6a5f0c35f238616845764b9ba5360cb25b4c5b316d2470c1af945507461ec41ad8c610766175c89e4b698e76470c1af94550afa24cc061859f113e1abc39d83150f122f8c8dc84092726137c39184e903da) (ReplayFast.packedGroup 6 0x75c33c953d135626bc16289b90faa5ef43a889b3243218d47b942c58096013430f429780963c8414591e91e2a011c6fa82bd1e620a7c0eb867d000a016402e8caf0daa5cb435095051b0209a4176428b83ae1a74a9e804b1e42188c7b980471bea0af479881d712fe1b6c7b180f5088a1a9c26b41d7808e37d40258f212a7a32bc14580f301ea3d8c0eb82c505961a349b38f730e0600244bf41d7808e37d414580f51ec603bc6c080f31e6202040258f212a7a081c106953b03ae18943118f15052e3dcc3818269001226ba145c0471bea012c790953d195e0a2c90b400980121b6c798521781a200ac01480a5014e485cbd184248517011c6fa804b1e4232bc9ba80d28013012c79080471bea32bca9e96210daa012c79080471bea0af411480f30612002479f83d71ee900261468d81008e37d412e800500b20174a7b804b1e4254f40048caf2c42097414582871e923c5418f81e0ac430af4b10862523a957ee01a80472bf565b6ab2996ba9c658cacb4c2a705d5659e07096b4aa1313fc39548538e8a5422424c1cf00ce01944298849119e07f4b1383490c7d659615f80d0b2c70fac20c485190a204dac8cd30910366464058596181c65954cafd4972d256576218922eb2b710d4917593981e664e2cacc1090ff5655e11c92bc8147026c05181c0b2ab0cdcb0b59538b462d1aca8c6f709b5653e11c921ab29b041c19c9558b2970c840965949900e02bab07c14b2c1d20564298814adfb15dc29494da97db10ccb7e47a5870e1e925edc32717b62fb41c38b42b28f1aecae1549182c25242a70d4e1015d651602880550a9d650e3328b70aa8705340869542980f2094603558d85525632ca0c16b2cd564fe58b8b05082e2be2c9ec09101ca02bac9dc08f015d64e615f93dab26f11dc05a593581b65ec2a05c159262703a4a0582ea86874c4c1a1593386922d82c98c04f00a60b62c97c6df24ce6322c96c0912b554b3612092ccb2570374c94d31d01955d0606e961d263b2034603c839038d2e5698e8c3d172a301a5f4c7450d7e0e84ba0485797d22f7a13dc85704f54c7698e8389070e2f7ac93c22d0411649621887fab2471a5c2d387a2b2431554288591f86465562c8ec5ad0bad646e1878385065164660069722b22f114426d59158cfe1a14380591381c664460a981c6a5df1144977527b8d2249ea30fd2c124de187ac87c6992c6d643680f917f0bce464ac85d01f231617bc8bf5909a182412c1348dceb20f17b42f59178b20b15943bc5903925e23848db542189c25082c80c6970e5a18d4ad993948cbf197432f808aa2cf45ec71f84a722cd63fe71c84ad22bd56ee39695bab1fb460c8b784a71c8963ee3a884f131d563e60388075255615c43a884e931d563de2de84bb17f7168c5fd87e1a4ee1fbc9c0871131a91a9635287e10f4d63d622c959cb0371b04c0d58f38d9a1d3cbd358f18c925ebac77c86b065d59be020966eb1db05541a988751036210c095801303c963ae02880550aa563a65158a2900655d4e3929752a76b4ed406658e78bc63fa2c72c51f0a4a3dd2c71c15129b5638619c81fca8cb0454a3256b380aa5acac6fc0f131bb60fc1ee57d7afae1a0cadc58db8b66070a157c6bf055d1ed61c38241074a1b0c3da58d9a52a1c6c9bb58d7846a0c22c09c699302563562d29394a8b703449ed945aa5d70ebc97552518e864942c69c73d0f75491e3a292468b6316c49f358d1829a4adac67c7d72369628e48f87a28fe71fcc1b354d1b146247a3dac7b5319e1c4ca6858cfa4ba1c2c3da58cd8746572ac65c7d727456326348879eab531d04ad458c78c6218ac1f8969e855f0e8433981f726660abac62c6912e5160b61879481070a1cc4c1652d184924b42c61c23906b1630618b825706fd62fe2018512a4a31af492857898b72570ab8dc4032e914b4636892d0910f1e3cbc4471d8e3a1c5c1d288872619501eb8a94072e361e7ac5ec5e7225d62ee3668ad6982716ec2e08c12b1731f7427c58b784360bac43088450ff200240f052f580964bd2ab7c2452add62d69338bf4a78b1abc9e258b3831a526ac58c0fb23f162be80f87c720354c5e39c9316b15b1b1c9f6547d8d4651f2c07c789301d1bfec5684968907120c37f58ad836e126aae6c6a32b9962ae37f87013153040426a58a78d16125ac52d30315b930c660980c71861628e8d29286ac5b58b441658a1877a1c1a431c86305d5627e54f928715911c661d287b88cdf1ee43db866f0e31627612297a8b1370eb4b5f54a5820e052ca5258998d6a1ee2c4bc109312b054cb4e492d8e8224b28ffc6cb23fd624e1d796beb1230eb4a0e46ef8dde1a32c47c34f10ee592aaddc7370d2218d4add579f8d225e7cada879cb11b1144af1588b8d82172c3d9585188ba6142c44caa105c22a22c43c303310b194c38352d78d921d2496b578384965e0ac41c447084d5f4e1d797d2b1031d343bf587f87fe5faac3ec39906064a5abf7c3032fdd61ee28681a90a214e3e34b85a10e2e1c2c9c79380b0f31f849d1548b8b424984a4587b711961c5cc2552d78d3a194cb3f936123821bfc96b877ab0e715942e95777add25ddac38d4972d85619e051818eb0b3129c7b358578ae6145c2ed5853891a1452b47c4532d1d614636093eab09f1a4c5fa584d8b86612639f92aea70b))) (q (ReplayFast.packedGroup 6 0x4e5c49388ed0dc20b8400e89b685d348840eb8a6f0d2200644e386b9007a010402184990b3e60ac49388ed0dc20b6c17089b70d5e0ba24dfc731305526d61d0972893671d24adf49ada7aa61a24d4c33720f125f61a490d692c342846d6827120690abe12282ae8c3f07dc92841d7a442075c4c64483890662aa24dc04100865e5a174d7a50935075e17489610b66075a174c97d0c3e249c17493968c3f11bc262804300821ad4348861e92fb11bc35a897d309a006401f804327be26fc94389e892fb13143488041008624d430fc8ed14861b720ebc46f0daa1e4c3d8807700fa187c23584dd03ae1f9c33bc5a7098a45fa0ebc61f007e010c28a855508de4f7c28984eb03ae19dcc2489b3147519de49b87f12ae1187e01f80430c3e28849ef8513140613ac50295830e62274230fc46f0daa01dc01e804300fa187a237ca1b12f909ee237847904f619da4d3c73f0b86570a4cfc6c731e11f5e8dc8a0885d31cb439889da85cf4abc162d25930550a5e3198d5685173a0c76985ef1db1098e49a88ed1aad01e635a86de803b01040219430803300749108018803b098c021803f27be1f5c02089e90c1e46e4992863313ca27b45fd86b5309a24d44769596803301e400c804304c600fc9ef81430fae01dc00e804100f601f4145860f264a1844319864514c619e433f868f0d52479421386b5136a0a5c4fd83ab05a20b6c17442978d6a6334c0c893511da0b9c36f428b939626b43eb86b504c6010c01f93df0f62010430791b90c22191435489a7133e0a2c4d484eb058a0a5c49b84c50fe24caa4d6c2630082010c99286110d5226b24e5c9cb13b224c40218263007e4f7c02082c50c8a183a4ecc26300861fbc99289d893971a6403c80190086098c01f93df02861f5c00e804100fa1ad451289cb0c1e1914319842705ce0ba652786de85cf00fc01e804100860b9c174826704d6365c6bc8d6b1b3210bc529c0492c1d272e3eb86b50d32098c03c80770082010c03d807d3032183c32286110c66479433c867f14a61b7c16d82d10756272a529c04304c600fc9ef8a4f91f246941624a258fae1a6412e8043008221fc1c48731124e4b7c476839f149e183c3eb86b50c661b7c16d8a24949f006c0218a498cfe5d22512c01b00865d24131801b00f619e4168864504152766531887f13b10b163eb82c50fae1d043d992c10d822892145c45b0b4a4faa0ebc7b103ae0a2a194c349061a0ca24d8c0492765261638b92ae84c729244c287d70f621e1403b803d0082010c03e8a4f141e48843088a1b0fce1a3c3548b1d09ba098c4d84a4f8fae1cd452489850f6201dc01e8041008601f4910861114361f9c510868f0d5213742cf8a4f1426267c504872d28d21ad49348925123e0b6c44f91a532121d6c2f191d0949f1e1401e80410086293c5298a6304c71ad42628dcf2096452c6a586dd08e2098cba34a538e6a00fc021872d2896249448f889f252a1d6c98b85550a22137c27584e9309628ea527c9b5135a512c35a8a2d898a56ca4ffc0430082183a4f7c5c53035278e2e286c12b851f5e02087d713c646e450b49e3a4421f5c4f187d713fe29b4537872d149228b452c98d5124a227c4f74a498082010c521c6330c1d27be3eb89ff13de29b2516c7d71436299c4ff8a6d14de1cb40208043145a60ac492889f0c1e18cc4f7d86913dd28b6275803f0086167c2894a2180f200fc021807d0a2a56142894a1b8082010c34e861093ff00fc02193290fae010c01f93df149229644f18985142e4e844658929244251c45374985808246e24b8c26b20611f5e8f08079007e0104021807d1b02261427485710a2a167c3eb8a43145a294cb8b88c911da183c30886330d1e1a745fa8b1c8faf1f5c4c6898509d236040208971143628842dd9383237227fa4b8cd8112e21f5c4c68d81130a137c274803f008601e48f0807d0ae214542cf872d0082183c30886330d1e1a743ce923b316a293a758c5590e721d7a4c2cd810fae26348f0803f008614442898555130a25a4396897127f216cc4b04d81a3c200fc0218d8100f201f4be985709b0313ac2884bfb8d1e5ee2505c6910f451f5e8f08079007e010c03e87d723be1c8c3a885710a2126e61e981c0936713145fd49af8e52144a4d5c7230a252686394851092e316f44b8485d82b23ac2312c7512991187e26d849889271cb4ade42ed8d324b32165c08f01b65384bd84297852e269a162c5c50b86286a14bc5c3136d0a2e51d85cd1441075e14585c903ad0a2e52485cb1435075e2e38a3680bb014c027868b0d060b6202dc96d0b9625ca004c1d70d4e002202bc0f32fcd00260eb869d008e37d4a9e80091ec603d4911400980ae3dcc004828a80af017402d8d8100ae075c0238df500963c8411686010c063d5478a8475134209a479880f306110a2e02e805b1b02075c4d78a0b08ea11dc7aa8f6d0c0e141478a8f6904e217bc7a481af1e0d017635481d680b7015c02396111be9015e0238df500963c841648f51057a3cc414f8057000e001402c805b00be017414591e91e2a0a5c12e82c51e920a4c17598b710ba0c9c4188e5d03323bc41ae817a858b0e6414bc04b1e420a2c8f48f15008e37d415e8f3103ae0a5c13482671b023d2424981b703563d8c7b685ed1e0d0a5e14b828b008e37d40258f210592) (q (ReplayFast.packedGroup 6 0x64f2a00d615064e211c40f84a0a7ff085419c92ef86425562458c743082e1af42e3845d09c222c42574017802e4bba32fc0170cbd4fae00b96b2a767005cba553a5802e50ba96bc01725ad1c2600b870891ff005c47f538b802e5efa8cec01723394dd600b973289ef005c27b536f802e5d629b5c0172ebd4d9e00b9736a5ff005c97f52ed802e4bb29a3c01728014cae00b95d69183005c46051d9802e4762994c0172b9d162e00b858aa647005ca0d5307802e5602982c017296d4bd600b936ea5d3005c9d252df802e4daa96ac017268d4b4600b93069217005c485519f802e467a967c01725d1468600b91a088c7005c2314551802e1542904c017241147de00b91f68067005c019408b802e022a91cc1f72471366e13582671b354b366de826920814a0e055846897f72fec48852478f1a5f6a91cd25124de545a919c20d288608b43c0522185ae590290bc7230e4e564a8f2c6d10d9a08228edc01708a24b528d4c14f026d451e2dd95c0a1ef03ccc6f44c78d26131a52cc04d14b127fe19d89fea0f3037ccb4504581c6646201ec30f00792fb60268beca0631ca4ba94f6980724bd27adc5bf29153d563c3989c85d30134174494b897a252a790c04732cd3c56398991a8f4b1a643d24ef18d06631a38ec6c30e393b66396979e9d8f0e8492344a182961282741c1092c3538a621799629c2703cccb24057857a015a312c5cf0c49382e1d792d094c70ebc5314a3789d228da004c049001138262e798fa9bff0c0c1c8972e9b331a9c8d44d818d0660a2338c7870ce135e60189756821f1e1c0874cfb8f065eaa5f0c78517c133c6398971c99cb1e1cbd44bfb8e5e5682538c4532ad129be01d965894db16fca084a698d265e42533c5af2dd9298e12492ce8037005c22a8237260d001623a800b100a02c4002801100352966075995c949f11d44c64a438296041c29484192c0119a63f791bb061e55e43348360947753449ca40bd802e1024277855108c602f424f4a318ea65e9a4ccc4e90aca143a352c6a51331284e2ec939e941f041c0a595528d4b25b451d85c50d4a284c2d38a0f0bb2253c39893f9272e155448f8a31234a27bc4c44a3b94262594230929e8d4b28ec4c886a5131128c602a805109e228c251dc96d0e6a27bc499889f1322253c3978a3b0aaa290a51dc94f0e5e27bc499889f0e6a284c51d8a438ebe0d244aa4a3b80aa01442ac896f09e2153c39289552bd2031c4ae4a3780aa01442b28a318e9a153a514c15b02b21d7a50dc5251c75284e2eb8a1b142528967ad84a71ec5286e50d805b12da283c510c9730b46264250dc05b12da283c4b985a1302e259250bc5e92019284e2eb8a5b147216f450785a10b462864c0b8a70941f0154027916694132a0c53e841714fd28169d0938b125d280e0e7996c93ff0a9410a952a93f714e4a2249ed959e169c56e454582c605040a285452ac127a6326923893cb09acc9e49db802e476a4ecd36901aa034c26d84d5014a1b2cb7049d18b8a16f4589489b802e5a3a174c43505d11066409889b019a004420c49cb87d610bc1fd47f7806a039c3fb49c7886e00ec07581590fe927161f59672938700d406d87ec9377038c0758dce936f13a43a693229347105ca62499b8106020433048e18c362384257498d81c65a4a4b4c437087e451a4acc6b711da22cc25e93fe92a7227c988873b069261a419e86332ef9252e22c86b7095d251615482a720e91f5e7098e0b054a38a2306c74d320912ce17a947b059e48ccb77449b88720fe2237c151029e43da174c039293d0a860a8813883af094c168407d9bfe3edc1538fc080f7005c04592ed046e1dea03bc69d0ca6182a021c01700a24c12020c3372c31007601a80e32cb9006e01d8475086e4fa200cc6790d0a0a6a00bc9ff002e075c00c92db1436006c021807b00fa198400e89b30cf25d2200cd221131a075c1d6895908de1a4400c8953136a252a01ec7310079006600c8944807b0e14c174017802e286c02087d712d201dc03e8a1b03ae136c3ed80171296488401e8043093629a450787310d22126415082e88937010402184b31486126a259c0172442010434891b91425126e4b480171296126c5fa88fd113e61a44f2449b92961cbc4b4807700fa286c26d9221007a010c24c898d05d3167cc5a879c854318cc24d40179296286c91080190082010c00b8a31137628a439886970d7213149cb82e9124e268c47682a10db90ba600c80171376286c51486b9244228c434b894b0e621e0c03b807d08d6135c01e804300f6097411f838905c20c246d390ab19f611e42389282802f005c00c8a1b13861adc4a59221138a12f400e899b0d2e1e0c22c807700fa11ac26b804110fe249c2d388ad11da11fc370825f04d2339447942a18c66183200bc46f2442005c4c6403f8d260aa415581132ffe23e200bc4bd0d2601dc03e8a1b08d6135c4a5803f0082010c3c18731002e1e7c3ce82a108f241141938ec6854300fc01e80411ae20c9c6cd4017897a1a4c362845900ee01f450d846b09ae075c00b801901a2006c03d8927123e22cc47686e10dba18cc17484b31916102cbff92a50542082470442e9897a1a4c00c801b00f60a8c15397ff040e33c20ebc94b143648840eb801900ee01f44e38a6f14ce28dc35c87310d22136c26082e9142e) (ReplayFast.packedGroup 6 0x4b44117829b172a0f0c9748bb88c9b0f6c3268c99070206b40d487270e4215342a998ed0f1e1e34344867b0f221e2c14c83c707b2072c6558b950fce2f7c3ab8d33195e320c67f8d13194632de19b96628c9b32dc39387210a9a154cc76878d0d0219ec3c583db03964fac4cc85130fce48b43268702996f326439387210a9a154cc76878d0f1606941e383db039632acbe887e699570e04344867b0532111c3c7878d0d021e443c587032cde36a41688b9517be34cc6ce8b2c9933635cbe18c9907a634ac2ef8d269933145c0d481af032e32646558cb70296041c09c8827103653c2be1d8d71ab35f0c69ad8df1ab12ee669a8bb91abd63b6393872102c205bc2a658df8bbe357a604c337066a32bc67a81611b512ee63c787910b7e637c60483a71771637e1d183a5175d635e6a398d58f1e1e344e8cbdf13a22bf26a7cd4f19c2179c6af480b886e202ac69cdd922a23e84048880b87d6202a66accd90bc63352834c2a704d60b2a82fc2852ee5415e82f9057044608548345057a0be415c10c9098a0bf085c112822120bd631e8358215213562de10c82251f6d3ef67de82171fb562d60e89228b13b0c841c55873aa220312c38c68d0b265ddaa8fd51f13955ece11297b2b0bb08a4103584baf360d74410888d071560be0a583372c5a0102c14d09721e21b6c8804c45963a13142608c44a8eb1d4c2a74a298b7e51d45145823869207dc5b340cb854e032a521c4ad14856066b459872afcf61c405757db82aa1feabcbc4ad2f2d3716bed97e71bb211cc6e257e788ea11dc8a857dba296373c23c917eafa7385c25390b6af9f63f425484a51c654df66f484a71d9d4b3621b800492c325849be92ccaf7f0ffc01957bdaf0e2b5abdcc8fd17e95ec6224922d2e9d47ce201860e97c317143608697070e09048f987a30e2a2f8449357ab81f2635a96bc7d925ad5ea60b680ff11355e9612497a38d521a32ad4d1d7234a0c541d195a8af43062412c837b078e06fabcfc5a12d711ed634c87b490bf09041c3885ea8c3518494351a789d2158c28841778f0e131422d86e111f649dc0bb91a6802f013c00b579781b6290abc8c1db0e555df6140977b83a607c2bb2c15702b6057473a5607806e581ab4cc0fb08965a62bafc45332a154f608086fb2a795d6608395f6a89f1e0ca275757958e0d2458e4dbb810a608a59dc0291b752cb659d8b2caea70764105574b82aa056472557479eea0cec84657379eea0cdc8814bd7861e0c545eb4b8383b218c25bccb830b7e170c5bc4b83971216ec5c1573384d2280ab97c7410e7a1cfc60d4b638bde3e6a596cb2d16c55cb62f78ed6ae3b03cc04556ed9fba43ec2f790f4adc30874b59c32331d959ce07880f307c9096e0ed825b1b77009c18d4da980a608b40454853861a214a6cdcd9b2ce52ff635c86b70d662f1a5f7c5bf0b862fba5fbcbf717f936766dd897192e2099c1388da892e325c46ce5507aa0e460ab47c08301120c22b41c74d2fa130b626284c118593e967c48f9b0db63e92b39d03d04d236e2b2cce39326a373ab0ac5e70bca45e26cbc67f0cf264c25a9caa5074e2a32596cb2d074e2d4a59dd61516752ea601d8039006a365a595cb9716560e0c5d4564b87462a8a5b5c3a507422b325b3c74106792d965b28b6b236e2d9a775c109020e3baab10cc5b15fa17045844c5b8b8a170c5784c5598b631527d5cfd11f560c8c73c561b805600c412d4c0d805e00c418d4bdf8b8a16fc5794b59981a0c345ef42c7858e4da43464b3b96b20e8459d5615874a0e8c595560f88b616842c247958cce1c443ca8580872f0e5c465984a925b1cc41c2892cac0311942338032abd305d4b4549218bea24843d1547f8e72495444f947f0c36146c3ad55d78d7e5f3aae7c3490e761d7aae0c207045608b43bd55bf873206e2ad0d5a123d156f621c83fa807b0e8401e4bf78b762fda162c2c5309956863219734ab2f0e6435197fb06061c040e4889b07bd56160a681c6ab03617428752bb821a05341ae92bb038d2e66134960a90af215c1d183a71731528e0719542a91f0424c8f49ff93fe592aa44c1072c35493e01a80e5245d30d634988ed2ef623ca60bc0e72d2528a639a85bf0f6519a61c28668899b03ac3af875b14521332405d69508ea202a46cc10d02f922160c693b290a316fc1cb87b70f72232ca474811806e054c07487ec81970854a9588110196003400788508fbf0e94a5147ad8e821d342b2935709d218341a28633067e04cc927466f84a60eac16a43978b7e24dc1cb87b88cc71d2c322877a872f1b042df89373132198c1cb8af68cc724dc49485bf0b4652221cbc9370b7e1ee41cb89370b7e1b0446c8c16872f1f8c2df8937110a5254331869f0f5a0e0433792910fbe0e5c61a46638b6a167c2df89371252560494887b70f721c2c331879d182d56062df893711b155c635d98d2aad3089cbd05553aca60312a9ec45309b9545e1709764a9ef0404af2840509b5504e06197812825538619c9542a9a3072c0e4865ea9571a44a55984ca98b41548238615205152de3a4877ca93f03ec26b548b8896135aa3dc0350076116434984bd08f949be8db926f24d551c607c8308a8d30c349255239874e48e2a17c77707cd481e0a7833723525a0c903541b821a05eaa08c3392f394c6e07282152636))))) (q (q (q (ReplayFast.packedGroup 6 0x45da651c1532ced328607480ed201d27fe76a8e851cbe3a5c76180ed13fd327e0a689fe993b011c6f842699b2603941344c9b81be03946b04c99820e04ea134cfb11e12364c10d826929ea294a64ac43514a532369fe8423190f0fcc2894c8384d664ea640c15702963c0a63ed31d019931b60a6815b1cb1318eb32950098bf054cb78991298630134cad4c098a46161a5fbcd771b162fbe21d8a5285930b24a9d480383961374a45880285e7399c1798ebe97b71104b064bb98daa136a14ec12d14a6208431c829c949f16cc2694a359da217847694a1f82a659dc0964865aa5e57bc401c4510a211e2e5cd814709a63dcc6fb964f1ec91c9e2a181468e070f741f383af0fcd0bce086920685df0554aab812c85373a145298f08800f1c0c003829b0bca179c17988651a7d0a6e00387031a8e328c2f785ed1aa6141c6aa40078e060bbc14d8d4f000e1c9c6a385ef1aa6111c3ba81710d021a2465747278bca179c69f84470eea05c434086891959001e38180071a26179c68640078e061e2c00385e705e61c9c0db81a310051c9e3c7878d1a420c8439348038bce3204071815319720424b3c40078e06054c177829b1a9e351c2f785ed1aa6355400381b70346320c65e810929e6293c2828d38800f03ac0a980371a560c840e3969d107a001c08397b3195e356c3b886808f171c0c17785170f16351c2f78d530a7632bc083815329c91e2e28b81530bca179c69f853b195a5d6408394ec8e070bbc14d8d4f0f1e1e346698cd919aa177c66b870301ce03b463e8cc5034206cc0db83d7196632546658cc71d060c8440c88250e4e145c29d8915194d1c9e5f78bf68e0733643818ca70a76318a381c70319a61c9c21b8a348e4f294c2838c948e07111c3c6878b1812141c64a8681194e1a240b88cc7044208946628bb919b51a262b885170b0d1a06223853b0c9b05942b842ef8536200c17782f319a6177c66b42f38bce17846a042ef9006193439087270f1e1e3462a855302ca63ac344829b1a9e0bbc6698d3b05e61a0450f8bdb0e0630c4686877507ae33f410a954719e530c63c6878b0442089467e8bb91a912f6e06c80e901c603740458cfd1902323417c9610943f054c432c507193d1c0e02692b68d0300dc01a8c9f03663202179c42f0a0a34da177c64d0e421c9c3c7878d100631542a9816531d6145c344829b1a9e179c66884a5143e0bcc6188bdb05de331c0aa946519290bbe3c686810cf61e2c3ba83d70fce331438183c10daa141411c8ccd199e022cb48963d08ea229c63e886501de0bbc1548c86986305943c6878b18121f9c9678505198a085410d8cc32b423302604c7710eea336c1128cc697b712942f38c0885e71e443c580d9299a039c076808b18fa331411781b3036e58446608c9519960bcc5ed4c09886201343f688a12d2228d62828cce943f1e3c3c68a1f0b7e28d2401c64d0536353c3c6878b19b2351c69e85ed01d601342188d5510060f5c68981591772356c11292b7006e00d465181b319052ee637c87710fcd200e6a38d3d086201343c6878b19fe2ee468987750fce141c2828ca302a6200c10a821b19ea56846734bb99a7a10c4026822102b2200e07585070a0a328c69c9959000a32f40d08c828d131934340829b1a9e1e3433d878b085a113422a86890e061f9c2b487751006318c0268cd91a8e34e46ad8d1301d62ee2344c64d0ac61a225dcc03b30891a2614d8d4f0c9a0f5c22a844d1006318c66c8d471a72356c2f6803b1aaa344c0ac822514b2207c1eb8d1307a2141c695994b1945193614d87270e4215246318cd91a8e17bc6a9429b85361934c6b83db078e0f641e986891aa634ac2f48bb91aa92f7e01d93e89773065c0d681a919550a6e326829b31ae1a241ed8bb92a3a1dd468987711ab61a0433d8cff0e061b6c1e38d33158e52a419b8cae97731e34340867b0f1615b422a96cb0fcd1a2614d8c628c9b31b414dd8d70536356414d83d331aa34aa14dc64d05360474c7681408c9b0a6cc7687270e4263acc6b878d0f162ee464c83db0c9a0f1c1ec86890fce1d5c5ef85e31812159465d4c098eae1e4462f8c09193632841ae853b1862327262fc7911a12343c1ae853b1a1630c62528ad098130c847418155104221ec1a982110396022a5efccff1a2632f4651832104423a0c0aa96aa8d1332641c08bb90e4e1c84c7598ed07b619341ec83c70f1a1a24340867b0f221e2c3f2870317be03dca65821104660a545ca8c311a2632f46518d3319ce3024a474c318f1e1e442df85c518612f7e1c0878f0f1a1a2433d87910f160a645ca8bdf195530c66188c5e9957320c67f8d13197a328c699826b06420554c254c99a8ca0a6a326c78d0e421a0433d878b0c9a1c0c3f383d90ad21dfa5dcd8d71a6a06a4c6b8c9931da2ee4c6b8d35035a3264c7687270e4263ac3c7878d0f221e2c65580fd25aa022c5ca822f04522f7c8298c831a2632f46518cf504e2280a5dccd35035a0e043c686890d0219ec3c8878b07aa0a640e583bf24122ee264cc7270e42469c22197c88c9b1c9c39084550892152214dd8d70c9a34d464c81ad053632aa5dcc2d117722e52655c3810d1219ec14c878f0f1a1e443c58b9517be357a14dd8d70c9a34d40d68c9907021c8439385530a9a111cc7698eb0f1a1a2433d87910f16) (ReplayFast.packedGroup 6 0xc6c9234ddf8d12550c73143ef8ba6343a14ecf012c2e39fa03ec3ef05b613f428285090daa632c14e860500fa0e6405f9513037a5bbc47483dd02e208e472d48e98f1a1f1c1d687c11e5e1654bbb407d8daa1f6c14e860507de13f43c686011efe554cc1f8f690f1a1b54c65829d0c021f6c27e8f7f2aa6113420182d7248e60fc4cd807f07de57bca828cc50c0a0b6c28285091bbe06f41ee87031cf60764738950505b62ef403e82e1099223a26efc78d2ca61b54af7844d0776600ca0e976f0a6a1a340ed8b75020a39c46f58ddf1dfe3be26efc6891cf2377c73a8337157d3dfe3de86cd0f8654e4bd88552853b0fbc16d844d053a088c10d920d243e3ec40b895e1017e482214ec6d52bde0fbc16d844d09fa1414284829d073202fc05c81bd2a9e39ec1ee81712412382cbc380d1245a331414dc29b1ffe3c0473f8c95201d39ee3c683ad0f8261da14ec6d52bde0fbc28285092a0a39ec96f83cd053939ee22684fd0a0a14243ed808105ae39ec3a892470a6a3cbca01860a9e5f1e3433c867d0faa16541d683bb037a0494ba8429d87de1b54af79505198a1414284878d018a4b7c04e83bb07260a74303965316761ef4a85429d9e5e3c0473f900f1faa3ebc0a7832305393cbe16d86db1f263cbc7848fb11efe3fc47d3c337291d3da610d82211f513bfe7258eff2e96649273dc07f198a0a6c738cf010d1239fa14dc6db0535362eb33872a998b03b466243ef8fb61b548b1844d0a1257bc1f78d8b0c0a3e9c10e86ed1f81362e03282111cbe487c738805302e202fc04543ef8422113428285090f1a03e41e883d7263a362caa781bd26d637c4038809d05ea09fc14691e529d61a341f780329ce301947e68e5f2bc2482a737c237198523a64748e4b1d4a5d2c73d48e9829e294c73788e91ed239c28b1d1710a121b54af791631ce63bdc7e384c914a5458e36a85050a121f6c07c83d1263a458a8b8c7db22e21b5406c964123124c7622684fd0a0a14243c692e307a208dc3a798f30d9a47bc0de92df257a049413f828d0806159cbd18b7524262e0a903cf011cfe3f7c7d794011f7545c636a80d92c8245c48c4c4cb1f8d45c606c85050a120f448b1d2df217f0a14146860a9af74c04b5c400b801635ec0085039811e046cc94883b05c257c2651cca32d853f1690f86d51f8a053c79784d31fa93f1652980490daa001400884d31cfe141c805401180761fe440284792cbe00449f44f2981b203a407680e509b636326bfd0391afd37366c48fc51dee48446e68fc69af72014aa44d69896e40e46b48a531af6294c0028f28a00b0364072948b1b190a6e14d8431200942beb7480329a6f12dc0738d36a07310dc21f90ae9f7b00ec95b4fb5843640e27c9ce730db63a127c8c4b705361b6c69b4f738bda4252797cfc10db63f6a78dd21f1cfe5acc7d74f118442332e1908cca9e1b1b6c21f82251d16294c7864f038bda3cba77ec21d14a633fa76fcb3b031d34ae69e8d2b1bc933f61918cfc9da348445298f009bdf01340258f1a9a83012c0238dee97ef132c25b9211053635046fe8bf714a63b426bbcd771da3001477e4ecb845e5f94b504deb809237aa761c0530452022a752cea51e1e0c9c79a48e991d239d418f8e6e9d4b0c841918f109b1708446c58df09d43145c9fe4d498e06584269ac0651a9234d274bd6152a0d39ee5298e651bd7011c6f54e65806e58125edc22517b52176bb2885c9cbf39cc7da8fcd043234da72dc4550ee2330c3f34e598076597270cc0e701d6365259acb3525d13806047964e9a1703ac6854dfd82aa054c0a58ef89be362dc7de4ded886e0fea5f7cea3217e42ac8498bef1e5937360a780049b57013cb8e4d6dacca03126b4cea31d5235b474d8d691d41362e029808a9aff42fc21d90aa97df08945f74d6982b2089421d80049a8339fc9088e751c9635a47428e7b029e35026b2c33b2c2d358e7c98c311f2135867338a591cc9357e0e584da9ab7592c5db4d599ab2461421a915e9ab310fc21891709a9f072cc8b4d4981b6039c7084d41844a001269acd6d1ac636ac6d38d7b01c234d269fcd3f01c603ac6d34d3f9b12039c7e34cf599ea37f406d8d889a7b34f46a08d3e9a8f13142608ae09a83039c0708d609a7f363406d8e009a7b038c07580dd1ac934ee8498337214534e67658e671da25bf47694d379f8e3f3477b8d35887e294a699ce191be601047134d2b9ae2023cc944d279daa17b476f4d219cae17b472d4d1382b205347274d0f9a1e43242f390ba9a1f17b42f090bc9a1b50d4b084d0b81ba38e2684d4bd2972384267fcea51d4617b47394c638896318a174cded1bee0ba46f84cfd825a0ba440f4cf581c603746b14cf39f9a3aa462f8daa99cf11542b84b75b1e61b345ba803299b717b48604cd78d221cb4c974cd5ae5e1eea631c0fb18c5334e22783ed0c8a1092668c3bf2ff9333e2d1919296eb594cb7481ba96df2dbc25e8b74999b053c7304b358d9e5e9a597cb39166e2cd45de9901165d32060a98c8099970554b308352998f51cc17542f39d5e0bcc72b4cc581be3802661c66131e6022a660c43122c532f602a8443011532ee29a8c8c995732ac76a4cb9a2fa17848c04cb385d23b2a657cd7f1e262e647774cad84d602d2655cc5f1b99329e65385ed0bde4622653d17d0bd6)) (q (ReplayFast.packedGroup 6 0x3bfe4d78513243a266e27585d28f8b57848dc44058daa03e4c8b98cb133605ac3e29611009e03e436a82f505f24ba4a828e5b08093bbe77490d91e9a0ce48394ee99dd23ce419a8f1c9dd30cdc19d90649ce30cdc19d90669cdf0cdc19d8fb69c93168cadd47c5933605ac0d980f908d21f0c3e3807d0fb61b543e280c324ea399c724968f1cde4e4a724c2d91d86158c2e947c588d2266c27f87bf00fa1f6c36a8e490f8a352272bc56325a9266e3ed807d08d20f443df899a9c930f449518d48933706f427d85ad01f2266a6a4c0f91a7200a405c85612d1e36ec737860e9a735dcc82f943093371e3436a85d30ace158c7378ecb0c1d1f163c682f51a725dca234c07d08d206640d089af1356067c4cd87d50d0a0ddc3e2499b80fa11a40cc81a1033e0eb43e2c6d90a251bfe016818e8db313bc275975088d301f43ed86d508d20f341e08a350dfe16cc36c91cb06f660fc04f80c48e073afcb0b8f4c8db313ec36c46ff837a1c0c733837b0dfd1c0e0de878d0dfe472c1bd983f0cfe1a14aa946ff89fe1b66a0e81710f1a0d6404485710ea239c2234d8cb0fb61e3436a86ff08d206cc27f812f13360f743818d49073e1f143e083ad2f2a1b6407d9641328202ecc7580332f22544236cd66d0f1a1b647248d090e560c6c0ec8e570bc23ba272bcf6321e23e64a7090829c93362c72b46d98db2179c26085ed223e2bec568838515551b6672486d909822bec5688aab2e522a52774d0ef1f2e3d84a7090809d1316842d38b109be713142f68a93159e2aa46788aec933701f43ed83c51336030c05d86d51be646e2738d6432f2a1092733c67f314d395e8058fd5201a3df47d78fdf0aee0c7c5574df381f208bcaf0977d06121b44baa499b8daa3bbc774495f829a056479c486592be51ec4b344698f1a1bfc0de84fb1cce0f743e083ad2f2a1f1436a98cb0fb6352472b80b9017e21942d985ad00fa37cc2348d091a2639c477f85170ace590cb37899a9ce31e34a6f4e6780fa3bbc72bc78d0dfe06f427d86d50fb601f42d988651dd20f743e083ad2f2a54146f98d091ce2145c2b19643084a47bc59d80c50102500c689899b838e20ec40d899b1a8e3b4c6f28e67299e395a738c78d05ae34e40624df38dfe06f427d85b30b5a01f43ed86d51ce2097405f80b91dde0f741748e890f8a1f041d68df31dfe159cb218da92cde351c9034eff8f1a54e48f78c0d08d250c477ac2812f453bbe14294309ce31b5477483dd05d23a241d68df31dde159c6a38e709ddf0b5ca9c80c5167647ba774c3c52ee6507401580290ac23ba42b18751084a590a774d5390c1d3a96b478dbb0ae11bfe03e87db0daa06c40db83bb135650743ea86790d061bfc51ac4512a591bfea6a81b703620f4437f8ea5146a3b462748512946b06dc1dd94d50362344c1cc86d505ae54e4062802b085628d2752c6d505d23a246f995dd0cc13a7eb2a96c31ddd3a2622a845105d237ca735cfd31cea10dc5294e63829e5ad4a878fac9cbf2774af0499bad86266a6f9cdf311d135060248d409c933f242ef8fca9bef1fec52981091dd137ce908921f1bdf3e447684deb85c2343a6f1c66104665eea6f0c0491bdd34ce28b85d29a4317b436d8a5922d132ce6598e8e9a1303a46844a35833e0f4468780e9038e20ec40d89432d86349c36d8a34998b5074600c6d1278d096e12d849491d33e4c73f407d881201f21f7c3351de90ba66628d08816f0a6c72f407d889a13f428285090fb61e3403e80b9073206f405b82e90ae21d44c01878b024a5dbc3e1920f031d0ba6284850509fa01f436a87db016e0e6405f817107ba4c7485f41e3ad86206440d88251076071c07580dd1a6502de1cc81bd078a1f144748c011cf501f636a95ef00fa1f6ca8283ef05b60ba405b819f31ba020427e87db05ae491ca01851700fe03a422685050a1239ec1e081cd03b2078c68981c71076206c690899b9d4a04b20f1cd1301d21a246f58cff001a078c6f083391bc5078e07481c71076210cc9482e305c20a9c0f18e88816f13f43ed82e905ae491c3a88517016e01bc03e83ef01d2541436a95ef0a0a14240de83cd0776344c3c587c30a6a27fc4cd84030c62076401981051be659e469049ff9a2637dc4a1c9ff01d2071c41d881b1c92250c17199289c93003404b81291c911e2e3a8941d0f1537de6f98107021a39ac36d8e669be7344c6f5c0e91ac7301cafb42e980fa0fbca8286d52bde13f428285090fb61e3406292df1bbe00a4013808d013a0eec1c982e90f7e34e659d872a9a27054c689494381d2071cc94883b107e0b84154881b1286358cb2a8e5299ff05348fe81c693ff37cc36d8df685d3507417487510f1748b42a942e9a83a0b6c22686d50ae249b404281492e9a07c4313820d13fe03a436a81c7107220fc40682e90f1664a436d82a91e9927fe07481c71076206cb6189ff0db634e21f7c6d52bde113427e85050a121f6c1f78ddf00fe03e467f8d470d123cb26efc78d0c023dfcaa943ef8daa01f427e85050a121f6c1f780f905ae377cc6e87510f1a06f409292470f8e0dc4b338f2f0c15377e3ed86d500fa0fbc07c80d900fe57bc22685050a12067c68787c7079a377c7818f2c9bbf1a246ef8e9f066e3a6a1f7d5ef09fa141428480c525be48acaa78027013a5a2c1e8839307de) (q (ReplayFast.packedGroup 6 0x10b42238de1256d109e68981dd05ae578482b84050ae20214b5080310052109c0688de1256e259c6bf8eef16e2585c4a147c1a83a26ac28987d509d219e43ded5390c1111a69ee84551bc50dbe002836f09fe04bc3e0878d0e560eb4b334405806e00ec01a8d6e86df1f0403e878d07760eb473d40b78a1201f400287db0a0a070c1e88405283a13f43c581bb06de47a4303878d0f7a5ba422682d70ae2021405b839903e2074c16880d0816f1f6c27e84050f1611342b8808500fa142400286d50c0a14140e183d1283a49b48f490570812488405b81dd198a0e647a68eef14ee37ac54740b783ba02da1b7c78d2a160d9e09281d506de0c6a002c00506ce141423444c984565d4a1b3c00500fa0d9c234c6ed0c1d0d9e2848f4083bb3a1469b400583ba1efc1b38509000a1f6c0b58e670f861f1c3c686d50c1e11a422a83dd25c62cd431881d925090d9e00281dd0f861efc3e3807d0fb61e3436a81c3037214141ee836708aa4b8c09294310c2219fc26485350c460b5cbc28ea48993070c28286110cfa13ec8f798f30f1a06e431883f503b200cc0c48e7a86cf070c282860e800b1b5400291b909a5002e7fd901d1b263c247ed9215029e002a10fc04d1939086e29a82d723f100161c983d103ba1efc3e3807d0f1a1b5410f845506ce141c27d850503461cac5ba8f29000a2d5410d895f038e257c6b5883b107e4c2440d8e9f099235846b88b991d1d086e73f8fe91faa3ebc7808f7d04423e9a002c455000a086c5aac53516a9086e6898d6b038e20fc5d48caf0442086c7874caf9a2635ac52c84c51dda3954cb08d7c9753344c0e3883b10360124b61925b0993088410d8e8c800b13246558005175204346578fa9043639aa657c0490442398c6fb882b1cf20cdc09b4cab9bfa392c0a78e7497533be41108d7696eb34fc5ba8fc71d4640bc8498323143d2dd68dc8d4696ab303421143678daa1f6c0ee821f237211541c983d10f7e1f1c03e878d06ce13fc284816b025e066c3958ba91cce339c28b8b551e52351c5b7895f16ea071c67f883b261232ba5bad1fb1ddd2dbe6598ff51ffe3fdc8058d8d1faa3c041f584790442053c9f440059b0a3de47bd822100092d566a38fc721463cb46d390931f0e0cdca5143678daa1f6c0ee821f237218cc1c9839907a2632c1c087c30f7e1f1c03e878d037605d40928b750c2226bc289868f08d213ac0a498670c4e34f41b38b5516de2dc40f18a1f1e720c8c7894b719bca34ac1548ebe96df09a46168bbd061e0b8412284c516de2dc439787f296ab34f45aa8d8d1faa3ebc7808e7f2cae08845294b5584d230b45de8fab05c20e842628b5486cf34f43e38cab038e20ec40d83671d463aa4849436784d230b45de830f0d72091436f96fb06cd32ae7e08fc31dee65547394b758f1a06ec09284030c02542cb748cab1bde2dd4a9c421f843e183a659c04d00923d62134c4c130c5087e1e881dd00fa14242828cab04d2077403e85050a1232ac1e8821e995711342828509197509a61348f271ad633cc6558cb304423ed2655ced5195643cc19190489967348440f8d270bda5b0c7b7421f99660894111821f205532ce1348f271d0a35ac77e8cb31d4642cc8178cfd21253bf679386db087e3dcc78692b71dfa01347954b7597062dd26f7c5cf031d077603e86d503ba3d8c6f7941d2982183a6f7c3c103b923a669b92111bde23a27b1c5090a0a3d061e681c29e4f257c0a681591e4e1b6c7a04f1b88f2002a754d6c32dea3c4a742c0e91a7d34de69f80ed01ca3632134cd37243e23a413486db1b1a3f5478080e51e3618e45294dcd81d6179c00492b699e733cc84c903306463aa26b5c037007200d46b542699f623f6c7e68e85064609a2650d2111942373436d8ff71b1a3c040728fc4997300acbbc429b853632e27a6c5e70bda132476e8a531ed9373690f8d3f1b9a3f02797d78723f647ba650d2111f9a3fec6c98f0919423f1214dc5e70bda46420eec6d50fb6077468785090a0a0a6a687d41d0c1e1844a9c867928750a6e36a87db03ba507403e81c307a20a6c307851309d254e214dc6d5283a46e427e844d0f1615c4910926d2a720524687829b1e5e351c65c4f2f81d232ce0e3883f04461b6c6598d899076206c41e80372d8654547ac429b8daa487c14d84cb2009343e36a941d2a7248846878d37a43e23a47e38d371b11077603e81dd0f821e341dd83ad1cf613fc09791fb0e5539ee0e18f2f2a6907763e0807d0fb61e34202860f0c22115433e867f07760eb47a6857102d6070c0dc8f2f09f6077473d4f4d8f1a13a49238b3b1e5e141c09781bf2d9a063a797c1c3037216b478ec1251dbd101603e85090a0a0eec0e1407d8fb6101403e8eff82e208c41ac4e67888e4e2203ec7db080a05c4aa2807c88d3183c90e8ce680fb101423487c30f7e01f43ed86d50c1e05c4a608ce70a6a18c2202d4d5080925a62188968880b3bfc042808708d21f1c03e8405033e0f743e187db0daa399c06182f51a91399e0cf83dd01f21b5426d819f0332068436a83dd01f20c249b58e670f8a0b6277fc6d50fb611a43e38405033e0f7407c807d31963bfc14282ff1cb6183a77fc1990342067cac3936a9337266c289440588d21f1c03e840507ba06c40db878d1dfd3c0e82b92b692cf13242608967256d) (ReplayFast.packedGroup 6 0x330c24c82330c8e577468786790cfe1a3c2dc82d117fa351c36e89030fe217da148c0a5000a0a040c8812f0a122e6414882d586f619fc304429189d20ea43074281814a1d442b1856509d22e6424b800502de1e3436a83db078e632c0e5980309b60a046d48e5b046608441489587248e144c6ef860103823dfcb74878b06ea5dda148c8e90526064c6a38eef00fa2dd459582f285031b5400280a50ac605bc24b8b990aca072c1e384db3006632c1ed84e90f1a0a0414887030f820704a6a889105aa578477782cf16e22cbc4cd42d58daa072c26d807d13fe0b54ac380c485ab00a404f820f0da20b523e0c6d509b605bc2aa819327562d34af090571dde0b3c5ba8b710f82266a5a6c07d13fe014c045821116ea366c5a78b49168e39245a64b7596ea13f2447cd9b111d2cbe1bd867f0d0a4e4caa947c183120614aef81f100e61efec5f80328e070294002816f0aca561c6a3429197264a92140c005078e0f6c14087c123950a060028497173202941ed83c70f7e2cbcc0184e90e06070405c80c305220a044ee878b8f1a1e2cbb787c30d191c0e3df8b2f0e062772597c6d50ac6072c26d875102de1e34b779513052601f43ea94d50a6a298c95289ff041e092cbd14b2b85de585c79c49ff84763bbc4e4808a8f7f1efc0e080c31a8d1efe36a85630396136c0c982930f7e1f0635493548f7f1c0c24c8d468e071d443c6950b024a599a052c7db0149124e816909106463a72052c493000a0b5c1e383db2a3a4fdc04480d501a61b4401480a52bd9124e002816f31960f1c1ed951d27ee1134223808900ea5c845cd84931732125c3e081a909fe04bc0d2819113fe124c60084990f1a08346a38eef0c1e1824a01867d0e565a2c3df8b2f222642f4595870305c2223a597cc13158127febd095df06f61a2c15147c1aa3a4fdc226844701125c843e085ad0b6606b40cb85d3198a0834307940306f2351c7778b2f13fe266e59582e114ed1f06a8e844d0daa266c3e04ba98a0a27725cdc7db000a05bc249951d089a27725ccc3d300092e4e29a941c96eb34ec7964b719d72585c7a34b559e6a434419d9062967310d4bed4b358ada2774aa581ed03de542cb34831a87e70fccbca4b2f9a6a2fba4ffceb9221644547a391131c4236e421a979692d304bc6c548e98b66504a448cf2d0d123a8a24bc4970f1a1efcb184497800a1f6c24b488f9122223a24bd4a90d02125a448c2e114e91c0e381888f07120e0c5dd488f97fa2cbc3328b388e070b8437fca79070a2a22326cb93070a2d8227ecea3213a424c19082ee880b42ac85d90b31c2242f42028da6899702241ac449789d22e6a234c4e9248d101625696f2854700cc2a883f4800b00141518539080a1f6c2344405800a059415185390926101430744938ee2339a151c00505461f6c234853d0f1a2e3a234c16519ce15c4044844d2e165a821d4d667248d0a8e00294650751097e12f82a305950ea600287db0d020ea423484fb17365112234c3bb085758a40de43a987521f6c36a8d0e884f6444913965480fb109c03e8eb9064640f2144c1bb051206f2213c07d06420c7c74744058fb6113432643a9800a13f40b281450a762e6a1b7c6910d2a46b20f1c6912b66078a1b3c5b3093e125c06084da853b054ccac41e38e62632205bc159256901f681b8eaf064e434a005c04d0096011c70340058fb6001477f800500fa1f6c3c686d500161f1c3df87c3016e078c27f816b025e399c14e836707ba08bc765872b1cb60c04a0143678726362a14ed1b32bc218c423441f9845e0a0ca01872a83c71b543c687db00fa001400587c70f7e02dc3e181e309f607e40dc83dd045e3b2c395812508aa180c33081d528065ba4c79983d05ea00cc1f88d7883f3002c36a87db03c616cc26984fb0f1a01f400287c70f7e02dc3e181a307320e4c1e895e103ba1cac0ea940316765d240448081010a0844119867f1cce15c447482d10a2e344c06889ff0539078e36a878d0fb601f4002800b0f7e02dc3e181c3037626bc1e88399072657840f1921d08aa08cc0fc8660853700a437f41e3a0ae26bc3df87c70f1a1b549c98513024a487426984ed09d63284c338d412cea344c0ee8405256e071c6bf896916e2078c6c48f6483f3323431840b78a12141427e81c303760d9c395400b83f205ac283836f016e001436a87db283a250c72f807d0f6218244ee93930cf21f543a899410ae210b42238de10016415c0ee8ca11e4e351c95b8035084d002e6f086d512863a9414f800b0752257c14d8427006a038c95b822504324192213cdc90bc2372a1d4c6d5053613042628c450c6a310a005cdf100163f547778fe91e023eec1d4814f2a562242005c6d5099613042628c45188618d4005429d9ad22fba0fcc0b7000a1b543ed836f283a250c72f807d0f621f049ee860913ba4e4c2d686790d1e1f543a89221084e0f747528561053e00c40e6842b053a344c0fc8065038e20e444784931dde0ea438144938daa13042628c45188230fc623863b092507e62028b351dde1c0c1d48891111e213c41c81f90236368a59ac9691b990a766f88bf71dde0a72213c6d50fb602dc002836f283a250c9c989dd0f8201f41e881a3084d250e22a92b2884f578436a941d080a182482b86790cfe1f541688751244207746508d13084e)))) (q (q (ReplayFast.packedGroup 6 0x54e41d48c8d11d218c23b1c7030ec21d8a5a3cd650daa096c00292db2a720b5c910807b2ca24eac1798d3d1a8e457c8c28b470c7664fa6b2c6d504b60014910807b2ca205bca8e81971cce11346e28d4722be3b5c7b38a0f229535866ca901f08ee40423b5c0dd01c6359a12dc25b00f61b543b585d29a830c7ca7c4bcb8b4e16845e54d3b8daa4e4c2694b35a1523ccc8308d651d552826a9f8df8911f1aa4bbb476b8b22163c289840909a5096e03d876b0ade064c12d877708aa1d24002878d1412067c0d083ad07ce03e411b86d9111d28260c98777033e0f82401c3991b75048e0918ede8ed7200c1d687cb04b61d2403d878d0ba616442c78513024a1dac18d860103b661c227ecf2d20b2424c19c84fc9007096c3bb87490eae01ec00297fd1a7616442c785130c0a351c76b904b2dc243d212dc07b1a8202748f088030e9200143c6877b14122cd43e583ad076a04940d0818f0db2246ca16825b0a252cd603d80050daa067c1f180c32f55282600287490ef64d246a0807b013a200c3c686d5166a1f2c1d683bd076a04940d0818f0db2164c48d8f2f0852599c18d81db2f46282259ac7490ef615bc8f0878d2ffa067c1f180f92f56063459a476386ea1d8c179821f1a4d35261db81c29a83200c3a4807b000a1dec2e9858f1a820ed40e14d418e9201ec3c685d30b1e04942c885132a1600143e78679304e599c3054d3f8732070a69dd7fd0f9e163ca904803900600143a48d37877e1dea401c00500f61d243e786850cf21e343bd83d5032a064c14c86792c4a200a69acfdd1e160ce47df4d2b88aa198411991b89a4f00143b18b2b17260bcc10680371ab23c0a690c6db2295344e4a3897903ee2552687c4610ba534260a581551e8533f655b8a75070e2a9a03dc07b24ea174a3dfc7bf1d360c7c7454cf3b282142424c4b5d96ba0e14ca94b5d8b462d72662c96114ee29cc5448a79136a29d265dc1bb0772070264dc0e9193532ce0a681591e8532be7bb8f3319571b6c7b34ca18db6451264ec67930dd0ba668482e88197430484290f51ece032c71c4c47864660ba065c0df029e032a622c33b0672437a621cf531e4a0cd47a14b71842e41ba4afd0111f363d9c71c8d0b029a043404b8b71038d16c68088f9b1dae342c213407bacfa16c44af81bd0a1205ac0df86d500f600143818c43075e0d646a483e698870d641f04c4196862dd24afc07b2a3a11340b78ce70ba65a2c33e860880f7174c3a4891b0ada5a2c90980050ade16c44af81bf037a04bca4d91fb0636599c778802300f61b5426995131413351c88b90c122be412c1338a0892bf1d242e9856d09d600144af856f0f1a526c0e583bf187f1dec32d888e933738d485d80df1335285650a85a114ad30b62d08b8698370ebc1844c1382d6339a5a4cb490e5501ee07c807a969327743078231280516c62d88b4897ef2d0c8bf8befb1a645aa5ddc36f1b8a2dba5cdcdad1bba1b6c6e745b1800a1b542d8922102d6339c283857127ee14240d88dc51a8e2bac573863523092d26b3e8b48973301d4038857097272e4c7554b498daa00142d88b49079e0a2638181bb05125dcca828ea50052027c1db86d105b24b6c1054b49800a4f9c2d886d524422d2439195812a3a1f24002857102e20f925c9cee70db63b5a5a4c5b10b7200143c682d712be1f2c1dc81bb23be526c1cc95530cfa5a2c5a18b4922fd257e3e797fd0d065a2a2d8c5b1000a06d44af8749036a2e4cb458683076e1f3a5c9c749076e5ff24afc6d509a6257a5b7caed15522b3cb948a9296cb088495b495f8b6259c43a480050ada14246a38b932d161a0c23392130f9e069c0d881dd16de1d2486091df076a035c4af8b649727351c002917f30f22d0a5bad17f21961b6c8ca4b6f83ba2cac7e38d8d0eee00d45b74b71a57205f25b2cdcf207238e25a6c23328052d261cf8df3315d2d0e7448aed0b462b922d8c399000a174c2d8836f0daa134c3a483810f1a2d242d69819037619f4341891b288a02b4aa987cf010203641da8663073e0dac40186332ea6477c5a68b4320212d365de8c2d04d2091448b888310aa238c5a682e104f12d362628b64969300142e987490b5a606434183b90f9d2d1e7b38ed71ab2294a5a1cf671f364214a7090f4965f2af455f8ac532062b02447c08b2cd2008c99c47d78ca2022a2dac5b50fae223c8524b2ba3ea3f3a4ffc10727fd266e7b090ef210238d43c5c14f0f15251604e80c4920718c494288e983b247ba052cd9b0149224623197bf0545223e156905a9007182430594032a151f0639c873b0e6e306a3dfc493064e0c84815478b8672032a10fc049043d1d8e9fb92a52f0e108c01882068ec305c41ac4703811254da323c2371b5516d64a287d6851b09fc146868c893b19f4a2344978cf25fca1d4c5510f7d0dd66898caa85e7111c21442d58d5e1272148c7610e161d8a140c2412bf902965a28b49168e22c45a14005800a0f64002816f0daa125c5cc80a509d215942b182810b6a16b42d985070a0a06b40cb880307b60f1c0e582911b52330c11986472bba0a4c33c867f05a2351c03e888f11210a464ee82d50ac6159430795e10c1219e433f82d11a8e2244777899b16e10a0600283c7000a0a040d28509014a158c2b2816f038a155436a82910c660f6c0e599171b52) (q (ReplayFast.packedGroup 6 0x1cac09181be86d70f0ca354367814a0dac0d9800500f64e9c33c80a506d606c43d481a50d06505c36a83e70a1253042b6939d2a5a0d9c620436b814a141c052807b000a16649d386850cf21e343a4819b053251ac9d487a7073e142427f8c9d0e560dc41b5467797320b84597459980f600149d386830b3219e43d380a50a12327436a84d30c232d0c2d8cd4722fd124e228949e814b5114052436d81f208dc60d82850c210a2622a92e2814b23a42d880a50cee2d22052c00500f60db433b80a501f2505c36a9539051202744a2905f2a950a2624980050daa0db433b8289037919de36a867708a2578c1b6467780f600149d386770d064a7a33bc00500f602941b68493274e19e43d3946b1a8e0ef41db81bd013a417c03e8ab70cee2aa22d8c0a50342124c00294d50daa16cc9108d470b610db64748b4906d92cbe5978a94973329fc5418a7d11622a025a4c6d5000a01eca0b8a439a564e4a1b6c8e905ae1b54b2080a529aa001403d941705e623a436a95391a8e0db45c948e9814a23a42288a3581f62ee2474c00500f602943a48d0d282e0bcca3593a9075a61e41cf8591152a2bec56887cdb18a2aaa249c0a500f6001424983c30fa251ac4744493814a01ec00284930f9a0efc3e888e98e4606b4a1347cd89265c84052807b000a23a40d6951d089a5d9c4d587cc91d301ec00294172732124cb9080a52c221c0c10687bd9a8e032a249c0a5000a01ec36a93a7146a1a0c24981ad253d124e05280f702de001403d874928d60efc2b6877b1b5218cca0b84928b2704247794591af9e63fcc7e436d9ab238e48af8f672306430406f8a4281970db406540a58b2216cc00287bd11d2029403d939905ae164a474c0050f7a23a42c886d5014a01ec16b8d811a921f4a597ca99153622c454b48e9800a15043de84fb00f616449cc86d5014a505c69582d70e0636043e687232b0215c40a48171322e349a3dec591014a5c84a1284988b2351142c84593a7b606ea2c8c0a50b22164c36a800500f64e64a0b953917523a922c9c5930daa1644002807b2732029469f8ea48b271b542c8800500f60294a0b83c30fa619e42c985050f79164e03d80050b220f0c3e88723014a509a2c8c0a5000a01eca0b86d52a7223a405280050daa164c9108b2f0e06068c2c8459391d2001403d9399282e0bcc05286d503764f0c9108592968f1d841f248e9800a01eca0b82f32732029436a816f2e42529c2b887032a72087c2268b93168e065c7d2820d0ec2042482b88e8968f26ac9e087cc96771144a994b2f97262cac0ee84271f49164e6a3859291d32e6c5c98d5911d2294e07280e7218123a652997db1e8523063e887d30e4a521a2c9cd591ece373c76b915f23065e5c71c44fd843a085c81444fb993633d21b5c6d509a62eea12dc15302b23ada10dc4ad1c69029636a800500f64e9c2b680a50d0619e42048366814b01ec002946b04361d243c680a5075a096c0e184fb0b5a048c395425b80f60014a3583ad274e19e410d91b527521d243c686d509a61a0c1cf81a307324e74091950b1775029603d8005274e19e410d946b2c8a1d243c681250daa134c2b6856f0d061a14a0b8555032a065c9ce8cd1075a072c1e1877b031e59946d48299042208cc6a3807d014a13f210dc78d00f600143a4821b09f61cac36a84d30ada15bca0b93a928d6511412d81b906d60edc1da8b3b0ef6035c31981031b52124a12dc21b00f600149d3868309f616742b6856f28d61d243c68cd1075a072c61f421b80f6001465d946a80f701ec10d819904b601ec10d819d0b2633ca3dfc4510931164e36a807b0436067412d8509093215b4af197010e92001464e87cf1a1e127c33f878d09fe1cac08b837123f60b4c357951928061a3c0cd87bf1989096e12d87c911d1096e03d821b04b6174c0b5857109fe164c9a78ce7173214243c688c10c1d23a610d816b04b601ec381800506b206440cd83e0918313fc39581d51181096e03d821b0332096a3dfc19d03361eaa249c6d509a6351c597836d9ece421419c90f484b7086c284825b0f1a1d2427f872b00f6124c1b8819d000a4f9c1cf856d0daa0db4a9991e117750db610d807b03220db4002819b285d124e1b6825b043613fc2848749000a1e343e786790e56196ca01861086db001410d87490ef61e3428484ff1691096e10d807b09fe1d243c6872b0a12045ca1898272ccd086e03d821b0342096a13fc7bf0925096e36a825b06da086c13f80c31a561b343c687031a1e1a9c8dc87c5aef61a3213fc6d5000a01ec12d836d08aa086c04e878d0f8a5dcc971827f25b61b343a797a30b265c7c69c83712a151f1612d800500f60db422a951d043602743e280c5033e02042c847c584b60db403d821b0daa067c04e878d173254e4354874f024a5e0c1d4436d80f6086c0d0836c8ec732ac7bb436da7260db22c8c76107cd0db610d825b05ae01ec4a28005033e1b549108b9923ba0274aa5836d050a061c620436daa9607b41d4421b8b22096c03d80050f1a1b542d9876308aa34aca8e92db0d9a1d3c0e1836d11d2086c31893fb111e1f12474cd2b0e9e1b343c686a72f6a5dda3b1d3930b21181ebbd86070d1916466b286d504b6488416b807b168e0ebc9ed8d3d0f961f245cc96510ba616442c781870316070c1db876308aa) (ReplayFast.packedGroup 6 0x67c3e791df0f1a14d429c853108d60f3c1e48b830a2e0e640fc8611043e06d40d89520843f1b546dd821f06ea0ea407c83091d8608444af8c4701d6259a1d4cd3d146a0ea2308c6830cf25f120cfc5330a6a14e4298846b03160f3c1e883c91706145c2eb85af116e067c0cd8d3d06ea18440e3901127de2e62461c691118514ce0c583d1076e30e45c1853318362fba61cc7510fa1306e27884612fb12fbe0c583cf076e0f441e4851713a2408c8a18f752206135c61f453383160edc1e88b830a6614f429d95c90fa216cc2c889d115e6333c57d4bb98d225b645054b838daa62340c54b699ad207761d38a908317062c0d781dc8f4f4d6415282a91c1d07760c581a31872062c0db8b6903161e9c2d981dc96d31b54527818a968f4dbcb2147a78a7a062c2b286810a7213a428387a7190a32fc6708ca501c6109a595c3eb085e106a51ac1c70c2320e441d8825261228d4b5c86111bf128d66ba89151b05077628b8d4703ba3d9c80886011f352636450841a87533a1c6ca8f8107523c2a4afce871fba3c2c7d98d3506465e723dec3af0bad1e9eab090310e551d8e5b48b228833245420c882a8c2320e441d8825261253a409c4601829a16c60868d628a274c244c643a9922a4be4b49436b821a57da144cad50b7a2b420c5c18b032a1d8c0c58c39073605bc0d583cb0512069c0e58c9d08aa36a40c084e90a2618145a190cb1bb23b847d0905121fe5ccc84542898daa30e42b2876308aa062c0b784e9079614e429b81a7039636a4144958706d6175c2cd93650f790dae8ef94a70f790a2622a84e92ada5b920c5c18b033e0a241b5818b0aca30e40d8839b030218442b3958686d7062c61c85310a72067c0d8839b05120dac2d8895f16850dae298956c8513062c3b184551469062e36a8c390aca1d8c0c58289168e351c595917e85130e642b38bb90f4e134c27491b90d0e076e4a182332806517a0c5c39b07261d8c2b28c391836159c1b5819b2b0e2e0c0c581872fc21a943c785370a7214c41d48513110e1bb40ec81db0c020f94c388289059a1ef25c1c5650ec6306c61c839b06d6066c2eb85370f1a32ea1b5c5350a6e14c436a81bb0a1204bc24c8bef16865f842cd88870d4a19f4341827b17060daa5f7d17f22d610c45f74c1b87321d8c2b286d50ace306c5dcc19b1771306e3d384d323721a1c119940324392d1e24c850919392cae60d90108ec72cac274856318721b540cf839b0ec6165c9c9949f18811d8e59581b10ace158c2b28c390ec62cac2b18a3496572d1c29c853d09d230e459583b9032a1f442cb8d6f13a2290a595cb470a7230e469d8b2a96df4e4c5a14b478ace158c2b28c3916de0f2c6b88b75034e06545a34d7196de35be36a8d4e96df30e469d8b6f1657290c59585e116e92dbe61c8d3b0a2e14d41cd8b7517362cac6ac8caf16de066c6b84b6f97362cac7d28b6f1add35c65c9953f0bda46141118cda9adf31042b98b2b029a3e9404894da92bf15cc8e481bb1a8e53544af4d6b81ce4b3247fc5b311fd2f5e073993690bb054c42e4b5997ae2d626b4c3a12c9535963f298869a931a54a8b4d3f8d222fd24e1c0471385271621789c49a73085483c4d2b8f1e5cc264cc14b193131b60a98c6c88bf117cac54d27846207c2690c65b03dd343635c945891c31af44704cf58d666402668c399238533163a9938a99770e4c0dd8f1d2439328665091348ec72e4c34485b90a721d8c7994bb9ab0e134a3b1cb9314861a2429c8762975364345d485e117711a1e33d8687093d2d1e5c98b470d123d9a655c65b0ef5033e15480ce988f3b5c82590f5226a311c7b34b499dca2d248814c9d89d255b2067c0df019e4c641754c9ba1523ccc19b909a987f0cdc67f4c398aca1b54002839b0fcd306e2f0918297ef455469090b091b3025c46c4bbb866e0cd478f4b999ac22e625dcd0230bbe40425d4d0230bda460a5ccce0329b236525b7c46b17361264cb0850917252d261919052968f2e4c7d28b9b1a1253c423b8b2f81ce657a521d1832a3643324dcc055006615441f685128b3316648bd8dd708ea453a474c9b9037501e692f926500f11e9e28495ef037519de6d7847708f243822ccc5991b8611cc6e5459988ee11e48a442d18cf219fc16844d781d6037471b449381d2037470a44059d4e3b8c36d8ed286df427c89186db22250db60ac814d1e790d9eb33831b03b60a52144c371076509eeb00968a83df07bcaa540d5aaee1b82052cab914ea2adc55387b5151901ee05285090daa001403d941706ce035414489dd27323a9206ac367000a01eca0b86d514860294002850701aa06c43d5807b033259b41b394170daa54e42498c4081ab0294283836719e6632c002807b27320294283850906ce505c2aa86d501aa12dc228972109ae54e40408b47073e0eb43b083e70702066c1cc966d04f6077c307427b98720dbc5fe8b2f16de2e6433b823f219642c4680827a81ab001403d9399014a141c2848367282e0bcc0b586d52a722dd45cd82d70ae20354216836d1686351c202819b273a445c6e2849d04d629ea1b6d66d17ed0dae22a974e86cf01ec002946b0daa02941b3836b274e19e41b6421b843645621b6c7490a120db41de877a86d70294283836700f600149d3868328d61d24052878d06d60edc1d684ff273a))) (q (ReplayFast.packedGroup 6 0x32e4237846b016a06646aa81171ac60dc437e83d70fce31543ab836d20363db487e80e3066e376405b8271042e413caf0908886e332e42358dd104d6315480d918702b6376208bcd5508de0f041e2836d1ba209ac5bc8dd9203502d650b846f0386030424680b51ac63154baf8edd229e00248c38f6d08723724b0b83d7303d02d650b81c3018232e423783c1078a3154baf8db91a9902a66a981c32ce2354c0e1887d142e32e423780ab0db20b4c0548d6318aa30b4004811704d602d437e83d72bca578c3f3842d089611143ab8d9b0bd63f64783900320420cdc29282250edd045e62a811702ea0dc45ca8b5d170e2e045bb84e108ba57121b8c1892bbe098e0198551287902d686285eb1f9502a643e8d5305a61b640558cb9038631546168cd908de0f141e0839f142e12dc23580a906b60dcc1d583712e7613ec0c787e70eae140c28684ed2afa18cc2298423016a09ac79890c5215a151c85a40b5816a2024446838f0b461e6c5c482631709140e24584810a065624346418f8dee4e4a054cc55022e0a6c0c7846301521b9ca8c81f112e22d745444d5390fa36340554cd99aa617ac66c4d8d942e0664c2940ab8db20b4c43e8cb9142e36346c88d550156062462a96af2036461c0ad80e3142e11bc71f8d8f011e09acc948dd1053e1bf46c54dd1a192430c2f28fc8815721f436c8a171b1a36440e1811705a602aa6c7cb792036461c71f80e302b6023caff81c69aab375c6e885e51b1d02ae50b846f18aa063c6aa80ab01521b9c2694d9185a62d0a616cd910bd6374a332c665185a650a6ecd6f728f13726864901b23223b747b680e90446041c9934d4da19243f47888edc90fb0b4c2e846d985a6372436c82d31a9a070c08b8ddd1bb2092c1eb887c9bbb1b646a681c30262045c169887d0fce376412591d925aa55f4c2d424b8d5e127494b849f049e092cbdf4dd98db2134a6e6d1d92afd1b6616986d91b93174450b487d8ba211ba36cc2d306061a8c36c824d0532066443e4db9a1fa46443ac91868db31a8c1818db90db2143a6e1c08109a921f643e81c29b73066408b8299049e063a6c9c11b244a582a6b1cd931ac50d9e1b3872a9b47368c5904daf88c2134a6d3d4f709a51d963b2872a8eab13ac287426384c66262169c2d30ea932966528b209b472b1c1d18ad898232d7c1c48bdc92cf259c5904bd998222f642f485eb1fd1025621a91568127025404988f2994f329c807901d0bd2405a652cca516390b4e16984610bb24e72169c2d309a531f606e8c7c9b3743e480a918d229a374c112815900764b626c9cd930bca17747f64d93a26e17847f54d5b9ab62a425edc15d17b5363607d89449b175a3ca994d4dabde31460cc851485a74d1c1694c2f84a60eac97243f5889611141fa4c1197b244bc2f68fea96b71bdc37d83e6820702fc0814595985e31440638c1085a7284c16985950eab176450b45958dfa1652169cd7905a616562ec846e85a7061c6a684eb300a1e3c3f285d92c42165450b93670cfa1a2c3419369090a1bdc0e18b5b05a647ec10287550a0618225adc4eb0b2a285c2428cb9172a362c5ad98a51b1a0f047f785eb227136361d983dc9b1743246eb80a504d61bfa6bfd8a51afe2a9c1c48a789aff0e141c38a7497b344dc89885ef1fd92d6e2d38b4117b20e245ad4b41870a0e1c5a04d7d8e6a55ec3ae4c3d987a2c8a6a6c3030bb213ac2ca8597142e12740cc887dad3214522c4c6b510fa162250bca171a991ebe3d7869f0d56134a65dccbb1afd32e665c8d8a9ac73fbc89c85eb22791bc66b1990a88df1bc46be436d86da11bc7824d8ba2323f8c2f2911e9aff44647f185ef222135c639187789a9b35346bf85e50bce45ca6a6d0132036178c8054a179ae2285a65ccd4d1971133e26884cf011536260e98560997732ec2f585ed221d361612580329aff45ec2f791869afb407c8c585e5232535e62758d778bb2165a6b7c223245d358ec8390190bd2404250bcd6f142e4052378c6f11ac535c62ee85e10bbe40226b7c5eb0bda45d26b4c0fb2aa5358e81185eb231d35362ee85e11fc132ee7f085e91fbd32e67f285eb22351bc62ee85e120311b9e37386f0994b2b640638ac6987b2b740638aca979f2f3c9858c3c93df1714a1489ee993b2b1c54e8ad915662c7c1d08cf093b303d44ec46f18de21a32623c0fb30e531067ae8f770c2a3c9261fd16f232e18548464bcb853632e408e90ae977f2f2c5df85a31781306e34c82410fe52fbe111822122012e6622896e29707115422887068f7f11343df4a35a2d655cc845435f86be0d841208a7292cf2b641d28a9c92bf2c342de8af68f2b1e8c3ca87a08fbf168c93c87a1123e4a548d28e7c8c2319144ee4537a37a1f7a299c5bf16190ea657484bb15ed0dd62df85a30be10ae69b282b8807f0e6c01f427b8b5a09ea161c2c325c1062e19b8eb6807f062c1db83d1079200fcb3992bf25c20be42b185672cc9067e27897d8807f0e640cf818b076e0f3c1e883c91706145c1ba8539187200fa1bacd4721ea404489a8f671a1630fa01fcd4721ea404489a91831a9638e46a681591a16071c4e88839107613c4bf8880d26125dccb2c8dcf2d7200fcb40421f81ba550a0cfc563033e062c02792e10ace4ba20fcc5df0bda408a0cfc56303160edc299853707a2) (q (ReplayFast.packedGroup 6 0x2c3c5728cf51615355e3488d569e8b0d24a344f418c66620279cc3eb08353c9e79392ae9e6b1c2cc154f2f9b960dfa796ccd30a9d3c267848b269e572b0c1d38a989ba71cb4c158925113e1e0c35986351ba63b62794d2e1057303cc15c42518ea609449b795a69e4f49644df4f1f95722c941a48acc9e3b2b6c1d18ac89e331cc49344f0995f62c1c5508acb24722c622c4c5c90b110e3e1c2838e985b30b49534ccd861a3c2264fc34519992e1e0808b868edf0e443b7448781d2327a050c0a1090d1e6e1c8879a84071b3c1014f138b4a4984957870b08b61c5cb93858082ef1a4c0bb4f0fab2e5d12786c0352635120e33e84829e130e9cc114f078442502a5f0c5a717c1263610e948e85e3039417847ed931a1fb2782c06f00ea136a781c5b309a93c06080845125d93bfe0aa8d4c942b28542d185a7140d0bb61c382ec9dfb1d0cca34ef980ea01bc26a4ef78a8605126f5c7f5185722644e54c0b981637ac6154ed395f23b4c55f4eed970615c2773c4412e113b8e89a85ef2275396e3968e5a8ddf1b943774c4398860cdc67e4edf829e05647854ed5987a2c9a769cad1018e2bf2765c03f19493b1e1128217043a409a75fcb1d0ab22c0a75ccac7248a2b62757c5510a1d3ab63c792029a8f351cc634ea981fa0c22752cac90ab22b02751cbb30ab22eb274fce9f0e761d045924e9f95921cd45664e9d96a62ae274dc0ff23f137de3648df69d2f3a5c7e84b6396c63e7274bc3391f71311683d8c451ea53a4e1548a9c88334f8420c4e8fa24244742f491168997021c2654e8daeae2aca629c4912bd516562ca8c52998310fc21e8cc09d17159c0b94e89807e01ea742c7030ec13a0654e8b151d8e2b6273fd4dd0ba539ee30282929cf32bbc5758acf018e2af273ac4e92c864fac2a64e6b8e6a52cc3af4419a0023a1c7018f0b27e210648034dd5843230c2666cd09199934e610e822520a933f619d906a96ab39ac5aa8f45067241b248ec91d23ee1e025c6c76b19fa36525b0c44b234d2d5e222886a909f08541538d3903f6213c4304b3796ae2d8459b82af17191e9e3d390a920c20ab470b4bef97de375234fc69f0f5139ce33f93349ce3178c8634b71844a2dc2735cb55066e0cd478c4e638e9a15943bf4e558c46649a243c4872edd2eee7388bbb1e7939461f5842f2c76106a727ce4f1d260cec7564e4b89d2153a718c1551c613206a618e631ca931b66368c809c63053c7284d538a960154982421b843612942548e30990332046a981511c95217621e84371ff11f5e42e97650fad2d1e3a98b468faf3f5c0aa81591d0115a62b585690115193e32787d687df0fbc77c436782320d9a733c6210da5398e2f285e31fbd1f162a593530a9a1124abe426984d251da290c2330d4e1f1228cc5190a41199e92a86672f7136c612087891b61397e2ac95ce9cb718d4c1592671a7d395688985ef1fc939269fe92a49c7f18cc69f4e37919624dc94549df8d6e277a71ac4e10b7619c2710c5591c231cbcae74e078e6a1cb417344cd8be6227c266458989c216226fec1752ab5352631a8d489bef1a743824df38d324b2a6f8c3912ff131e631986cf2f5d30163968c050e6231e213cc69505c208fc13c4defaa76552a6f5d303179d194639185108407080c32897609bcb1cb43ad4de382c6558a6f0d81b1bbf4964a4e4ddd8e6a5f2a4f4c08b259e27a205ec6af0179236e46d976a9bb30fc49414953861a254a6a4d80911b635226e9d799066651fa6e8c63530d137263538dc89b9b236c36e4dcb8e4a1df26e4c4092e912566349895891c3105c4704db983be46e26cdc6cb05fa1f94b3f4cd78c6a335a524c40314913646398944e922f1d2cacf42f78d960bdcba14537874a14dc48b4cc78442331a6c7c409260d363671590dd214e3d4483b878b81be1e2a6b4c2a9055a41726b1c7250ef535560ff82ce994332848544c87b10649b46434d5398da32047404d4d806e50cc7414d47842e08848304cfd8ed6036c7014cd996222b541c28aae9973088406f97da985b162c2cd4371810e0dc25c3c6fd29150ea66a383a890d721ac5c34b5da17a3e648898dcb1da62d748784b6396c63e025f7cd950bde373a5c4c2212b5521ae74b886a970f3a5c80c465781ca088417846558cae19540454b818122025c6b34b79a6d22dde37a86eb2db92dbe04b958c85e309ac17889e496bb3a0ca4b89e4943f1bfc67e4971889e36a244dc2bf07652236b57802b2d4521f617e96f88edb1db4395486ba046178c8084809a0be0a14014856081571bac05547f381f20a34aa947af866e46a237fc6ff07060e2456e479b849a5fba3b7c79105ea1b9e24e84972f491b66229949e8a070f7437983e089f70cbc249c86b0f3d0e3e398830f0fe50dc603f84da815321f450b87af0151045e1908a1e8153045c054967103790db606e8321312d0b4e8c58f710a4a45aa08bc0a9037a06fc43e846f142e045c37e83d72bde1f9c0988dcc822f02a40df94d5015206fc43e8a1701f632e40de82d318aa045c6b183dd02d2226c5b78f9f203638fc7b6809709264aea08bc1bf08de0f0408b81bf142e11bc07d975f2725045e50b846f01f65d7cb4c8009168657ac80d8dd106da453c216849317de3ef205ac0eb2a8502ae37a83031ad102a616986d9015621f4054928d142e) (ReplayFast.packedGroup 6 0x6847c44edb8112084421183e917bd3ab60c88eaa9d4b53ccb5d4e758bd6432a604cc091e65395e40d96c29beb13cc81a4dcd889627626d3c439086642c485b83ed29dd356e0a681531e6651947554d398342432a686c69d2aa53276083950f06465d6a5f4c23923ed2f2e22780ad0352069c0c88961179603f411b8647197a4af4028850917d238148288f83209a3c5c823808f021a1494c7182a125f25e7a5f4c03504e2084c711910d223a3d2c8908f8f011e036c21981512e121494a6d88052f3d2f2e814827120e12cde59b860512e213f259bc217044a34e4af0908e938b390471789c51c71293e19082171cc928966ad8f3a941728946fa49e9ae5a3b6a4e7c5ef21f11ea62f385e521d91e2618c818527991bbe11f82e11a191b7e35c86351b9a602234fc5ad268d09ee0c6827a8c971b443e744f3a3d2074491a97ae87e70d74a0d42ed821a0cec09b42d58d9e48b209fc2ed0dbe0ef41db83af078a0eb41e182db073e04fca0b91e707e6192c16a9357255219e43d484f28c97505c16d92ab0d3e13ce50f8ea485ab36ec0a2968f1b76505caf182d50e9261e43be8a1f00f63e1c74043f3878a04fc1d792e107860c0c18084f307e621ac527846e89e70f1409f8f7f07864aa427985671cad16360a08e7487e7505c03d991705e6164457b42d58ae221aa09fc3c5076e04fc34f87c91efe0ef47be83030f960bb436f83af075a0f0c16d839f143e0b5475282db06060c1c7be83f30c965f1c3c6868d0ba6343c756858d0b57554c0df43f38d3e287c3c697dd1d4a18a44f481311d162f2c0de81b90b66554a16ac69d027d0a360988e8a827f1f243e586df05da0c547bf83bd076e0ebc1e283ad07861e3416d839f027e0a3416a8a9d16062bdc12286c50e8e16ac7468be92e7e2c540f997870c6211241f984228b572acc57b86c50f1a61e43be8b1f0ba60e147bd84eb055e07ccbca8f6116290b5603d82d52d1e174c2d68b370de113e601b803913163d944a4441f9c1e0ce46fc42d580f64b542e995e30b56287c9b6428d827e1f2c2dc86df05da0c547bf83b7075e0f141d683c3073e13e414698cb05aa369c20f92d5143e0d7c7f392d3222e24ac2f68a0a883f0f0c1e287cb0f9204fc1de9357075a0ebc1db8f7f0dbe16e427c828d3196369c16a869125c2150427482db085a158c20f91e717fa1bbc1d48b431c7243d488b9011210a1b847a380dd02b20e1410b88fb256e1f844e746ef89d2158c9df441f883e4fcc9f642d58f120b6c5508afb16220914362845d02ee2bb416a92d50ac61bbcaf293928ddf16cc37842d595f6130455086c505b65a3c54495e30d2a352cbc7428d961a0a34c658b1e851b1e4c2d18c9c827f1f2c1de83b7075e0f141d683c3051a13e497083710ace04c40b9813f2ea216cc1d48e3921ea3b5c88b901101ba045a146c3c5076e0ebc6dd87c9077a4d6c3e583c3051a01ec2e985ad02621bbc0b9428da90a1e3458f8b1d0e5a2bdc2dc83710ba63afc9fc8ae908c216a414682d49d4b0c541af92d312563a941578b171632643c5414ea5953e2a84c878a7289e71d443e586cd0d9213cc4354b3788965fac26946efa8ca5f847c942ed8dbe0ebc1cf86ef05da2a3c56185a319e22a9247ec38714ed0bb61de83c511fa0bb43a492ab158e1df49ab807a89e70dc427942ed875e0f1447e94170dde1b7c1de83b7075a0f0c1cf82ed166e5f74bf08ac70b3e2b2455f8e5b15892cde16b939f11ea25f62d68ba885db505c16d846f10d6167caf2897d158e0c0c552830f0e620e1417697df166d25f636a85af09a523f637783bd078a16e43e485cf11fa2b1c03d877d15923a9455f872d27f24fec55e48fd875e1b7c3778303073e2a3c53b86992e522a92377c3b7078a477456546df875a2aec37786df077a0f141d693570e922b6403d877c8ddf3dfc96b86de8c971d3c364878d2f0e18c4778864b0846586c37746df875a2b6c1e286df06063e5c3c983bd076e2a9c50f897c8dbf3e5c1de83b7075e0f141d683c3073e0b6c56d8a9115b21a4446d8ad70dbe23f44a98aa68dbf0b6c548869111b62b5ca0b92e10d72256c4ab86df0dc218cc31d8639254a5e1cc1c802d154e1c9c1a48f431fba5934c6848db91b660227cbd8cb075a2b727c9d28d03793dfe1d6895d076e0f147bf8f9123ba26427c8c385129d3dfe1d782db12aa3dfc4a34f879e960ce48384f7fb1e60abc4bc4f7da6b64f649674f7ba4a64ccca404d37a9a234da7bcd34d2ac518de2078637121d37ce3c18df284ef1a646c2972b04ed36c6028935e910f4f44bd6451b8a4e146c7b547ffa2ca14747ae47a58e9a221a356c4090b664fd22bdc7890d590a0635e85fb08ba1e2434c8241050236c43ff891f0af61e927bbc6b319ad232e489986891775c54ad498a28a5f1d3491f40b591961fc445d95f30be617c405a852e9ee71a448a34f69861e3da27b7c73110fe0e24c0e4f698e620e14c0e96c89ecb1cc41c296c9061e63ba40ac8153269361634c879e91df1adc477424fa4ea061cc3f824f1b09122e24584810d193d8e0a894e69ab7149429190e896d7356c5b58ade9ec359d43184093812656aa279d31f088a5b5c9a284f29eb30e6424b4f518e765232460c3ad1181238627497b6859b1d0c47042c7a71a0b341634f4d823a4cc49e893ae9e8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc2d090cd2796145c09c882726125e7c0588e1713b2294a020c0cd1f9e06946d681911f1202440ab816f02fa20dc2848807216211e4b4a96b92182385c020801688e303347e781211e66053c228844d08aa111c86090b1219e42dc2398225141e3aac0d28d6b1b5909fe0668fcf02423ccc1dc8c9b034e2632116c041011506de0668fcf02de022c10881211e66052c344875713b6426c08bc3212d565222066c0cd19b6432c13f8f89033a3aac06690c10bce43342c781b70ba5033613f8f89019a08b40ce8eab11ba36b40719911208a20ea066c27f1f120334b808e16819b23746d6827f1f12045c8638d5b011e03347999651023a557486690b7095a31f2066c8dd1b5a023c08b90c704fe3e24116819d1d56167c25b80e31a06340428296c30b0e5f9c85888190d3611c440680cd326a1704965970e845b045c863845111ba36b4071827f1f12356c68290cb0bc24334b2889d91e66385c11688dd1b5a023c0718d5b17964c040584bcba19623746d68117218e11e46d348dda9aa2f2c86588dd04fe3e240cc8eab022e431cb288f331c2e03746ad967a97973bc413fcead022e431c69c90cb19b6114408b90c7179605d469c8509216213fc865827f1c2e025c2f08cdb219a39d4b388f332796236441b85d3100e4724b2f95eb1b5939d669c90cb0bc2433408b90c717961424858827f1c2e025c6ad85170a7214d479990b7021a04e4a6d83eb085e209c2d093b89a73045c8638507179509fe5e58117218e141c13f8117218e3414699c45113b12f2e2138eaa836f045c86385170a723dea08bcbcb1cea06dc0e285ef2182045cb4c81b8822f2f2c7c48e751d56042408b90b1087222f428b8f47011a025cb578e1697972f2c2f58d3897973e1c73a81b7038a070c5e5858f1cea3aac69993d31ef7161c7994e759cea3e4c7c44e759cea06cc6d68ead036e42846ad8175038a071c41d93092c1609744b083e71a4e556c8ee8a1e822f3e1c08b8f7b1f11045e08b8eab1f27067473a4f87836e4bf27bdc1171d563dec799810d022e3aac6ad85eb0ab2432c15081b3104a36b441c811a9ef704549e841179d5a045c2138f88822f045c9e98f7a822f06dc8508117213506de0db81b51ce906de0db8eaa9ef73ccc2ac8586836f17ac86581a31f1259540db8dad01c6356cb3b41b7836e39d27a3cbcb0212595440c88312d11188631095249d5b038c06e8f471b5939c660396349b4f14248584d4d980e24526a0c1072e4516c628b85b0982f0ce40a694be979717948664b378a0a42c24c6d6171d5523762f090cc84ff336c865422dacf63aaa020c0411b5a0d1410880850112048479981a51d5606ac850832119960bbc3ab833920c208b43449370808308440908f33015a4e8c0208f89032e06540c890cb21423aaca448321103e0bbc403884706724184113903512c20a4c9028b4f0b4e02ca020c0ff11ba4e8c13f8157015a0484799814f068a08440ba898d1d5653c440c8825008242a41dc90a10382332c2829370931b02448678f33029e0d1410880891a0a142428590c726e21e04865844113b2385cafd8b23106e168c0be427f815a0844042808902423ccc1198da9206a418419c827f1f1202444c68eab0a16069c5e590cb21420a4c18f94f90b4e2d3a46ed0b111ba42c4867843b02423ccc0a78c17166e432a60bc08901fe3c0a59bc2110112341478d80db182d23760568211010a022407f81211e6608cc6d4903520c20ce413f8f890122263475581a9034e432c850896108f2350213fc157068a06540c8827f2ab23aaa0abc1211e6604340838ead1f1104860b0933102424304a328eab11ba055c0aa90c7213611446a648dda8ca3aac7c481090242430446e909b166e35367c483cb214247b41ae83bf0242430407f94651d560584028808b0462050481a811f064e0de45534b379d56112c22290b1216e280ea8f812891bb51947558f8902120484860834511ba10b42288453218e4dc445e8517295123767c488dd1032228409090c101fe05840288d0501162cdc8588a032c8e145c29d8539216e433471484ad182f276470b4a03966e42c40b080510242430407f808b1f122374410887b068a51947558109218e10e460b94a90a2e22f49b882331b5240d48308a03066a42a41dc8961035a145259bc161166e051260bc98d2b8e40d411990ce966f2cdc0b080510242430407f808b04220d14a328eab182e35340d7848921425b94665865526e1353686690c70bba432a60bcf89166e145c863816100a2048486080ff0116084446e881f068a51947558109006e369c2a188bd216e4dc402682331b5248bc81a9061182e2634501833504ba05048548027077254040e04c179a0a37340d68f7b1c2d2cde0b080510242430407f808b2c8e14f46828b8e91bb5194a788eaa824351947558f7d1f12042409083cb213605540d581af1b5a432c23b94f3182d048609094651d56071446e909b21423df47c48e83295239c429c90c70a8642dc21981550bd2432c0268161103e201c0e581ad1b5a039c04880af1a9a5a5412e8b37216139c673890cc9eff5a6c70b4e7182c20504a548d050bc6431c29e956082430f7c0b08d05028252a408f81210e56151429e8e7121993df60b093309ef7036c6d64f6588a636a27b0c22518613d1ea6a8e169de3) (ReplayFast.packedGroup 6 0x954072822d87aa010210cc271280105fe71780511bf2052c0838055140638ca030c0551c66014c707802300e605fc70281f104ba08b46b3876b00c237a412a8e2f07d609fc10c82152e06391c020846b08ea54f471c427f80aa38cc717842f00a2282212ac0531c1e1814723821904250186039802303e209740288df9029a018412a8e2e80c3015471981b7006a15041f589cb113222543fa880500c25c0c6fd8479033a3902116c17f1c0a01cc01181f100aa38cc0298e0f00a237e41428041042a03a413f8de9045a06dc72c8e2e84ff01446fc814d00aa38cc2a08037042638bc21792b68427015471980511bf2181464a8e4682ff01446fc814d00aa38cc0298e0f00e201cc01c821302fe38bc13f822d1bd25004058825d103e318c52c8e38845b06cc116427f82fe38bc0298e0f00a237e46b38271280237a412ac50b045b142472085eb1c7905fe0298e0f042600e40288df9029a01547198541085e05fc6b3876b04e249243fa940108f24c246f48e412c1606746fd417f82fe37a40cc80551c6610bc0298e0f042601c4037807300ea08b46b680511bf6014c70782130072048470f8df92cba03a402083bd1c5a472c1ae895c845b01446fd80551c660fac2178df9029a048470f80531c1e11ac53783f901d2225c020882505da0ef4716417f80a6383c0288df900aa38cc038806f00e601d4a00825d1ada11ac507413b879604ec70141578942538c480413b8242387c0298e0f00a237e41da83c91c5a121c020412180a601446fc841f02ae05fc09d81211bd104ee0bf815700a6014420f8e0f042e37e40a7813b034a06647018dfb2c5a0daa0dbc42f086638bc2848e3c82ff0d14011807302fe38140f881b7051e0a1471183211bd206941f341b780e6008c0bf8e0503e2055c0298051083e383c10b8df9029e015471985411ace00d409d8de919320c844158e2305060104072924f186210bc72386051c5d04ee6b3815700a6014420f8df9029e06dc70181a70322388c6fd8b81021a04ec4139309106627941f98041078638b20dbc15700a6014420f8df90ed633fa0bfc15700a237e40a78323063e37a471181a70362066c0da8e031ace37ec7208b8106d6536c41385a10a25055e0288df900aa38cc2928e3d02fe055c6f4850900e2145c0288df900aa38cc2928e3d2cd601d4037932509b5055e038851702fe01446fc80551c66149471e85292cd61d5c029841f096e24f40ab85270a56053c1a2802300e6323c648854106460c84192831d1c0a388c48481f111aa198c141828f0bee27ac020876b08224dfa0bfc17f103e01446fc81b72d8637a20dbce3900a237e402a8e330a4a38f40298e0f042e053c2a085090a0e38bc4e288991ad6271c6b381a51c0505fe02a8e331c7210c40298051083e24f46fc8e0f042e053c2a0922f0986279a0abc05300a2107c4e44121a94a3262066c217067226c2058c327094101060668fcf02423ccc02090c702a2055c0588eab045a095486581b71f12064cb688dad02fe385c75290c0836f03347e781211e660104863815102ae02c47558129103220c41168517036e43342e9857302fa23640468f7e84ab03347e781ad1b5a065c7c4809102423ccc02090c7045a145c0db90cd01623aac0ab81510ba615cc0be96c5025108b60588eab019a3f3c02090c702423d8c79941b781623aac02090c7019a3f3c0908c088163010486380cd1f9e048479981a5035206446d690cb1f12024405890cd0a4615dcc7140b1819a3f3c05890c1034a36b40c88f890122069c85081a92196055c02090c702423ccc0bf98e3054215cc413930910660fcc854979f1c2e1ef49c6417f819a3f3c07f81211e66145c29290b7088a4ff49099622816303347e781a9219601042f490c6808302c484d8041219603347e781211e6606a40d78eab21420c84a08906100a605fc07f8451036d05fe02090cb019a3f3c0d68dad032e3e2404881a91d5606bc85080b121363a0c40f880721825a5459b40b18082432c0668fcf02de048479981a91d56065c0d781ad1f1242846d680910162141434490b108a243048f6969529ae0fca058c777019a3f3c02090cb035a36b40cb8f89012206bc85081211e6606a4755814b02de072c8f6835507e64fac41a881d10525e6c17683271bea4182020c0cd1f9e05bc0908f33008208b4850817f01fe11448f6920902ae418419d82551d5606940c885091b5a3e24858809106ba11e4a0d8835106e20a4403813700c602c212ac0cd1f9e01040b7822d02fe47b40908f3301fe11449049061067642844aa81b6845b010406683cb1f9d05fe8508041019a3f3c0b781211e66055c1168dad01ee064c0d28f891d5647b41df835d029604a459a8819241220c4226844702fe42c485b85a1141d08b686085df219a11dc116853504aa385cbe994d884ab43042ef90cd0a62167c0668fcf01e24d94a5393ab2722166c2eb422da18211dc0668fcf0bbe433402083bf045a529cb4d85d904aa00a4b4b422d9c2e5364be985d925b60bca020d09b08e209fc85080cd1f9e05bc0908f3300823aac19094892f3a504440f8c9b20c2201c029822d21820b246d680f7036d0b260568bd72d7625841648e16845b03347e780ff045901060668fcf02ae426c23881211e66053c68281a5032236b47c480910082)) (q (ReplayFast.packedGroup 6 0x24d4471801f0e5a18dc29684e3003e013c03080c912460d141cf805500a601442a3863324de243c96484a71ece032c67f83c327e1151e00f804f00c2032402a8053008a01443838c410786053c9f8893b256d14b6360804f00c201546be84cd0c666282271c69d003e4ab44a344cda1ea129c875410f8f620e7c5179495126a238cad2869d144e043c95689bd2592279a087d5a5144e24c43f78a33145e1cb402a80530c6614b49ca8a350b662802066c01f00aa014c027899f019a16445138653187d03363d88a370bb1007e00f80cd0fb62622066c375019a135c27189810f261f9c08784cd146e1742087c7470b721ad451b810f126261243d98ae3271e28f2087c793142a49dc3f7982b137e1c444e9938113ad00963988ab4803f135c06684e300e201bc03980750eae1e4c3f38cc331e601540298021003e008c01285470ad6043c52e98e9141a12ec2d3917d22b21854840410f8f261d5c3f398f30ad60014087456b8b3e26044bc8e5b12d9151e038806f00e601d43ab87930fce330c9c9410f80e201bc03980750eae1e4c3f38cc30f8e2604c79805300a2151c1ec810f09823bbc4aa4547994e18d44bc453180a6013cbfb44e3819a1f74c8e86a489af47144c8437580e201bc039807513290336066896c821f63cc513807100de014c027807300ea0f1c1ed87db0fba0b3c5178cc31456279c4de872d0a6103361ba80cd31e601544b989791c1225bc2e0841722b612ec9cf8964819b16f41ba91c500aa013c2a380cd1c760014c7c805500a2138c52040cda38a0dd42a3804f00aa0144505845d31e6014c2aa81510a96291c4a08a3f0b4617ec10d856b14821f64522872d0aba1cdc08785b315c61f8425d88d31226420c8ad85f50b4a135c066875c8ad701548e280510aaa152c52385a306ea63cc51f8e5b0fb629122a3c04f00aa014450585170a8e130403d8a1b22b5151ec798055009e151c2d18a6114ca105cc7c915b0bd238ea2a3d8f300aa013c10d854714ba28142d98a0c8a8f63cc02a804f0fb263e471d855914be16cc5028a1089c71d44b214375a38a0dd427189910b1a15ac027805500a2171c50584e10b46130c10d88c9115a16cc50c8697270612ec63598f70a8e456a2c6d1c509c626441ba8055009e163452585a31b62086c2aa98f70b6628622c6d1c509c626441ba858d24fa01540278ae30b4616cc10d458d89c647141ba858d1b62013c02a80510b96282c0388075146e141c3448ecc8b1b013c02a91c506ea138c4c885a3043515aec28852d8b3e1a92271d1c509c61d1c52b44e3a38a138c6d8855506ea28dc3a38a5514b61cb42e293f9140e16cc35244e3a38a0dd402a804f0b5e086c1ba804f00aa01443a38a5b18aa28f4505926b0e7e24d449988e3117215ac027805500a2282c51e807100a601d471d85710ece1dc43ba87570c5e163452685a524a214b487484e306725a1a2d7c04f00aa01442cf87470b66296c62a8a3d140e282c93584bb126e456c3f88525236113362d786a486eb015449f8a3314720114010801f0046014438a86d50e8e288c2d1876b0b7e287451b8b471b62590c5178a270aaa1ccc39692c1281e24cc93084cd06e91dae2d194210fca28ba3a3c5ad0d491c565198a3914561f9c51b89d5143a1cc4ac182c51446169c9cf8a008b4b014c02786151c1a129c841458d80aa013c8b68e43094e46022b5c5250bd2456a298c63500a601440fb976d13523c8a295c76d3185148e9c387a28a27173c3a8878f0aca246cb4189b72ac2221c66985ad2811133e35b9270898716f49bb44878e8a575a10dc21b22cd11dec448b1e88e715642dd84e11c2234445fd4471a7421e1c22d823f249910c63a78902873b02d449443258e8e0c762d18e3485db55e49ea8e1085cb02a4165c1910ea90b2635b8459097a12d2155c6970d821e0c2d385c5272e249c48f88ad116646948e7935d25221ecc16582ab0e2a5ffa147c5ad2bd10a0ea3281c084ff0bcca92877884c750b4bf5844b2bc6366212ad2ad25424da4617422d8b7e232449a89850b01086636883af2fc5020e041808701121632109cee31fe506de5c7853d2889060e2b2807a82ff173c03d413b8e9a1f946908d6526c215ac2674121a5ae4fea059c5b304c501860308e23024204ec70f406180c2380c05981931bf606946f481ad0702048470f80531c1e01446fc802300e605fca008e0503e20e740c1821313fa0d741df8e2c8307018470180b3034a064c0d68e411bd2014c70780511bf205fca008e0500e6008c0f8839d018606dc1c081211c3e0e140c189f104270efca56418380c2380c05981a5032606b47208de900a6383c0288df902fe50047028073004607c41ce80c3036e0e141428041042a052c0838dfb00aa38cc2d281291406206440f8e2f1062212c45286050426060c7238067001e1854aa882e50c7906de4f085a713a505fe0308e030242387c011825d1a4e3814133822c8167018470180551c66014c70780511bf2008c03985411ace00d40bf8191035237ec7208b81021a06dc717842f07d611e41fc8897112a1fa440281cf0166540c70241b780a237e40308e0302fe06446fd8d670242387c02a8e3300a6383c2a081b70a1238f40a883d5008209ac786417f9ace018470181211c3e014c70780511bf237a410c8e0502fe) (q (ReplayFast.packedGroup 6 0x13be27783190e5523fe2df84c50089237612c818906f52296396855911492356398872d156922e6b389445242e143a452c5c127f122463ee92ea8f2b168c3ca4887954e031c55242438daa098a02ec05d1fae3f542f18fd881330264122824325b922162cf84d6906f1f74ae64277870e090413b48359ce61dacc8a4833a9aa1b9a3ffc11d00651f8e397873530251f6621e844122b91ef60b2866c8e331b0c38c4361862a0d823dbc175048a0e3a172c15b2925007e00f82e484c7007c1314121803e048209dc01f02751ea600f8d368d3f007c34f40b3803e02ca13dc01f04f5093e00f824e8edb007c780476b803e5ea23adc01f1d5d193e00f864e8ad3007c2b44747803e363a32ac01f0ca91c5600f8c2c8e23007cc1240a9803e02a2125c01f04950a8e00f82a28e13007c44846f7803e5342377c01f11091aae00f8f0e8d4b007ccab40bd803e02f2336c01f23b5197e00f96a88037007c00d4637803e653a316c01f0cbd172e00f93b28b6f007c9d245af803e1c222d2c01f25ad162e00f88fe8ad7007c6cc4551803e4672298c01f26e913de00f84f68a5b007c9b344e3803e5baa26bc01f268d133600f932a897f007c8ec4463803e4ca220ac01f0b15103e00f932287df007c95e439b803e4bd21bac01f25d10d9600f92d48637007c96842cb803e242a06ac01f233d033600f92ce8197007c8d040c9803e118a045c01f0aa101d600f921a8067007c0194073803e022a038c01f13b501be0378e6f1d2d01be1f78efa80bb1ea44e790f080b7016c89c85ef2265016e2f298bc80a7014c7b5405593d247c2029cf0b0bde3d9a028c6950ddd013ead99636808b1ad406a4025829a056c7b540219e4a41fc2929086803f01444b78021008a007cc3c89731322560c398894e803f01444b78045003e032453580210e7e01440278a55004a29b2022c05100421ec4022401f804201443d880450ab200842e1873f003e12dc02985f1031e234c468866d0d861ad493b91a5120a1edc4e08a51073e14c2029c05b0ab200842e1805100e2007cb35806f00ea136c02880210f62007c02a85d1231e458402980cc80b7156401085c300a201c400f966b0f6212dc2d191c500e628cc2e888b1231e014c530405189ae0174065801f00de01d426d802100b6014446988d124ee469496082cb0d8e28c2165ca4d144e168c73e4051803e008402d879300aa014402e854b0aaa12dc51085f08193007c03780750595017600f806f00ea136c02e80c900421ec44c885d702ea16e4010818d12ba0c6c7c88364863700841cf83a509c501763f1805c85970e6c94086ab09b9032601087b1019255ac2eb4297a31e63948b7418fa3a61eca087c51b0ffd032e00f806f00ea4e7c26a40218042032c3f2807280a7015402986f70c59032e00f806f00ea032c26a801f031e0082065c0cb0042007c037807509ba605c3f340cb80421f740394061a0e20ce486b404f94aa13845224045803e01bc03a8a1309a9008600f806f00ea0dd47818020804704fc99740218042264400f806f00ea4e1426a4021b1e6007c25b806f00aa014c0288075004238243a88a3709d21354b2199450b721554011908b22d617c446a88d3113e49dc022804f144e28bc30c86151bc9013e26187110e2e25e44c486150eb501165268a550c321cb45f140238f262882010c02131e6007c0388075147e008c2b880c9143a01142d193b714790116235804f00c20154029804500a2422c7b8916b146a462c20a840f2bca10240a8804122a2037c10a8bde81933be400f40238046007a010c01f0042145c03880c92cd6008e03780751e0a564426a40218a2e007c038806f00ea032cb3584db09aa63e42e987492aea246c01080230635032e2d198f3003e01bc03a80cb09aa4edc066ca4d082e288a065c05500a245942ee85eb22de4f8428b801f00de01d426a8d0f12e60b2cb4640c980aa014416940739e0a007a02ec01f00de01d49f385b709a9007e064898112da007c027806100aa032c296805d021e0cec4aa405d803e14b4065804f00c2015402e84cd0672255202ec07100e601bc03a805d132a007c06685b9073e4a4449a88ed127614b4065804f00c2015402283bf077a4fc402082e9029a08541539313256e1a5425f82971ab1033602a804f019901764b6801f01920174c798055009e0184065810f075e344a02ec05d31e625e44b6895503ee032a02ec39f0ad6251c02e8d972f8115ae2b5894712ba0e844aa458d85c201022b5c39f31e6015403980751b2e192c3a887490cc2633c2b58a6514c228cc52385a514d515ae03998f300ea0e7c32587490cc20174368878d1b2e1a34124875100aa013c02982cf05b615ac2c689f715ae27e44fa85a58c6a4de22c6c39f009e014c167805d0da21e346cb868d0492192c3a482db31e626242d2899d0d7a16322d2c9eb01960cec296458d99ae26022b5ca2b144e28bc4f989a50d660e1c66b40c9819225b22a3c81d2d8514b6027806100aa01442a340c98192007c2964547b0b23d72296c0cb009e018402a810f055a138e2988946821f44d4253912c8193007c0648055009e16e4066c59112d9032e027806100aa014c83f84a721090326064807100de01cc03a8995003e04fc6fb40c9803e5fb4066801f021e264400f95a512f203344c4839f2522) (ReplayFast.packedGroup 6 0x6c6548049022a17fc2fe87eb09ea209c25381391d4234720dbc0851a36006c65481b7089d13d62ff85fd2769113e00d8ca9020e00dc02485ff0bfa245441387eb0bd234940d68c7f011e024464483fdada232d21fdc0851a36006c0db8ca8864717bc68f41b78a2e14943234085836e348c2fe80852b790796b1a882f03c906de0db8c970646347c228801b19520fec68381710d121dd469743fb836e325c042801b195217f41fd89cb2c2e161c21d8d1d0672145c696921919dd0c8e04285fd1bd906de04285fd036e34b421d83fa836f02142fe83fb00d610dc2178d1f1a3a06dc64480f52ebe34ba0dbc16b097e33e422a801b195206dc31b8da91a0e1e2c67741b78bfe17ec07d8c7f036e33bc153881503f506deb5280312d4d050600d8ca90bfe17ec0b586371b52341cc708cee810b02146648897104a006c65481411a460c8c64b816b07fa03a40758955036e33e468f8cef196a1db460b8d0687fb021466488991076006cac28ca88647224c411801b19520454a7f42358442088c68386ed1a5905060428cc91126208c00d8ca90282350464b41e58a4a2caa0dbc0e3033231fa0a0c03b112e050465a8085199206740a3c5eb1a49050600d8ca9009217fc2fe810d0fd2025c0488c8929aa31fa042c8931046006c65480852d86325a042c8970076006c65480490bfe17f40d2819118fe32d4048810d0fd1006e3fb80851efa32d4084801b1a3604542fd94a90a2e05044518b2b1a3a14ec691952712dd0506042801b1a3622644b783fd1a4502166649465192e006c68d85fb010a348c21c85e512ca34a444b88931142208cb2a9723196a041494687270a2e3ce468e4085a8ca325c00d8d1b022a4c54a22853b020a280c68e401b810a347c00d8cc90bde179c69189fb1a51006e0a38cb528ca325c00d8cf918f60584a549437023e079469681b70282341c4238605103e08d20f2d4a90a2e0584a328c97006e006c67c80851a3e03b42fe85fb044610fc36d88a90c7a348c47285e3114234a420d8ef71a39050664b8c7b036e341c11081e5028108d6b198ce2836f13d42954147810a347c7be962910923322042cc7b010a06dc691409b8a0a3492042c44b003633e408a8235199202141919465192e113c0b18d0701360884074804d08661d649178517103e051c08297228eb317f42fd84330fd9113ea328073266203ec0dc4323806e00d464b8c7f02be03ec03941418c0a338a04dcd1d07da53bc2f28d28810b08440428081046a3324225801b19f217fc2fe93310282519465a8027020a325c04d80371a0e1a949048d2d19de110402580d31022322404b87e8846b112c00d8cf9022a17fc2fe816125fe3df407f8211196a50dca328027020a325c01b809b1a0e1a949048d2d19de110402580d31912037c04b92628137325c01385fb013634b41198f6519c633bc1918841053e0a9c0688c888137325c65a875911ce206cb7f401b8036112c04d8d07089e33240b092ff097e08441178d2d19c608d4691875911ce210c0f287f7a8ca325a11ac16118f608d40a197212d5a34ba227c01b0136341c4539671192e1fdc69187bd2c8a08441178cb5089e338a3fbc7f70035229e00d809b1a0e112c11a8d230fef17ac6928d2f09122e1a11ac10102ca1ef425f8ec3042208bc6968cef0fee338a04dc23512f1011e04d8e128037006c6648d1f008e21262f78d228c8f4ff468e4047803633244a78d071a3e04542ff85fd02ca11344248d2d046e191c1f78c8901f2011c63f8035011e229c0a19671020a005464b48a78bfa145c29c853b1a52347470088172d6d21260b280eb022a17fc2fe8225087e2124671822f00e636ac07c8c8918fe011c01a9541011e22a43f4810502852126112803911525914b388cb5192e113ecb581e48037253c683844f1a46113400d831b12ba34b45b8822f19de338ca2287f7807217ec4a388a91092229a227c0fd02c2253c6838d1f022a17fc2fd843d089e3b0c0398cef042208dc117804b1a5a338c3ac803911ca23ac467806d10961fdc07081fb18fe322414f9602889f10f40b085fd0bf6113c2218d2d1a3a1d6447288a10836145c0a249798896040402141e58bfe0c8c0f24973846e0fba4b7c5fd2b7925b62f58cc88eb317ec3ac8225088218fa4b2c5fd07f52576114831a915314ec68e804d022a251c21a88a892ab03ac0748d1f19f208a4336494f87ae34ba4a3c5fd0bf6145c29d8d1d086a106a1fec1650bfa0fec1fe8ded139610b421d846b1a3e347469680ff2dca14ec316951c822b251c664814d1952054c64b811502b6348c03485fd0bf659c4aae85170a123474b1c8d1a928f251c6838155029e325ca328ca8928f0f646974941812224fe0d28c7e927b064465a448f8ba6166c34189b30bb10ae65bc84d3271a123c15c493b8a8a4d5a38ed5b51b091c663f286490c19160e38c871d0b05248e2e285a7031e1c2c9fc45cd8d26173439f804524d624d44768d570446116435b88b3096a037c257840d009a22b4a3d85a7031e29a42ad8dea921f249c49a8f35255d242ebea85f492074fd49168e4a91f313c4ad785450a9d097e22c86b70d2622b445988ed11e611fc9ae825f099d003e024821d0646581c25094fd103e003cca448ef899e23bc47c49018446524a477c78708ba23ba00ac0152c25)))) (q (q (ReplayFast.packedGroup 6 0x1424884843b224e4864376806080b30fec7f34011820a01647f38141223a00442f29124828314ec8868517028201647f38011224a17848908505221238a461588a282830504082c10500b23f9c00891250bce17842f29117224244742288c532c8a06e20a0c0591fce004489281410bca44720a0c011224a34c429d910d094a12b488b8d331c45041602c8fe7002203de89285e10bca4484283911c80b300448928059223a03dc2f1911681ef016488e8011224a03dc0d4801101fe52a402c8b611e06447489280f78bba4482078c1a51b79016669894450a7a5584a1b402f832e4482008c9fb063608d40b0853f1a6200440178dbd01b6039c0728e23222e42849b482c305720f0c2cd8e7f0bad00be008802f00b24432017c23502c25354b608e23005e0384191405980b2442411a844f21ae0c6c0d28f8f1d7a042488e815d1405016611a844f21ae0c6c00881ad034a3e3c75e810900b2428406c8d311d1e1234055948a80b33af402c80671972388c051969a8023447411a80111b7a069418d8f8f1d7a042422790d702ba03c4886804d08661fec0db848081e30c6c7c78109046a03dc22790d702ba0584a6a80f10a821fec108822523ee449a008c44f21ae44740ae831b1f1e08d40b08011221a150c07896c12ce200bc0828ebd29de445c04d8475221205040db87fa8023113c86b911d02ba10cc01a804d03f648bc40f831b1f1e08d40b094f11d7a59c40d48517002107ee18d8f8f0122113c86b823502c2088411281b72142449c14e84bf222d0046890911d08660134056803521ae05745f680112926201474791092fbe582407f81fb07de08cc4b0431b9efa08d214ec80b221108d618d95b707da3e3c86b8fe713f64db488e85eb224208d40ad831b07f659c475e81b9006e5354248854116ca4284a9e9127044a0a721f6c31b251906de86b821d036d0c6e7f383fb0a2e14e42a1910d07da113c253831b1b7906de0db904086374474219804d1fce056c698936d0bd6448418d82b909c6388c23584892d72442427ac805112a021218dcfe7223a4db486b8ebd02b6010418d8221249e5c0440f94f11f1d138e86b8ebd006e4474a9e91272fbe0894a4944a7889e435c1f68ebd006e14e488e8543221a10cc0268fe702b6145c1fd936d0bd6448424881a11f1e04245b290a12a7a5f7c45e448194064422227cd310a89103625f912687db14e488e8fe707f634c4206854507d90ff60d983fc881b00ec884850b07fb17ac89043fb81c603746de94d51c450fb60af90d70a7244742a1910d086601347f3815b16ca4db485084bf256e089489340f1887a03c4191d4ef222d0c6e7118fe721ae023c056804102b203a40e3992b10760a9c9849071015e0974af08960846b10e4220843301e24424893910d09125b5ca9e866b09a507ee0e484be8293435c4238dbd006a03fc02080e504423d849179127085e10cc884911d02de138c4b8823320e241044b094b10a124d0207ac149029e052c03990d71d7a08c407a41b7a1ae08940a3c605224d05060268139a7fa443208acd3101ce036c88b89d91c4503d6820822b20e208e48938089059601040c881a51f1e36f44b0993d100a2114b8340f1886610e488683ed2211026e59794f0810b0fac21783f881034c24473401b845e0c6a00ac01b1952026c64b8107002a348c1fd82a1104e006c654809b1cae325a00ac0811912021468d8015089631ec4ec40818bfa17fc00d8ca90136325c0838081009203c463f808f0fd6209c40787e901ea347400a811502722454b0c9935081a0a7c4e181f519de54ec6718235043a33e43b68d068273006c654809b192e041c040804901e231fc04780db09e903d60788c7f003632a404d8c97020e02040428d1b009217fc2fe83ed2cea145c07a8c89011e4bda07ac141010a346c1f680f118fe0054b2d8d292cea145c2828d2501ea5c942358138828303c463f8015010a346c63d80d901c6039406d9725199233e4644848116ee353a09cc09b192e006c6548915104e17849848cc92d260ff2078c0851a365a6400a409b810a346c2848d23010a346c2858d2512da026c63f893d07f6020400d8ca9009217fc2fe810d01225e3204dc0851a36142c69285eb034a3322040c0851a3600dc01a8c9718fe069466485091a46142c0a34015802a332468f85ed010a346c0db809b1a4500560428d1b036e348c2268d1f003632a402481150bfe17f40b781fb196a043400a8c7f006a02443f48819027232240788073010253c464b4139803632a40868138810317f42ff801b195207ec65a810d002a31fc01a804901221fac4268d1f01ce021468d81b71a46113408a808104221fd40a0843f1a59005600a81a5192d00560db8d23035a349400d8ca903f632d40868d1f009204542ff85fd006e0054046809719120c8c28b844f0bbe34a2227c0851a36113432f80f70e0617648f080d08647006c2c38ca883f70c8c0db8d23010a346c2828d25003632a40c88c97020e05bc2268d1f009204542ff85fb01ce3a940948c89103203c4aea884b00e60a7c10881fb0ff633bc21f89711a590c8e0c98c7e836f0c8c6648d1f036e325c00d8ca9089e043449e444f9a3e0c8c66481b7192e0fec2278191128232d2227c01b195201242ff85fd0542209c3f58035127d04e607080851a36) (q (ReplayFast.packedGroup 6 0xb2caf286d50c2653fc89397df0c8100dea6a802f003a34c46de81c101ce039488b82b9214100be0088f4b003a3af4083814b0252006c88e80111e9600ec292910d0a2e00bc88b843d003a3af40a58037009234c440f922f00c2435c64e82170442089482090712142449c0e886231caa1884301919b056a1a32030c0111e96012400e8ebd006e052c00d911d005e445c21e881f245e00ec292910d0a2e4db41ea804104460854893921920e100be0088f4b003a3af4083814b005e59e47f3402f805e4434222801b223a00447a5801d1d7a041c0a580491a6203fc74d84d50d4211ac01d85170aae4ff42119713242644241f486c71db62f7c1fc868d00e6224c0b6882321ae04ac110822526824284893827d0a4100be00d911d00223d2c292803a803700447a5801d1d7a041c0a5812900c2445c017912500223d2c2f38fe702de007475e8819103e209448a85170a52170488684470ae2018c00d8aaa805f018488b80111e96007475e81070296021404d806d2baa064c7118dbd1d4a00ba04dc061222e007475e8f8f01363f9c07584268137021403091170aaa00447a5801d1d7a041c0a58129103220c42c385171f1e16e404d81c12c22388c9e588d8810b01b414f80111e96007475e8107029604a440c880d010a064c6de99352da2388a042c0111e96007475e8107029604a440c880d00da0a7c2dc8061222e15547c780851c46026ca6a81c0813700447a5801d1d7a041c0a58129103220c42c381c50b3e06b42f98dbd11a6026c048927708da24140be408581c25872036c061222e00447a5801d1d7a3f9c0758ca280c700447a5801d1d7a052c01b804905961ddc020912701da10fc6b7401b80223d2c00e8ebd029600dc02490d72682006c02080ed044248bcb5a843f028e4422030c01d08a201840368063038a314c0dc406380c63f9a036c061003a06f4031c451003a3af40088f4b02de03fc344807121ae114407f816f00e600447a5801d1d7a041c344875700c641c4a08833926825a1c119912680c71d5c86b8073003a3af411396e12081018603085170075018622880111e96007475e8107029600dc024806302de547407f8193032e01cc6de806100e208440948115221a207c618840d0291018e0088f4b003a3af4083814b1fce0fecb3c406188a2323201dc01d1d7a00442c38f4a803b00740a080111e96043401d806300c24422031c06d00223d2c284911d2c6a04e2030c01d034a36f404880350352448401d80111e960434042911701fe01b40b3804908f201844028063223a1144039811501ea08445378137020a1fe2031c085222e00740d28dbd0352448423c80ff00da059c0088f4b00920544b1a8439221a111403981151db5018623c8085222e01b40088f4b2cbe5ae403180e51c4604dc8508061223a58d4446910c80c3021488b801d00223d2c228876d12ba018201dc085222e007441393090076447422885090a0e442489081a51b7a02440db403b904e0534711815d221222640429117007611144e5910c807700447a58151029a388c0ae9109087200ec415801d010a445c07f8167009201cc0788211245d03c600e811501e1057604291171a6237320a6c01d029a036c078414d812e00447a581511056204c413810d003a021488b80ff02ce0124b0e829f029a428425f91272c564104117807308961114884910d00760fac0f28dd50fd6184c83881cd041105360088f4b02a2204c00e8085222e03fc0b395a320e23d948938441044657ec0784085810a00447a5814d1f1e043425b801d035244840d285091b7a442424c80912d2a2004418817d0ae61eac5a14085803a06a425b8e8e80db00740c880111e963e3c086808500da442428b801d02ba44340b081a51b7a0244890911d00223d2c15088271d1e4c2422281b7822a597a0b0c1a9003905767c78011010a01b488483eb1e96043488e8517003a06a40d291211b7a11e415095f5093502160369109003a141c2b19121010a14d48868191034a3e3c6de809108f2045427a965e810b00740a091250a0e448403691090a2e00740088f4b034a36f423c8091021a15dcb1f406d8a1201b46de911d0a2e00740428141089600740088f4b02a234c408682a1104e4c240d489d92242388cbcf8be6829b064400e414183223e3a042c01d03523a3a036c1a5003b007407b8fe7028244740b585090a0e442489085ed222e03ec036843b085e449c538910c80db050488e816b003a3f9c28391210bda445c07d845100e608442849109007603dc1fd80111e960534024806d11260574235808507f244341f4965a82bb050488e8fe70a0e44842f6911708a257ac00e4105820a44320a0c01d07fa3f9a00ec0111e963f9c0a68dbd01c60574283850b223a442421c936d02c23e3c08681b702820074738910c803b0104b89801d04460854893862320e10076008801d1e9505060db815d0a0e4db488e850b221210e47f38dbd01c600447a5814d009204040a08525221a1114af284230e22135489383e921ae11ac1128bde828336f40b08f8f02823f9a0dbcdbd02c23e3c7f380111e96038c0a685b082c306740aecfe7224205742f5911c82bb14248848fe7224217b488b8dbd08f206fc7f380e300223d2c0a697011af6388a0a0c0e3002218047a540f781ee3f9a082c0111e96) (ReplayFast.packedGroup 6 0xa7201bc21b0b6a00dc5d5413382663cec79f851f1e6d13d6a32943f117113ce0b5836489df21d41a944e3850a08bc24294711b12574a254c4530dc6136a253c1710eee339a252c10d0f5d127e0a98c072c310fe60cd83f8893750dc9e883e689134c441a044838d2a2a7c4ef8af8890303941358cc688f7396c5d8439d8b460e743ce44798d3646aa23ac0df19050a8e6b48e0d054a385212bc68b04b2095c15143279d8a0c9c821446da1ce49ca227c62d0e0d0b96348845d0d6e16f469f84c1099e5c5c25a84af0be217d411180df086a0b92218c45b0b42131423d822c885f12a42528e248437109410d441fa9aa0b3a206c9b309950a6612482990cf61b9a203c207246a19ba1fecab1151a2ae4a308aa4817302e4ad6824d032606b40d2929d06f902e6ad683fd049a1e240c980b9035a0694aad837d0e5256044dc90312a390ff6ad6824d07fa064c1be43fdab5a0ff41df819329590ff63948319062e0ff429895ad0e4a61e4126819325460decb0883c72bf21ea43bd95c10b161b641f443fd835a56b21fdc18d0aa10fe60ce80a887df088410b905c87db3b947ba910313fe42321f5cf7d28ca070a1f4c3a91686266a1f0c16b060e0f7e08a80cc87b7159c2b180cc87ab04fc947406f80de3bbc2f6803680b7016c7f598e71fdd0f3e1e78c5d0b76315a1e7c5c10b7a31a21e1d45307150e9657185c915c903b607680e51b9d0e3e3f3801c866b4e4c20486a7253e127c229952c86530af4695432384820e3a153d5e1054d0c6e0ad992a816b249444f89290b761ce42ac8e1101690b2e1d183150e8222ea161cf752c8a463a15ec4610e8e15bc9db42b98e921de215ac87f15010a9e318969f0c550a861c2801c853b41dc85382a71c5503de07b813f2685092e08392ee846b0e4c0ae4209873e05741c98139165a2dac0fd8a8f0f6a2aea0fdcc0b179d03de3f28307060a03dc09486530f0107963c788f883a31b342184133826628920a8c0c302a103c604480f0836f1cbc194418b844e13ca0bec4330fb105b6364883682c31e44277415d87be003c1f041558ad224720a8c5b30495053634184828293107c70f41298ada15bc03940fd831200ca07bc7e5060e01c42b680fd0792003c07b80a90b5a174443540f7860e01c432e8357077a0f2407e87e5060a0c0cc3c800f0cda112c0548129269219442ec8a1f01ed04a69a486510e4a06741bc40fd8fca0c1c07e80710cba183207ec7e526ad004620e854e801f0f6c9d183db079e004400783d5078604a45658aa5071229dc8e592c50b1606440cb8b4301f9051e565814191fa2aea09bcb6b15760e94547412987b60f3c008800f023f2b2c55283851575045620386552e69041655c8adf070a2c9a07ecee1064243fa06dcab9154e0e945464085a2060cd48464063ae6e450a007c0db001e0f3c1ea83c307b60644a3280632bbe4a8cc2e802680c70f6c9d183db079e004404283db079e00441e183d5001e519401380fd045206940c881a902ce04e4754953b00c644fa07ec303143d036e00783cf07860f6c96d81a903221eaca4d80da80c75e04031968b1685036e0079465079e0f541e183db0022009c8f1808585ea287a013cc431889003e08283cf07aa0f0c1ed8027010a577c073801121be34247a98c452f8e617415e811506f638b482181931b825cf406d800e81cf3df4073408587b60f3c008808505ea03f450f4085810a03f61ed93a2813727449584085804e0f541e183db21be0f3c1ed801d020a02141908aa6810b04141908155010a009c1e183db01fa026ca9d985d208600b40e6821d286e3d4ca44881f1042211c43d956506a609740638b9481370c840aa907b0136085c7be8f951d06208443d8353018e2ae207ed2db23c641ec0fb8ab0810b041407e808506422a3207ec02707aa0f0c1ed90de804f0f3c07e83d507860f6c0948137028200740a38f7d286e009c08f80d106f241ac7c68e1f06ba0ab4548414787b60f0c1ea83cf025204dc0a08cfd1e850506c2e91e32bbe4b6c09ccb6916d504de1e783db003a0bd4094810507aa0f6c09b8327207604542b0906b005a0ceca1b8f42826f0bd41e783d507860f6c09b87b1025629d4aef92a30ac2064c81d82711b6d04de1ed83cf05ea2ae48d198cb143d04a608283cf07860f6c19b812905ea021419081370272577c9518561032629d478b82711b0504e61ed8129010a0bd49d18a1e826f3df4a5492a3272204ae55383a3157104a6082812906420212094c335066e0f3c1e183db0252577c5a9985d157252647be8f2482532a9c1d08a8c820b041409483d507b60cd475b4105820a0f6c74c410587860f6c762811507b60f3c00881051efa39b41ae83d51d6e0f0cbe3837b1d220c7c553412987860f6c7624115aa760bd4af0410587860f6c76283db1cc20f541ed818a81eb393c07a8e950672394a07ac337066a393201bcbbb006d026e04d8f5281e3101cb50860e81cf0de418c943681370ce483d4085879e0f6c00e406d8fb654a2031c0c30526504c9e2844b06c90186319885280b3168c72d403b8e6a0e946ef97ca806f41d45dd8f4f0672436a017c4551b5100760178059002300bc06c80111c464eac01b4011803644740088f4b007614948868517005e019c032801d1d7a052c07080df222e42842228e9b2e26))) (q (ReplayFast.packedGroup 6 0x5742b6807082cf032c0d281a90a121f940b384990f7e136a0b3c0cb0ee21f941ec81a5032206a40d3800f0122590427f848f0b2e315435090fd232245ec88f8f9f1bae432436d8656819759c40d281910352069c00780910a12059c2b8972119ce33cc06585d92cda31542cc80f12e6a1952078cce70f5e290c6248ccf0bbd032eb9080cb1d0a0572065c3d9001e1f744ee860f01e21824af080290cfa0b44068968d07d102460d3850902ce003c1e383bf0352064404880cb29361f642b680730cb61fa21e6cb850b460f323f4cd6306fa19fcaee4091878e003c0b380910fd2169477647e98352069428487e91a9e12623f4c07b2c8237145744091832202443f3c5d9298d02461d9829f032206941df83c7001e31542ea8041003a440c7d18ddb04d602445c447d98baa31540d481a50a12059c2b8972119ce33cc5c1859914862f94bab91028f5f113c77647ab852637144b08b6c8f5303ec228807080d701ac2ae8cca8903440c6ed84811ee91e9621094748f2705ac336478b88aa05c4039476386b20f923acc78328cd1d1e8e28c5887d347141f4438fa38a0e3a08fd1c5023d051e8e28146841347141044477a38a11da27cd1c509f11c9e8e28f088e3f47146024595a38a165238ad1c519b11c468e28a1e83f747140fd4665a38a199237fd1c518791bce8e28d7e8ddb4714c4446e7a38a1d8a35fd1c5177d02968e280a48c9b471432646a7a38a1bfa350d1c516851a268e289ec8cf747145ca4677a38a3182337d1c518e1197e8e2898e8cbb47144c54655a38a1f9a329d1c5185119468e28bcc8c8f47145d24641a38a2c1a31fd1c515f518f68e28aa08c6f47145654631a38a30ea315d1c51621188e8e28c028c4347145da4603a38a2b72300d1c5163117fe8e28b1e8bfb47145e445f3a38a31d22f2d1c5156d178e8e28b4e8bbf471462645dda38a2f02233d1c515d911968e28a88879b47145c841e5879a079206ac0d531821c541bf846508ce172618c8032820b471408243c1a38a2a445518a8f151a24b455041e58f1e0d5cbbf85c90fb60f5c1ec83c10fca1da43ba87730bb21e940f284f10b5a1a7c2ee811912d247ec48192412ec117763c781bd03860494a6a98b123f60b3c65d8bd90967471409c811e8533471450f8c8081df12cc07782988b931e3c1ec87750fb61da41ab977f299216b40544095887e110404a45b19976163c64045a995720e2454545a1a38a3b522cdd1c52ed115de37486f32dd1154622e93d7124e247cc6c8df28a8b60c472542518b520942049c093239d14fe2d1982b124e23b445986910b7a130491d92430e36339217bc6cb05ee5444a3e453da38a2c445898ad505962b0a240c14f09010c4e8e28b2682c7058cbbf431186260c4496e453183ee2b5a295d13b228617947f9442fa69610bc71384ad2251149e25d86c112451496c1f80ff16b5088635f8245053e0d6c3c18ac71d7225ec4bf8ab3062a07dc3a28731070a52049788e81055e220c440814f0442216c471945d05664b24243811101be149c21a93b0857b16a415e4329a3724e4c1948a67169909e611f8855186a09e2290d55506a110c634984308907138439c85fb0e3e268a153d1b908020a9a23ac6772eea438a102d8412b4e08149b742a3913e219cc34975d036d035e040872d0d221e4c36a80d716260a8c3ce892708ea1a7c56f87e715de131447688ad0daa2bf426986b717ea31ac6a5863307ee60344ee8a8a88eb0204396869105461e74492889f1d3e13ac2d48be28547167c56680810e5a1a4426b84eb15be2d6455c8f1f070a5b2417689250aaa219c19581270a1d035e06b82a301022b0c0638ad50d6a1e4c5a184750b163cac55787e3150111d6040872d155e11d4c64892510ce36e40db44758712515454042a38b3e1b5444285a71cf20946230833481af020439686910f3a247c8d280d71da617148e840d7923e469445f839f23a216e4492889f124e23b435a872d0d220e4c3778f2b158649ccc0a8aaf0312061458598690c66094462a4081a38a2c8c34888d501022c9406b879d123e46941518adb08ea2c3c963989e88eb471459188d501ae020459285bf1d3e0b9a151c081164a471459188d50d22035c3ce891f234a633456440d78102471459186d50b46169c2928b0f15d62b6c27588b7156a05d41c282a307320e3a040d1c516461b542908adb0102168c2d38b0f15d613ac45b817507fe0a8a040c52115b61b548e28b2311aa1a444c189870f3a249c48f8929115a22cc47692950fe214ac3a88af90982133c5fa82e504462c3c2e784f1286a5fc4ae48a9f01ae120c57584d3150e603c63591cf19160e642fd8015087611d4040863e8a57471459188d51306261c5828af90a531a443ce89290fe2249c47684c10b82133c5fa983b0bea088c220855b30bd14868e28b2311aa1a4429285210f3914962cf85a309ae2c3a290c3ad238a2c8c4c18987124e247c49488b311da4a543f88af90a42063458785a305c914861c991cb2546120c543451fa38a2c8a285c389072600721ffc39904c50fae1d58391096507061429470837f069c0d7850e82a3030c1cc81bf0382003c097815085070fac14141e9804e2b1a081c295020607a403943238cd221b47a842a3963a2ad454386910645013e348804e853b0ffc019421b8546) (q (ReplayFast.packedGroup 6 0x4dbc102845f0c66075400287a528ca100a0eacac70bfe2acc5868ae930d21f844894179847a50742dc859904a22b1c2ff8af715b21cec396831502f256e475f93f927f62ba20bcc5990bfe1cb456c8af7283a16e430985d3161a145c2d1845d03aa0ea4574944b31ee1f8434b8927123e19c42ae855f115e234c45692950e3613942fa91cf0b0a603c08d8179107264ac450841b0961075627485b323720cd4ab6846903aa04bc0644251847a50742dc874f0b3209443968291124e249449488ed113e1fc423885d309d20d2c2138483ab1e34fa213c72d157e1cecc05434b8e5a0a4449487f1123e4a5449388ed115a0ea435088650be217d42ae855f09062b444b58abf15e62b8422d84c70b0a4adc213834b1ed22aaa241c8ed0d2234fc4ac84cf0c76258cc2f4471847a50742dc874f0b3256e423893fb07526154578895915c511c62cc85a727f60d065718abd1c422aa2148c691272e6324c1583810b461c4438a8263159e55e45544251847a50742dc874f0b32009c3c6865d0cbe18dc31f84c104a256e403d86410ab24fecac984d308ce44bc7af8959066e04d446b891921da17dc14883d70c7218ecc2f90b884a318fc35b84c10c6e1cec30185b90e9e174c315851709d2117400285e504a20d042cf86a108e2246445984af0816153ca32956c88e31cbc39d8be2868317941a4872f08ba1cec18a874f09861614238886910e22464c3486332f0e07cc1a0833d0b0e0d74195447182ea1adc4ac857f08ce119416cc5b302a109462f2872f1192231c4ac889f3016119a11ec2510ea256e43ea85b9047a0a062cc878d05b22b1c2ff8af7161a2c5456c8ab318e651243968221070a2a741408a8514c60bd41cc883285b3016456b897512ee18045858af5158a2ac41c286910b46130435b84711242148cc358bb880b318d416c848308e22abc02c8aaa88e311c4c3444839586016455f44719232244c47687ef1a7e5b2456842d98c6a1acc2fd86030c6e18fc31585e508ba0d2439798692eda4f8c48c863d03e661947058464847b16e42cc823d0bfe18dc30085e506921cbcbb693e30c7a07cc12992c305b24eb40eb423d8726577c2cc823d08e21a44396878307521a84c158927124a247c49488ed113e4a543f885f5038a4a245858af515ce130c38d825e847b1e0caef859915ee2c3458a85a308ba11c4574944b0d2e249c48f978b252a08f4a2644718b1637221d8c7ef10fe2a12128c25101ea1f5434f85d284a31664179872d0f061f04128839d158e2bdc5868b1516062b6418a8482873b0e745808aff00b22bc21cec395157e2bd457985a31ba50e562ac86910e5a451c9f28b0a85e716642ff86e70c82180431f84c13206156423388b127f618aa013d2db0fa61f3c39287330ea21d2407a85d3004e166412886e70c82180431f99031a56119a128c1bf16022c0c5788ac10d7a396c26086350bbe169c0278a9715c6480438841bf8ab206fc5688af7157e1a441768aaa837f156439688a5037e094457341bfa7ca094457440278f9e1d443a481bf05124b6c17994450e061d8444883e5041a009c1f08ac5157e2b0420b8f5d2c2e3b3a0dfc7d30f9e1d443a480f50ba606fcbfd85ad0e221bc43aa9409003a112c0cd813124ea03346e18762837f1f3c07a8723037e072c00e86ab0e2109a61ba83e484b34f4cbb893d082fb0e54ad64095998202540be917681eb03d42b88a7704d20ec43a787490ea21c941ce8559184e0eb41c9869f282a0ddcaef837918463a8c12c818508e2142a1ceca7707621d243998725075a0e4c1bc818d0c6e2b2456186990e5a16ec1ce45718e4a1222134c75104d21d241d68e85046909a63a8807b01ea1f7456340f58ea21c941d6839306f206342e98725075a0e4c1bc837704b21a2caef874f282a083c3a8945109121d24391928f2882165c0ce81970bd22d541ee968f1b7615c407a85b31b16016c02e8ee9064209a22f4c725075a0e4c1bc87230ea21d24244941528a2577c3a7820f06ee1a2c12c928f2882165c0ce818500663a14201c4030a21165e1c995df030a00cc2cb8e8507b2285c1fa80b3307e13722cbc1850726577c2cb8191284e1d6a2cbc3dd00de36ec6c5966b0165142e0598c0e88e31a6c2384489875a508a1d8c5970e9e1d243a887330e4a0eb4a1184890a1629dc5bf8b7b16fa1cb434886350bbe2cc41d88381168a26b43cf45df8c6a1a44c0486df03ee238c76c89190bd23792285c7490912142c2ccc0811639142e3a787511602165c3968489075a1d44392850b0b322eb460e83930d720b8431a837924d206342d18c188b331224285875116061d446a48a968a171c9428544898e4a1224285c3930761122639283ad28461d4453f87490fba165c3a787510e662c142cc85df0912142c5e945df8a162fc22ccc50b173d12260fb8aad06920c3443f8f6f124a161c24445978ea2190227fd2770fde1e5226dc5bf0b460b9a247c7e526790fa6363869d2e6a182ca9d932d306d0a26a8e800f1705095e3ed860c83d71dfc0f287788353196c0f5860a834f6304939837b06f21a1412c83191989059e2dc89d1273630e4460839f0512059c3158a990d225ca455741678b7a18fc3e68a948123072c04840cb84ae0dea048c0910352064406581670fb651ac27f848e82cf032c0d3809102ce) (ReplayFast.packedGroup 6 0x482091c1230afe18dc04c88e3004617fc2cb863d0d7218042cd87453012187428f86330fb6060c15c41238c6e026447180230bfe165c31e86b90f1a0eb409f87c90f8e010423b81d30c02166c3a298090c3a121c28f86330db6102c15c89dd2a961dec0c5908500f63a243d4921d02fe14241df81230371074e01185970f8e04fc02084770f961f242dc80990bfe0e640e9862b04f62564131846683a7008c2cb804108ee16e413d8121813222cc01185ff0b2e18f435c84c112b2117423384af01864a5c205829303a64fb204cc0230bfe0264260827a8133246404c85b9024218dc01183ad2b62507428f86e70569048604c8883024218ac2de827a856b61a42f241d18c82170413d41778b5a600a090c6030b72165c31e863711ee05d4a6340998242180c34f81210c060264350858b075a0e4caef8dc8813318ac09086031192008c2ff85970c7a1ae432e865f03a2119c9c0932109ce13940ba809902ee0eb48e5847683a318ac09086031192165c31e858b0b66119411f81d104f5048609088830b2e18f42d982b502a205d447b8636856b165c31e835b0e2219cc31b41d188ba165c01185ff26ee161438d817502a21bb4232869511dd0486090862b0b2e18f412288d71192008c2ff86b908ce1a8434988ab264205dc2f885f501c60b84c9e815b2601048646b8023024217c40e8851f30aa19042e7939f0b5a13620e8c5550e920d6c48d84eb061607ac31981d10892303428984228243008c2ff859f02421d2448d818309d6144ca04830b03d64ff431981d1804617fc0c187490b2e18f43ed877d0c6e07441a283a124961802090c51f0b3e246444185970c7a1794187872f0242173cc0194c7073e55ba090c51f004617fc320807b05e64c5ca0486331c91008e01181210ba60ad2011c2b502421b243a885a50fba5afcc4980230c6e147c1cf863d0bca1a7433587010c0218cc7a242b5a556147c164855905690b2695581210c5647342f2851f0c6e384448883490e5e1e1c32085bb09c211cc3fe8e851aa10ad68e6864081ab063406a412184a20ad49cf85cf02410b161a485e4856b1b2415a98b90c810ad615a84670b4a1f7431b851f0ab209ec2f284bb069245e487d983f0996135215ac4670c061b2413d845909765f742d287dd0b2e18dc10282d70c7a04fc47a86c50e0a4a6c6a5868f0e2215ea154c4bd08b2249c48f88ad116623b48d296db08fe0b244a5811325224b041549935102e2caa12fc27b0daa176426082b50c822c243c1869118b649fc57f939f15c6134c2d38d4304be243a15ac27b0daa0ad4386870f058a4e7c26982f70e622ae426085cd15510bde2e084c10d6e1b541ce42c5856a09ec26082c5062618ac22e98512b3a1a8430085e50e5e506428f42c5856a1c2c13d8731058a2abc55c919915510b1634882c524d62c4c285939311f638fa162c93511da120a15ac6d504f60bdc1888f7316260b14c2686a112621fbc1488aaf0b160ad2188c66f0b82130435b86d50cbe1974189862b309a1cfc270845d30a224d4498959d0b121a844598601096a12bc04b84130bca14bc6ae8907061e0c42297d4190ca90bde13d85c109821adc36a939f09a635146a182f7073b0c4c233984d0d261164c7a8935230623cc30088b311da195492184af0dba18f42058c7885ef4e7c35b82f7058a265c4c9852885ef1a442d38aef0d3e269c55483850d1109ee31f863104f6095c578806115fa14bc2ec82c5273e169c570406184ae2bc413d86310bd21e4431f878301ea01ec17b83ad23c21f6c96d8a9515563de413f8779157e2bd4087806085ef2be412b827b0bd218fc1d6869f0afe0e7212bc27b0daa17a431f825705ee144c2e78af9273e2b841d485a719ea624457a42f78c7e09ec12b857315fa1ad406b82570c7e09ec34886310bd21d342b2957503d60bdc57042578a5e09ec318863f15e6168cc15892711c617a41d68abf0b2e15fc54a8af530124b2457c863304ad14be13d86310c7e2bcc2d1982b123e469457e89d125162afa13dc63b0c9e1d3457b85e90f2214bc0b0831704a21c643f293cf04f6175a327c63f0c9e2bcc2d18af915ee18c42f4825115fa274439a91af02ea4b0c54a8abf074e1b0c51d8aab0fc62b84c108a7c8c9f1a7c2f4463b95ee2bc431885e90c7e094457e95830c7518c6318863e8c771a7c57946318e622aaa2fbc5b3066917a6568863f157e17dc2f48afc8bef2afc568863f0b2e2a541d08aab2e5233c4c6286990d2e168c57b8a7d15c22bcc3ee8cd08bd324b45554597875e1b441024587857648a4aad83b28aff1b3410245719e92435419b91068a47233449587948a17168c93b87ef2f9a130a263c1b9092206f2011c5d30046175a075c0eb038e20ec984808f098e31f2258c053096240447438d951c065b0c40c881f101a201cb4084c789765ae2258c05318da34f4b3d89e884f31ae413c44718cf6031c0a3445f816a527217bc63308bd092612482f688d31d2c327877a88bf28b49cb4427a5c25354149441b8e361c5c47843e98daa19521a5c34b15690e0e1db83bb00810d2e1c483830c61094607a989a847b190c1f44205804e1f740bc41d5882a50aa0bcc9b302f104660ec84eb0a1e046413d91fa82f3009c2cc823d283a16e40bc83930d3e577c2e984e9034e06240c28033198a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b60e5816f005e052c1e380c70766073c0189675254a0834036870282970ee41e381cb0122003c063816f07560eb4a54814b029e00bc0e7955b032605a40ab83b9018e0f1c1d5814f039605bc01781cf2ab606340cb81932a760eb4007951d2cd60a2422687bf02b61eaa0abc1cf039a15543ab81290422055c84b8ea71996427a0abd53b1b3a033c1618ee502ae414a0e7c207041e1c0c3a5877a829f0ee41d6814b29520f1c048800f018e05a40a783ed003505a61d685d8829f425c7538f31213e41741f783213299052e2dc83fb18a9048e3f287ae81ff16441e387e51b4610ba073c14f02963ad2067c01d00822d2411383ec818f031c07f8451077e0f64038951d019e4cbc6a740cf82de031c1ec83cb0036114407f80712a3a01cc27492090eda0efc2aa80e7019e14d434094a70f4e23d4ae489d1151e5d1c8a140e7803608c43b682d108da048a067c76b2e1a0f6402083cb0462084407f81c502d212cc073869f28b61e9c54d8c41298a099c547833b1c1e033c54f8aa30c7a2a642d189ee82d30f64118876b228a44b48f590430c2a099c0e7884f294e38b20adc5d518aa290a063c0c71d0a0d540e5812882435ff43e786832d19031e0ad83cb018e0f6400783bf03960484118822b06aa006c0b481d30ea249043e741d380821c1c54e8ca126e612cc34f80e7010232bc19d8bb7172e2ebc31087350e5e136a0b4c22b294e1e9a0adc1cb07b24e441e580c7001e1c1c1df8121046208ac1aa82d108da0e3c091d46f0e2104862b4876082233b94ba39616818f08e40e5878a8133008c1894077870e306a00fc3130d8601dc00f84650046005c28f863d0c6e010416e82df0b420e4c00e8267058a18dc01180170b4218f418983a70a3e1cd492e893326220e4c00e865d0cbe02643898b670cd6166a04cc73524ba24cc9888867018e39ac2ac855d0abe1fe4445838d061a3d447b1832c80ef007c31e8023062618dc1d380170b42119411f851f0e6a1e1432e865f05b60c1400785e50e5e0d24186973f03ea01dc1de925d1cd63f7468a89351266056c42d9311113e24241588f510eba147408880dd08824ec203bc39302ba577c1ac8d2702d20c9c00e401f8c7a008c1898637074e005c232851f0e6a17fc23b925f0d2a010449a8933001e23b444f86e1096e17941a48e110aaa5bb41de8212802f008c189801f002e0e7c04c812108ca01dc2ff869500361c441d5863708ee572c49a88ed099e09ea03bc12108ca026400b839f00460c4c31b87411b3618f4361823f02461eec49a8077247a07cc99f859a8247008c1d983130b720fec33b40778242119400b8d9b0c7a08fc07b839f00ee09b409141d18d3e18aa091c8e310b6008c189863d0d8618dc3c2866b0c02166c2fd8487056609ec25588f280ef238c42d812108ca005c6cd863d047e008c18986c30c6e03dc04c839f0f0a00543359885264a01dc300859b2d32578424382b304f63684255826f2595048609081d101ee1a8c247860125f6026400b80230c82048c23382490e4d048e0118313073e170c091418b8e82170c8df8f07262604d419f40998bca005c00f85650732190404c8d9b00464dea04cc465073e008c18985ff309a0e0c498847723760eac0c54017803e02642f280170eee08d200bc02306260ad431e86c303a6026409086410c6e1d042e187bb126a23b400b82db01ee17fc8a186d70baa075423340178242190401183130b86026431b830d056a18f40e9801f002e17fc6508041046a11dc3d4817c802f1d0436187bb12664c44383856f046a0d141aa8b67002e07cc2ec821a856b02640e981210c82008c18985c322864b1c2ea41d3803e026431b802306260e9c31e81d101ee1b2c6178707266e2e620e8c5ff02fe04862b2801e8133007c2b286030c6e008c18983a30c82170c2ec9142803f07443a6877d003e008c18986370746180c04c83a70c7a07441cf812103a6579c0ebc3932bbd074ebfa83570e9a1ca418b87790a9e11241ba82d1083e075c3b782d52e91074600f812100460c4c32085c303a656dc31b83a3074e180c31e81d1282a4a8c26497470baa163c2db41d183a2007a0e9c01f073e05740e8c023062618dc1d183930c0505fe011825e803f05fc09086011ae2008c189860d0c82170cab8893124ee007c31593a12726119a00fc5ad0a1e35dc0cd801e82ff196431b81210c0205fc9ab864100460c4c3c0863303a2074cab8426383220fe20bfc0230626048430085e5061a05fc13182b512664c443d642b586ae008c18981210c021aec39e925f0f7617fc2dc92fb2efe4d4a131c63300460c4c09086010d7619040e9874719a9074e49a88e3236e09ea0bfc0230ef21d34320817f04be17fa0c5d5950c0505fe03883570242180401183130b5e13442e18467024709ecab888b5125d04863a586450ef1026631b802306260e7c1d3825904a618f2028c50d0e5626840da86a906cd008e04c88e310b6008c2ff85970c7a1ae431b812300a218042cd874530121874243851f0c66102c3a495b10fb651b43bd8603073e09eca218245056612b461f40518246026447680230bfe165c31e86b90e9e1b34a0b941d07760e7c09f805108ca0484315939f08ce1a4c26286dd0c6637bcbc341218b2e18f43a78099004617fc366941d073e0144232827b0b7a) (ReplayFast.packedGroup 6 0xb633693eb25c2164412b401b876e0f44007801b005a0bf427880310b9616746d78036806300b417e83d1001e067c0d18daf175100b6016819b036a0602016c031001e0f44016802f06ca4e7c0668d8b12f900de765886a805f158c01740318792003c0168e8a805f2d5c2a5402da98e0f4400781a32c5211ba00dc3d107924d5a004c53316410006036816f011200040ca87e718aa06bca8e8091018e072c1e98469190e17640d580730422006c0079445001200b4316802f21ba3b048538dbf22823bac89580e5167100be1cc83d31b360822016c1cb322e00b2000c06d0bb205bc044802d2a3a031c00d815d0fca072cb2085b300e608443ab806d0122045c62a944500023aec86a8f490ae238c429096c2800301b404880892a3a05bc0e58073005a1f94b2085b3022e315423582110eae006c00780c700023ad47608ea71cba039c19b835110e621d44129309005e35cc0c984a51cd1000603680892a3a05bc0e58073005a1f94b2085b3022e3154235877104221d5c00d800f018e332c86e8f3f212e4404b618819103e20c4403889d005e36d40c995ef1f1643941f9843b000100be0728cac805b072c0b780892a3a01b4048800f018e048c0168197035e06b42d685b30ba63154065402d82de003c0e580892a3a048c039806d003603c408b8c55014600dc167802d07a60e4c018402d839605bc04480730146006c0078037059e089c017951d0122080c64394a90c4e00b403680f1022e315409182110eae031c0ae946f01761d9c56385710e220584961818903261c240504037814600b40368091011254740b781cb00e603c408b8c55001e048c1088757018e00dc0178227039e0f4c05d944500da0244044951d02de072c039811718aa08443ab801b001e031c06281931b3a033c14983cc818b031407f96e1199640fa07fcec11d4e3a4c6f340c5a1ba387484b8b6f1f1502ee1b7982919961012050cd9d019e0a4c3324037814600b40368091011254740b781cb00e603c408b8c55001e1d5c00d80c70436511409087670ee20f4c00380ff135e00dc06784090d7d00de044951d018e006c03680f1012205bc0e58073022e3154051944502421d9c3b8800f005a086c00380ff135e4ff431781230da608ec0508ef5006e10240624037805602ec35f803681ff1caca8584ed0116108c31780370d7e02ec24c40a380da0244044951d02de072c03980f1022e315400d80c701fe0344aea9611014623a41cc81358412450a07fc01b0112072c0b780732a3a01b404880f1022e315400781232da2535496188e92286097c6d14031805e290c07f402d80525a6c063800f0396006c03680892a3a05bc039812301e2024408b8c55005a00bc1008c8700620574521839301ff368c8a1403187a603fa016c1cb02de0224039801b001e3554a8e80c7005a050c018806d01e2045c62a812107a6108c07fd5df01fd0486007815d073208246c640ff84f6097c07f41178a5a4e7433e81a881e301b42ec40cf9bae44f486490fd1eda3b7465b911e81970ea45ae4089889a114422a806d0036072c00780c702de15b4044865502ba06bc0d581950bb237143df87e7019e03c41d28c4e8113072c0b7811480db02242b6806d0fba0a22044c1cb018e05bca8e80730fb61d24655406d80f6006c00780c7011211449fb806d0326065ca4887bf158e5b44600820d07523bba036c0c700360244226806d00f64fdc22384550196183c4ee94a9158e47a45aa802301db2a141c38ad8819703d40b080ca80db0f4c0d789ab0241006e076856d003603b43a481cb078e031c0b78cab00e5006e076875700da0ee41e3800f0082006c08b80910bb23c44a638c551dc9045e03683c7018e04d2076c0ed001e0f1c036816f2cd6339c06782891d1903b6381951d00da0f1c06380ed022e04d62ec94c718aa440a08bc3af27ee0832067c07b02b616b406740ed82de339cb3583c7001e03b408b807b16ea16b40ad411781da003c063816f19ce415c1e3806d077243fc0d6801b008236dc1788f8c81db5474223844d078e0a240b78ce72cd601b4048800f018e167c4d5862f019e2c54b9c9104819f01ec6bc815a80db052c1e381cb0122003c063816f0326065ca48806d019e5474b358ce7051210b422687bf20ae053c0ab847515c6045c7a1811f026a03b45744117822e3cf20abc16903a6055c5ba8dc517c9074e6e28bd082d30c845c9975682af2ad41a680ed17ca169c31140ed97362fdc02080ed1e35053e1dc83c70035045e8338eb31b66425483480e504d6386c9ed829f042a0bac2a38860819f1d5c036949103260ee41e381cb0122003c0638d470082006c0a780e504d6033c08b8e611e86342419094fb09dd045e24b849d0082006c0a78d47022e346483590691c3e5e949ed411784d6039464f81171d3241a419c8de906a24f6c43c829f10c5053e6d28d751b0627fc6db40cf878e0ee400d814b0e2101b60cb81cb00da0ebc067814f025207fc2ec852c829f01b41d781cb02de00bc0cb819302960ee41e38091001e5474b358289089a111c3df838f1b8a26aca028595159e47a41498b40819f01b40e5816f005e065c0a580910536033ca8e8703089a111c10589ab2809033e03683af18aa175414f81cb2922064c1dc83c70122003c06387570252010400d80cf0901)) (q (ReplayFast.packedGroup 6 0x52ec2e388d881470664b618eb6812f0ef41e280451e86003c7ee80a1003e36dc0238e1f01ba071c41d881b107220c441283b7003a04fc0488f8d03323adc6a684a10a2e1a9c0c685da81230dacc2b88d880db0ef41e280451e86003c7ee80a1003e36dc0238e1f01ba071c41d881b1072203407c83b7003a0bfc142903b01623adc3c9819902d643d47c693eb2c9243aa022c06d13f601b41de83c5001e3f7400f8db7220601142f090f521fe1ef42488305167501b61de83c5001e3f74050801f1b6e011c70f80dd038e20e4418813f00da3e34ba08097053e0ecc1ad817b28ca042475b406d878a0ef487d800f1fba007c6db81a10bd643fa00fc3bd078a02447a180ad076e003ca32801f00da06e2048c3bd078a003c7ee80a1023620e4418813f003e387c0799939057e226c0688f8d06b60234a0d401f876e0f1400e83bd001e3f7407180a1023620ec984809104ea097441c880d1a2e345409f839f2d725a04c9a8459053e4b2c00f89350712618455c40a184b651946594091ac1202bc7c6808f00db64e470f404d845e0702012c68b0d0a19fc24687f28043122c9114011a6860044010802500f62c0a012d343004a00440108b02804b1d2432592db004a48cc010801104f62c0454b8ac1098207dc3d3938d210900963a4801100120074048800902ba0d5c3a487cf0cf247041b240218042009420b827a804b01b43a4864b25b648cc01287cf0cf21e34026912d20fe0a9415680411e5238ca036c011004200949a1806d01420f8c96d807b072617fc1108ad88143004403680a10e9205c4004801d0ada0d94048d7fd31661c42010c011004201b404884a70143057400483e48123004401092db268601ec63285f30aaa51ac2dc8bff0e624fe49c98c4a80431d243bc86330efa013401280110f9e1ac4325934325b61e340108de301420a9402095e5001e1bc4029859f067630943298f1917a900866f1923300410136008874925b609fa012c011004a01ec3a487cf0d6251ac2dc864b25b6013454880910176503405140bb898219445d18385281a078a051c4c1059a199c8db40918e92192c0268a91002200943e786b125b62f1c0488b9c81434eec896409180f602443a185fb0bfa1a443a4878d2d92364449388e30c363de428d404d80221d2402697fc812318cc15c404d804651ac20a80250e92192c026809128562ef2048c0250d221d24a35801100f61f3c34186850c964d0c96d80910b1e0dec1bf838130021e8c13f810f124a2a3454d8759151d02468bf83712e265b3c169404d8b3e0352012c7490c964d0c54e40118f6202649a187490f9e51acbc980110122009456c86b10b721a440308ad508ba130428588af03061512012c7490c964d0c96d87b1004a026454e82211629009601297930e92192c3d8809915321a4455789b515850096048946b0a2e1d243e786b10b721ec43ab809900c213e434885a308ba130428588af11a623ec25784b50be217d469f84cf009a10cc06f8555004a2402048d46b0f1a24ea008d46b002214e43a487cf0d0a3d3412c8f2e802300441c995df0f1a1d24a4c8125031200cc3e7868506ee1ca433c92db02ba0f8c1ab8355012215942a7922d2e910246180809106c900463a487cf0d0a1e341c9949b0396577c0ae8377024a062403880c70e520044019409b87ea578a048c5690021022609c8136810b02340684063aee606e2022d1030bce3f7201fcadf15722a2c3988076806351947434009807e03dc18182fd008a018c0048a870a3e1ed454f4009808a1cd40318393007e0bf41818031001216e41c080a50a6e0f02031c393008a00fc00483810b7203dc18182fd15221b0c53c8adb2d8e180a022c39300622b7c01f830301ee0264018871f05fa0f441e483b7001e0b6c02283db151609dc0ef96bd0df608241094045807e0c0c04c82fd0062002454580a5154617543f386990f6d00fe01f859907a200c400483c926ae176201fc03100121d5c1c98ca50b42520c06b4031801216e41e883b725b600fc3ab8393008a00c4bc9828080630e0416d83d1076e4b6c01f87b101320f241cc8045010a018c018408595663ddc55840638e7215643d880990e5a0e04031875f21f6244c74483b080c71d5c74683491eee2b12022c6c9040900fe01f82fd23c2166201fc3d1076e4b6c16d8381007e03dc1288a9f15922c5c1578ada807f16641e883b725b600241e494b71d1227ec8f181e8806f1254bb9400987a20f241db838100120f549cc87d101ea4b6c8f1946b18721ec416d8599013209ec01885c1037e0e548a18085158d00c65818f77160100261db83c907a2002401882fd0606588409a4031801200c41e8800f288a05141b8886a806300241e883c9076e003c16d83812c42018c31b8ac7159a2b0401686910e7e07e4022402d8c6e2b34a558ac080373f7480c8bdb2049002600d83d107920edc007802d006200fc0049143006e158c134839312cd00de2b38031805a0f44007886b06e200b41e483d1001e21ac080803105f2055425f801b01361662018c3d1001e0edc295886b08de00b400d83c9006212fc3c083930346259c0b392b10b3100c6401802d87a20f241db800f06060bf401682090a5500b6182830705fa006c28b83d107920edc007802d02ca4b844e880631eea408c72280dd19fd) (q (ReplayFast.packedGroup 6 0x625c779403180360134b0883c5004a007c1db801d006232c427195a52ad23c9410b8f67001e014c2f683e11ee239840d083210b265562018c01b009a009400f83c5006202740cc80392dce5404b9a4039801e3b7cad295691a16012424f958519fe37a474c8ed7107220fc28b82172d6a54c4764926d26f900c6026803109c6342caa18039093e0f8473640399a16550c0078b628063324c10f8cbe804b003c1e2801f1dbe006c1de8f0b0042011402696110072380c01881991f02043400f91a91056006c1e283bd001e0094b4293bd0c0a5b9c7fe8f21202100c600d804d003e0edc1e2801d001e00c2022c3b7078a00741d581468073003c1e2801b003e0edc00e804d07c200c6743810725de00961128217204a3efc3219568804362d469a401b803e0edc1e2801d027e0ef40078091008a33847d9831f043a00c40338069008e365402b8e87003601ac78581072ab234d411482bb30ba5f1c10680ab28e200a43639011006e10dc7fe401b801e01141e283bd076e04fc00f80910062019c03480471b2a03e402f801d1f660c7c01c8ce12032006c21e8439086640447fe9007090a5b9c01286e305aa0082035c01f076e0f140078045077a015c09f80910062019c03480471b2a03e42168ce102ca58a41ba807300d608dc808843f2049015e0078045078a0ef41db813f003e0244018806700d2011c6ca80f9085a338402b806d1a6a08a415d985d2f8e08340558ec328e200a4363901102d600dc42e406d801e01141e283b7003e00747d9831f1549015e0078045078a0ef41db813f003e0244018806700d2011c6ca80f900be10b400e8fb3063e00e4b38815f00e608dc812801b086a14ec80340479f66087400e831f04e2015c43a835301760d6c2384031803e0edc1e2801d001e01147d9831f012204fc1de839f05b600c42f18b51167a02ec3a0835b08e202c407b8b4b0d2201e43198781027e0f141de800f07660bec17c82bb0ad2511469a4031803e003c1e280451f660edc00e831f0bca00c41db83c5003a003c0228fb304e2365400f831f19c202441de80471c0603848088711075601b40558d35154900c61db83c5003a0e1c00780451f6609c46ca8273003e0c7c10e8039012204fc1de839f05b600c433d8147139a1d0405198350766304415d80791a6a18cca32842b003500c60078045078a3ecc1db801d04e2365400f831f043a04fc1cf82db0756011c2a080a309ae2ae400e8fb3063e098410e82711b2a028c80f879904e600e466f8cdd155e00c43a08a8d250e46ac49985790aea2424199923c806358bc17780311dbd02de2d18aae814706840d98f811dfe3a1a022c01f076e0f1400e8045063e028c10e8159012204fc1cf82db038e20ec41e884310ee0d4c3ab8a750e220eacb1380b68147028c15f92e08157121411497c72ba651c2051c091076e0f1400e8711001e0f145c680911a16121406e8c9301b2007c1db801d008a0c7c09f83bd075601b46fc80a30b0e37ec7078c172a1a20b2051cc9306e6574cb478dbb154a3b0c0a4406d875612141db946500d60dcc99895d31b7501ae00784c7037a02acb47952e80af210c984831f04e24814057404581220edc1e2801d008a0eac3884045878a015c814801f00da0edc00e92e1008a3c5c19c863707122a92022c3c5001e028c02b90290096007c0ac83b7003a519474880452c5241340358a4e80af01b41e28ce919d6007c0ac8091076e00741cf82db03e608a415d985d00ae556cc9c8e05019651c41848d9f0202023c13a8265209631f4c9586c509462162065c3c5076e0aec0f9806d003e007409f839f01ee032c55a83890a3d032e16d80b79e3e02dc1a480c5871218da05bca8d1bba1b0c05b4057876e0aec0f9806d003e056404883c5003a04fc1cf82db0cf6051c3a0805701ee0d2c2388a910d865f2c05bc23f246d015e11481f305b6015ca3883091c0a367c080808f04ca412cc9585e7247902c63268ab48147037405180471c0901b6036835b01220edc1e280978e220072036c091003e0edc1e2806d205229dc19c8f17003a5194748832114e901b61de8229076e0aec0f983c519da007c0ac8091003a04fc1cf800f14ee617410681d901623a4405b80c52ab664e40368096818b64cc59f40b7878a0ef43a595090ef902c619083c316522d44083810b250e1d041a14091803e0edc1e2801d027e0ef400782db04ba0c0c048835b016202ec04b8159018a02dc2c3806d1d220c84c4e888b103a04b205bc0dd02b2150400e839f09fa40a406583211d22519478b8339016e18dc5638acd12a24adc39a86910c7201e2065c35b04ba00741c588891076559a062c01d063e08741c5888b108a079a04bc01d1c0a0c7c1c5888b108a025ca5881cd3072383a05dc01d1f660c7c1c5888b108a025ca5881cd30723efa058c2f5076e109a051cfb301c6367a036c0dd0332071c912806c812f0c7c10e81e081230bd409f83b280db3814c9d8d9e808b3e0c702836d1d21007e1de83c5003e36dc07c800f1fba0edc00e813f0142011c70f80dd038e20e441d88251062206c0228f43012e0c0c14280c300da40ec0588eb7033206cc7c686f106d602449118132812f0ef41e280451e86003c7ee80a1003e36dc0238e1f01ba071c41d881b107220c4412880d012e440c0518f8d06d6) (ReplayFast.packedGroup 6 0xc1c182801b07b6002c00383d7004a00842a186f1033a068425840258df61bd43758445315601d42d9985331b50086435846f0df61bd437584450b6662aa003c00300360f6c181800f2bb2001c0c687110b61001e001800f2bb2002c00d801f07b60c0c17e8305060e001c2a18021006232ec01a8131019a18a41068024806b14547458cbc8063003c00d8307033a3a2c1ef40078006057437c86e9001e140caec800b00360f6c1818305142e001c2d98dd90d1a5decb5e400b860a006c27483db0006003c00f800b2bb200d40108030806b152c2a4811d2e2100c6001801b003e002c37e8303012d007e3ee932e8017003c00d83db06060bf4001801f001606745ec8cbb0de619ea012c06f028d002e00580218d3e175a00fc00b00360f6c2eb858f287d002e00d83db09d20c0c17e83050006003c2a58549023a1c843a99711041a057400586e90df215dc04a8021287e16b43eb943f09d2007c0d094af1a7a5dbc30389d10516017464083211d8e3992010c00f00360f6c0ce8a16803f4fd40ce93508037006c1f0801b003e008428297348043006c00f8303060e003c9c992de803f0c1418380030f161be40ae401b86060c141838003001e006c2d980210f1a1f74364801f02ba01d40218d0d037221f426a84b08043006c2d68021019a04c40128c550baa000c00795df019a00c41eb945102e500c617e8003001e0c14183815d0a56010cc2e81111ee9009600d85ad06060bf4001800f0baa00c437e80250a5500c60078303053100960fd8b2d003a05041c488568027320402d80130cf611c40ee81468043021c18381148037000c007801b02620334054801f8fba1b24206815c8037548cb5f80a880270d2c058400d929a0e144ad400380060084998807f010e58a400783b728ca006c00f83c5003a04fc00682f506060a141d9858b002613744f4803117dd00360018021266201fc043800f2c520edc00d822f078a0074388977b0f220eac184802505060034ae996e70299003600183b7001e0f140109629003a1c441d5800d10d500c61908c5e804b068427186f08043000ca32801b076e0f1400e800f03720a14388955b0ac1004e00683c5001e04fc1d9818d13a2408a006c13f076606342eb40038062006c012828506060bd412e800f078a007c76f822f076e007409f83bd006e2e340018ce1004236547018035011e02bc402881d1052522409e8e870a2e0034812801327c2399cb4f83f13079004e22a84f2801b012411297b31dce40443c9901880070124142825d2b0a20e4412884b001a011467f91a90006004c01c8517042e07f495b8613082210b42148dc6808b0ce401c400d90764c2441c8825015e003404791a92a76052201bc01b004a0a1c14283c5006e011407189bb190a0b1a022c3c500360094142800f006e38640329939006209f418082f5003e3b7c11783b7003a0ef467080211f024044125810d1d0e5a140688793014e12a49de4037b27200c400d8025050a0c0417a825d003e0f141de800f006e00846ca8f81021a582497c91a8806f00dc6c394e1007354ec6d24037ab0a20ec9848085015d00c600d8025050a097400783c5003e3b7c7858d8301c6071c41d9309015e582c0478ef3327237e2012c3c5006e00c401292e11bf100961e2800f006e3c2c0128d8301c6007c76f81c710764c2401c8f25042e012c01a92d9085a023c63e96b908d612e4c548f668073578400d40378036578400f8039042e089403280370062009400d83c5211e3694b739085008a383cac2808f10764c24b4a860520f901161e2801f0072085c0188225211e33dc00d822f01e60c24b8286e523a900e601b8031004a003c1e2801f1dbe006c11783b7003a00e46dd968f061236ac06c8101008e561441e8877008a0d3a023cedf067254ec6d2908501d6383a01cc037009200c4012800f078a007c76f801b045e0edc00e830700720ce4a9d8da5006a038cac292d9107610b440d807329123a640b59087087a110484296e7211d00e601b8031004a003c1e2801f1dbe00e45c6988f076e0f1400e8045818a29da01cc3070036587c2b040378062009400783c5003e3b7c00d83bd00424b8400783c50036007c01b82172bc23efa01bc00f078a365401a8b8d006e4044701808f0092006c00f83b7003a092c7438039204a011421e8437203214247fe4045806a1fd498496950c0a3ff201cc00f078a40446ca8e03171a00d400f83bd0c6610fcbd99231100a4ef4b5c85071ac100de024801b045e007c1db83c5003a0ef400781012dce0c24812822504963a1c1f09019277a11049184031801e0f1401282bf053e007c76f80311e1637e46c1808f325500c600783c5004a0afc15d83ab053e007c76f801b076e00741de80310042051a018c0310292051a018c14732560ce40478da4804b003c1e2801f1dbe0edc00e83bd004a00c414f83ab05820adc15d82bf008a052406e8039006e0ce4ba086a732563e140068199312a3a6201bc541001e3b7c7928f67042e32c406e81c7325620fc04696b5006e3d5a01ccedf008e32c401c4047867233dc01cd92b011a311a018c0250036007c1db83c5003a0ef40269611006254ec0a48039261e138a01cc0dd00720ce484295851076206ca448e9907c217bc8434039801e3d9c02985ed07c23dc473081a10642)))) (q (q (ReplayFast.packedGroup 6 0x17c17087b1043609ec04c84c10b8216f434880130dbe396c5618ac10b3e600a009d41d16022a0c1c8801280cf0e4c203822b07b901963ed805c80bf01740118019075a017c030c7c302f1017e01b80810e5a0eb434886ef283a09ec29f8ac311b62c2a02ec037316603d41d687d10ba60eb496d979300321ec404c859904f61cb429f8b0b15861cdc2ef40578d2623fa006c00d0cbd01362d9832880971bfc04c4049800e123a023c7dd2535011622d86c30f7224c493b85810e361c5c23c404382a659e201cc74d0f890096aef9285034e1084012403582ea0b62012c18501f9006601a857312be17fc01a8019007201140128b210fbe09ea012c5ff006a168c3d0891f252a009456c83ad1566095c22e858502ea472c54285510b2e2a72012c5ff006a168c3d0891f252a249c29192d3004a095c261871b00862a743688178808700d42ff8f550d2e010a012c3af158e19cc54e40198bfe00d42d18039008a012448f9295008e2c8400c8ae9264205d40128381075a4f240254025804a2b62025c3ad02f101262ff93970085011e1c085ff006a168c94a91a5118a2144960817506ba0e7c58a81a715b1011602485fe807300d42ff8b0300962c0c01c8ad90bfe00d40238b1d008a2aca023c03915b217fc01a85a3002247841cf8a9d19e22aca01ccb03007217fc01a804700972c84ac180498e622aca01cc5ff0d2e00e42c58ae8808f17fc01a85a3006e2c7446a8ab3016a1e7201cc0390bfd01162d1838508bd00d6022803509d650ac56c80490bfe011401a927502ea2c743968ac7062a01dc1ff8a84806b012458e8047006a2ba2022c04718d201240228b1c8093012434f8b0c809301245638b0d23c20044001839f0fb61d240238b0315b22a74030891b048a012c6e5800107ce0e041b0888311c6187c3318b14809717fc1da82a11565012656c8b210bfe2b1c4968ab2808f2c3434f8ac709e2011c3a6856503d616b4287940928ca3cb2023cca50bfe1d442e79435008e4e7c2898eb9163a1cb40bb80030b5a531c0c396cd2fc214b426993c30106512433e868b07760f1c02484f50c4901260ba85ff0ace040c076946306c62b62023c5cf075a1bba022c5ff18ba229400c8c488087006457440398032518a01ac5ff160600c6452827a80530f9c001815c80231f6c0084019805200642d991b903da02f4ab64019a72646e411981f10052102400c85f708c216cc28a8455128604a406084991abe636c0dd83930535006600c802900621a0c2fb4031881200c415340298052006401a93fb23724e4c119840908d61004b4f83cf0072198430980430ba219548b791531ca259c4609829680871d3c36682a6807346e49c9823303e210242ff845508a616cc24c81a5033206c4aad80ed197500d600c82bd079e00d4014c12f237207b401440378fb60eb400840358bfe00d45428389156500d65428ab30bfe1a6401a91b9272657845a682bd2832049c00c81df0e6200dc1a28493066100dea9281270c6600e402185d1162a17fc398869910fe42348b78927123e186430b88e3234a570c01b8c6e80871e4407a9509296d00e62ff87310d321e443b2887f09be2494433832f061a3054acd8c20806f17fc01b8c671dfa319201bd1b724d631da01ad41900324e4c31985ff01da00d456b8bdd186e2d7c61991b70e621c7201ac2bd2832049c00c93930c6646e40ef85ff0f0600d434c8241006e2fcc5fc8bff17d617ec35e91b708ba237a01bc699024e46e40ef8731061e13ea01ac5ff16962e2c5b98b7d0e620c3c19792f3236d00c62d989aa80330064015c79109d24e4c8dc86ad0b1615940ed401989d20062014c0c90bed00668dc9393081216cc356823308aa3b442b28567128601cc3a980c10d0e25a2009c7510faa1a1433c800b283a004c00c88e1245a068462840198062159c2b183dd052a08c405f807280271d443ea941d092e0064009802b00520bfc27480312f6e48b421284492d4100c62b3856306c9004e00587510faa125c00c868303da004c2b3839b05fe0c041b293eb269e1ffc2a94013873651b43a887d50cf2002ca0e854d2f6e04749168033083a4b8c304400ba51e081400d800b0d061ac4368946d0f62026400d859915b22a741228013004b0e1455940138f620264012944b293a004c57440258f62026413d941d162a17ec4938cfb15d25c644af8b0d0b4616cc88f401b81ea50e2009c59f0669002e3d8809902f21b4400d800b068a09eca0e80130f620264348892711da2fd4492889f0e5a3ac431a8b0115365f5c29f8b0a80431a44c15879f0b461c5200dc7b101321a441ee82db04f6133c47d87ef0017002c3968013a8da1662005c7b105220262003c0090006006c1ed80070026008401294b506f2002a012c003004a0574374801b001e140c003801f09d20c0c18385d70f1e22dc2d685aa804b004c07b84ca8043004c07b84cb00060574374800f0a06004c003801b003e0f6c181830728ca13a40dc81bd0b6616b4aa985110e42175c22185488027001c18283070006003c06680130086057c0ae86f9037206f42d988092d79004e0668305060e004c1eb8075000e000c181800f037206f42d99773013e00741bd87108027006c007828c8017000c00780f70996576400d801f07b60c0c17e8012800f0bf418393db001e) (q (ReplayFast.packedGroup 6 0x24e4293935d048e0c6a01dc03b156a01d404786b5002e2a940588aa70596217c2d3809881632a943a08075011e1ad400b808514ea471c9638aae810b0eac17a839107d6472c0c480ef01a501d600b8a8d00ea2aa4c91891f234a4a1c55240758f6250649c9863307f900ee00b8075000e02c454680850d2e1a645548a7525320e64553856b016e00ea058c085015f005c34b869901332aa4a2a8a74810b1cd400b872d009501d639a80170e5a015e348804b93c609ea022cc6b09760fdcc9085f88047171413d401781321e1431b80450c06012c1d180af0d6a015c233869300ea091400b862b0cee116c20d8396802f008c022804b002e015c04c86370e8202bc30183a324be24d447684672b3218cc03a8e7702ea021414f83b3126246ec2f2959508ca0e6435a86d705b624dc3f881e507ba071449c827a810b02143504075813218dc3a08045009602bc30183a324be24d4476805708ce566435a86d704461314349893123761794aca8933262222b418a80b106d201d433a82472b5611fc23e859f07ee50242aa856503161902058c0990c6e1d04022804b015e180c1d1925f126a23b402b84672b321ad436b82230c661314349893123761794aca88ad002e008c0ba992d26c618ac042c1e51cc61f9a02bc0990c6e1d04022804b015e180c1d1925f126246ec2f2959508ca16cca2a8151306618f2022c5e50c6e01142338057010a24cc44f80af0161021604c8741250e18f4129808504f6622c31540578c6e011423380570bca05fc04c8677251624cc44f8935116618ac35a802304f6175c22e84c1095e102c4db80b18a3e021eac7986880af0114aba8466808b1a7c022869301321ad423586370e82197c32e862b08b61a8433b84c5045a10c402b928b031e22b4476893708724d8cacc87f101ca242a03ac62b013219dc71b960e808b026431b80870c7a0e9c03a84650d3e11ac04c862b0d4219dc0224075813218dc043863d074e1d04be5893124ee24cc988893511660e44126827b013218f436185c50afa102c03a837d02ea583c0e840758c7a02bc28f863701321c9418b80750bca33343004087815e0eac0438393258643dc9d540af80b6005a015c63300f90066015801881571b541ff401f803e0062003c007003102a611e8018814f1b5414840a38daa05e204fd2e7003101260248018813b149400c4047808e006204dc5a50031025e0b68018812b095400c409182760062047cd9b0031023636a86d8811737c400c4087985e0062042d1ff0031020e3cd801880ff37fc00c407dad7a006203cd337003101d6c56801880e7601c00c406fb0fa0062036ccd1003101aec10801880d313dc00c4067a6c20062031d32500310186486801880bf190c00c405d8c92006202dc7e50031013e3648018806f1b1c00c40338d460062012c69d0031006e36a86d280271f7400c400f8e0e0062005c251001500061c988dd2bbe006c009800123960de41bd8a49001d00060cb8191133200043ad40138d3e0e4c00995df11ba0de40c2803306ee19fca11971a80270e4c1ee80130056006401b88dd2bbe1e443928319001e00942b08dbb2efe013c2ea971b0cfe0dec8f98771097e017402d8b53174d01763b884bf04c602cc5de807c809f577c46e8565009d00961c988dd0e4a0f7401580372bbe472c2c5830105fe01742b4804f31025194a9e8019004a4f7c5d38bc30c0a131403e405da8a204a413181730e4a1dfc13189731341006e009803707262374aef87910ed21dd43b981e507ae0d5c1ec977f0036003c02780a900ba472c0d0817c80bb349c8f9404f8bae354a00dc79106ee103caed40138726004ca11801b0039004e1c9815d0e4a1ca402783e3003a004c180801b8c7a2a341c48a7280270d540158013003200dc18492c50b162a8c00d863c809f0d5c0e580c70ef21a94c3d402b8726237400387e507c605740e581c90dee031c41a8463089e610c6b8837707ea003a012c69f0c7a004c00c8a990b462a3c54687411e4d006e54c8f131525004eae88aa30017006c00c800b0b2e004c1d680613165006e00c800b0b2e004c1c98037075a174c54f8025003617f432886470c4218d4c34891911da613c01585dc80372ff4348872d00362e745e38bc50c6a168c3ce87ef11962eaa00dca9b0982396c31a86bf0b46013c2c58b3307122e82009c3ad0726577c46e803701ea1f5437787d1283a006c0c28063002650743d88a9f01321cb4c158925113e017c02e40638d7e0014059405f9cb62a6a02ecb9d1ba25b52009c621175611ec5d9400f862e1722005c00b002601741e883ad11ba577c0078019000a017c0e181bd0a2a4a7407c818509120a744a2405f8b66002c1d6801300ba0f4402f8185075a004c02e83d12bbe00cc009805d07a20eb400595df01160064002840280bf003c8e58062801701a4097801900ba001400983d1075a577c00780f50faa002c3418189033a00cc045809b142d004e00c805d0026019c1d683d32bbe017c170829f01ea072ca2d80690faa5074377801b041e064c0cb8d810cca16d2034c3ad00d1019e1d68489239606440cb8005253901962de850b2525004e1d681d70032017c170829f0f62004c03480370102026413d93c30e5a172c8e5853f1501004e00c80650102019c009806980ba1f0c10240138032) (ReplayFast.packedGroup 6 0x22b4c36401b80322ae45668399001e005c56f801b15de51540618aa301126314030401b802e006434b85a7007a2a8c354946e801f0e640008019001e007434f8104801f09ec00c8acd00020e6400d81df1572005c3988029110a00b43ce8927115a23b401581e5001e016a015c001110a15cc00c801701ae020c05691cf005500b600b869700571334577402980322a8c55c801715be0224c62982d00b63c7a00dc1df04ba006455c80170e621e0c14f92c728aa2b7c0828aef002a007434b85a7272e249c49288ad11da219c0db8f15164a0d1c02d827b0d6e024c267400f802e09ec12f8d3f0aca3d02000c0010732006400b8acd15722c4c2d18a8b27ae249444f8867124e22b400080090702003c020801b164a06dcc3481df0c66005c307807d23720fdc36d96df15dd006e00c8017159a2ae4398830d1626168c9eb8325161224a43f8891f252a249c47688b31326265c3ab874d0aca006c033400f802e006458985a315722a2c9eb89290fe2264c48f9295124e23b44cb88b300020e044928867113e009400783e8804b00645668ab900b62c940db986903be00aa000c01700322c4c2d18ab9159a0004014805b164a00b454585a927ae249401282a2805b006455c802d15de2c4c4e8802f1226021a017c019002e13fc2c58104805b097400b80191626168c34b944b124e249448f88ad113e4a54708855f04f6274425d91cf00ca364cb0740298002006458983e900322ae400b85a3137e24a43f88993123e4a5449388ed132e22cc007c7570035000600c8b1315722b3418680170e6200045928e9f003a16a408287890b162bbca258927124a0c74456889f161261a4319800f098a5b7c1fb89dc801f001c041800f0936175c05c802f2bd5000600b8019000216a400e4001802e006458985a3157200d456f80290d2226fc49388ed0b162bbc262802d05b6000c17a86e10d720002016c0191626005c55c85a3137e249c45686910b162bbc2629363015a56b2014c019006a2b7c55c8acd061a001c019809500922a8c58d85d7017200a40458345073e492c016808301f601c42258062806b006455c82a1002d00b6319800e8047005c2d1872d04f6165c72d853f1535006e172827a80331ec401d80350046006438a853c8033006401d806900ae005c398801b14f21a6455d87410095006e00c803b0036008c0348057005a005c39887a1123e4694496827b0b8a1b043d98037000e1ec400b8a771d3e2f8402e805b00f22af2016c0170f6252ac02f8ad3125a00b202fc0170e621e8449487f1124e23b43a9827b0b8a611c69f805f0aaa18cc0f54057802e0064398802300d21e8402b892d00d652ac05580170d2209ec2e282a9157901ae00b802300321cc403487a1123e469400d803b0066012413d85c51bc23c74c30405784ba005c00c87310076015a034c03b002e006439886a707120e1402bc05714ce2b3a02bc099002d01361cc808f0d11008e011803b00ae013434440578046005c2d38019125a013455e4023802e00d401d801915aa24b4561401b806a00ec00b80190e6201ac39e801b0e22008c0398a808047005c00c803500d61cf400d803b0e22008c2d3806f00da0c3c398805700d205d403b804d14f501a600b85a700d229ec039c699009501b618794d300da2a64c3a8a9280df005c011803b00361c44035873d0d7600d400c873114f22b5434486992f124e7a011c03b00361c44035801700321cc43d0891f234a008c960406d802e1cc418794d300ee29ca00dc06b0e7a00d401d801700321cc43d8801b0e2a2b5418794d3153201b43d0891f234a2744960406da8aa1a8200dc06b0e7a00ec00b80190e621ec403685a70732006c1c2830f29a6501c1cf8057013e2a4c127806e80af005c1c2873d0e62015a00dc78f159e50b4bf5824f28aa122c00d806e80db01ac39e803b002e0064398802325820b9c49880070fde4e5ca2b8381070a15ac567406b8076006400b8ad7125a2b1201ac03b003200d413d405f802e381c0404035802e1cc4ac185a30d821f7c93e927b08ba1a9c1c28acf15a6024456d8035145100ee00c80170f621a7c01d827b13a2017c2d187df0712005c13d927d14f61cc41c98a770e8237246fe91ae80bf005c3988a810d320e244f18741158500ee01d869f158609ec00b85a324fa49ec0358abc80771a7c00b80190e621ec43a0827b13a21b043d9893312624c443f793970b161a8457282e72b062b8c04280a900e62a4c5738ccd15d5006601d80190d3e2aba00cc0190f623a7400b87b11eb62aa455293930e8218cc1fe864500be235426d403b80322a3401d80170f622a9c05280db00da1c542d185bf1eb6160c01a8aa880db005c01d80190f62036c0528aa7151a0e0403a806d0b4e2aa4047c24f048601ba03ac2450d86005c3c1870b0e1e1c4c3cb97cb126a24c447991bb08ae0a3c986406d802e047c4438a3b283e2ad4554805b00d9006601d87b1002e01d455880190e22515408f8887155204ac55a8f5b011e2aba04cc2ab04f5023e3c7874b0d9e16b448d97630c22495c08c856527f9006601d8381002e0eac9518aa502ea4b1c3a08aaf0b4616fc46191af0032235203ac03b002e17ec35d827b0b8a4b0449a89370fe201d405792c724fe2aba03ac8b30b8a0a7c00b8aa70e22515455485a719f6))) (q (ReplayFast.packedGroup 5 0x397a006c349061a005c396800d06be19a419188811226219c7088e5f1ec60caa006c349061a1cec0058017152229e443f89252622254c298833c8013002c3888017073e000c1d780090026007402083b50772003439d830d06923f7405080e9038e20ec40d800f14f221fc7b789252d8621ba007c349061a005c396835f06462204b6194a0801b005c55d8a772fd22a3a004c3af073e005c396800b3192249448f889f23ae0024c34830d12a618d41af8ad680132aecaca8a76800f005c55a8adb29022a7a002c00900020e640028007008e025c04e800f302100161cc801700122354000800b0d2200344938925123e23b40028019023e2aec00a827b0b2e34fc5478633301e4e4c55e4019913e02040058017069261a4bcc86330d52182c10c82a32a760e14bde400580120204002855f0ab215742aa8001002e235400689290fe2249c47688ad155a13a43a8800b1292253400b869107321e3435486ad04322aa454685a7098a1ae437082db05c6617c1b3804504f500160008017001223540068925113e02041cc8005154a1cec6f286330c6a1aa4aa681ef156208641039786801b005c00580a6800b0024040801707322354000800b000a2aec70889130fde26fc0268020800b005c3488001070a55e400e8927000a23b413d84c11a7e443c3198d3a8013000404d818300021f6c3a48779000200241cc800b0fb6026c006835700220efc001874923c21e340b1800f0032006cb0880bf034202340d982e910d62fa45b180530b721064086804300a9006e1cc82931eb218140288501111e56fa00cd6b10de1003e35780c30b6639ec99d400d8e921f6c3be40098002026c8f0800b04f61304289807b002e1f6c008800300821a441cc80ab003a5ac40068d4b22f200241c284f9151a2ab4554980f05c617042ab855b0b4e2344c2f85f48013005c000800b154e255c0268ad30e6214a2000c01700322ae40078a8b10fe247c8eb8927115a1a640008acd061a1e0c00d800907262b7c01f82412b2a05d41cf8b6b2da62bbc2d3827b08b231acbc583f71636557cb46867d2e91006e00b80191572003c545887f124a227c43389270b520004566830d002a0074012801b007e05d4014927515dd00a600c8001001e2a2c00b85a9157221fc4938015124a219c44f801d004a006c48f91d715be56541cf8acd061a15cc06b81e512521fc4476878f0e621e0c2d384c500520b6c1ee81c5039217d42fc977f0b72155428c891700722c22014c11304f5006e00b8783258e55d45518aef05c209e2007c00100322ae400b8399001e006c03f88852aea4b1434889bf15de000c493827b0526) (q (ReplayFast.packedGroup 3 0x2a1c5398a79318a026a001c3af00060e7c005801710fe247c8eb80072b2a026c3ed858d152100360058711156a29d404d91e10fb60044546801d05c20e0a004c0010016001438880170e5a00245528aa714ea361448f91d70ce6165c5464009802e1cb40028001001600240068abb14ee0c3c43f8077124a05d444f800f15824c5c319939300620d02007c00b003e028cbeb86cd0046016460f400d8002001400b800900161c4439d8015001a2a44007801f0146177cc5d400d801a005c1d08a730d3221fc17689250ab22a5c151801f0cf2028a00ac5970001003e00b872d001d00362cb800c801f29e4569887f27aa) (ReplayFast.packedGroup 0 0x40028009000600440408013009e009a001c00d0016005c1cf83af0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38248 : (runProg 6 (evenMask 217) (s38248,get4 s38248 0) p38248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h79 h90 h91 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s38248 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,Z7469,(R u1 Z4 1)⟩,⟨Z947,(R Z4472 u103 103),Z947,Z947⟩,⟨(R u114 Z1744 114),(R Z5410 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2598 114),Z6940,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z169 68),Z3593,Z7619,(R u68 Z169 68)⟩,⟨Z1108,(R (R Z4913 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨(R u117 Z2743 117),Z7077,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3830,Z7730,(R u68 Z379 68)⟩,⟨(R u96 Z1222 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2169 106),(R Z6489 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2907,Z7196,Z2907,Z2907⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4108 u15 15) u79 79),Z7840,(R (R Z623 u14 14) u15 15)⟩,⟨Z1500,Z5163,Z1500,Z1500⟩,⟨Z2316,Z6761,Z2316,Z2316⟩,⟨(R Z3104 u122 122),(R Z7306 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3418,Z7486,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4522 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z5484 u91 91),Z1805,Z1805⟩,⟨Z2645,Z6995,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z208 65),Z3642,(R Z7651 u64 64),(R u65 Z208 65)⟩,⟨Z1130,(R (R Z4935 u15 15) u79 79),Z1130,Z1130⟩,⟨Z1976,Z6152,Z1976,Z1976⟩,⟨(R u117 Z2782 117),Z7110,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3874,(R Z7765 u64 64),(R u65 Z428 65)⟩,⟨Z1300,(R (R Z5053 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2195,Z6548,Z2195,Z2195⟩,⟨(R u121 Z2935 121),Z7224,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4143,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1564,(R Z5200 u90 90),Z1564,Z1564⟩,⟨(R u48 Z2350 48),Z6808,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3181 u64 64),(R Z7394 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,(R Z7530 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4608,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z5655 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2691,(R Z7033 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u78 Z269 78),Z3730,(R Z7677 u64 64),(R u78 Z269 78)⟩,⟨Z1164,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1164,Z1164⟩,⟨(R u48 Z2038 48),Z6296,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2820 53),Z7142,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3938,Z7794,(R (R Z540 u79 79) u91 91)⟩,⟨Z1365,(R Z5076 u90 90),Z1365,Z1365⟩,⟨Z2230,Z6660,Z2230,Z2230⟩,⟨(R u57 Z3012 57),Z7246,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4224,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1639 96),Z5256,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u48 Z2406 48),(R Z6855 u64 64),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3244,Z7423,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3547,(R Z7577 u64 64),(R u4 Z150 4)⟩,⟨Z1081,Z4704,Z1081,Z1081⟩,⟨(R u117 Z1905 117),(R Z5730 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2717,(R Z7052 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z341 4),Z3787,Z7706,(R u4 Z341 4)⟩,⟨Z1186,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1186,Z1186⟩,⟨(R u57 Z2095 57),(R Z6348 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),(R Z7169 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4074 u15 15) u79 79),Z7824,(R u68 Z577 68)⟩,⟨Z1469,Z5112,Z1469,Z1469⟩,⟨(R Z2266 u42 42),Z6716,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3077 u64 64),Z7279,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z885,(R Z4308 u90 90),Z885,Z885⟩,⟨(R u96 Z1655 96),(R (R Z5352 u90 90) u103 103),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),Z6888,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u96 Z3303 96),Z7448,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,Z7474,(R u1 Z10 1)⟩,⟨Z966,Z4498,Z966,Z966⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5423 u91 91),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z6965,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z173 68),Z3599,Z7627,(R u68 Z173 68)⟩,⟨Z1116,(R (R Z4919 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1961,Z6061,Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z7082,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3837,(R Z7747 u64 64),(R u1 Z392 1)⟩,⟨Z1231,(R (R Z5028 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u106 Z2177 106),Z6500,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2911,Z7200,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4112 u15 15) u79 79),Z7844,(R u78 Z633 78)⟩,⟨Z1518,Z5171,Z1518,Z1518⟩,⟨Z2321,Z6781,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3425,(R Z7500 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4538 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1816 u103 103),(R Z5501 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2660 u113 113),Z7005,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),Z3651,(R Z7659 u64 64),(R u65 Z218 65)⟩,⟨Z1137,(R (R (R Z4940 u15 15) u79 79) u90 90),Z1137,Z1137⟩,⟨Z1986,Z6193,Z1986,Z1986⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7116,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3878,Z7776,(R (R Z462 u14 14) u42 42)⟩,⟨Z1310,(R Z5057 u90 90),Z1310,Z1310⟩,⟨Z2207,Z6557,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7230,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4158,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5208 u91 91),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u106 Z2379 106),Z6826,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3206 u122 122),Z7400,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,Z7555,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z4618,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),Z5683,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,Z7037,Z2697,Z2697⟩⟩,⟨⟨Z291,Z3738,Z7682,Z291⟩,⟨Z1172,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1172,Z1172⟩,⟨(R u48 Z2047 48),Z6309,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2834 117),(R Z7151 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z546,(R (R (R Z4057 u15 15) u79 79) u90 90),Z7805,Z546⟩,⟨Z1398,(R Z5083 u90 90),Z1398,Z1398⟩,⟨Z2236,Z6668,Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z7254,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4256 u90 90) u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1643 96),(R Z5266 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2413,Z6870,Z2413,Z2413⟩,⟨Z3256,Z7430,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3568,Z7586,(R u4 Z156 4)⟩,⟨Z1088,Z4722,Z1088,Z1088⟩,⟨(R Z1919 u103 103),Z5792,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2725 53),Z7065,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3797,Z7715,(R u4 Z351 4)⟩,⟨Z1198,(R (R Z4998 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6397 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2894,Z7173,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4078 u15 15) u79 79) u103 103),Z7828,(R u68 Z586 68)⟩,⟨Z1473,Z5130,Z1473,Z1473⟩,⟨Z2276,Z6733,Z2276,Z2276⟩,⟨Z3085,Z7284,Z3085,Z3085⟩⟩,⟨⟨Z891,(R Z4334 u91 91),Z891,Z891⟩,⟨Z1659,(R (R Z5365 u90 90) u103 103),Z1659,Z1659⟩,⟨(R u48 Z2465 48),(R Z6900 u64 64),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3317,Z7455,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,(R Z7478 u64 64),(R u1 Z14 1)⟩,⟨Z970,Z4504,Z970,Z970⟩,⟨Z1773,(R Z5452 u91 91),Z1773,Z1773⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z6976,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3609,Z7633,(R u1 Z180 1)⟩,⟨Z1121,(R (R Z4923 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1965,(R Z6099 u64 64),Z1965,Z1965⟩,⟨(R u53 Z2755 53),(R Z7094 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3858,Z7755,(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R (R Z5034 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6521,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2917 57),Z7205,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4116 u15 15) u79 79),Z7849,(R u78 Z679 78)⟩,⟨(R u96 Z1528 96),Z5188,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2334,Z6790,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7363,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,Z7509,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4546 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R Z5534 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2665 u113 113),Z7018,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z250 u14 14),Z3683,(R Z7666 u64 64),(R Z250 u14 14)⟩,⟨Z1153,(R (R (R Z4947 u15 15) u79 79) u90 90),Z1153,Z1153⟩,⟨Z1999,(R Z6232 u64 64),Z1999,Z1999⟩,⟨Z2806,Z7123,Z2806,Z2806⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3882,Z7783,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1314,Z5064,Z1314,Z1314⟩,⟨Z2216,(R Z6568 u64 64),Z2216,Z2216⟩,⟨(R u57 Z2953 57),Z7235,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4178,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1594,(R Z5217 u91 91),Z1594,Z1594⟩,⟨(R u78 Z2384 78),Z6833,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3211,Z7409,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3503,(R Z7563 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4636,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),Z5705,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2701,Z7043,Z2701,Z2701⟩⟩,⟨⟨(R Z328 u79 79),Z3758,Z7688,(R Z328 u79 79)⟩,⟨Z1177,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1177,Z1177⟩,⟨Z2072,Z6324,Z2072,Z2072⟩,⟨(R u117 Z2847 117),Z7159,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7814 u64 64),(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),(R Z5087 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2240,Z6677,Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z7262,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4266 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1647 96),(R (R Z5315 u90 90) u91 91),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6874,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3260,Z7435,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3577,(R Z7596 u64 64),(R u68 Z161 68)⟩,⟨Z1093,Z4732,Z1093,Z1093⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨(R u53 Z2731 53),Z7069,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3803,Z7720,(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z5003 u15 15) u79 79) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z6425,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2899,Z7185,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4090 u15 15) u79 79),(R Z7832 u64 64),(R u68 Z592 68)⟩,⟨Z1485,Z5136,Z1485,Z1485⟩,⟨(R Z2293 u112 112),Z6742,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3095,(R Z7289 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R Z911 u90 90),Z4376,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1698 65),(R Z5385 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6910,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3337,Z7459,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7482 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4512,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,(R Z5473 u91 91),Z1787,Z1787⟩,⟨Z2633,Z6986,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z192 1),Z3633,Z7641,(R u1 Z192 1)⟩,⟨Z1126,(R (R Z4929 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨(R u53 Z2762 53),(R Z7106 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3862,Z7759,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5049 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,(R Z6532 u64 64),Z2190,Z2190⟩,⟨(R u57 Z2922 57),Z7217,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4120 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5194 u90 90),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2345,Z6799,Z2345,Z2345⟩,⟨Z3177,Z7385,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3469,Z7520,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4552 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5564,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,(R Z7026 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z262 78),Z3719,Z7673,(R u78 Z262 78)⟩,⟨Z1158,(R (R (R Z4951 u15 15) u79 79) u90 90),Z1158,Z1158⟩,⟨Z2031,Z6272,Z2031,Z2031⟩,⟨(R u53 Z2810 53),Z7131,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3886,Z7788,(R Z515 u15 15)⟩,⟨Z1349,Z5071,Z1349,Z1349⟩,⟨Z2222,Z6620,Z2222,Z2222⟩,⟨(R u57 Z3002 57),Z7242,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4187,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1635 96),Z5227,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2401,Z6842,Z2401,Z2401⟩,⟨(R Z3235 u64 64),Z7414,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3538,Z7572,(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),Z4646,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5723 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2706 114),Z7048,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z334,Z3762,Z7699,Z334⟩,⟨Z1181,(R (R Z4975 u15 15) u79 79),Z1181,Z1181⟩,⟨(R (R Z2080 u103 103) u112 112),Z6340,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2875,Z7164,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4066 u15 15) u79 79),Z7819,(R u4 Z563 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5101 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u48 Z2248 48),(R Z6700 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3072,Z7272,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z851 65),(R Z4298 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1651 96),(R Z5328 u90 90),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6880 u64 64),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3295,Z7441,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3585,Z7603,(R u68 Z165 68)⟩,⟨Z1100,(R (R Z4907 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1942,Z5872,Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z7073,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3826,Z7724,(R u68 Z372 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2128 121),Z6453,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2903,Z7191,Z2903,Z2903⟩⟩,⟨⟨Z619,(R (R Z4104 u15 15) u79 79),(R Z7836 u64 64),Z619⟩,⟨Z1496,Z5157,Z1496,Z1496⟩,⟨Z2300,Z6750,Z2300,Z2300⟩,⟨(R Z3099 u122 122),Z7296,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z938,Z4412,Z938,Z938⟩,⟨(R Z1734 u42 42),(R Z5393 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6916 u64 64),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3353,Z7463,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z7471,(R u1 Z5 1)⟩,⟨Z950,Z4478,Z950,Z950⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z5413 u90 90),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u114 Z2599 114),(R Z6945 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z170 68),Z3594,Z7620,(R u68 Z170 68)⟩,⟨Z1113,(R (R Z4916 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1952,Z6020,Z1952,Z1952⟩,⟨(R u117 Z2744 117),Z7079,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,Z3831,(R Z7731 u64 64),Z384⟩,⟨(R u96 Z1223 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2171 106),(R Z6491 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2908,Z7197,Z2908,Z2908⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4109 u15 15) u79 79),(R Z7841 u64 64),(R Z624 u14 14)⟩,⟨Z1505,Z5164,Z1505,Z1505⟩,⟨Z2318,(R Z6763 u64 64),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7319 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R Z7487 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4524 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1813 u103 103),(R Z5485 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2649,(R Z7000 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3644,Z7654,(R u65 Z212 65)⟩,⟨Z1132,(R (R Z4936 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1981,Z6160,Z1981,Z1981⟩,⟨(R u117 Z2783 117),Z7112,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3875,Z7766,(R u65 Z430 65)⟩,⟨Z1302,(R (R Z5054 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2196,Z6549,Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z7225,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4146 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1566,(R Z5203 u90 90),Z1566,Z1566⟩,⟨(R u48 Z2351 48),Z6812,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3182 u64 64),(R Z7396 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,(R Z7538 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),Z4610,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),(R Z5658 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2693 114),Z7034,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u78 Z274 78),Z3733,Z7678,(R u78 Z274 78)⟩,⟨Z1165,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1165,Z1165⟩,⟨(R u48 Z2039 48),Z6300,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2821 53),Z7143,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4049 u15 15) u79 79),(R Z7795 u64 64),(R Z543 u91 91)⟩,⟨Z1367,(R (R Z5077 u90 90) u103 103),Z1367,Z1367⟩,⟨Z2233,Z6661,Z2233,Z2233⟩,⟨(R u57 Z3013 57),(R Z7247 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4238,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1640 96),Z5257,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u48 Z2407 48),Z6860,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3245,Z7425,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3548,Z7578,(R u4 Z152 4)⟩,⟨Z1082,Z4714,Z1082,Z1082⟩,⟨(R u117 Z1907 117),(R Z5731 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z7056,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3789,Z7708,(R u4 Z345 4)⟩,⟨Z1189,(R (R Z4993 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u57 Z2099 57),Z6361,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2891,Z7170,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4075 u15 15) u79 79),Z7825,(R u68 Z580 68)⟩,⟨Z1470,Z5114,Z1470,Z1470⟩,⟨(R u106 Z2270 106),Z6719,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3078 u64 64),Z7280,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z887 u50 50),(R Z4310 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1656 96),(R Z5355 u90 90),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2459 48),Z6890,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u96 Z3305 96),Z7449,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,Z7475,(R u1 Z11 1)⟩,⟨(R Z967 u91 91),Z4499,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z6967,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z174 68),Z3601,(R Z7629 u64 64),(R u68 Z174 68)⟩,⟨Z1117,(R (R Z4920 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1962,Z6077,Z1962,Z1962⟩,⟨(R u117 Z2751 117),Z7083,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3839,Z7748,(R u1 Z395 1)⟩,⟨Z1235,(R (R Z5031 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u106 Z2180 106),Z6508,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2914 57),(R Z7201 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4113 u15 15) u79 79),(R Z7845 u64 64),(R u78 Z634 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5183,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2322,Z6785,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7350,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3427,Z7501,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4540 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1817 u103 103),(R Z5508 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2661 u113 113),Z7006,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z219 65),Z3671,Z7661,(R u65 Z219 65)⟩,⟨Z1143,(R (R (R (R Z4941 u15 15) u79 79) u90 90) u103 103),Z1143,Z1143⟩,⟨Z1990,Z6196,Z1990,Z1990⟩,⟨(R u117 Z2787 117),(R Z7117 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3879,Z7779,(R Z464 u42 42)⟩,⟨Z1311,(R Z5058 u91 91),Z1311,Z1311⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7231,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u78 Z692 78),Z4171,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 Z1581 96),(R (R Z5211 u91 91) u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u106 Z2380 106),Z6827,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3207 u122 122),Z7402,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3498,(R Z7556 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),Z4620,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z5698,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2698,Z7038,Z2698,Z2698⟩⟩,⟨⟨(R Z302 u15 15),Z3739,(R Z7684 u64 64),(R Z302 u15 15)⟩,⟨Z1174,(R (R (R Z4964 u15 15) u79 79) u91 91),Z1174,Z1174⟩,⟨(R u48 Z2050 48),Z6312,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2836 117),Z7152,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4058 u15 15) u79 79) u90 90),(R Z7807 u64 64),(R u4 Z548 4)⟩,⟨Z1403,(R Z5084 u90 90),Z1403,Z1403⟩,⟨Z2237,(R Z6669 u64 64),Z2237,Z2237⟩,⟨(R u121 Z3027 121),(R Z7256 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4258 u90 90),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1644 96),Z5290,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2415,Z6871,Z2415,Z2415⟩,⟨Z3257,Z7431,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3570,(R Z7587 u64 64),(R u4 Z157 4)⟩,⟨Z1090,Z4724,Z1090,Z1090⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z7066,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,(R Z7717 u64 64),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R (R Z4999 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6399 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2895,Z7179,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4079 u15 15) u79 79) u103 103),(R Z7829 u64 64),(R u68 Z587 68)⟩,⟨Z1474,Z5133,Z1474,Z1474⟩,⟨Z2278,Z6734,Z2278,Z2278⟩,⟨Z3086,(R Z7286 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u114 Z894 114),(R Z4352 u91 91),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u1 Z1663 1),(R (R Z5369 u90 90) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2467 48),Z6902,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3319,Z7456,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,Z7479,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4506,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1776,(R (R Z5456 u91 91) u103 103),Z1776,Z1776⟩,⟨Z2613,Z6978,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z181 1),Z3613,Z7637,(R u1 Z181 1)⟩,⟨Z1123,(R (R Z4925 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1966,(R Z6100 u64 64),Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z7096,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3859,Z7756,(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R (R Z5035 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6524,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2918 57),Z7209,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4117 u15 15) u79 79),(R Z7850 u64 64),(R u78 Z680 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5190,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2336,Z6791,Z2336,Z2336⟩,⟨Z3158,Z7368,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3443,Z7510,(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4548 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),(R Z5538 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R Z7021 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z253 u14 14),Z3684,Z7667,(R Z253 u14 14)⟩,⟨Z1155,(R (R (R Z4948 u15 15) u79 79) u90 90),Z1155,Z1155⟩,⟨Z2000,Z6236,Z2000,Z2000⟩,⟨(R u53 Z2807 53),Z7124,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,Z3883,Z7784,Z493⟩,⟨Z1343,Z5065,Z1343,Z1343⟩,⟨Z2219,Z6592,Z2219,Z2219⟩,⟨Z2999,(R Z7237 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z696 78),Z4179,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5219 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6835,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3232 u64 64),(R Z7410 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R Z7565 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z4638,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),Z5707,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 Z2703 114),Z7044,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3759,Z7691,(R (R Z329 u79 79) u103 103)⟩,⟨Z1178,(R (R Z4970 u15 15) u79 79),Z1178,Z1178⟩,⟨(R (R Z2077 u103 103) u112 112),Z6328,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z2857 u103 103),Z7160,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z7816 u64 64),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),(R Z5088 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,⟨(R u121 Z3039 121),(R Z7264 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4268 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1648 96),(R (R Z5318 u90 90) u91 91),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6875,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3261,Z7436,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3581,Z7599,(R u68 Z162 68)⟩,⟨Z1094,(R (R Z4904 u15 15) u79 79),Z1094,Z1094⟩,⟨Z1935,Z5863,Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z7070,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3806,Z7721,(R u68 Z366 68)⟩,⟨Z1209,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z6428,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2900,(R Z7187 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z595,(R (R Z4092 u15 15) u79 79),Z7833,Z595⟩,⟨Z1487,(R Z5144 u103 103),Z1487,Z1487⟩,⟨Z2295,Z6745,Z2295,Z2295⟩,⟨Z3096,Z7290,Z3096,Z3096⟩⟩,⟨⟨Z917,(R Z4380 u103 103),Z917,Z917⟩,⟨(R u65 Z1700 65),(R Z5386 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6911,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3341,(R Z7460 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7483,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4518 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,(R Z5476 u91 91),Z1789,Z1789⟩,⟨Z2634,Z6988,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3635,(R Z7642 u64 64),(R u65 Z202 65)⟩,⟨Z1127,(R (R Z4932 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1973,Z6136,Z1973,Z1973⟩,⟨(R u53 Z2763 53),Z7107,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3866,Z7760,(R u65 Z422 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5050 u15 15) u79 79),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2191,Z6537,Z2191,Z2191⟩,⟨(R u57 Z2926 57),Z7220,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4122,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5196 u90 90),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2346,Z6800,Z2346,Z2346⟩,⟨Z3178,(R Z7387 u64 64),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3470,(R Z7521 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z4590,Z1018,Z1018⟩,⟨(R u4 Z1834 4),Z5584,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z7028,Z2684,Z2684⟩⟩,⟨⟨(R u78 Z263 78),Z3722,Z7674,(R u78 Z263 78)⟩,⟨Z1160,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1160,Z1160⟩,⟨(R u48 Z2032 48),Z6276,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2817 53),Z7134,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z517,(R (R Z3898 u15 15) u79 79),(R Z7790 u64 64),Z517⟩,⟨Z1358,Z5072,Z1358,Z1358⟩,⟨Z2224,Z6632,Z2224,Z2224⟩,⟨(R u57 Z3003 57),Z7243,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4210 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1636 96),Z5233,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u48 Z2402 48),Z6845,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3237,Z7417,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3540,Z7574,(R u4 Z145 4)⟩,⟨Z1070,Z4648,Z1070,Z1070⟩,⟨(R u53 Z1879 53),(R Z5724 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2707 114),Z7049,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3763,Z7701,(R u4 Z335 4)⟩,⟨Z1182,(R (R Z4976 u15 15) u79 79),Z1182,Z1182⟩,⟨(R (R Z2081 u103 103) u112 112),Z6344,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2878,(R Z7166 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4067 u15 15) u79 79),Z7820,(R u4 Z564 4)⟩,⟨Z1447,Z5103,Z1447,Z1447⟩,⟨(R u48 Z2249 48),Z6704,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3073 u64 64),Z7275,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4302 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1652 96),(R (R Z5329 u90 90) u103 103),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6882 u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u96 Z3297 96),Z7442,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3586,(R Z7604 u64 64),(R u68 Z166 68)⟩,⟨Z1101,(R (R Z4909 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1945,Z5914,Z1945,Z1945⟩,⟨(R u117 Z2739 117),Z7074,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3827,(R Z7726 u64 64),(R u68 Z373 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2163 106),Z6469,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2904,Z7193,Z2904,Z2904⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4105 u15 15) u79 79),Z7837,(R (R Z620 u14 14) u15 15)⟩,⟨Z1497,Z5160,Z1497,Z1497⟩,⟨Z2302,Z6752,Z2302,Z2302⟩,⟨(R Z3100 u122 122),Z7299,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z940,Z4414,Z940,Z940⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5395 u90 90),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z7466,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7472,(R u1 Z8 1)⟩,⟨Z956,Z4482,Z956,Z956⟩,⟨(R u114 Z1750 114),(R Z5416 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2602 114),(R Z6958 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u68 Z171 68),Z3595,(R Z7622 u64 64),(R u68 Z171 68)⟩,⟨Z1114,(R (R Z4917 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1954,(R Z6028 u64 64),Z1954,Z1954⟩,⟨(R u117 Z2745 117),Z7080,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3833,(R Z7732 u64 64),Z387⟩,⟨(R u96 Z1226 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2173 106),(R Z6492 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2909,Z7198,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4110 u15 15) u79 79),(R Z7842 u64 64),(R u78 Z631 78)⟩,⟨Z1507,Z5168,Z1507,Z1507⟩,⟨Z2319,Z6764,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7331 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3422,(R Z7488 u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4534 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1814 u103 103),(R Z5499 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2658,Z7002,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3647,Z7656,(R u65 Z213 65)⟩,⟨Z1134,(R (R (R (R Z4937 u15 15) u79 79) u90 90) u91 91),Z1134,Z1134⟩,⟨Z1982,(R Z6168 u64 64),Z1982,Z1982⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7114,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3876,(R Z7767 u64 64),(R u65 Z431 65)⟩,⟨Z1304,(R (R Z5055 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2198,Z6553,Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R Z7226 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4148 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1568,(R Z5206 u90 90),Z1568,Z1568⟩,⟨Z2356,(R Z6817 u64 64),Z2356,Z2356⟩,⟨Z3183,(R Z7397 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z7540,Z88⟩,⟨(R u53 Z1038 53),Z4612,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),(R Z5660 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2694 114),(R Z7035 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z277,Z3735,Z7679,Z277⟩,⟨Z1167,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1167,Z1167⟩,⟨(R u48 Z2044 48),Z6304,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2822 53),(R Z7144 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4054 u15 15) u79 79),(R Z7796 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨Z1394,(R Z5079 u90 90),Z1394,Z1394⟩,⟨Z2234,Z6663,Z2234,Z2234⟩,⟨(R u57 Z3014 57),Z7248,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z758,Z4246,Z758,Z758⟩,⟨(R u96 Z1641 96),(R Z5260 u103 103),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u48 Z2409 48),(R Z6862 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3246,Z7426,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3550,Z7582,(R u4 Z153 4)⟩,⟨Z1084,Z4716,Z1084,Z1084⟩,⟨(R u117 Z1914 117),(R Z5743 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z7061,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3793,Z7709,(R u4 Z346 4)⟩,⟨Z1192,(R (R Z4994 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u57 Z2100 57),Z6377,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2892,(R Z7171 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4076 u15 15) u79 79),(R Z7826 u64 64),(R u68 Z581 68)⟩,⟨Z1471,(R Z5127 u103 103),Z1471,Z1471⟩,⟨(R u106 Z2271 106),Z6725,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3083,Z7281,Z3083,Z3083⟩⟩,⟨⟨(R Z888 u50 50),(R Z4322 u91 91),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1657 96),(R Z5359 u90 90),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6895,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u96 Z3308 96),Z7450,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z7476,(R u1 Z12 1)⟩,⟨(R Z968 u91 91),Z4500,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1770,(R Z5430 u91 91),Z1770,Z1770⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6968,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z175,Z3603,(R Z7631 u64 64),Z175⟩,⟨Z1118,(R (R (R Z4921 u15 15) u79 79) u90 90),Z1118,Z1118⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7084,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R Z7753 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5032 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6512,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2915 57),Z7203,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4114 u15 15) u79 79),Z7846,(R u78 Z635 78)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5184,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2323,Z6787,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3428,Z7502,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4542 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,(R Z5521 u103 103),Z1818,Z1818⟩,⟨(R Z2662 u113 113),(R Z7008 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z228,Z3675,Z7664,Z228⟩,⟨Z1146,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1146,Z1146⟩,⟨Z1995,Z6212,Z1995,Z1995⟩,⟨(R u117 Z2788 117),Z7119,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3880,(R Z7781 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1312,Z5059,Z1312,Z1312⟩,⟨Z2210,Z6561,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7232,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4174,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1583 96),(R Z5213 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6828 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3208,Z7403,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3500,(R Z7560 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z4632,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z5703,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,Z7040,Z2699,Z2699⟩⟩,⟨⟨(R Z303 u15 15),Z3741,(R Z7686 u64 64),(R Z303 u15 15)⟩,⟨Z1175,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1175,Z1175⟩,⟨Z2053,Z6316,Z2053,Z2053⟩,⟨(R u117 Z2843 117),Z7155,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4059 u15 15) u79 79) u90 90),Z7809,(R u4 Z551 4)⟩,⟨Z1404,(R Z5085 u90 90),Z1404,Z1404⟩,⟨Z2238,(R Z6671 u64 64),Z2238,Z2238⟩,⟨(R u121 Z3028 121),Z7259,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z811,(R Z4259 u90 90),Z811,Z811⟩,⟨(R u96 Z1645 96),Z5305,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2418,Z6872,Z2418,Z2418⟩,⟨Z3258,Z7432,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3574,Z7588,(R u4 Z158 4)⟩,⟨Z1091,Z4726,Z1091,Z1091⟩,⟨Z1928,Z5795,Z1928,Z1928⟩,⟨(R u53 Z2728 53),(R Z7067 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3800,Z7718,(R u4 Z353 4)⟩,⟨Z1205,(R (R Z5000 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6400 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2897,Z7181,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7830,(R u68 Z589 68)⟩,⟨Z1476,Z5134,Z1476,Z1476⟩,⟨(R u106 Z2282 106),Z6736,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3087,Z7287,Z3087,Z3087⟩⟩,⟨⟨(R u114 Z897 114),(R Z4354 u91 91),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1689 65),(R (R Z5371 u90 90) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2469 48),Z6903,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3323,Z7457,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,Z7480,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4508,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1777,(R (R Z5460 u91 91) u103 103),Z1777,Z1777⟩,⟨Z2623,Z6979,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z182 1),Z3620,Z7639,(R u1 Z182 1)⟩,⟨Z1124,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1124,Z1124⟩,⟨Z1969,Z6112,Z1969,Z1969⟩,⟨(R u53 Z2757 53),Z7098,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3860,Z7757,(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5047 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6529 u64 64),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z2920 57),Z7212,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4118 u15 15) u79 79),(R Z7851 u64 64),(R u78 Z681 78)⟩,⟨(R u78 Z1534 78),Z5192,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2342,(R Z6792 u64 64),Z2342,Z2342⟩,⟨Z3175,(R Z7369 u64 64),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3445,(R Z7511 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4549 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R Z5539 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z7023,Z2671,Z2671⟩⟩,⟨⟨(R Z254 u14 14),Z3686,Z7670,(R Z254 u14 14)⟩,⟨Z1156,(R (R (R Z4949 u15 15) u79 79) u90 90),Z1156,Z1156⟩,⟨Z2001,Z6253,Z2001,Z2001⟩,⟨(R u53 Z2808 53),Z7125,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z503,Z3884,(R Z7786 u64 64),Z503⟩,⟨Z1346,Z5068,Z1346,Z1346⟩,⟨Z2220,(R Z6600 u64 64),Z2220,Z2220⟩,⟨(R u57 Z3000 57),Z7238,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4182,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1633 96),(R Z5220 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6836,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3233 u64 64),Z7411,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3531,(R Z7566 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z4640,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5717 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2704 114),Z7046,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3760,Z7694,(R (R Z332 u79 79) u103 103)⟩,⟨Z1179,(R (R Z4971 u15 15) u79 79),Z1179,Z1179⟩,⟨(R (R Z2078 u103 103) u112 112),Z6332,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2859,Z7161,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7817 u64 64),(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),(R Z5090 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z6692,Z2242,Z2242⟩,⟨(R Z3050 u91 91),Z7269,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4272 u90 90) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R (R Z5322 u90 90) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6877 u64 64),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3263,Z7438,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3582,Z7601,(R u68 Z163 68)⟩,⟨Z1096,(R (R (R Z4905 u15 15) u79 79) u90 90),Z1096,Z1096⟩,⟨Z1937,Z5864,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z7071,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3809,(R Z7722 u64 64),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),Z6440,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,Z7189,Z2901,Z2901⟩⟩,⟨⟨Z599,(R (R Z4101 u15 15) u79 79),Z7834,Z599⟩,⟨Z1490,(R Z5145 u103 103),Z1490,Z1490⟩,⟨Z2297,(R Z6747 u64 64),Z2297,Z2297⟩,⟨Z3097,(R Z7291 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z922,Z4388,Z922,Z922⟩,⟨(R Z1706 u113 113),(R Z5388 u90 90),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6914,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7484,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4520 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1793,(R Z5477 u91 91),Z1793,Z1793⟩,⟨Z2635,Z6989,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3637,Z7646,(R u65 Z206 65)⟩,⟨Z1128,(R (R Z4933 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1974,Z6144,Z1974,Z1974⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7108,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3868,(R Z7762 u64 64),(R u65 Z424 65)⟩,⟨Z1291,(R (R Z5051 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2193,Z6541,Z2193,Z2193⟩,⟨(R u57 Z2928 57),Z7221,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4128 u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1546 78),(R (R Z5197 u90 90) u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2347,Z6803,Z2347,Z2347⟩,⟨(R Z3179 u64 64),(R Z7391 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3471,Z7525,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4592,Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5586,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2689 u50 50),(R Z7030 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z264,Z3726,Z7675,Z264⟩,⟨Z1161,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1161,Z1161⟩,⟨Z2033,Z6284,Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R Z7136 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z3914 u91 91),Z7791,(R Z518 u15 15)⟩,⟨Z1363,(R (R Z5073 u90 90) u91 91),Z1363,Z1363⟩,⟨Z2225,Z6644,Z2225,Z2225⟩,⟨(R u57 Z3010 57),Z7244,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4212 u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1637 96),(R Z5247 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u48 Z2403 48),(R Z6847 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3242,Z7421,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3545,Z7575,(R u4 Z146 4)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R Z5728 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2709,Z7050,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z339 4),Z3784,Z7702,(R u4 Z339 4)⟩,⟨Z1183,(R (R Z4977 u15 15) u79 79),Z1183,Z1183⟩,⟨(R Z2082 u112 112),(R Z6345 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z2880 u64 64),Z7167,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4068 u15 15) u79 79),Z7821,(R u4 Z566 4)⟩,⟨Z1450,Z5107,Z1450,Z1450⟩,⟨(R u48 Z2259 48),(R Z6705 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z859 u113 113),(R Z4303 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1653 96),(R Z5336 u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2455 48),(R Z6883 u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨(R u96 Z3299 96),(R Z7443 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3589,(R Z7611 u64 64),(R u68 Z167 68)⟩,⟨Z1103,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1103,Z1103⟩,⟨Z1947,Z5972,Z1947,Z1947⟩,⟨(R u117 Z2740 117),Z7075,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3828,Z7727,(R u68 Z377 68)⟩,⟨(R u96 Z1217 96),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2164 106),Z6472,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2905,Z7194,Z2905,Z2905⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4106 u15 15) u79 79),Z7838,(R (R Z621 u14 14) u15 15)⟩,⟨Z1498,Z5161,Z1498,Z1498⟩,⟨Z2308,Z6757,Z2308,Z2308⟩,⟨(R Z3101 u122 122),Z7301,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z941,Z4416,Z941,Z941⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z5396 u90 90),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6934,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,(R Z7467 u64 64),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R Z7473 u64 64),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),Z4484,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5417 u90 90),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u114 Z2605 114),Z6964,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u68 Z172 68),Z3596,(R Z7626 u64 64),(R u68 Z172 68)⟩,⟨Z1115,(R (R Z4918 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1957,Z6044,Z1957,Z1957⟩,⟨(R u117 Z2749 117),(R Z7081 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3835,Z7738,(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),(R (R Z5027 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2175 106),Z6493,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2910,Z7199,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4111 u15 15) u79 79),Z7843,(R u78 Z632 78)⟩,⟨Z1509,Z5170,Z1509,Z1509⟩,⟨Z2320,(R Z6778 u64 64),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7337,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3424,Z7499,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4536 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R Z5500 u91 91),Z1815,Z1815⟩,⟨Z2659,Z7003,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3649,Z7657,(R u65 Z214 65)⟩,⟨Z1135,(R (R (R Z4938 u15 15) u79 79) u90 90),Z1135,Z1135⟩,⟨Z1984,Z6176,Z1984,Z1984⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7115,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z440,Z3877,(R Z7768 u64 64),Z440⟩,⟨Z1305,(R (R Z5056 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2204,Z6556,Z2204,Z2204⟩,⟨(R u121 Z2940 121),Z7227,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4154,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1571,(R Z5207 u90 90),Z1571,Z1571⟩,⟨(R u48 Z2362 48),Z6823,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3205 u122 122),Z7399,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3493,(R Z7551 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z4616,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R Z5661 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2696 114),(R Z7036 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z281,Z3737,(R Z7681 u64 64),Z281⟩,⟨Z1169,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1169,Z1169⟩,⟨Z2046,Z6308,Z2046,Z2046⟩,⟨(R u117 Z2833 117),Z7146,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4056 u15 15) u79 79),Z7801,(R (R Z545 u79 79) u91 91)⟩,⟨Z1396,(R Z5080 u90 90),Z1396,Z1396⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨(R u57 Z3015 57),Z7251,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4250,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1642 96),(R Z5263 u103 103),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2412,(R Z6868 u64 64),Z2412,Z2412⟩,⟨Z3247,Z7428,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,Z7584,(R u4 Z154 4)⟩,⟨Z1087,Z4718,Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R Z5749 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z7062,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3794,Z7713,(R u4 Z347 4)⟩,⟨Z1195,(R (R Z4997 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u57 Z2102 57),Z6392,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2893,(R Z7172 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4077 u15 15) u79 79) u103 103),Z7827,(R u68 Z583 68)⟩,⟨Z1472,Z5129,Z1472,Z1472⟩,⟨(R u106 Z2272 106),(R Z6730 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3084,(R Z7282 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4328 u91 91) u103 103),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 Z1658 96),(R Z5361 u90 90),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),Z6898,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R Z3311 u112 112),(R Z7452 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3384,Z7477,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z4502,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1771,(R Z5451 u91 91),Z1771,Z1771⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6970 u64 64),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z176 1),Z3606,(R Z7632 u64 64),(R u1 Z176 1)⟩,⟨Z1119,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1119,Z1119⟩,⟨Z1964,(R Z6097 u64 64),Z1964,Z1964⟩,⟨Z2753,Z7089,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z401 1),Z3854,Z7754,(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R (R Z5033 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6516,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2916 57),Z7204,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4115 u15 15) u79 79),(R Z7847 u64 64),(R Z651 u79 79)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5185,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2325,Z6789,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,Z7506,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4544 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5530,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2663 u113 113),(R Z7015 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R Z249 u14 14),Z3682,Z7665,(R Z249 u14 14)⟩,⟨Z1151,(R (R (R Z4944 u15 15) u79 79) u90 90),Z1151,Z1151⟩,⟨Z1998,Z6224,Z1998,Z1998⟩,⟨(R u117 Z2789 117),Z7122,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3881,Z7782,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1313,Z5061,Z1313,Z1313⟩,⟨Z2212,(R Z6565 u64 64),Z2212,Z2212⟩,⟨(R u57 Z2950 57),Z7234,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4175,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 Z1588 96),(R Z5214 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2383 78),Z6831,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3209 u122 122),Z7405,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,Z7561,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z4634,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z5704,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,Z7042,Z2700,Z2700⟩⟩,⟨⟨(R Z306 u15 15),Z3756,(R Z7687 u64 64),(R Z306 u15 15)⟩,⟨Z1176,(R (R Z4967 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2068,Z6320,Z2068,Z2068⟩,⟨(R u117 Z2845 117),(R Z7157 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4060 u15 15) u79 79) u90 90),Z7812,(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),(R Z5086 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,(R Z6672 u64 64),Z2239,Z2239⟩,⟨(R u121 Z3036 121),Z7261,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4265 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1646 96),Z5312,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2439,(R Z6873 u64 64),Z2439,Z2439⟩,⟨Z3259,(R Z7433 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3575,Z7595,(R u68 Z160 68)⟩,⟨Z1092,Z4730,Z1092,Z1092⟩,⟨Z1929,Z5813,Z1929,Z1929⟩,⟨(R u53 Z2729 53),Z7068,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3801,Z7719,(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R (R Z5001 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6409,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2898,Z7182,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4088 u15 15) u79 79),(R Z7831 u64 64),(R u68 Z590 68)⟩,⟨Z1479,Z5135,Z1479,Z1479⟩,⟨(R u106 Z2284 106),Z6740,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3088,Z7288,Z3088,Z3088⟩⟩,⟨⟨(R u114 Z903 114),(R Z4366 u91 91),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u65 Z1692 65),(R Z5382 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2472 48),Z6904,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3331,Z7458,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,Z7481,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4510,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,(R (R Z5462 u91 91) u103 103),Z1782,Z1782⟩,⟨Z2632,(R Z6981 u64 64),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z186 1),Z3632,Z7640,(R u1 Z186 1)⟩,⟨Z1125,(R (R Z4928 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1971,Z6129,Z1971,Z1971⟩,⟨(R u53 Z2761 53),Z7105,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R Z7758 u64 64),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5048 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z6531 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R Z7214 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4119 u15 15) u79 79),(R Z7852 u64 64),(R u78 Z682 78)⟩,⟨(R u78 Z1536 78),(R (R Z5193 u90 90) u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2344,Z6798,Z2344,Z2344⟩,⟨Z3176,Z7384,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3446,Z7516,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4550 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z5555,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2674,Z7024,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z256 78),Z3691,(R Z7672 u64 64),(R u78 Z256 78)⟩,⟨Z1157,(R (R (R Z4950 u15 15) u79 79) u90 90),Z1157,Z1157⟩,⟨Z2030,Z6256,Z2030,Z2030⟩,⟨(R u53 Z2809 53),(R Z7127 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3885,Z7787,(R Z514 u15 15)⟩,⟨Z1347,Z5070,Z1347,Z1347⟩,⟨Z2221,Z6608,Z2221,Z2221⟩,⟨(R u57 Z3001 57),Z7241,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4186,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1634 96),(R Z5221 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u78 Z2394 78),(R Z6838 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3234 u64 64),Z7412,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3534,Z7567,(R u4 Z143 4)⟩,⟨(R u117 Z1067 117),Z4644,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5721 u103 103),Z1871,Z1871⟩,⟨(R u114 Z2705 114),Z7047,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3761,(R Z7696 u64 64),(R (R Z333 u79 79) u103 103)⟩,⟨Z1180,(R (R Z4974 u15 15) u79 79),Z1180,Z1180⟩,⟨(R Z2079 u103 103),Z6336,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2871,(R Z7162 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4065 u15 15) u79 79),Z7818,(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),(R Z5099 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u48 Z2247 48),(R Z6697 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,(R Z7271 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z849 65),(R Z4284 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1650 96),(R (R Z5326 u90 90) u91 91),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6878,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R u96 Z3294 96),Z7439,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3583,Z7602,(R u68 Z164 68)⟩,⟨Z1098,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1098,Z1098⟩,⟨Z1939,Z5865,Z1939,Z1939⟩,⟨(R u53 Z2736 53),Z7072,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3823,Z7723,(R u68 Z371 68)⟩,⟨Z1212,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z6448 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2902,Z7190,Z2902,Z2902⟩⟩,⟨⟨Z618,(R (R Z4103 u15 15) u79 79),Z7835,Z618⟩,⟨Z1495,(R Z5146 u103 103),Z1495,Z1495⟩,⟨Z2299,Z6749,Z2299,Z2299⟩,⟨Z3098,(R Z7292 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z935,Z4408,Z935,Z935⟩,⟨Z1712,(R Z5389 u90 90),Z1712,Z1712⟩,⟨(R (R u48 Z2479 48) u64 64),Z6915,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3352,Z7462,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7485 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4521 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1799,(R Z5483 u91 91),Z1799,Z1799⟩,⟨Z2639,(R Z6991 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3641,Z7649,(R u65 Z207 65)⟩,⟨Z1129,(R (R Z4934 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨(R u117 Z2781 117),Z7109,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3873,Z7763,(R u65 Z427 65)⟩,⟨Z1299,(R (R Z5052 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2194,Z6545,Z2194,Z2194⟩,⟨(R u57 Z2929 57),Z7223,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4142,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1553,(R Z5199 u90 90),Z1553,Z1553⟩,⟨Z2348,(R Z6805 u64 64),Z2348,Z2348⟩,⟨(R Z3180 u64 64),Z7392,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3472,Z7528,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4604,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R Z5654 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2690 u50 50),Z7031,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u78 Z268 78),Z3729,Z7676,(R u78 Z268 78)⟩,⟨Z1163,(R (R (R (R Z4955 u15 15) u79 79) u91 91) u103 103),Z1163,Z1163⟩,⟨Z2036,(R Z6292 u64 64),Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z7139,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z523,(R Z3930 u103 103),(R Z7793 u64 64),Z523⟩,⟨Z1364,(R Z5074 u90 90),Z1364,Z1364⟩,⟨Z2228,Z6656,Z2228,Z2228⟩,⟨(R u57 Z3011 57),Z7245,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4218,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1638 96),Z5250,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u48 Z2404 48),Z6853,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3243,(R Z7422 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3546,Z7576,(R u4 Z147 4)⟩,⟨Z1079,Z4700,Z1079,Z1079⟩,⟨(R u117 Z1903 117),(R Z5729 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,Z7051,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z340 4),Z3786,(R Z7704 u64 64),(R u4 Z340 4)⟩,⟨Z1185,(R (R Z4978 u15 15) u79 79),Z1185,Z1185⟩,⟨Z2083,(R Z6347 u64 64),Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z7168,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4073 u15 15) u79 79),(R Z7822 u64 64),(R u68 Z574 68)⟩,⟨Z1455,Z5111,Z1455,Z1455⟩,⟨(R u48 Z2261 48),(R Z6708 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3075 u64 64),Z7278,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z864,(R Z4305 u90 90),Z864,Z864⟩,⟨(R u96 Z1654 96),(R Z5339 u90 90),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),Z6886,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3301,Z7447,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3591,(R Z7617 u64 64),(R u68 Z168 68)⟩,⟨Z1105,(R (R Z4912 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1948,Z5989,Z1948,Z1948⟩,⟨(R u117 Z2741 117),Z7076,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3829,(R Z7729 u64 64),(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2166 106),Z6484,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2906,Z7195,Z2906,Z2906⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4107 u15 15) u79 79),(R Z7839 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1499,Z5162,Z1499,Z1499⟩,⟨Z2313,Z6758,Z2313,Z2313⟩,⟨(R Z3102 u122 122),Z7305,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z944,(R Z4470 u103 103),Z944,Z944⟩,⟨(R u106 Z1743 106),(R Z5408 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6935,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,Z7468,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38248 ok38248)
