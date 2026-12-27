import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s34207 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 113262180548652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301325) (lf 139653009899604) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 999887087736193038) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 11677630469) (lf 1138699) (lf 1138699)) (node (lf 97318457376912) (lf 113261375291470) (lf 97318457376912) (lf 97318457376912)) (node (lf 8855446076609906966672) (lf 1022408384407977998) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510795824) (lf 84672461881366) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 126456320548966) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 126456320933990) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350227) (lf 15235022880) (lf 122610379350227) (lf 122610379350227)) (node (lf 15638143161) (lf 7674674284960909033504) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805747853) (lf 1135026961925505114) (lf 10805747853) (lf 10805747853)) (node (lf 118211393151171) (lf 1135032462906196068) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890961617) (lf 15235481688) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260709) (lf 999902483717783608) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1008919572671741996) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300559) (lf 8412724223781565628506) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958115) (lf 8117504219226196017166) (lf 1958115) (lf 1958115))) (node (node (lf 42334217707533) (lf 17047076997) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550824083) (lf 1080983769014206554) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1022418280415428628) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 8117414151631694954518) (lf 679987) (lf 679987))) (node (node (lf 118209782161559) (lf 1026932874152804428) (lf 118209782161559) (lf 118209782161559)) (node (lf 139100906021045) (lf 138550679928916) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 1022425978204897318) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 8117540257918819696672) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214813719) (lf 1035953267681312868) (lf 2214813719) (lf 2214813719)) (node (lf 7047094345) (lf 1135019264605585484) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8117540273311982485564) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 98965106622469) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 1135030259721961516) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125265038) (lf 9298240000213807661152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693645) (lf 6493974571253223391252) (lf 7315693645) (lf 7315693645))) (node (node (lf 927837190414786694) (lf 1135006071204577332) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447573) (lf 918836590645182516) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 1022425977131155478) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 14899396630) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 1135020364855738446) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 139654889652348) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 1022431476971077688) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227907) (lf 107763145932836) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 139654889267324) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 1144037464345411660) (lf 6107553867) (lf 6107553867)) (node (lf 57731273252903) (lf 87970325725196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490127) (lf 118760409858116) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79791760605869320014184452) (lf 119852807585797) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 12483674196) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 1022418279878557708) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 103364025614356) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 138550680019068) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 1144027567130001460) (lf 100617327796375) (lf 100617327796375)) (node (lf 103971162662587912732344344) (lf 124809469181978) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089207) (lf 118757591285786) (lf 2089207) (lf 2089207))) (node (node (lf 12550627475) (lf 131950455947348) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 131953878499412) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1022431477910601798) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 999900284157624368) (lf 3326221) (lf 3326221))) (node (node (lf 55528894341157) (lf 927840484519739436) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140365) (lf 1144052857642647630) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243913) (lf 14899314700) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342681) (lf 999920077514702928) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 123157785346092) (lf 100617059360931) (lf 100617059360931)) (node (lf 130306960629901) (lf 139653412601940) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 91268994875406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812062219) (lf 119858445475930) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026295952) (lf 1080977171944439886) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839167571) (lf 1022431474152505358) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 6936696430122569564182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 17047175173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 981896881167351884) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 1022418281489170468) (lf 122610245001371) (lf 122610245001371)) (node (lf 1108019664322756792) (lf 999902482107170848) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14832377997) (lf 1026943869403299936) (lf 14832377997) (lf 14832377997)) (node (lf 8486466154191170060422) (lf 139654084378736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 15235514460) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 114361557975096) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 119852807913516) (lf 7046897705) (lf 7046897705)) (node (lf 131406606508239) (lf 1144037465284935770) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859787) (lf 999917874062229518) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270128132100) (lf 927840488345157684) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538930286629) (lf 1080987067549089888) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 1022435872601735188) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8117450180428713984022) (lf 2007267) (lf 2007267))) (node (node (lf 7896026202252887867526) (lf 1080976069815566412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499761) (lf 1026940574022533210) (lf 499761) (lf 499761)) (node (lf 68725718556749) (lf 15235072038) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852565098911132447113276) (lf 8560280130087163756576) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270359) (lf 139653278638180) (lf 270359) (lf 270359)) (node (lf 14564270279) (lf 8486466156383682871372) (lf 14564270279) (lf 14564270279)) (node (lf 107598382910851810972958756) (lf 81373255860236) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211591) (lf 8560280145480326545468) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 119855827861509) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 139654083772460) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 1144046262049177700) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 7969714097152671875092) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 139650057429044) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 1026922981702271028) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 124809469149206) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566549) (lf 8117288053041151606810) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 139651802259534) (lf 12416393367) (lf 12416393367)) (node (lf 14161600707) (lf 981896881435787340) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862871) (lf 1022424880169648188) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 8117540260117842952228) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 113261375242284) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1144046260438564940) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288167) (lf 999900281741705228) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342673) (lf 127556503011396) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646727) (lf 131950455947308) (lf 1646727) (lf 1646727)) (node (lf 792729753094504590) (lf 125356809240676) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085573265) (lf 1022431474018287628) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 999907978860085268) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 112162669387852) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277846) (lf 1144031965176578100) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101272279) (lf 1022407286104293408) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 14899429402) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698373275) (lf 17046757460) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 1008923976758198358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332287299617) (lf 1044959921408114758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 8117414165925346115632) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044227608580) (lf 139650056749100) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 100344827885064449117683724) (lf 1135024762163740756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 5903633721598635327502) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473755) (lf 127557308317776) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 8486322021408760414342) (lf 17047175212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898132620) (lf 1144034166481567830) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 101164599672846) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 125356003614820) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 131953073193044) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1044959917650018318) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587536) (lf 87970996813846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981044251920580612) (lf 927853682484691020) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224218816401005428890) (lf 139651668426828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1022431475628900388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 8117450185926272122912) (lf 1024123) (lf 1024123))) (node (node (lf 14832607381) (lf 1135030260326170720) (lf 14832607381) (lf 14832607381)) (node (lf 4899528773) (lf 8412643151291691417676) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976446263456) (lf 2056414) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424565) (lf 7969876248729490063420) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3391869) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 17046339628) (lf 15637749927) (lf 15637749927)) (node (lf 113813078204559) (lf 1144040763819868250) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 1044957168870948878) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 963869282075574277) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025196665124454420) (lf 139653278974052) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 15234924564) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 108861718052886) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 113255335444485) (lf 1677910037) (lf 1677910037)) (node (lf 401441) (lf 1080987068085960800) (lf 401441) (lf 401441)) (node (lf 139103053766861) (lf 1022425978875985968) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054572732) (lf 91270471270436) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221199) (lf 1135033558995271782) (lf 221199) (lf 221199)) (node (lf 15638012101) (lf 8412697194487219961932) (lf 15638012101) (lf 15638012101)) (node (lf 128108474179749) (lf 82472767504396) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 7674737355146901635140) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 11678031916) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 981883686490947636) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395921) (lf 1022395190134030348) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980484325) (lf 8117306064141126238228) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 12214501381) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 7600977391653600460852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 16845553686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 8117360110635189665818) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 119855827861588) (lf 14563877013) (lf 14563877013)) (node (lf 55531042021443) (lf 1135019268766662732) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 1022438074309378108) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260681) (lf 8117360117232259432486) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 123156980039724) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 139651801841742) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 999906878811570188) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490133) (lf 999917877820325958) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646725) (lf 17046757420) (lf 1646725) (lf 1646725)) (node (lf 1071953480082833550) (lf 17047175342) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132506252353741) (lf 1044959917515800588) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718383) (lf 8117540251321749930004) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 12483354708) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1144037462734798900) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1022420480244023328) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 7674584212968361459744) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894363) (lf 1135024762902249558) (lf 12684894363) (lf 12684894363)) (node (lf 56630687948871) (lf 1008926175781453914) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401323032608) (lf 1022438075651555408) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326229) (lf 108863462883376) (lf 3326229) (lf 3326229))) (node (node (lf 125906229469349) (lf 12214501420) (lf 125906229469349) (lf 125906229469349)) (node (lf 121510062301387) (lf 1035947767908483156) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638257893) (lf 82472901722126) (lf 15638257893) (lf 15638257893)) (node (lf 3375457) (lf 1044957174105440348) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 1008918473160097836) (lf 3288670247) (lf 3288670247)) (node (lf 44535523106831) (lf 8486529212276024311894) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 999906878945787918) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 131953073381488) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 1080981569990950998) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1022405086275698708) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367650955440) (lf 7305703369191469744150) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 810731505810817156) (lf 963882479503720524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107765) (lf 119858981978196) (lf 8389107765) (lf 8389107765)) (node (lf 53332555817037) (lf 15235055652) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056411) (lf 108862389141536) (lf 2056411) (lf 2056411))) (node (node (lf 990895282853200020) (lf 139653009899527) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5436416069) (lf 1008918473160163404) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 6493893502061884063756) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 108864268189756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 1080983764853276716) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125297862) (lf 8855464099248444571744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389533805) (lf 6789077440436839301140) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198697611) (lf 1026919677798285319) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716973740181) (lf 139654889586812) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 1022407285433204758) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 999917874599100438) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 1008919575289135182) (lf 2214797333) (lf 2214797333)) (node (lf 3825606689) (lf 1135032462637760612) (lf 3825606689) (lf 3825606689)) (node (lf 15101305037) (lf 124809469362224) (lf 15101305037) (lf 15101305037)) (node (lf 140204511772910) (lf 8117396144929766834212) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 6509830169) (lf 139654083944560) (lf 6509830169) (lf 6509830169)) (node (lf 8560262142083443769540) (lf 8412724216084984234060) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8707908163813707907236) (lf 6789122472035066576908) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490125) (lf 108864805060676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335889) (lf 112155286667269) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 138550680338556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298454544) (lf 1022405085738827788) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 7231970434992514236436) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 125356540198919) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 8265060178308352278580) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1022420479841370138) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 103364428267546) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 125353386082388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681079912863791333380) (lf 1026933977221201998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621479638) (lf 1022431477776384068) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195149) (lf 107763280150566) (lf 3195149) (lf 3195149))) (node (node (lf 29140078338083) (lf 17047076908) (lf 29140078338083) (lf 29140078338083)) (node (lf 8043708269824413548682) (lf 1144037464479629390) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 114358605185036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178841) (lf 14899789894) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384601) (lf 12483674247) (lf 1384601) (lf 1384601)) (node (lf 7583703085) (lf 981896880630480972) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353681) (lf 1022399588314824718) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 14899380244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 119859250782298) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 1144040761269731380) (lf 12416639157) (lf 12416639157)) (node (lf 12765696388745191374874) (lf 1022435873407041568) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16577667257) (lf 7674638256163890004000) (lf 16577667257) (lf 16577667257))) (node (node (lf 14832328853) (lf 1026940570734198874) (lf 14832328853) (lf 14832328853)) (node (lf 113812943986883) (lf 139652607983706) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025212065) (lf 16846028880) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 14899609648) (lf 3326231) (lf 3326231))) (node (node (lf 1026919682161262724) (lf 125356540198956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 1026943867054456916) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257833) (lf 84671925010446) (lf 15638257833) (lf 15638257833)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3506533) (lf 90119) (lf 90119)) (node (lf 1324114368224616454) (lf 12482936876) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 130306155323533) (lf 1135032458745249876) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 87970459942926) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 11678048340) (lf 1006739467) (lf 1006739467)) (node (lf 131953275027624) (lf 963883581632593998) (lf 131953275027624) (lf 131953275027624)) (node (lf 8855446076609906933904) (lf 1022413881966198798) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074449) (lf 6051252714582900473878) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 131953878499333) (lf 14161207443) (lf 14161207443)) (node (lf 833265998702641304) (lf 17047175350) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610379350171) (lf 16845635616) (lf 122610379350171) (lf 122610379350171)) (node (lf 135256306680024) (lf 999900283083882528) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12684894357) (lf 139652607197189) (lf 12684894357) (lf 12684894357)) (node (lf 127008023109831) (lf 139653279072356) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961569) (lf 16846094424) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309861) (lf 103366441533496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1080977167783411756) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945543) (lf 8486511200076538052698) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056431) (lf 999913476015652878) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 17047076999) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6863008549520194945170) (lf 1135026964542750810) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995510293) (lf 1022420479438716948) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 999902481436082198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782145171) (lf 1035940071326973957) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091067) (lf 17047142484) (lf 16980091067) (lf 16980091067)) (node (lf 53332555767885) (lf 1022435873809694758) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020088513050675347516) (lf 999917875270189088) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813711) (lf 1080989262411497477) (lf 2214813711) (lf 2214813711)) (node (lf 7047159881) (lf 139651667624012) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 999917877149237308) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 12214919173) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 139653009899564) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 1144046261780742240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693613) (lf 6789122476433113088020) (lf 7315693613) (lf 7315693613))) (node (node (lf 927837190347636870) (lf 139650056749061) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973625493) (lf 102266661666868) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 1022431474689376278) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 127553416003606) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5973155865) (lf 139651801792517) (lf 5973155865) (lf 5973155865)) (node (lf 13624713411) (lf 927853685907243084) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 1022438074040942648) (lf 123710025195727) (lf 123710025195727)) (node (lf 3416479) (lf 8117459195324550135844) (lf 3416479) (lf 3416479))) (node (node (lf 123156108083344) (lf 12215238700) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107521091) (lf 1144039663368699980) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798918) (lf 7674638245168773726220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 999920076709396548) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187975) (lf 125351036813317) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 117660227846230) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 1022420478901846028) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 8117450179329202356244) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715085) (lf 17047142533) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 1026919677798547508) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 1044959918455324698) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023655) (lf 999920073890824218) (lf 2023655) (lf 2023655))) (node (node (lf 14698111123) (lf 138547525812308) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 138550948364372) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800657) (lf 1022435875957178438) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162383) (lf 8560118009296671146032) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 98961684070444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 981902372551442516) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243881) (lf 999880490666328078) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359067) (lf 8560280156475442823248) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 125356808634412) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132676) (lf 1135039055815114836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 8117360104038119899150) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 123156980342880) (lf 9597722763) (lf 9597722763)) (node (lf 131953274978448) (lf 117659421818964) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107603027) (lf 1022435872199081998) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 7969714098252183502870) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 17047175301) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450858) (lf 1008918478931624012) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224371956933029675210) (lf 1022420480512458788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 135255501242552) (lf 103364830920736) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14832607393) (lf 1035951066443415557) (lf 14832607393) (lf 14832607393)) (node (lf 8486466157489772093574) (lf 139654889685116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8302034753247350751392) (lf 16846127196) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 118759604551736) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 123151745450028) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945487) (lf 8855464095949909688410) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859755) (lf 118756785979406) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 98961684070405) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286613) (lf 1135030263077634144) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 1022438071625023508) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 107762206408726) (lf 2007251) (lf 2007251))) (node (node (lf 963870386017198214) (lf 1135019265344110668) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499745) (lf 1135026965079621722) (lf 499745) (lf 499745)) (node (lf 123709890977997) (lf 16845684774) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020088509751603462204) (lf 120957017227296) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 270351) (lf 139653278654564) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 9298122895628379537484) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076771388835266596) (lf 7231799293808627335180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 120958896275516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171591) (lf 126452897726469) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 139654889177132) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 1144052859119042660) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 8117288049742616723476) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 12483739783) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 1080966177230815284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 138003608682518) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 999887088541499418) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 117653516222469) (lf 14563877015) (lf 14563877015)) (node (lf 14161633475) (lf 1008918479200059468) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862863) (lf 1022425979681292348) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 999920074561912868) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 11677630508) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1144052857508429900) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 8117414146134136815628) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 999913479773749318) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1187973) (lf 17046011909) (lf 1187973) (lf 1187973)) (node (lf 1071953480082866342) (lf 126456320868454) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132505178595473) (lf 1022435872064864268) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 113262180548613) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 8855419039062914973748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 1022408385615937568) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 127553684439066) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983751221386) (lf 981902372551442437) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878448541828) (lf 1080981570796257366) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401323098192) (lf 15235334214) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227925) (lf 999902483180912688) (lf 3227925) (lf 3227925))) (node (node (lf 99517145063587) (lf 12483739692) (lf 99517145063587) (lf 99517145063587)) (node (lf 100344827939107644646129676) (lf 139652338729044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960348811304) (lf 6493929531958414721038) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490139) (lf 999920078051573848) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447494) (lf 927853678659469356) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8707854107422429315212) (lf 8412724221582542372950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 614443) (lf 8117414147233648443406) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 126455514972165) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 138550143058004) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 15234875406) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 8117306065240637866006) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981059645284720644) (lf 112155823800325) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1126002723126591642) (lf 981897980678979662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 1022435873675477028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 107762877497376) (lf 1007707) (lf 1007707))) (node (node (lf 14832607373) (lf 1135030260460388448) (lf 14832607373) (lf 14832607373)) (node (lf 5436416071) (lf 1144027568740614220) (lf 5436416071) (lf 5436416071)) (node (lf 1013430876934635680) (lf 15571116136) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277113) (lf 8117450201319434911804) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 981902372551442476) (lf 11879653541) (lf 11879653541)) (node (lf 122609439694991) (lf 9298239996915272777818) (lf 122609439694991) (lf 122609439694991)) (node (lf 9224444023323630321834) (lf 14899331086) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 963869285364187188) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1080990366083973222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 16845537300) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 8117504223624242528278) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 113258758045774) (lf 2214797335) (lf 2214797335)) (node (lf 4094107697) (lf 139653010604128) (lf 4094107697) (lf 4094107697)) (node (lf 14832853197) (lf 1022431476434206768) (lf 14832853197) (lf 14832853197)) (node (lf 1139548160517701820) (lf 6936768495413189017636) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 188431) (lf 139653412855910) (lf 188431) (lf 188431)) (node (lf 14564335817) (lf 8855419052257054507084) (lf 14564335817) (lf 14564335817)) (node (lf 130307497435301) (lf 8117261023746805940236) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375437) (lf 8117459212916736180292) (lf 3375437) (lf 3375437)))) (node (node (node (lf 139271) (lf 11678048300) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 139650057748532) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 1022398488668962828) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676941) (lf 96766955749396) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 12214919252) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 918833285667848244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1022405086678351898) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 96767358402586) (lf 2072821) (lf 2072821))) (node (node (lf 12416458905) (lf 123154362794068) (lf 12416458905) (lf 12416458905)) (node (lf 55531042054213) (lf 139651668459596) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579599) (lf 15235252284) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293449) (lf 96768163708966) (lf 3293449) (lf 3293449))) (node (node (lf 12013887651) (lf 125356003328044) (lf 12013887651) (lf 12013887651)) (node (lf 13893197963) (lf 1144034165944696910) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266394278) (lf 107761535320076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 118760544075846) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 98967724531764) (lf 1253521) (lf 1253521)) (node (lf 1071952929991475342) (lf 927853685101936716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556881) (lf 15234859020) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040714415) (lf 118757188632596) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 117660227125253) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 8855464075059188760628) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905540248) (lf 1022424878290599968) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577650871) (lf 8117306070738196004896) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832378011) (lf 139652339130454) (lf 14832378011) (lf 14832378011)) (node (lf 98530627489893313900199942) (lf 1026940574290968666) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944727638820388896) (lf 124809469624400) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162391) (lf 114361021104176) (lf 3162391) (lf 3162391))) (node (node (lf 810740302977712260) (lf 117659958689836) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082829) (lf 1080983764853276756) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 6493947546356924235790) (lf 16175145191) (lf 16175145191)) (node (lf 3408225) (lf 14899970140) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 1080976068271767596) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758551622) (lf 1144039664039788630) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056429) (lf 107761669537806) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 138550143057925) (lf 13624369291) (lf 13624369291)) (node (lf 12282388643) (lf 1135024765519495254) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 1022407285298987028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085497268139327664) (lf 8117360108436166410262) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237015) (lf 981896878013235276) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 125356540198996) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057755) (lf 16845668388) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056379) (lf 8117504229121800667168) (lf 2056379) (lf 2056379))) (node (node (lf 990895282853200012) (lf 139653010219104) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5973286981) (lf 1026932871938080844) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 7674485122781442850828) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 8117504244514963456060) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 1135026961187029036) (lf 15637815465) (lf 15637815465)) (node (lf 8191291231262545068174) (lf 1144039664710877280) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194637) (lf 7969669061156398088212) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 1035926877187244037) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996995749) (lf 100067638411316) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 1022408384944848918) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 999920073622388758) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 1026933971449659397) (lf 3825410069) (lf 3825410069)) (node (lf 1441184869865881632) (lf 139653279039588) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16980386013) (lf 15235153968) (lf 16980386013) (lf 16980386013)) (node (lf 140204511772894) (lf 8117414159328276348964) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 270353) (lf 139654083960944) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 9003056068993060733092) (lf 7231844329804901122060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539277) (lf 999913479639531588) (lf 3539277) (lf 3539277)))) (node (node (node (lf 598033) (lf 113254932512773) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 17047142574) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461164236816) (lf 1022407284762116108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 7969840197942238478356) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 126456051843077) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 8486421107193269551156) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1022431474957811738) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 8117504225823265783834) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 126450682986501) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 1080977172749746254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144037465621479630) (lf 1044959921273897028) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244301) (lf 114360350015526) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 100067638149164) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1144039663502917710) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841)) (node (lf 3211609) (lf 127556637229126) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646745) (lf 112161864065100) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 1008918478394753100) (lf 7583703057) (lf 7583703057)) (node (lf 8855446076609906966728) (lf 1022401787338113038) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992464) (lf 6493947550754970746902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 123157785665632) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 1144046258827952180) (lf 12416639145) (lf 12416639145)) (node (lf 12765696388745191309338) (lf 1022438072430329888) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16443580633) (lf 8117360113933724549152) (lf 16443580633) (lf 16443580633))) (node (node (lf 12684845197) (lf 1026940570868416602) (lf 12684845197) (lf 12684845197)) (node (lf 118211393167559) (lf 1080987068354396256) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025179345) (lf 1022438076188426328) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 127555160834096) (lf 3178789) (lf 3178789))) (node (node (lf 1026919682362613892) (lf 131953610063916) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 130306155323589) (lf 1035951066443415636) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 6493974567954688507918) (lf 16175145189) (lf 16175145189)) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 117660227125292) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629957) (lf 139653278367828) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 90169483231246) (lf 16175145161) (lf 16175145161))) (node (node (lf 1812045835) (lf 117659422220374) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026295952) (lf 1008919577906380878) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609772716176) (lf 1022420479036063758) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074417) (lf 6493974572352735019030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 131953878687856) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 112162400534604) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066955) (lf 1022408385884373028) (lf 122610245066955) (lf 122610245066955)) (node (lf 135256306679992) (lf 101165807632416) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14832378005) (lf 139652607549530) (lf 14832378005) (lf 14832378005)) (node (lf 7896134315035445444742) (lf 139653413290086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890896033) (lf 124809469722716) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 999907981276004408) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 139651801792556) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967751) (lf 8855446081551400173658) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958091) (lf 114358739402766) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 918833285130780677) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 139652607885402) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 1022425976996937748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023669) (lf 103364159832086) (lf 2023669) (lf 2023669))) (node (node (lf 819738705199775878) (lf 1035940073541779532) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16980091061) (lf 1026938374999277654) (lf 16980091061) (lf 16980091061)) (node (lf 68725987057749) (lf 1022438072832983078) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050675216444) (lf 118757993938976) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 270363) (lf 1080989263955099748) (lf 270363) (lf 270363)) (node (lf 13490512069) (lf 8043744298613848326220) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 7674512144379207122956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 118759872987196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 112159246352389) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 139653278367788) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 1144052858850607200) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 7231844334202947633172) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 139650057412660) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 981886985428484148) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1022435872735952918) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 6493974574551758274586) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 139651802243150) (lf 10268893333) (lf 10268893333)) (node (lf 14161584323) (lf 112162668970060) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 15235219512) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 108862657576996) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 12483674156) (lf 2617548835) (lf 2617548835)) (node (lf 6107521035) (lf 1144040762880344140) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798886) (lf 8117360102938608271372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 120959433146436) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253511) (lf 126450682658821) (lf 1253511) (lf 1253511)) (node (lf 131403519221927) (lf 119859251101786) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 1022424876948422668) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 107762072190996) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456909) (lf 17047142535) (lf 11879456909) (lf 11879456909)) (node (lf 828762948696850582) (lf 139650057011252) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691792317210438467608) (lf 15234973722) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023639) (lf 8560280126788628873242) (lf 2023639) (lf 2023639))) (node (node (lf 12550627467) (lf 17046339589) (lf 12550627467) (lf 12550627467)) (node (lf 918844288368394372) (lf 17047175252) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800609) (lf 1022438074980466758) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211535) (lf 101166881374256) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 981883680853491756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947140) (lf 1026938369496236116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227497) (lf 81373390077966) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391835) (lf 120960238452816) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3506535) (lf 548875) (lf 548875)) (node (lf 6715398561535624495238) (lf 131953878499372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8117504253868195217548) (lf 139654083772500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 96766553096206) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 123156980359264) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 119858445107284) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1022438071222370318) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 8117288050842128351254) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46732801155093) (lf 17047175175) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486450842) (lf 1080976072969683020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675162) (lf 1022424878559035428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 134155989614776) (lf 7674728328156437577760) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12684796045) (lf 1035951068658057312) (lf 12684796045) (lf 12684796045)) (node (lf 8486466157489704943750) (lf 927853679062138956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714764448) (lf 127558584352872) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506477) (lf 120958627840056) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 131948912214060) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967695) (lf 1144039664308224090) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056395) (lf 999920073085517838) (lf 2056395) (lf 2056395))) (node (node (lf 13758472331) (lf 98961684070407) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 139653010538592) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 124809469132820) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007219) (lf 8117459187627968741398) (lf 2007219) (lf 2007219))) (node (node (lf 963870385950048390) (lf 139651668025420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 466993) (lf 139652607950938) (lf 466993) (lf 466993)) (node (lf 139103322218715) (lf 1022420481317765168) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 14899478560) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1812127759) (lf 1080990361923141637) (lf 1812127759) (lf 1812127759)) (node (lf 14027399365) (lf 1144031966787190860) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132901) (lf 7674521151578461880332) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 14899707964) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 131950455947269) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 100067639148596) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412305) (lf 1144052859253260390) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 87970862596116) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957263) (lf 112162400952396) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 1135009372759359540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1044959918186889238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564565) (lf 87971265249306) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 117656804573268) (lf 10805780629) (lf 10805780629)) (node (lf 8338874188302428700867) (lf 1026932877709574220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 1022431477239513148) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211529) (lf 120957285662756) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 117659421818924) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 1026933971449708622) (lf 13758980235) (lf 13758980235)) (node (lf 131407143297191) (lf 103363488743436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 114362497499206) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253509) (lf 17046741036) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 131953879007344) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 1022438071088152588) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 999913476418306068) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 113262181015630) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675685179542) (lf 1144034164199866420) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384921) (lf 1022413883174158368) (lf 14564384921) (lf 14564384921)) (node (lf 17114783927) (lf 6493992592248802672672) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797013) (lf 1008923973335646294) (lf 10805797013) (lf 10805797013)) (node (lf 1026932878649892996) (lf 1135024766324801622) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944727638820388896) (lf 16845946950) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277077) (lf 103365904662576) (lf 3277077) (lf 3277077))) (node (node (lf 125905424130211) (lf 112162400469036) (lf 125905424130211) (lf 125905424130211)) (node (lf 100344827939109294114897932) (lf 1008926169741606996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960214593576) (lf 8117243010447808053262) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3539291) (lf 120960775323736) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 963882476215304236) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 9298167937122211463254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133264657432618) (lf 999902480899211278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 126455515242598) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 17047076948) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 16845488142) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 7305658333195195957270) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147925139) (lf 112159246417996) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1026933976952766542) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1022438072698765348) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 8117459193125526880288) (lf 2072827) (lf 2072827))) (node (node (lf 846764701211852940) (lf 139653009899525) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5973286983) (lf 963882476215369804) (lf 5973286983) (lf 5973286983)) (node (lf 827491) (lf 16846225512) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 999906882032795708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 139652338729004) (lf 12416524453) (lf 12416524453)) (node (lf 122609439662223) (lf 1144046261378089050) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 981883680853491717) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447603) (lf 1135039059170656368) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 1022401787874983958) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 999913476552523798) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 963883579015348302) (lf 3825410071) (lf 3825410071)) (node (lf 4094107681) (lf 1035953270835429476) (lf 4094107681) (lf 4094107681)) (node (lf 16980353243) (lf 1022435874480783408) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 8117360116132747804708) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 139653412872294) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 9298140910026889052236) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229124) (lf 6051252709085342334988) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440973) (lf 999907982081310788) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335877) (lf 12482609157) (lf 335877) (lf 335877)) (node (lf 90671650296583557193433100) (lf 125356540805220) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553310987325458780586000) (lf 1022399588180606988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 8117396136133673811988) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 123157517230176) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 7896125296833490157620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1022407285701640218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 101165404979226) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 125351037140997) (lf 14563942553) (lf 14563942553)) (node (lf 55531042086981) (lf 113262180597838) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371954918371161194702) (lf 16845865020) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217))) (node (node (lf 8338730055520019054755) (lf 126455514972204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 8412724217184495861838) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 108861046964236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473751) (lf 999920076843614278) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384593) (lf 12215238791) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 112161863663692) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 16845471756) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 999920073488171028) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 117660227526742) (lf 1812127763) (lf 1812127763)) (node (lf 1405154423310975000) (lf 9298185932829023305780) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1794139) (lf 1022425977802244128) (lf 1794139) (lf 1794139)) (node (lf 16577798361) (lf 90170691190816) (lf 16577798361) (lf 16577798361))) (node (node (lf 10403094669) (lf 1008926172358901850) (lf 10403094669) (lf 10403094669)) (node (lf 98531217785703672605851654) (lf 1080983769819512922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212121) (lf 1044959922079203408) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 118759067680816) (lf 3211543) (lf 3211543))) (node (node (lf 1026913085091496068) (lf 119858981978156) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793849541) (lf 1135026961187029076) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404873) (lf 8117261024846317568014) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473761) (lf 127558113624156) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 139651667558444) (lf 7046766631) (lf 7046766631)) (node (lf 12322920480632667160590) (lf 1144046261109653590) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941707) (lf 8117459183229922230286) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 138550143131772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 1008926174976147546) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076869) (lf 1022408384810631188) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 96767089967126) (lf 958547) (lf 958547))) (node (node (lf 5838675991) (lf 1008918475777507404) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 126456051843156) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294605) (lf 1022420480646676518) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 999913477223612448) (lf 2072701) (lf 2072701))) (node (node (lf 990895282450497676) (lf 1035953265466703877) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7047028805) (lf 1035940071327039564) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 78074720927756) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 999913479102660668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 139652607197228) (lf 15637881001) (lf 15637881001)) (node (lf 8781587041621250719886) (lf 9298194964217533874272) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194605) (lf 999881590580625428) (lf 7584194605) (lf 7584194605))) (node (node (lf 927820697673220230) (lf 1035926879402246196) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 1080963978207559732) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1022413882503069718) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 8560280124589605617686) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 1026933973798649934) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 1135039059707527280) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 16845766704) (lf 16980353229) (lf 16980353229)) (node (lf 140204511707358) (lf 103365099356196) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 794657) (lf 139654889177093) (lf 794657) (lf 794657)) (node (lf 5302231115) (lf 8855446073854818779212) (lf 5302231115) (lf 5302231115)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408207) (lf 114362363281476) (lf 3408207) (lf 3408207)))) (node (node (node (lf 335897) (lf 5637505029) (lf 335897) (lf 335897)) (node (lf 90673421238059478307602444) (lf 112162669707340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085573325) (lf 1022408384273760268) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 8117414150532183326740) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 131953610252400) (lf 10805715087) (lf 10805715087)) (node (lf 135802102669479) (lf 8855355988668131672116) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 1022435873004388378) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443547829) (lf 114359544709146) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107127827) (lf 126452897726548) (lf 6107127827) (lf 6107127827)) (node (lf 97926681115943860034904068) (lf 139651802677326) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144037465621446862) (lf 15235317828) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260685) (lf 7674674293757002055728) (lf 3260685) (lf 3260685))) (node (node (lf 55528357437477) (lf 102266661404716) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140421) (lf 9298194954321929224270) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243941) (lf 999920072951300108) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227993) (lf 999917878491414608) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646761) (lf 113261375692878) (lf 1646761) (lf 1646761)) (node (lf 132503030849705) (lf 1080976072432812108) (lf 132503030849705) (lf 132503030849705)) (node (lf 8265082710607389065360) (lf 1022405085873045518) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 6936669408524805292054) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 125356808634373) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 1144052855897817140) (lf 12416639129) (lf 12416639129)) (node (lf 104576584816600607743361050) (lf 124809469231136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443580601) (lf 999895885037305888) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832328845) (lf 1035947767908483077) (lf 14832328845) (lf 14832328845)) (node (lf 127007486189767) (lf 1135030263882940512) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025179297) (lf 124809469689944) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 7674692312553558081592) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 138550679928876) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1080987063388209236) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 7674566188674247294990) (lf 132506789388489) (lf 132506789388489)) (lf 3391845))))) (node (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 119859250413612) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793800333) (lf 1135033558256894036) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145129) (lf 999890386271125518) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885787659) (lf 119858445107205) (lf 2885787659) (lf 2885787659)) (node (lf 131953275027600) (lf 1035941175670653006) (lf 131953275027600) (lf 131953275027600)) (node (lf 1728595) (lf 1022425976594284558) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 6789122477532624715798) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 138550948454524) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 963882482657837132) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1022413883442593828) (lf 122610245066907) (lf 122610245066907)) (node (lf 135256306548920) (lf 7674692299359418548256) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12684894349) (lf 139652607565914) (lf 12684894349) (lf 12684894349)) (node (lf 8486430125394151096454) (lf 1135039059975962736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709622460577) (lf 1044959922884509788) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 999913478834225208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 117653516222508) (lf 7046832169) (lf 7046832169)) (node (lf 114912858267791) (lf 9298167939321234718810) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958059) (lf 8117540248023215046670) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 918833289090400308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 1026943872020545632) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 1022431474555158548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056437) (lf 7674728322658879438870) (lf 2056437) (lf 2056437))) (node (node (lf 963853893275631750) (lf 1080976068271767557) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 138551150198964) (lf 1008926175513018458) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725987057741) (lf 1044959919260631078) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050138345532) (lf 999920074293477408) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214780943) (lf 139653278367749) (lf 2214780943) (lf 2214780943)) (node (lf 14027399367) (lf 8265105227498765598796) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280612) (lf 999880490532110348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 999920076172525628) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 9060384773) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 139653412601900) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 1144040764490956900) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389500973) (lf 7674566191972782178324) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 139650056749063) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 1008908583192756276) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1022438071759241238) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 6936696432321592819738) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 139651801792519) (lf 10805780631) (lf 10805780631)) (node (lf 13624729795) (lf 963882482926272588) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 16845832248) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 114360215797796) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 112161863598124) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 9298239989218691383372) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563297027211302) (lf 96766418878476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260753) (lf 14899773508) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384583) (lf 131948911886341) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 123157785985120) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353743) (lf 1022425976460066828) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 8117459186528457113620) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 112162668904453) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675685277862) (lf 8265105214304626065460) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691792317210304249880) (lf 16845586458) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023607) (lf 120956614574106) (lf 2023607) (lf 2023607))) (node (node (lf 14698111115) (lf 17046741076) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 981902378993926230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555735073) (lf 124809469542470) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178773) (lf 7674692308155511570480) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414894044026257412) (lf 1008905279020367916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100344237589254090412032012) (lf 1080981565829988436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 5682272792713718054926) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440987) (lf 14899871824) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3260777) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 138550948364332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 139654889177172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 999900281875922958) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 125356003598436) (lf 11476770955) (lf 11476770955)) (node (lf 3557187619) (lf 123156980039764) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 124809469083662) (lf 6107586579) (lf 6107586579)) (node (lf 132506789224625) (lf 999887088273063958) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182836929063844724740) (lf 17047175303) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486385306) (lf 1135019268498227276) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029609626) (lf 1022425978070679588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 7969876233336327274528) (lf 2056315) (lf 2056315))) (node (node (lf 14832279693) (lf 1080987064931844192) (lf 14832279693) (lf 14832279693)) (node (lf 1646665) (lf 8265069198701746569292) (lf 1646665) (lf 1646665)) (node (lf 1013431976714698912) (lf 1859806) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522861) (lf 14899675192) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 138546787287084) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 9298194960918998990938) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056363) (lf 120955809267726) (lf 2056363) (lf 2056363))) (node (node (lf 13758505101) (lf 98965106884660) (lf 13758505101) (lf 13758505101)) (node (lf 33538661720085) (lf 1080989266572345444) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 1044959918052671508) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 8560181045397803286550) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 139651668041804) (lf 1253401) (lf 1253401)) (node (lf 466977) (lf 1026943872557416544) (lf 466977) (lf 466977)) (node (lf 15101305051) (lf 1022424879364341808) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054703804) (lf 127554087092256) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 221207) (lf 1135033558256893957) (lf 221207) (lf 221207)) (node (lf 14564270277) (lf 8265123241897275113548) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644005) (lf 8117243009348296425484) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293511) (lf 127555966140476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 17046757381) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 102266662404148) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1144052859924349040) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177933) (lf 7231862348601457147924) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 113261912580174) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 139650460450868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 15234940950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 999889287564787738) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 119852807913477) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 1080976073238118476) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 1022435875286089788) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 127554355527716) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 119858445107244) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 1080977167783460942) (lf 13893198019) (lf 13893198019)) (node (lf 135805189808295) (lf 8117450174931155845132) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 8117540278809540624454) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384581) (lf 17046011911) (lf 1384581) (lf 1384581)) (node (lf 1071953480082866318) (lf 138550948774012) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 132505178579145) (lf 124809469067276) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 114359142055956) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 12482936837) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 9298167918430513791028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 1022418281220735008) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 7231862355198526914592) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797005) (lf 1026938371845161046) (lf 10805797005) (lf 10805797005)) (node (lf 1630279) (lf 139652339548246) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098144) (lf 1022435876628267088) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293461) (lf 107763951239216) (lf 3293461) (lf 3293461))) (node (node (lf 125906229436579) (lf 113261912113196) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082885) (lf 1026940568519524436) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404901) (lf 999881590177972238) (lf 132506789404901) (lf 132506789404901)) (node (lf 3318163) (lf 14899937368) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 981896874993221676) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 1144037465016500310) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 103363622961166) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 131953073365104) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 1008923975952891990) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1022399588717477908) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 8117315072439892623382) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12147957909) (lf 963882476215304199) (lf 12147957909) (lf 12147957909)) (node (lf 4094074925) (lf 139651802644558) (lf 4094074925) (lf 4094074925)) (node (lf 53332555817045) (lf 1044959919126413348) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 999907979665391648) (lf 2089211) (lf 2089211))) (node (node (lf 990879889287708812) (lf 139653010202720) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7047028807) (lf 981896874993287244) (lf 7047028807) (lf 7047028807)) (node (lf 843875) (lf 5903597691702104670220) (lf 843875) (lf 843875)) (node (lf 3408193) (lf 107764756545596) (lf 3408193) (lf 3408193)))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 1008926169741606956) (lf 15637749925) (lf 15637749925)) (node (lf 131406606491791) (lf 1144052858447954010) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194661) (lf 5903633724897170210836) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198713999) (lf 1008905281637974068) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740197) (lf 139654084280432) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1022405086409916438) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 114359276273686) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 981897977524863054) (lf 5972893719) (lf 5972893719)) (node (lf 4094042145) (lf 1080989267109216356) (lf 4094042145) (lf 4094042145)) (node (lf 139103322218701) (lf 1022438073504071728) (lf 139103322218701) (lf 139103322218701)) (node (lf 1148555360443678942) (lf 96768029491236) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 270361) (lf 1135039056553410672) (lf 270361) (lf 270361)) (node (lf 15638143177) (lf 1144034165810479180) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229092) (lf 6493974566855176880140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457357) (lf 8560181070686570725444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204817) (lf 12483354668) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 131953610571888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901283135817486237712) (lf 1022401787203895308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1135039063399366860) (lf 101165002326036) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5436088337) (lf 125356540198917) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 8043699249423435006004) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1022413882771505178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 999902481704517658) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 125351037140999) (lf 14564139161) (lf 14564139161)) (node (lf 97926090784102505085681668) (lf 1008919578711687246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008928926708973774) (lf 1022425980218163268) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178765) (lf 103365233573926) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 138550143057964) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 8855446074954330406990) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 999913475881435148) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490135) (lf 120959567364166) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646737) (lf 12483674245) (lf 1646737) (lf 1646737)) (node (lf 3288703017) (lf 963882482120966220) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353737) (lf 1022398488803180558) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 120956211920916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 119859250413573) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 1144039661758087220) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696388745191374922) (lf 1022431475360464928) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16577798329) (lf 6936768493214165762080) (lf 16577798329) (lf 16577798329))) (node (node (lf 12684845205) (lf 1026940568519524357) (lf 12684845205) (lf 12684845205)) (node (lf 98531217821732469624815622) (lf 1135026965348057178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212113) (lf 15235416144) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 120958090969136) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 123157516910636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849485) (lf 139652607197268) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257865) (lf 999883789201260558) (lf 15638257865) (lf 15638257865)) (node (lf 3490145) (lf 15571075176) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 981897974504865836) (lf 3288670245) (lf 3288670245)) (node (lf 114912858300615) (lf 1144052858179518550) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 108861181181966) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 138550143148156) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 1026940573485662298) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076821) (lf 1022413882368851988) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 101165136543766) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 1026932871938015237) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685107381) (lf 131953610063956) (lf 12685107381) (lf 12685107381)) (node (lf 68725718605909) (lf 1022424878693253158) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 114359947362336) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853150860) (lf 1035953267547095140) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 5973352521) (lf 1080976068271833164) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 5903624713299868942348) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 114361826410556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 9060057093) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1080987063388209196) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 1144040764222521440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501029) (lf 999883789603913748) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 1080962874132037637) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 139650192015412) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1022420479572934678) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 120956346138646) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 1035941170838618117) (lf 3825475609) (lf 3825475609)) (node (lf 4765294659) (lf 139654084345968) (lf 4765294659) (lf 4765294659)) (node (lf 1135030266232520908) (lf 1022420481854636088) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1148555360443678942) (lf 8117450188125295378468) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813465) (lf 139654889250940) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 9298167931624653324364) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 8117288045344570212364) (lf 1892455) (lf 1892455)) (node (lf 3440975) (lf 8117540277710028996676) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598057) (lf 5637505031) (lf 598057) (lf 598057)) (node (lf 97318524510375) (lf 113262181335118) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595533) (lf 1022413881831981068) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927759) (lf 999902481301864468) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 138550679928837) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669463) (lf 1144026467618357300) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 1022438072027676698) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798679) (lf 999917874867535898) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107127819) (lf 131948912214021) (lf 6107127819) (lf 6107127819)) (node (lf 125907571876035) (lf 125356808634452) (lf 125907571876035) (lf 125907571876035)) (node (lf 1144036915530088654) (lf 16845930564) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293453) (lf 8117396151526836600880) (lf 3293453) (lf 3293453))) (node (node (lf 55528894308389) (lf 918833285130780716) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 1144046260572782670) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 120955675049996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277145) (lf 118761215164496) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7379454317793767374980) (lf 113261375709262) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849681) (lf 139651668361292) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855378520966094717072) (lf 1022407284896333838) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225344864161882050265136) (lf 8117261029244364079126) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403111059) (lf 125356808921188) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 117660227911766) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388194831515674) (lf 1044959918857977888) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16443449529) (lf 96767761055776) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607387) (lf 1080983764853276677) (lf 14832607387) (lf 14832607387)) (node (lf 127008023060679) (lf 139653010636896) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025113761) (lf 1044959922616074328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 8117414170323392626744) (lf 3227941) (lf 3227941))) (node (node (lf 1324080283297005574) (lf 17047142444) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306960662733) (lf 1135030259721961556) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 8117288046444081840142) (lf 132506789388457) (lf 132506789388457)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p34207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x439c681892112f2062c6c549218c5a188c34b8d79124203a403f9047009635b421e8c95083224f24bdc6a70d5e1e5c38285f30c0a181c38390e121ce1c643118d4712f62d7c34b8d79173613a45fc8c2097372484316862309e62e6c03f9047009626844b78d6d087a0dc449e4b9b81ca2e6c2ba8d90973731d46bc87190c5a362c20883e11762147c5cd4c219b163644279817f0976339c0d08cd096bf1a3c19c8d3c92f31c6487687190a3e14945af897892f71a9c35787970e0a181438390e121ce1c6433a806d09e213b40a88cb3006625ec610845f0a7e0db46c58d5f094643b6876851b17dd308638c8717184125ee38c87171af2035c5fc8d8b12f6105c610c5551b212fe62b38c210a3e2fe24bdcd790e3218b429f817f07b6064c6738c75081e02141b480a506821d646b6882d07261f0c22b497992f625e403f50eb8efa1d323cbd0eb0be61814870871b0f2e43d469e868f12420c9c17c8301057e346c10b8d2b20a209fc81b50f58432087c6958d1b057e0b525afc71708f230ea3cbd0eb0e02360c30290e121ce188c3cb869716be340c87a818b0e32362c87b851b21d943de38c8beea1eb43d46c5849f030632ca5afc6230d2e360c38c8b5f21ea362c2b2851f0a5230842388bb0a1eb064465984a11abe00fc1fc836c96bf1c6c5af47518ea2044440c876ca1e7139c837c06120de1f7a876cbef17f214842388b9a8f2f43ac3808d8321c21a3c3cb8193030e06346c58d030b2632cc2b2849f17f11e5e87090eb0d1e24843808d831af20e7c13a860505e2439c18a870f0c5a19d463a803101a643b41b683db0822145487986c906d21c941a088311ada20cc0248797067605042b4806108b643be877874ea1e70f6c879818b1a0543ce1cf81410ad2139c22d90f18fba43be41387c4a1db31d46bc862d0e36103c6af83df169924866bc862d007e00e42078d5f18ea0f7c49050eba1c21abc31186a70d261a4438180ed0766055c38b823921d11dfe413877ea1d326a44d5807ea1c31c6c8708326a1cf1c5c62550e581c201fa871c15700fd438635b86af0dae17ec38282bf0b6d437e333826ea1bb402c364860b0e41436e24883490709436617782e701fe052409350d781d6070c03d8482a1ab0a8414f908ca1a71c5c3388738a1a31c5c37486690e71433e2b8848189021f8a866c0e9038542ae85587388fa720a43e947c18ff21f02865c157047203b403f50c983463b72405c8211015431e26d8feea18b1fcc2b750c3891a13da860c0ed090a01f414550bf86e235aa3a4c7e3037a1d2485ec7f10ae142ee41987f2a0ff165c83f50b981be02f285bc6290d7a14422e1c3710b8542d622f843ca1670f1c20550b1876201fa848c71b20020c44802829f05424242857d06f00c1400638d8631048e092480050ad8c9e1a42855c6b50615205633386968c2b205430a47378cc61cda84dc3d1213542a63758736a14f0dc47ec508f8e361b0414f82a1211e144a852c71b0a1a1b0418947438e8620c2851c4490d0142861218632a13f20f43f1509d837a15c23fbc3831ff91d163a287f689ab03fc096428784760a02141c28700ea0a0a267c4d50d66133a84dc6650c6542661e983cf005d171e2cb85c6a12f166c33583830dde1762395c6450d921caa84ac231045616da849c59b0b3e083a409c615105e20f440947eb8e8a1faa3f2c8330fc942461eb908f87aa00ba846c3cd079200ba33ec2790cf9422e2ce859f005d422641b87b790421eda843c8311066206a842c48b0a3a13da841c2790d0142062cc86d90ca216da83fc3710b8d1f5640588210fa941f60728288a0f7052c0925079891212b283bc7e3107a1eca83ac7e3107a20ba839c0c30182008c0398126a0e303dc08c506f90321d42836c29d0d86040c174506b86820e1a16ac03d045607240fb42cb85961ab416a50698922143207dc0fd01f61b0a02ac05900aa0214051506785260c2a832c1250de6049a831c29105d13ff63788ffc884b0e9c212847ea0c31ad436084cca0bf12c425c86c2a0bb00ec0a7807ea097172c1d5904aa0b707240fa50598dae0b3a82bc051068e0f1c1c2442f885e0d1c1c250558cd6414e1e386328003003400084a306ad412e027904aa0a3013c117807ea09f1424319504d879618ca825c211005a0e22824c3a70846120a823c051075601fa822cf2f0cf23c7a821c30320831b5c169503f82da05c4169503d8302061c169477d905a1df281cc22b207140ee0a981c2a073013c0e48210a06f013c11682128f4f20ac3d3503588da01fa819c7150ca21b643975031876a01fa817c07309e5205e3dc86150e8a205a816c48909b612b2815c6730885120641e87f088f711ec03b8480a0531b943834fff9ffe144a813c4470ae140362ca86cf0c864032812c29305a5408e3f1848b06aa1d243e584a4a043136c2b5501f8b3216d280ec6f30d851e6e38c83cb0a211cc636987150e611d1e3a3879a8e6314d4398501b875e1c0a80cc6d3202f1c54398501586c200ba809c719092215341e8850aa0231c64248854d07a2144a807c6cb0c8e0c74391500d83c216aa805c7130916147c27b500986820e9436a8368a00f191c18d8726a00b14443608310a007148c25250018a223ffe24b8499005d3ff62cd866d041617627fdc6ed0e7d3fe603980790515) (ReplayFast.packedGroup 6 0x91c361916189261254017515f9e163e7c2b48fa4a2bb18ac8ae50f9827a00dc87c515d8c520274845515b9e163e0c19c8f6ca2b3067c0cc808d0161455e0708421229d455620f9153868e0e1a8a8c6a90d621c0a8a7c09701794536025804f04d9444e2cd820b2225452e36a85990b6e1c1411a9138a2931b542fd8702a28f190c0f08256a28b1c4c61b5143a28644ce02884cea2133e3c19c8f2c9fe30bf48994f4b9fe23d2c2d18fc29f9344247e445b58daa406c2da5135824244d287ac02707a643d28a1c6e5099e13441a483868e1b0d1c1ea913b0abd1c2e38586a50e1945065df8592a27f0ea41d7834c977f13bc5df513d82960524383513b89da134a89cc7030e0a055c18151378cca0f1c21f513589da133a899c2fb00fd44c6373860705f61c12897c067003e07da896ce6d1bc61064734512b809a013c1774ec99d923a340d68dfea253199422f8696a177199423586968ae715cc418d0bb1061449e35584b50e0d4456363863f0e471c4439151078b36444a665cccb0d5e31d44854ccba22a332c88391258dc2434a888c5211a29332e6658319054a4454036806f0d5e44941939111060644a2888c667007e2404373873913520c64888478b90421e2a888c03d222221b2892cccb222a00fc48086af0486449c89586b50dc24492895d11521a6238a894c03b007a3cf473082ad1f05449e88a82431996199c01f89010d5e1b9c39c8299224b0c2c189816902e205fc4d4803d10da26140f09125132e448c49685211e99448e01c803f224544960de8ef4a24711c420a5121837a340288fc3c1201544762be81c2a2330c7c88c511b8cca1a4a88cc03b007a409636b9024a20f00ec01e88c50dae441a88bc66508ce1102392c7110e4944563578c751141444e2f986e319a144460f08f3ca21f19942338696a21b17cc3308692a217140c0b550f9894243e2884cf590b823ee287ec6d721f9441e149831f05a544163ff88290f1144063138696a1ff151c2c850fd807600f414882f905a1349e10b8d2697eb2fd403050ef84c20c4a875c06117ea02aa7a0c66508ce1a426cac6671b07090c1394d6d86aa3d0268dc1bd1e25334633085d299971abc4df8c758dc22fe633187388fc71f8c41e87f10ad524d637284e90e0524062cc86d50bf616d243ac55b100306f479646af8d5e1c5c38d890a8fbb208440047979a7a346c1278c748eb3157c2c7474f904e1d3c030470f88b21aee87780608d5f332c35386af17f22404303862310ea1a5c3cb8d95126a43ec2f985db0e1e1aec33a8d030eb21c04668807f02a235b43ee8d469af3018487581e29adb1b1c31f859505a20b3c0eb83150b4e1c8c6afc7ff105220d23eec71b064e1f72668c0df035632523eec3351aa91d666bc86a70d5e43ec68180d70e0e360c1cf81410ad211643e287c3104e20b43ee875909ce13942548cd107120d046af803706aa128424e8cb31b1641740c780df18ea325404180a499a312a438c87170c5a188c6b684ab19a236440a4807f01be10f42af4ccb8d4e1abc5fc89010c0e188c43a8697126a43ec2f98675082e35e468180d721fe1c1c6c181410ad244041c590fd01be01fc0a48ccaa20335e46c1839f082e1ae435784a909ca1f7441387c508b6440487e84d301be440e0a4807ea2030f6c1c3906b004e357c1ef8c7501ca02c287fd0ff09da01fc06f90fd096e364287fc4170e321c5c1c590fd01be01fc6c884f10aa943ee50589790e0d1dce415877299971c6438b855f0352332a5dfc4f100fd25e60a98978926b188c316804b00a210f45df870121f624d487ecd791ada106464a49358d72013402886af09a624d46c184ab1ad943ee0268cd0977f013c02687170d761abc17588e490eb24045fc8bbf0d5e1a9c43a87070d1e181c69e90fb00fe054c1988d028ea31d4403050fb9b061ae4357862f0c460134025804f00a233441368d6d09a612ac44250f9984e044487bc7db0ed320b43b44bbf97f21e5c480887501ce03ac23c8475177d309e1cd84e6977f16846c18d03177e31d25ffc06101462fd65af874c977f1c641b6853f1abe362c24e83e30aca2e6243ac68f0e0221d40758d47177e34f25dac51b176921d6380868f0c0e21d25f6c5210a36247243acd471a7a21d403f8155177f0ce46814baf97da14a45d74bb58a42147c5cc48758c46012c317804f04da013435786bb05d621d25d0cbb517422efc28e8bfe9743145c28c8ba0976b309c5da852317e943d61c48442a1db13c4412c47900fd1a8e41488250d45439e41387dc8ec720ac3b150e18e2e1c642ac4d958e2e1c6c5c54d2b8a3a2f2a610c7c316bf20b43ac4a0b82aa25e6074807e92031e5c5fc86230d261a44480803d007e365468d85a31abd240607686a70d5e1c1411c897900fe414431186b70d5e174c028871b1202365469585c11ad91e5e5fc86b70d5e188c353879716be282c2fd86930d2216d4382823901da00fc03f8c210e363554673c31b10ad308638d890697f31abc31186a70c0a1a445d8c3b30e052e6e075807e94171e5c38d90e71aaa0c6c5054b5f8f2e1abc38d86a712f235545af87071a8e055419a8d0296bf17ec5c083010bf625ee18c8ac892f31abc35387031243055c38247978d5e1a9c3cb870712f624840aa8d02924325ec35386af0f2e1c14302860721c2)) (q (ReplayFast.packedGroup 6 0xf2c8c352198d86485e1a28364a42b1ba4334873ea427191c18d87228f3b1e743e252118bb61c0a907c1cd03e548363e88838a417038413751a986820e128c8c5272352111c8c88838a41320e43a2917ca40f190426d86cd0912148c1aa84a507ca1edc3e745378a6e470a902c6690dd20ea41db85d0a40707042c9520189de17dc38151ff8a761cb28fec0ff20c947ee2508e78a3f31c0c36b8302a3ef1b248d451f586ae1e5403051f38ca21b6439651f187520eac38151efa00a10f28f6cf251e3212ac74845b58c0216d28f5c65306c6407a8e3c651238d47a61aa916aa3cf024c05d51e58da645e41db8706a3c703fc8f0c1490249477e369918ea18b08f4304480d8a36136c3ebc83321891f0618f8310895f08e4181441d87821234404880d0fca1f043eb84ff083a06b425751dd84de09c41208210895b12b43e987e6a3b7090c18551d9a3aa13ea8ebc093018544268848f78a1d71904875516b8a3a45ac3ff51d5a0ea1ca28e9c6470e51474629c8592a39f0d547e251cd8cde472e370873890671f943a18832a0070d5426d84890d9a400a8e4c11f0ee61d028e3c6d9203d43b6372807909da1c2c8768706a38b14ec80b51c38caa1cb28e0c093217146fe04980bca37b11741e38438a37719c439e51b9a24a157a8dbc519077e20428dac671215146c628c918894af46c452b51b3890215ba8d8d125167d46be2d291ad894a1f4440151ab8a6a1cb28d4c527234f191439051a58caa14c439651a38ce21bac39c51a187a2460a8cfc6450a42462c8ced0750e41466e07080c0a333195439751978cde42a28cac1a30ae1464e29e86550e6546463a2856aa0431494810518f8caa463629e872ca31712342909189877e13da8c3c52b0a154616337854b0e7d460e297850aa3033ba40d08ec0a2ff380c0d48df0a2fb06f42b7517b846607ea8bcc6d30e0945de11d8608a2eb122c8b9c3c109ed45ae252913b8f9a1f9a893c02b024943d607f8124892b133c2668495024943be2a084910a1543b636a8608a1d70d542d250dd8c7e1ca286cc23303e5430e37090ab8cde1cfa3dfc7bf0fa612b2842c0df018110ee312843aa0e70d041c447ff877e1ffa386c3cf0e19401e01890eaa00b012c8b54fff803643d24bcc47721d920f689590d890671c4486e482d8e323ffa2dac5990b69170e36f85c290571c5c85548298e364012413c6b3224d208638d90ee903f08e44bc48198dca44ea408c7132185203e3889006900f013483947ff8e2642123fec0e5051516962ca85a4821f00cc08741e7806a079a0f2c03503c9078e01a81e286b300dc1ac4357806e0d5a1adc03706b5029e01880a6815300c405440a38062028a052c031014902ae01880aa823f011408f40b5808602d2100c047040107fe02381fe822700cc089435d806e0d720f4c03503d1080e0238202822300cc088437580920dd21bbc04906ed0dce02483728b8b165c2e247f990661ff23f7c83d100d1e8e40c87a28f0320643c0475d90321d723e3c819101d1eb640c87c68f5720643d64013904e004a3d0c8270f411dae413876a8f3b209c3d5478f8f3a1e3a3ebc7f90fad1f463fc87d08f731fe43dc4615904218523f0c821103d1e4641487908f9b20a43e647a590521ffa3cac7950f491f263ca87e08f631e543e4479f8f2a1ec23c3c7ef10211e163f787868f071fbc3c14755905a1e7a3a9c82b0f0901863aa80608e9b1d4c030474b8e9a01823a0c74b00c1004e3a080128e431c4439047298e221ca2393c7110e4d13ee38984fa89ff1c4c27f44f78e2613da27cc71309f113f638984fc8b4f16542d345a98b2a16a22d5c5950b55454e0289152a2ab01448aa514f8096453a89fc59d227d41ee026907a98eb1c5c63a4bf98e2e2fe285cc04b217133462cd8cd0a26f117c89b51298c9e44a2891c64f22451abe38a86aea1b7014486d47378e2e1cda854c717215141960269064a12b166484a5071807641c2835c05120d5135602684d4a0d31c6483450678e36419a217c051085d416e115905aa09708c4825420d809e0832107c04f041d08460278210871301441c4438d80a20e321c3c051070d0e160288384871701441c5473b8e2e1cea39cc7170e711cf638b873c8e7f1c5c39f4ffb8e2e3fea109c04f042507d601e81f48a1f1c64287450d8e321432189c71b0625144e38c85128a171c6428545118e3214420eac59f03a90d362ce834c817f012c05f40c38096030a2ecc59b0bb1049e026812682530134094412d809a04b2095c04d0255030602580c08177012c05d40bd809602f2058c0390161046601d8118824b013409245b78b3216da2ddc5990b75175e2cd85d68bab166c2ea45d38b36174a2e8c59b0ba107ce01e81f283f700f40fd41f7807a07da0fcc03d03f10d9e01f836686cb00fc1b2436b807e0daa1b4c03f06d10db601f836c86171c6c185430d8e360c32187c71b061d0c4638d8310a01f1c4480745b98b3216e22dec5990b791cd638a87348e671c54399472f8e2a1cba396c7150e59455e0259156a28b1c448a2512f807a44ba480c64b120142de38c90b6a127013c8495009807e40228b8c1bd1dfd45be2be84f2a2db068c706516b817602548b4c0970c65459e71a81a31dd5275e55a827913ad0d261c4859d06921b0a8b2c6c3021245728b1c62b0492) (ReplayFast.packedGroup 6 0x1b0a9a7c6f10d854d360e4820ca6971174859481b8ff2206a9a4c155268f03ac0e15345852e045416753438ca6102c209901f01ce180c300807ea68317742d250638dce0be4831533f82a213ca99ec1692673124491352678e36499a51dc525145f1b243904a29a67228ec514851b145d28ee28b852514754cee3038ccb00fd4ce65158a370a3e290299bc47b090a038422153358202040c999c6fb0dea1b0a998c2ad03c54abe1c4838520ae4aba997c129265b040c08086c2882b492c3044409882a187420643f788120fdc319532b852a0a6c1815329853e091c188532787220cfc088930906ad414e1b483650ca6414a992c75303fd4c8e01880d30e814c8630f863108214c7e1da8485263b1a243418632a6370b0c08c47798dba16f2220c79f0ef110ee21d8440814f029c40053198ad23fba3cac3570f2a1d828fcc3b5076601f403d91f8a62f06f4792531581da1212989c40109094c060738482a5f701f403c84f2814f4c0497d80c501d2038c06e8fe70896113c7198f791bc209e404180a6a5f7158497d931182aa070a97dd1bb21864c0497d9310a617158498553119fce3fbc2258a8309b62a02987c3ab07154c3630b862508214c068619300a61701ec0e153098f2a1dc2980c5610cea435a97dc801260209e48da9197036a4bec4e453078cf23fda982c07d00ea120a981c5dd06b14c068da8f7925ff19d414152fd872e1d3a97dc6750ac2112c79690d71fcd4be631c86cb06321c8a97bc6f10cda082c2e952f58db61cd2176c3f3080618ca172c2ed0d6a0b92142c27305092fee06d8bfaa5e7041436152f181e20442977c58109e54bb62d781f6a5d71b542db52e9895213ca973c2df05b21b0a3c1c2e10d851d7e3c1875ea5cb4a1c08852e38b620da23b2c0f30221029e96c8765014d4b8621184c707094b7e3b48110a5bb1e0c3b752db868241cc2f883688ecb2d7c3b252d9810602d296bc08b01b602f296ac6bf0d620baa969c23303ed4b4611a81f4a59f1b9c17352cd8d92149439252cb81d240ea858c03f21614b262d8836c98470c5c5074bfb811602c25f8cc2317f6146c5f84c238a4a147c61152c789221342962c49b0d854b0e6af85a49c9f00cc01b80351c9d348e6b18d230b8235fa960c49f02214afe2998558a57b1d343c385eca57712342448bf6a573191c3648722a563022c05d5073874a41ca939c1c503c5277618d831913b947de01f8039081d2f3e93992b10a5e310c95885330a6a49cc5e78515189e30345e481bd23ee1d142b7857109b6111c60e854d17bd0a3e38d82992039076614781d905614ade14c929ea56b051c09552b381ba0302958cbcf24e630d23bac10f0ed21dd2957c66b0c654ab618982a1025936e61568db8a557090c93452a9844642ba8fbc839186a14bc2998c43181a47dc5e452a78486434c35a8312a3a71b248e952a585324a5494952a3861a0c3c35a86270e714a4626d856e979f2f3c5c48bcf25214a86320926aa50f1d743b64bcf979e14ec943529f84860c4a946c3bf07d54a1e9398bcf09ea156494687e90fba0c8c29e9033250d4a7685787df09c54a6e37092798da61c0a814c6d30e5d2f3e5e79029170d49b63739278a0532f3c8144be78532498a5e7cbcf24da2f9c3f588390a2a14e45a786450e421b245b0526d979e1454939926ca4831914393523f81fe049a5e7cbcf170e2f3c814ca570532498c55a4bcf979e2e245e790290a2a2dec0de8b612482203491f4bcfa052295c14c8bcf2536056c1898243156d4a6e28a84f9091630325e7ca57053240a428a8bcf02b60c4c12181a515222aa48ba880d1512154c54c4bcfa05214545e752638486498c8ed529985f24a1294bcb5b088e2d3a94ac627062540a684f87f10fd620e427a8515252a15646278c43181a1b240de87210e4a15bc31f831909b2312457d86d514ae0be48145295a4e64a42949c6ed0e714a4652b927f14d94a3e14c86c2a423136490852798dae49e2943cbc9189219043699286a51b30343ff853d17914a2e33586ef07061742944c1e10d9e169a943cc0d1792312424586cd23d20d5426c85a50bb64936372870297cf4a1c2a38be70a2a13dc1df924ca50f1454920528585224162941c6c90e494a0636d872ea4ff1bb4869527d8da61c1a93dc29b041d49e617c8706a4ef0a4417c82cca4eb033c055524196c245d45ad4bcf979e490427c527394ae495e14c86ed24ae1ce2938c48b09f149be338873ea4db14e46068bc90d924672935c3550b5549a618f9066a4870c7c92152678526458c83352658486434c41586b524c705fc1894bcf89f213ec24583c1179d498618386c2a4bf458c188525d8dde1b0a92dc65324b31b7480f52458d96191c92252578c4e4956189817f0615494e370873aa4a3022c017524f8c8e1c82926c539169d492e37185d8a49319148ea5247828a0492922c31d0e51490e149830ca483154c5f3c48d09162f9a91fc55316d548f60a5812aa4770f1c2ab5239845e084a91bc6a50d5a1ce4313830a905719c4121882aa46b0a4c1675233828e0492918c7690e954676322919d0ffd48be3298368a45b05a4848522b82d2489a914c6730c65489e1e585330a21489614986c2a4471b2426d8725244320c42b746bb8d76115a90fc63f0d8e1c8290ec0950185486e0a9807ea30f))) (q (q (ReplayFast.packedGroup 6 0x417a00bc017003a01fa00ac015003601fa15bc2c5056e1b0aa13c3e3014950969968784a8470ecc075847c858f1b9437183888573046415c82c70d8550862348bbe812319ac2e9408f811e0244319541f897610b2a0ec3b3029612ec279541b8b620d9a971c3b125c54ea611593a88ea300cc3a85419806604f41cf8750a82f0cfc2e08374885b052c91f4421884210b431954158aa649ba8cbc553232d2ed61a2836a97432ed45d04d2b9a5630da5d7c64b1e812e865d08baf0a4a149c5cb4bb5976a2e82a09c53f02fe40ca133c26104ce18caa08c0f3281f128c993475f81ce0fcc04880b0815302a43af9272a81b03cc156810e84bb01cc03d84830c9e11f212ac2550c1a09722d7c5af05a91e160a584bb024d08063c28200a81700b40fb540981e6501e09e849f21ef044487b84e0a80b130c0818126a80710cc8a7540181fe41ea817c077205d4ffe10b81c503c94ff611e82350b6d4fee21a91bea7f3120c23e864f08254fde1d28435235140c60769030817f098c1078025017d4fd601b839b215d327664e85c119494fce3fc8808a7cb024c84552d585f24eba684c04d009e4b52142c04b00c60a12650d3e51a1234fc1578ca0a7e3032464453e3993204f467c4d7587be034c0554d5b855604ec0874d599ab2356c1cc8d749a4f4f8c6938d16a7df0abc93953ed828204e465452b181b64ac29f5c0cf010a028a969c5990b3e4b4a9f4c0d9019632229f3c2af15c54f969f28ca30552326a9f2c2ab055a342a9f1c223043a34126acc3a1073a35626bcc1c51af14f869ee874aa7bf033c06b8c68a7bb1da408953db85864eba9ecc08b017d4ef61d493bca7af1a3c86253d5994a12ac64b53d381e643e29d7c5990b3e4eba679c5a319e53306024804519814f4635886bd0b36167426984d108460e1a9e7c4a315c54ede9e78cfb276e33e29e7d3cf0ad2159c6bd53cf9ae215946b753cd8b32167c11b81f6a35f19041aa91aea79735742508d80a79333cc2508cf8a78f10ac96b53c5891a13e29e1c5990b3a0da29e0c5990b3643148bb8d7ca77f1e1c3a653bd8b36167425b8388a77736046bb85691a014ee62ee8d92a76f158c67b506f807641ba9dac3ad01ce0ff4242498f8b32166c03480670c1126362cc859b131a26242ee898ea627039c9894bb18d621aa41da8bb0a3e31ac435491f0a75f08d40fb4cef99de33a41568c989afb34046a283391a7533266b38d7d095633229d2c23d060541be07c808d2115412e2cc859b00f601e43044c95876a1a3c4abc0ed090522e636c8734915b059c0b1802e85c301141708df08f5741bc27044cb8c2e187c13744c589c61eac3ef42e185c21b5c0238e0909960b6c70882e10092387c8388de5115a38ac80486d50df6386c16a84c51c6922b68388de5008e382426582db1c220b8445684a11172386a456c0471c1222b41568e050daa0b5245cc2e10092402470f45cf8dae41c22e6c34106d1132e0248e1f0996131c71945cb8f461f7a265c2e1008e38240248e1f209638d42658e2b0b9a01ec03e8129005203dc2e582108b9b132c71580491c3e011c704904b1c6a04b417080491c3e00ac01480f70712172e6f280491c3e011c70485cd0d4a1b5c80486d5274a386c70284a10b46255a265c0491c3e011c704904b1c6a0b840a5812901ee1b5c80486ff0daa379470d8e1105aa131670282ad0b4622e2170c0471c12012470f8c95192613140a584bd07520b84094802b265a173c1c442e1809a0b8c17082db0e0a172c1a444c58996380c0a380471c12012470f8c9519264ebc26285cf265a0492262c0471c12012470f8c95192648cc015802902020844262807d07114ebe2658e03028e011c70480491c3e325464982e305c20b6c83684c5024d132e0238e090092387c64a8c93276a13149d784cb05b60cbc70844cb8092387c64993b5192a011c70485cf265a04b4262c4c509961b0a9dac0471c124ed40248e1f05c207449d58210a76b08b41178e0d067238429d8c769021d4ebe0238e090092387c9d8904b275e4ece0a4870aa7630b8c16d8706a75f04a482580290e164eb61178210a757172c2e787028f0741943c18124a0e3051483853a9839207ca9d3c22d0476175a9d2c1f705aa08dc2e953a3853e091c18553a18b7a08dc80f539f889e112c539539d81ca03b4207509182d214cc848539b81ba479a9ccc68d0d0e18ca3b7c5eb0f0e1dba9cbc3cb0a56143a847c6c1211d4e563188247049220b29afc35526bd4e4e1e5850aa72308d40fd538f805207da9c6c6610be61a429c5c64d25030c8494053838dce0ba2924d18b0a42492234dc48d27051a6634d86170d314e2632784710d21170e2cb85c2a70f051c09353858d821404283900106254e0e28d93818e4241d48b9537fa426421c33e51a58da646929becef9065a3c029bdc1490255423e28983d7211d4de624884cca6ef141c848528f8dce4a3a82ac59b20a947ee7e391fb1fdd4a3e38d928ea6eb1504834537387a210e29b8c5dd0cb619f29b7c23305014db62a09186a6d709e412b536985320c2a33ec63d0cf94d9e1f284450d214d962f786610d214d8e33190a8a6c31f743f4535f8b4a0f949aec7b91005406e1b683b120354d6e2a2873ea6b308dc0fd535787620db29aac64b0bf616dc161870aa6a71c5c37693518522) (ReplayFast.packedGroup 6 0x2fec0cb46a38dbe1a8aaabc6690dd2174aaaac0f90231554e1d78364aa731474a9c441d86e210742e15551878213f2a82d50502d5553e3388ffaaa9b02bc05680ba8ef315149cb45b78ef255342db446d88da0da2aa6c3b106c9552e22e9549878e1042aa3c02b02d54136327904caa6f1474a9b554580f201cc140554381ca02c2aa0c2390501385619b8ea3034e3852a9fc49f1c8113fe24583c109fd428e32e90a2a72b4e548478310a02b1b7480a553d8d66144aa9dc7e10d013d7e7b48f5f066a3beaa9bc6cd06aa54dca9cc48b077e13f2a9bd3610b5554d630b862508150d0e1a1836aaa670ebc1b455318dc6174aa97c19f01ca456280ac653203e40542db552d83de00baa85d3a12a160d92a95c34306c954a603087b108a9549e0d08efaaa2b16dc2dd83a50682194c1b249d9aa2a2762a92c53b0e69548e0a881189e670c5c7995521845e083aa8fc2332a0554762ee8c4caa3718dc2ee937110364a22a8cc26b04d219cc8df51ef8c4e18ac31891eeaa2f052c093551584f22adaa77d4ef0a15544e24584fcaa2303b4145434b8696126a852d0a50c62143aa87c26b217209ca830d0612a1b41ec26b550ba74201f41d8950aa12b4254107550b83e616daa84d3690c4e3fea12cc63d04b1541e2048411007e42322e3c65f06e210742e35505804e126aa81c0df051554069ca908f062540560f79014a74316f49d081f2a9ff082ca7282ef05ce00aca7ec149024d53ee1219066a36b15248da54f9848208240ea442fa5ee3ff41d590db085e14422d3c63f0d8e169aa7bc52f29eb53c4456850d0a1e1264a79c3d7005d53c624b83d50a1553be35e8632a06b11cc81a54ed822a0662a75c6650a8610faa74d32903e9539e949862726d153967fe92f729c70eac1c254e18a5e48b29b6c49126d947661df852123b1537e3c7883aa9bb1c2c2c38698904b11dc412533b8c0a4cea9a1c6d52685497e38d925e8e1b0d2c38654cf8c5a533aa26c39b2899513e09e944e8153085c05442b9829e0ae2142c06705091f5e28b87d6a447149491151638e36458a1a4c0510691172e1ca85caa42718e490942c58e360b129a7d093269d4d5636b9354a6ef14049bb516b891645aa8f4c6cd23d143b603d90eca95f0e8ca5754a5875a52925cdc04d1735503609d940ca82f0e74a0b53ef842e4fba05fc0df017d536e09c8110a663088499852db87624b6a900c6e3240120ce28f8832a9b310ac8cd41f7846e07da97ac32525e94bb611b92eca85b0514a16541d8af65072a0dc3b12835508e2c39422a82b1baca0a5273842e49ca98dc14f2635170e32f85c2a6cb192c9b252e1874e4b8296cc0c725b1535e11981f4a9ab08e43fe54d38dda2fe2a60c0db29814d36115934c85c3010c17045cd874a17329ecc0db27b153461d793c2a3530e948d45155874e4552357c61b0d5d41ae1d2906aa0b700f482d54cfa5e6026c0b554a1852e528286ad08d21aa058418850f7827a43daa66c6e10e6d532e2fe91eaa9930f2c299850ea98f1bc42ec50e38472438aa62c367004e02c22e5c137067e12ac1ad85cb09c5525e2b19496a8d70d94a358368a9870e9c211838aa983022c96b8673017552fe03e807703ea009405854bd808a04dc3a7525983e649640fa54bb80fa01dc1408667051552e63328288a96f038421591bea96b187421f54b38ce610f2964c3b1259107de2d881f6a58303cc09e92c0a963050c3a754af8286139a003c0370f421d3c0038356a95b037c8f354ab96be51b2a54c3db08f9529e0108368a94b00fc07383fd00fe00841b354a38dca135aa39c0e728e540c611d90308133026c04c8632a9430a54017549f8856038423e549d8cca0f1ca4dc64f0c65526632283bf0a420f925cdc1471735525e1cc849d07ba5136a268356a44b1c6c91252f58a7a4bd2a4ac16502c2422aa49c64f078e44dca48c267291f037c802548d877a0f92909c2792426421e84386808a6f1b4c29b548b8d561acc3834827899e1b9441384cca91316742cd86bd0d621334138c3a7070d09a6138862704d122e632888b8a90f143c28884910ab951f60a3947d024e12642855485a45e1042206c40d0822194c2e65483a11640241a086c3053e00baa40c29923b54d0631b9340a8ff03748df547d828e51eea02923f0a213f46248854f0a1538a67148fdd08323f42799c1e11e654bc609892f0a8f3131c0935057887641cca2390570cd610faa3bc7710f92139aa3acb5f287d2f962d18be4a8e70ff40584091870a02441c452f3820e4bcaa38c3e128db020ca36546f80f201d40e1546d818e0292a35c6530b6d51a60e281fea8cf0ea403f54658df21bfc07d54638afe070aa30c3a7084e0e12a2fc43525ad517685787df09c9516e3cf8060a8a30384a28545981c202f28b7c3a902aa12dc8b754578eb60294a2ac3db06c9514e04280d317ea5102a28c4270179110608f844106ed4d3e014820d041e0a749a7544f89c64b7c3ed544d8b961382a25c3b106d151261d583888b5f1b5c2d7544786820e941b2544587fa11f2a21c3af09e5510606983df014950fe04280a4a87b0e4c1b9543b847a01faa1cc15501ba070aa1bc22f060550d630e8442a86717ec3258692a8634cb4093542f87520e12a16c0f7024d50ae11b9046a8531bb439d52fd80924bf2162c6d70526)) (q (ReplayFast.packedGroup 6 0x85c6bc5465a8ca0462a5cc0df291e52e406056a182560494372932cad3f1b4c396569d8dfe12d4361569b9eea394c2508f6ead333c4c79284a11c995a5e1508312ad2b0f1cb49c45f0815574e41485352ba55a462c881850b115a3e22f8665215948a61219228ad1b12348b9568b8b4e357c90f567b8c9e59eab44c0f10ea15a1e0c58f2c8c2b0efc30a5667a1024ea42e950a18e364282935c6cd24d555963299564aac31c64ab0504d8e324132a75c46729d5572e32595caab8f448cae352a18d9a4a82b0bc6c92c2d4b1e2a092c6ab87193cae150eb8d9a43aa944c643251120a629a832302d20c4435696671051520e0289482ad0b04e43a856838c8259a2b1ec5450a5a5a0c396963d0d4a18949ad56838a8a185c30e935b0d66142a5d9c51f0a522ecab40c6250a1559fe30b872eab731ba4adc567d88e21044204930d0792512c9c4567b88e21a5ab3cc5490dd61ceab3bc45f087159d62a2962aacc701ecb315515a69a5452b38c3252ce159ce29d91f2ace314ec36d55d1891612246084fd1aba218942978fd0aa5b1944a96566faba2189429a8fd0acd30d54b34566d906e1edcb344e65893a3992b35c07308f9205e1de8816acd3111ca4656678c3a1cd2b32c5231795598e039847eacc3196c33d565f869e176c8e353638a924d8a851c63b2145133e2c886eb099e0e9caf3565d8a761cca390cd5f0e41596e1a08366acb3199421e565788961a02b2ac44f0c761a02ae5c6612b95405e31284128db71b6c80b4b918896113c5c843d397f6550c1e9843eaca7151c2c456518a5e150c2c7564f8c3a1894349564d8dde19b42e945f588e21a622eac6610ba90dfe2fa86ef0cc20dfc2e8564b8a72581e238858ea11b02b41e6841086c3194c8468361005d04a60a2812886c30d8420546ddac0e57422dbc6dd0b6d49762cd925cac7b58f439656498cca5782abbc2932aed590e00e9642aa7b15441e8953d2bb5591e080812cab8f193c01f80392b86571ab22c6390e41590e0328118ac8308e482e563f87020d3292ec49124b958f6355850aa8b7516ca1e563b8a2a47cab1cd32d02594776134823123b958161919604ac6f416c17545318caa14c2b1ac02b0052542a84ad09505d558ce133902aa27744ec27b56318c6209bab17c6db064a1cbaaecd5d90e7158b63378556ac5714cc9c9562984120b9ab13c6c12ac60f5428954f3a9e253cc285562582ce0f5c28956238412543ab10d4812746083ab0fd0752b2958761b583b8ac3706640cf808d02d502fe11680beac33037405e56178a52469ab0ac54f2a9d558e14d9562ac273f4431295d0ac2303848f356078c4a581ab07c6eb0a9e1cdab06c64d0e5916dea9685b6ac170aec36156098a1605fc28956058a6a405c35586ad2c09581e248854f0a2558160b485350622580e3188510ac0305a480855ff807a00ec16955fd8ce257429b3c64106aa0efc331864d0ffe1fa43ee87b726ce43aaafdd35706da0eb434853678bb64d9aafcd5bf15512b1e563831916f957de73b8fed09423f12afac29302d20c32298c5310e6957ce332845f0d29420e31e9082aae742dcab98510abe305a495b49e793ce2bbc18b8a4093cf0c6418d89e6a143199c85055ef9f4a3e5c2508e60abdb0ec49e155eb8756133aaf4c6ab09ad579e26884cf09260e1aaf2cf2b1f1a0ce47bb55e3845a0a02af0d4932251577e38b867121415776375854f0e75576e2a890aaabab1954aea55d98cde155c39d55d7863e4242aeac53d06461ccaae9c169200157462a790a8ab9f02bc14055cd861218caae5c5ef0d2957261e58533244e42dcab9c497093255cc31955c780e200fc01c806b27f247daae2c64f08be5522ae1c45f078e103aae0c3ad06d956fe13c89d0aa77112c32e953aa367145c8d982f6ab7b1fa417b55bb8646520217bc51722e90b3e148811705ee0b3aadcc6690ba156de1d7836c902f205ca4655b58fc21fd2ad9c6d90ca216f2a96c03f007a16f22dbd52d0b6d12068be84810ffd47a624591e8ab6311c4327852b2b5f0f2c20855ad8bb656ae58192f7170956a60b482430f81569e35c86bd293956963799162ab471dac3e255a1a0ea487aacfc5290a3e2eda236c41108da104aacec6290d854676364851f2339566e37286d70526458c3e054e5a9421b0a217d4e5085e53c2accc3d10a1d4b1e27486e5258d564e1d09592ab2f1b9c36b82f90e11544e28f9512ab2b147c938559381a6308405255918daa4e823e0c2930f81563e1aa948cab1b0e6ca2e558b86362842ac4ca450bba291aac3c6e30ba1561684f87feaae30d54ab85583809e01442ec5581906a1c92aa8c48b2aa13086610845483930724175557f8392083aabec31f29c155ee297816926e955e6079810ea52b00cc01b84a686b31f143d083588b73194c2dc4ffb85324a547fd55778dba497a351c5970d4553e614d94f8aaeb0f442a1850eaae70914120802eaae3129c946810b013e065233bc3550d9a16541df851d0c761f743db861521d619dc1f252778dae49daab7c80b0b8555b62508f20aad74d74946556989221b0aab3c54126f14a3628e928caacb00b41b093a0aac70a7401754ef8ce60f442a194f5048253ba2ebc6f10bad557632e955caac319cc1e88632aabf0da420452f58caa4bd2aaec4490cf5556e1178268aab3) (q (ReplayFast.packedGroup 6 0x15ae35286ab2e890d66408856b11f60d640318051009601a429b86d311e223b447a847f0b025832478c6d3087616043968617286923a67f08e2d08323f52408c8e906b215ac47d88110096014447c845d087523a6483856b11f60d64028804b11d22414476843b0b023fcc29488f09c4738bc75f81a71e55241685a890511d2018c034841708fe11242b588fb06b2012c0268e231d6a069cb7a50b590220d642b588fb0096014488b88f991da23d67f38fd9083238ca408c04b06b215ac47d804d088a5584b7a456b8ac20d640318051009601a426c890f299a23d448288f90ad642d4476848308963f9a2b5c9050ac2018c028804b00d223a4242844f0a3210ec47688110ad54e4e24893929f9701440268491294523d62b0835900c6014402580690dd253345358905298e23b4241844b2c7623d41b88fcaac771bac2489744a98f0f44b9750b58cde0f1c22148118782014402687f30fca45cc408848711ea243c37584d699cf01a403284f291ff070c0de8ec88adf1994028804b078e42d21acc35911da531c032806909e6154c48743598ade241c1ac86c911e115be38a88ff0daa1664a6388fb00ca01a426c84f311e212e482f856f2c7615ac3f987e505ee5c122b7c6d5003e111422589050bf64204382869920660ad486c4359a98e0d6447d852511e10d6626c94c711f6464447f85a100ca01a467388390e8a15bc2b580d7089613cc47883592e0b23e42a7890e99cf339c39248ff91fe241c20b806900c6531cb82847d0906463632786d3231923fe48788ff0c7e1b1c03194c700ca0144025804d0dd229acba588f506e2387c75881a703863c62ba5c54f11e24e0447c570591fe5c14483974b009e441c535890f0d8e531c47d84d9232223a4856864f0bb65d3440485c311ea153c47c971311e15d3631f86c70ff21d0c2d2921f069e145428d840b079623e2ba5c90f298e23ec482844b11fe019c03486e914d61824ba5570591fe531c47d806700d2243c3748a6b2e0a2414304844b2e9717747f457058da6531c47d864d2c1a198c34885db11e24d7429e88e8a98f531c47c8545121d531ea6385752e091ba633486e92b055c16478851f0a3a241c47491c38da6470aa63d4c72e9623b2a63c57b0aea5d442be8051009e007400d804b09b25d4c70e9705034237d40b5854111ea0dc44658a6b2e9a531aba9c1a71e2a106478d575180a2012c0268ead1d665d3e20c8decae9b19b443c574b8a96243aba4c3a9076610e2ba3c5f32b0d50ae01e942aae8b013402884d6a0c31ad483057438de60a6c36145d38daa17c42e9574182d25cfe2979574a4bb014424887190d8649742ce908b00e20e1ab9ec267200910962558ec0883f0e9c212847f083e18ca923c0f7248d519e0289466ae770f1c1fe9739868210f2b41c5232d055cde0de8f22ae6b052491f57339f2639742508fa0a34f14848d357318a8a53dab97c66f08855cb61d38388a0ff1b7c83f54e58dae1c6431483d729c9567638c959d0a255cae35985070e7d5ca6a1696368db70c9436d43ed815a104a1f3c3ed0c160f9ab93d6171abe4a82b92c8370fba4a22b91c6390e455c86326962eae3f08dc0fa571d853e091c189571b8c9a1cbab8cc3c92d955c5e75281a71c2d41fe32f907eab73023401755698e3255a2a8ac6d7007a00ec16845d38dd219a4adc95150ba53e4672d84a31f2159de1e39676ae2b384474f81a71e0935e60238d78a15b198c856535d8c8243ac291935cae175c2c20557138c7e4e02b88c64f08e25c3e1e5852b08155c361f88690ae17064c20756fbadf643aab84c6910d2603b423e56ffadfe15c2b83cf6f0b463cdab82cdff0afa389ab81c52f21dd5c0606f82632bc55bfe418921eadfb147c90f56fb9abe585ab7cc66508715bde12d80d104ad5bd67f385871e59580e29781692c061f02a75c3d129d55bceb4795c52252039414356f1835638b2b34c63f14754d769ae9668addf144c2bc85108497184c125481786aa205ab76d11f0a3e47528e8c47123a1553622f83c70cca44dc21c954d0b9a570ab75c48b06aa1474253477581e204c43ba556b86aa55ac950550d8d561a94a8684ccadd328ecb73c83125214e06245851f27015b962ee85c2adc7112c51d96e19062408220ec6df08395b7e076847eadbb1d1481356dbac3e28eab6cc52921d6357c39456d78bba5982b6ac48b0a2e4e02ab7d56f0fd155c62459570ada715441e88512ada318e451d56cf837a1f5a22bc62724d10f0e345863286b3122c41a882f0f9a427c252917320160e6422b83c306b15b36331935aad97193c85056c98a561e6a8d0c54323415b1e0de96c5a4424b32b61d54521995b0603d80790c121c2a9dfc6d5277d5afe2fd8698ad7b0784b5b424b84960faab5dc447077a481a9dfc6630dc2432a2f5d3bf0bd55ae636991fead6f1ffc9b092a0970b06ac7174b018a66404a535cb8514d62c02b5ac5fb0d215ace2a590c2ad6310e4b57c3a90711409e0de9026ad5b0f442a8850aad571b9438450cb8c9617eca1991490b6a1a448658704ad5303a414552f1a50e4bc2b53c023024d5a96049816aad47106475b4a6ba4fe29aaa1dc3b52875558671981a71d8146ae32686d32355428e13c90a283a7074c15144cf8482558212fc6eb09d242ac26741cf845a073c12f820c9af3) (ReplayFast.packedGroup 6 0x2f1631586bf2e090d9e3808367196a2f1435886210c521af42cd804d009601444da843d09a6252485f8972978b2ba41b38605047a048c82e827f14b50d9e2cc859d0c0a306c310967b06ce08f430c869708f21c046778d0920ba2f12684c12311c933be310823d0c56166c091859f042209aa60dc12318362cca65ac5990b3632d260dcc1b0e02166c091859f047a0844310862b0b3209ac13980df20764eec65ac3b527ad306e0918a5a97b708f435885990b361aa486290fb22212f166658a9495d31c042ce85992896048c6658b228247167c2cc8cb5178a1aa489881f50c321cbc35886210c525474b6c8d092b124794382870702965da49e1868f23ee204487d939d01ca037c13f843d064a2f1465a86b123ca4f0c35487072ed2052c2cf8599226207d42cd8ae9188e2bdc5ed8bc32eda0dc460d84e902460464bab8cee95d31ac435487050bb61c1c2cd95c72a2a2be456f8ae12eda0dc457484e915ca4d7455655c78d621aa438285db0e0e287451295c709d228c49ae8a42aa2b07846868a7ea3ef18a435f85990c3200e4a8a89a910da23148fb81e11a1a24b2b6cd51d196a1aa430c872f2db20c8c5e2890f12165beab6cd51d0d5232d430c8bc50e5e1cb4347870123fe062c19193bb16fd54762cf8599196a2f14354913103ea1864396872f0c421a4c30293c32a3a06440c58d7d0e025dac6658a30ab8f166c5238a1d146a28941b8976caa3b1864354872f03261cb2686cd1118b60f7c68653cb99da093467852d586322b3a888c6210c321a5a6a4cc631a920f7c6a64ccba79632c265accb519960be488883272efe292a888c32717160c6c6a94ccb8c561afc665806b00c652541894d178e02164a665d1112db232d46658bc50b324b5417c82fd1142228c5588a531022345a888c6b10d7e4adc895951d0d621afc89592b7196a2f14314862b0b322f9c9348169292a571c9d788c5137e26a44c2892d03c24442bb7cc5919da093c67456d98c561afc18988712a3b21b4a4a4cb5aeee54746be4c7b996a31ec0d38cd299ab335466b824f18ad5476bbb951d1a02354c19a8d44aa3b5dbc68486b10d7e1aa4b6c83272a2a0b440bb8115031a54748ae56d9adb218ac35f977d06255e062ba8d8eaefb342435886bf292a0b9c03595e2adb30c546848ccb178a18a43158599256e49a45f394952b8e26fc46289a9125a1b2c31f96d912cd5ddebb7859b0b3e5ddcbbe822d041e5e04bc18171256d5e0e35f86a9064e060c1685781aede18ac35f86a9059a4da45c5977f93ba354abbec6b10d7e0b9abbdc9dd17155dde6848bc50d621aa4bbb977982aa1c1abbbc6210c321a5c349977581d64ceabb9cd371a2a093c636576faede2f1431086192e9a5cbc34a576faea25dbcbb8c58726915d463589750aedf2f1435886a90e0a1a3c6be4ccb8d621aa42ed8ccb0e095da62cd859d097a0e2268fcd050b46347abadc5250a4e2e8a890d0cd2241332e2ed8619178a18843498bc50c325da4665975aaed31ac435f912aaeb72f142ed96faaeab498c1935705a92a0c42b7dc6210c321a445d880ed1fe1562635886bf05d15476b8082e699e733cc674542b86260c9a80ed51d189530fe0f08a4a87db18a430c83ec980b08dca1583b708291c862cf859d2eb5169639085a4978b5c142cc859b2eaa30fcbb485db218a1c0417c83b1180a56246c08d5d0b32166c80e96fb093a362429c8bc4ab135c14baa8c3f2ed208f4bb382f9180a4b548ff8afd2b12292abb6cd611aae0f7c6334c05aed25d542cc859b218a0ec417c8701187e166457b8c0523fe312c18c8d811aba354c24e84a11b12064465851ff8c321aa48ff5769aeaa30fc35886a92eda1c0cbb48d92aedb0bec35886210c521afc35b85990b361aa44d489ab188e364c8a884ef09d22efc1a48c1b1ad617041b88d2917b6424c23480b708792f1650e85990b362f145e1951b15bd34be64f84a11a5d4ee630c86a9030e062439a4c3faeaa16642cd93b9209643143809767076a30fc0e193ba987f5d542cd859905f25c1461d8c3f15e2546c5215589851609e40f08d06a7735c142cc859b2b1230ec9dc8c3e9a2f078468b5589aeaa5c146c982fb2b1209e469d828b01d24482bb4d2d51a32168ca688d5caeab1ac4354975520965d7cbb38707076e5da40e193c0aed7346469d824f18e55da635886a90e0e35f42be8d8eaecf16642cd976580ee01d43045763889e290abb0c65b26fd5d7e2cd85992eaa08ec8bb975d80ee0a2abadc8ad216d5d5e0de8c3aab1316642cd9588ae9719e469d572f8b32167ca6b5705ae965cbc35885990b361aa4baa82372e095cbeba5972f15f62e2435f86a9063e0b32ba5d74b2e5f0a94b9793af2ead5d660f08a48aeaf16646248a4903c23462b97c6b10d7e5d54b9782e6aeab1ac43548704aea31aa4383574d8b32167cb8f574b85f22beaa6dc00929b54f9607f93e4ae5f1ac42cc859b0d5208c4b82c7072c1b0edc30455ff85560ab479d54b58766120a93cc4e924f1528e30f86270d25499e36b95ff24cd50d60749540a1cb0ecc8724ef59dea37041278efea22f41d496650b59e563fb42b48fe49fbf3f7c7bb501d95ca30245188c0d2a3630127efc3311e553ad637f905e920b185ca5a48fb8ace15947ef48f984f2225a478d56320392046302860700fd))))) (q (q (q (ReplayFast.packedGroup 6 0x315c63e8ced19ea4f5cbc1833f095633fc1bb8ba918321e9c1aa87d909c1315e6ae857f0b0a33246298d8898ab31445f780d3133e35741a786290c32103c67b8cc31ac235bc2558c550af235ca62acd6f1aba35c4629c3e3093a2e52628cbef018e034c2cd859d2e5a0e3464484351ae52fbe62a8bef18ce314c637899f18b203142bf8c69019a31449fd81af18ad317eb968c5b874e4f42629cbef18ce166c2ce8c6f18a65cb462d838c98a72fbc6338c5318a9316e21a8c69019a3142629c99f18b235741a786b10c521afc30c86a9035e315c0b98171082631b439a8ba102c6059c809925c97df2fbc6ae833f18aa267c62c8057069e31bc6488c6901b2317c6298cad0ac215e42be8c6d18ca31ac1ee84ab2899314e6298d5d069e1afc354815302aa5cbc630958918ca316c1688abb855a2aea656c99f18ba3162648cc6f133e31646488c5117de015c02d80c50afe32b41ed931118aa314c0788d5d069e31949934cad8856315462980f11aba0d3ca118c6518d612aca274c9198de267c62c80c5019a032c6348c5f0afe070c9eb86b10d52054cb824bef98aa267c62c8bef095631bc635857d133e31640a68c5d818a070a5f7cd5d067e2fbc6348c6f133e31640a68057018a35740c28c6d292e44746354bef933e3164062814d28c631ba4cfc0cf01922fbc9ef8c51133e315462e81a118ad31c61d9933e98bb52dc637499f819e2fbc69c93df27ae31c40648c512f0631746018c670b82267c02593e51921267e6ae85990b3600f44cf85a318b532460678bef034a315a5f7c0d717de35749f8834f2eb20cac6a64bef97de34e4640d3d722a12fbe0648bef195a321c6ae8d3927ae32442cf859929ae31fc2d18039018a166c1d98ce319c232042e089a121c6562459a4ce381922fbca0e8c8e99c3013ca8a90e32b1132b60648bef2f22108c6474bef97de300e213979097df186469c8ce102f61aa40be8735009641bc35e8629296e142c0ad80390116422c077978327ae167c2cc94d701925e6420b8ce31b0a32b402b805b1aba166425181110ece1db43d387a31a3e2fbc601852106b9347e6ae834f1aae505c68f57999a72022c85c4ce1811634e467090b8af23166c2ce827099c310ac0d28ce0a7af0ed4bc84d8d867e0dca69cc0d527ae5e6406b8d33278e34e2683c215044e088c6834ce399c63244a5b8d8ca9b72d7c3b494db01495e9e64393bd191d4a1e943943eaf4b0e4c85757a3872e42ba683c5990b3e07d468357a19a424484660579f81e61d42bcec4752ecd482e310862b0b36167c117820f20a203b49055787809a5e1abcdc39f08aa43c4270579981aa033c62f4cc5828204cc662578f89561eaa690c049008e348256cca19177a2b645dc951b17753596bc78d64a7e3035c9f8576d8116024c0ce532599d25e0c67581c501de326435e86bf021205ec9928cf10ece5db2af6c23d20b935766ae94d11aba57b48a857978afa4c42384c6b10d521c22b44c1312d115e560a381c2af271ac42cc859b0d5211c42c390c50e0d5e462cc859b2f2152c61ca94b0af231a3c8bb512185b64482bc7cd7b0956331abc6c489094d5d2e6c9974b1aed359e6b984191acd1696363863f0b495e2e0a3923eaed3013407f95b8987b0ea4bb44c2f8d621af4603c04d00a2134a5f8cbf1187a301c28b8c2ea4a3012c9285789876613cabc3c0f721155a4e31486192d255e1607b8784a75f012c9d7572d8b361674b9655b98b3e167401c95b8af0708b41319092aeff021406880a2aefb15ec2855777882e0dcabbac08301455db6157810eaeb318a430c819308162feababc57b09e55c96023821d0e955c160aa8708adb31cb40c5872e8017002c051527384a649caae3c21b03fd549630c86a92a494f5e06480d519054b469eb81a1034631e2472c04b009e09ca1a4c6b10d521c1438381511021048e09195c71682188431592d12a2a296c13988e50b322cec1a486bf0d5227fcb97831b1a8a34646a9832f03c2340455f978305a24ebc18955c78692351430c86a90e5a1cbc197818b1a014b460918a5b0692048c35886210c561aa413592d10e09547631086192eea1a5aa8ac59b0b3e08b4108547782aa43329ebccb7035a31f29e4d72522294ebe01d859f0b3a024c07c802ea6bb1864354872ca5a3166c2cf91f9846208421b3c06703e90d261b383490d621aa4a688702a3ef01ec03e8302993b32746574cff99ea33ac2e08cfe9a5f34bc6c951e5857e4eba890c59b0b3e4eb2888c59b0b3a0e242a68386a1d312aca2e4d579aae168c687434986ce18641a486210d265cbc34880ed0472048c35891f90b3245440ab898f21d143ee85b8ba098cb319463584a118a534be69485c11ad50d262cf859925a20d22679d4770225311e11c951098374f2464c498f9b2635742d18d188693263c1a483670b32364c6ae8d190b46454461d815722410d264c7859b0246167c11c821106ce1ac435f86b70b321aa48a884ef09d20d246c98d5d1a3234a46b585c10b46311a574ccf319fd263e1b385991b26357468c8d3b0b46312413c8a4486cf048c2cc859b047a1c0460d8367131e412c862976721620ed41818ae9058634bc35f86a9031e40f42c94d2f8c521864207828b1aee3574639976b07be2872684cd2f1a6933be65893d319c932d6624975915f5) (ReplayFast.packedGroup 6 0x1a4a633c51d26cd319633284670a864dca630c6d32389317e47c970698bb0c8c62dc64d2051314eb8697088b7300f401f85b898a31984ba34c218d925bb260cc51f0d9219148ea87fe98070d542948b1c97df1934b4f4b1da48a357c8064a27808a5a224dfc6e30be61c0a153c2a7094d26e61aa81e11e7d26ce02291c893530784b4547f7a56e0a643fb820b0de220f24cbcc030825261686791b692cf18e439349458c8a4762496c1ad1d1d242e7018e91035a3b3200cd1250031238e0bf9010918b1d2417b486d8c725b8a038cf112ada392a00cc01917de259c4368a2713522314035803d00de078403889b9051609e479b4071944e26a401e803f0c9a5a7c29e8d6d125900664b38bef118a00ec01c89bf10da26cc4d48019130a01c4297890b033a0c9c95b88e2921705a4485407183c2191c18e89670da201b4035803b007200f401f8071132e149439488370fba4034935892d0a660f2c2048e5127f2128458084f31e91006643681e10c8e0c743688039007e147c3948837105e1f7484f900d251249ac4968019132e0bdc4a295c31832238a00cc5db007600e400c803d007e01c429c91230812394458e845d094219b437185d11e9213a41c249b3918a21b4368803d007e240436a85bb1372176c2f89761136530662ed92f71639300e1e3848297df43f44714be986e241e25f2c6cd235d2f8e1c384d697534bdc105870105c92c764dc85dd13652b4e37986d7052255a2561c3552019289e36c952c915f013c02586310c4a09ca3d7d46d0832308239ac33f00c21e7c974837288830e94b2d436f84c60a2216ad33125ba5032169c6ed230908060de9222814319049af4057933e357435e86bf0b32167c35480a100ae32dc0c4818102de061c6638c97021232fc251870918f2032c1008cbd199a535c65c903d0b464f9a100c057019a032c66193d71979015e050899f1aba0d3c31486bd0c561afc30c86a900ae06040ba818f031a33ec39a85110622080467b840b019a0f7463e8709022a2d44678831915ae147c5694201933e028402b8181040205d466992d103024f5c35f81750c560634188859b2f06300c67f8a6a8403028402b8175133e060435f862b031a0c4435e8629031e144467d8d5d0b32167c67680cb01b231f467b870918060454100849d19f207e430c86a90e6a33ec67493cb18a228a2100c20119d24f2c50142018d621afc2cc859b27b60b549e682eb19fe2c7202bc0a1133e357402b816f02f605f464c8cfb0946080467680cb01b231f467b94b719f908064cf8cf1193235741a786bf0b32167c35494d7088233a416987af18f9015e050899f0d7a1afc084870915761af435f81090402028401c8057018a18a42cc859f0d5206240c393b90a220dbc06680cb17c6161c1d98a2729ae4f5c670903d115e06b466f48af9aba0d3c2cd8bf117420f6c1f6908b00a232740288d5d01e2128c99388af1a960abc6874a27835a335a1b7c6bf0c56061c18886bd0c5206242888d5d27721c2402b85990b3e31dc64680f109460dbca6b8c8327d2161c5d083db264e5e9a1b7cd5d0e12062464684a3030e321435f86a9207a2b0c63f42018142357431586bf0b32167c354820129ae11045138ba9030e40f4188836f191631dc6428c7f09422b0e1578ac286df1afc05082010882289c5d4818703121aa42cf859929ae40f46ae80cd17c64f5c1b78d7f1952344c6a78d7b0b460abc9e74be3835a336a1b7c59f0b32535c6ae8c572e5a4f5c1b78cab19364f54657849d17c90dbe6ae834f0b3212841b78d691a96343c6ab93e686df03c41b74ba9933e2aee9688cd2944f167c2cc94d71aba0d3c354899f0d7e05bc0bd8cf9193233a463e8cf105a612843d7c2af019a2b8c67b93d715d111062cf80a10b32535c4cf805700b21af435f8709021205bc9924201933e08046768cf91932032c06c80f118fa33dc6018cf506df12ac2204201814218a435e86bf031205bc9dc851102121c24100836f191612ac3d7436f895203340658d331a6a5cb42558d308403016c1b787af019a032c6998c5704011ebe6418c8718be4fa21b7c6bd00b61ac41b784d30402032c63b80f10882322a384c0390b3e1674928444180b63574250944e840335741a78d35193e342469b80f121ee2fa428d8be28143267c02b8d5d069e2fbc0688c191576315cb9682011a6233b465e8d35095611040c28c9f1a1203c499380a1144d11066ae834f0c5218642098c531a6d08063848ba917de031c4cf80c504025e0c81d8c7c84031c2455d93d71832315cb968ba9133e015c02d8059018a357462d903b19f233ac67f8cf5067e12ac1bb84410f5e003c1004c5b8e122ea44cf80c5207632da384cabb27ae30643844c578d621af462d84d2957730645d48bef01a2034c4cf80c51aba1afc3548cf71a6635bc81d8d412b12070c0a68ca72e5e0b442508abb1a2130660628ba92622306262ac15518b930664cf8d0097532fbc4cf8ba91832161c628c57b19f930660698d7697532fbc06986b10d7a2ea426984d10a8e5e446bb4ba997de0344063899f1aba314462a8c571752306465b857f0b0a33246298cc6975335742cd8cf9191634d42bf858527ae5e0c6648d7b1a460f8c5d44c579aba0d3c3148619082616146804c198ac20344063899f00ae016c6ae85990b36)) (q (ReplayFast.packedGroup 6 0x2f129e5c0192df52f6e00c8bda8e4300643904811803220429dfc0192e614ee600c94e4a7370064a3348f1803223c29cac0192a0148b600c922ca71f00649df50cb8032432a9c2c0192af94e0600c95d286c300641b0537f803255da9bbc01927294dce00c9562a6d70064a7953678032589a9b0c0192ae54d7e00c95a4a6a70064ae4534d8032566a9a2c01929ed4d0e00c95d6a02b006480a533f803254ba81ac01920694cc600c94eea64b0064a7a52ed80325382412c01910492e6e00c8b9aa1ab006486a52e980325282871c01921c54b7600c9420a57f0064a41509180324242456c019115940c600c9030a55300649c2527b80324d0a847c019211d49ae00c9376a4bf006492f5161803245828b1c01922c5456600c9158a2cb00648b2515d803245728a0c01922813fc600c8ff0977f00645df4a0b8032282a40fc019103d25e600c8978a0030064800509980324262845c019211520b600c882ca0a3006482850478032411a017c019005d01fe00c807ea4cf04dcbc7525d87be36ba928c6b50e0d48e64c08971128210744d8473587221cd204dc09b07b148d600c8bc520dd437636390dc8427084c91c82310e1548a627485888d731af435986b90d5658e2334c49709220e32107c6710cd2083a8bfd17f036606ac74852258dca5a72633c6cd18cd35b60248d6c997b32f49a6521b819e536a8fac049296147be1499266a0c31b048304d79806a35e28ecc6412b1d1836366971284971834125425f8a92097a8eac6c927013c5e36496d48c5f18bc78b51c98e3648a28e2c3b52f2546be2cf9742a2e31b34b75441d8cbe1072891c6412ad544763209536a07f1b5c81f40078262001a6adc0f31ab536361c88d8ca233085ca3451038b3a5c6287ec4932c7d43ae2a894c6859f1b5c16750798dae48d2837c6d72449415636b9344a0a71b5c9a942cd8dae0b3281ec54f2c753ede36b92ec9e7f1a9c35486ab0d4a0ae278ec64f2cf93c6e18f95f49e2f187c8f746f18de253fa776c66529253a9e9e190529d1f1b5c81e4e418c7a4daa33bc7130ced0a1631494ce821f013c142403b80320edc11d8a0a800f03c4087400387be001c3ad80a50006003401d4e21868a512a6d5d4050f0535fe16d91e09adb035cbd2489d87be22726b4cf2d035638ca6b0cf0b065e3e0a081c2ef05ce040ca7e4d578caa41526a0cebf035a38ba698c1a31bd9348e0d08ebe92a30c8c45c48ff91fe146c28b896291ff254429289808a6314c447f8673114523fe4cd804b00a214c467e843d078e0f4449789870a3223fc4e0919d12d123fe399899b00ca018c00e801b00960134191816b11fd33f630b861d087914c62988d57125d14c667e83cb290e14c44e08d411a4514c636986550a61348e4a48d231a6135064cd852512d1348e4a4804b1a82348c7174d579292266c2238d310a4625a26a0c05100960134ba78eac9a73128c0788131264d34d6031801b016134c6025804d1a6134ce6df8f1b07be3c42698ceb31c42348e032806300a2070cba94d1f80a2013424886e509a5344e6d583e11d4d14c6298817b2b5d344603280630385343e78e8e0108323c5a684c5631e3933f62ad899b130e252467e8cff8a2e25a267ec051009623a2675d187272e4db48d490db074e0ea4204816f0b15338e22e91bd087653049864ce18ffe4d848754cd7ad1e117c1e386650b3a166c3588d5d28920d3c21c969317f214e495f4ccd84ce52e2661c0192d1e44a411d845f0cca0f1c89b84392bc2037c82386a90d7a1ac4276913d09a132f600c866720721b8c9d4905b0dae432a16ac1c505a932e621b84330c650b4636b82d0995b037481d4ca7829250149738125025613249964c9fa10a10dca474c9da2ae030405e848308fa0254333949a99370064a1d4c998c6e18e459c435b867e0e441ad4c97846a0b0c9c7931a99230e6401b80d7027e1d2a645c031018e1d02641c2fb259d31fe02484df09b6516a62fc6f30ab613325abc0190d661c0ca45823d24352646172927b05d123e600c90310d1e3fe2450c25301512276067943e912f0e641d08fb6911f0be436b829920b60b42445c6e70e0921f6198832d1e0921ee01a92a890ef05cc0b8814701fe0494bc5939b01260374a4080bd202605aa439c44f08922d5a428c0ff05dd16e6333824304d501be00c807f21c608ec382406d803203b481890e30e0901ae32585fb25d500fe00c804d220500f6364851f23aa544a01dc03707be0e648fa401990ee446400c4039906e1c9a00cc06d0072006443d40398032214401c85db0b720064035806f11f20a2401e803f18be223a01cc01911f200ec4398039113a225c43e86cb0cba4dfc428483b8c2e1ce2036c03b00da006443e406d803223e444b865d10e600e444e86cb0892484c428403b80760064450403b91f2320c01d96b30072006403588f900de0a240368c7f132100ee4398c8b25f220ec3a396b306320064035806f11f20a24036803b007a070c44581bd1c823bb4156833a911700644454c8b91f2006444b4c7f838645c247cc01918ea228201cc01900d601bc01c8c91051100e600c8c8b192223e463f8039007a3db46e382531e6d324663f8c5a991700644284c83803223e44284c7f864621de00c887690e700644394c79ad0641dc17b4c778c9a5ae2637c64d0cc6) (q (ReplayFast.packedGroup 6 0xda2427c51101fa0462426c03101a242ba425c0dd27f5212609b839509561392423c0d3287d20fe8cb81268f2b51041ef8794904705a49ca481b84f229f2404c5990daa1b0a3fccce1242247a2350d0e32ab51a7e0a894428c2b08cc16645c98dc617c42e2c6d50e09170e36985f3221a4e34ac191790e060ecc0ab806c8b570c8c29f45a988822ed4adb84cc845708acabf408f811e02c227ec23b045a3342253c3b50909121e2e49038877b0f1c9ce80df20e610f2159c7130c2900e61de8039090d0ac637284e9229100e625382b1056600e42ed85ab09fa16a4b59881a89fb0f042e184fd12ca4d8c4a544fd8d92147c245913b09f916a649885a910b5170e01a85c310121f943fc911f0b4e25522d5c2b1056616aa01cc2b1056600e42d5c9a30c7e1b1c2d588030fa21a844af4039894e0ac41598035007214e4238864f0bea4e242e2968f0c4a199c986840b015e41acaf1869e9037259443585a9863616a234fcf4f1e8a170479840398072247c31f86c70b56200c3e886a112250ace01c82b30636219c03585fb10b2171629c84710bea4e2498682330cce573a159c0390daa0acc2e2881b0d3e532c2fd91d10bea207c385481b908e16a441f45c58d3e11c403585fb0b8a42b4427469f92be16a443345c589de13c429c84710bea4e24119930d015e01fa159c9130b522162158c4a71092196c01c80350066206c365831925f226b441b883512aa202c3c886d505660ac4178828d0d3e234444585db0b8a07f4967481b9092244c42386390cb600c401a88ab0dae212c18d881b04f2255412a86530f161e3c41b88230e4e19f434085150bb611148f5908d202a0454477831f02c241547b6881f0331212e42e88498d92147c27e920d2c8900e69a1803906362172422c0e708fd20a66d88ddb095637523ddd6630b151ed611a83028ef311e49014487877a1de4243894f0a5e211c01880331bbe39dc0c692ed11dd121e1de8779108a1ed436480370066121c94188350f9a5e3441444878d9200dc01984872f1a1f343dd44878d924a0c41a87cd252a121c425884912d622d4372831f2469212eabd96031161211636483190f7600d40198d5e905323dc479852f09d2224c9b6944707d11eee41a92828ef31ed43bc8983224a221a3bcc4a70ef21454477852911ce4db447989092d6615144758ceb214d1de60b487bb108e14a44228779109d1eee9c281690f7614a441488a50ef2230a414c169105221643bc886a90531b24018803500664ae441b88350f161e4412a832d05651eee44092b711a11ed618a831b10c220fc97688548f1b1b84b6645a98d92147c27e920d23a50fa601b88651f2500e632285210072212a1dec4a711360ef41f48537006200d4b5c865110b2218c89188612c7a21aa1f4c85d077b1eec63b83e90f6a59cc4af8031006a09e412a87890f1a1e943dc85a9077a24ecb5989a68f6b14dc48943e998ee14dc3da892704f20fa43ddc31518c10fa629b8031006a00dc12a87890f4a0fa4b39891e8f6b00c401a80370c9220a428e928d0f6a1eec3e6878f09fa1b44630831504aa09e44818321117d20a66308031006a0c5441492a1100a1e3c12a827912fe21349c08902905314ecb4f861f23e625dc41488fc903716a440d93708b5318dc2d443e98d9a4d021dec031006e0ef431d844907d1226e46f89bd24fe226a46dc0fb2a4522ee2fd8bae91271b94ab3484b806200dc1df852107d51a8628f84fc8b5300d401b85dd0b51129e42586a112fa129c4d7938114d51a8625389af0d42256c28b851d131614dc49146a18d4229aa432c031006e00cc6e7818d1cc51eceac287b28d43129c4d78323006200dc43286a11176256c24586d1252a1f3c3ee87b7201a267436c919912460efc32483ea8d43129c4d78323094e26bc97a8923006200d4819899d2246256a27ec48b2529129e4ad88650636129c45d88650c8e13f449f8a6b112656a4610897c894f1b244328035006e00cc18e900f106a1f343c882b10d4229ac44984a711b6147c95b816912f9357e3e68791252a1a8415849ad8c7e44546af85aa89fb00c401b91a709fa248c32289ad211225f201cc7b7007126b64ad84fd124619148d38031006a00dc36493310e5220dc3db878b07d6184c9f244fd89fa191c43244fd92b61b249ef84fd135a199401b8d5d27aa25f4826823f234e00c401a8729106e1e2c9f2c25b10c94f7e9ea897d2662256a9eac95b234e1b2428f848b252a1f34ac053438d92147c24592950f9e1edc01880370c8a4a322d5c035006e1b1c2d553318a2a1c6427e89ad109614a429289231316193cae294eb26624ac227ed3431246256cb0b88350f9a20dc3db9343124613f44be8031006e00cc3648529094e0f9c243844f2342262a9a1ca6b10ca4f7c41b93d52e4659149a193e512f94f7e9ea87dd078e18e401b8d5d006a16ac4ce86532392224a8d3c31b10c913f65358639006200dc29083bf07d61ecc3db909f106e4f7c8d383150d3a1b2c27e88bb02b60a4c188824311254f9628f895aa7bf1c8c9eac6c912b5422629083bf0e4e42241f5534390960c7445d934314d52fd6068821917ea5dfa905d3ef055e1e043b680068f7f1b7c1b8865f078212343df841a80330064905434980320d229e8c0192f0d439600c90e4a79f0064a4a4bc58032) (ReplayFast.packedGroup 6 0x1afc35e8f5ca77b4ba482c412981ee04a29cfd39f0a064c440ca539fa622067a9cac3af2a5539fe4be8e7e9fc70ebc1a2946a9f633ec47f15389a562373a849d02f26213c1e84984089df303046e74e39829638e24afc23b12bd2f569de89ac97733c1c77c4b9197222f545c88449177138e638b8127247a1bb49964dfd9c7237f21d4c3a907154df611d95029e67005c00a816a941f27745c08f33141d4b1684c843c9f630e741cb8fb09e0356d43404ef1a6fa0cc49624e479c8e3c041568ef09efb04e4bcf4f67804a3d9a6d1c033006e00c46d14e4385ae1b0c3158f7c9b7b0b5c1084d9b9b3636f26fecdfd1c6e04d47214f6386623d8a9c0c54f02d5366e06a8d9a9b7b366c06c80d11b7936860198035006236829b8c0272a8d424e1d9899695d32ba4bb788b4a1170f1c21e4f7d84de424a44bc393112d373e6e7890a9ecf00a40b54f5d8212422a763c1af1d8d3c1e7b38f7d066e3d7277ccef91e0e3c021e7c43f08760f3c1c44e95808a3a5271cc1391c714d7e04c802ea68724fc0fc859f0d854d0601383889ecf0cd419c8f6685470a8c0b552d999161d8c96c4e958092011c74a4de9808a37a2998c04f045a01fa741c2ad1d0536e66dc8db49bdb010c6f64d8385061ff41938671045a360a98cc0dd2f294c2691f8ed2a5e33bfc70681a71d39179677f81a11d390d7681c827280070f7ca2080030eb617943d0835c9bd3010c6f4529781a6031c7124fdb80664f826e0c0d301ae3702743c0d7252d1e561cc87949bfb04ec09c81311d0d37666ec97751c4935d66ba80a30106386a4afc04b12bd379e00a80b09b9f373c0d581a91bcd370e77f8f6d066a3d926dbcdb71fd20e5c7e64db787420e4c7ed4d9b9b36033c06b8dc29b3736dc0698ef89b3336646fd80c71b6d365e6cd8dfd01a603346cb4dfd9b7a031c6fe4d9b819e035c0648d9aa58b0cbc7ae48b18dce22c27b1c32f1ec54b0e71281a71d6d38e609f81331c714ae602580db00fd4a5e0648e24a1130eb48444d99819e03246cc5295837e070403f52678ace3dca927cf65065e3bfa91ac279139d42260739088a41b146c4184997932e1212901c61b0c5a10428f5d1150d8e4b0a8d6c2791391466613a9198a34f3b7478f81a11d6d46668ad9169866e0ccc782513b9f120ce478f4e8b82723a2a122c24522d209b248fc675273e247c53d512380a20e9403f5039842240e48205105849e22d287fc0cb01a2365a872c0f1023d432e0229266a11b3b0c0d38e349b3f020c6cf4e8b827a04c47454e3b8266050471d485384f2214a844c01528e53cbe79783371f5d41d602497a29e0f0ccc783502381ce1212648c7691921407e3279694a01b1b5480f45738ae6493a7cac14b09e53d560aa94429e9f0f6c29f4f4587ba5042798c39928a53c261cc833f0f293c0e30c8629081d3bf67818efd06663c22786cf5504323d92775c2ed01613b16984835a9cf7052c9cd4e5f845a08326fac29926bd37ce15090609bdf00b49d04dcf836206940d78de88b7b373c2de81a11bdd373e76585bd1c01002687c84a1001200443ca4da5a0765de40e14d9fa5e2028a6afc13b0ea133ae30b873c99a333446758ddf07ba374a396c72d0c2e472a675c3df07c23f1241dc83b0e59335e7068ed3035a3a72668cfbd1bb20f8c7f24cc39c1a10647b84c618da61b8439c86172db12ebe11082251e6d2ea622590ce950f59fc39c44ad875a1212246c48d095a5a32542c6d52195272e13c89ca94fb13a487f4a458c761f843db83e52cbe19ea2e1c6e30b85288e2c685891443054c0758c9a93f3056cb0f49d38a3e565483a91d2937b1b5cb0541e986324b320f3c04b21c9002e003876d0eba1e040f481e700b2002a000c3dd0732034c22a87c50f861e845af8001284d26be0e581f2935b18a4310843c869714fc24d834b031e0d1420743ab80a20eacaf649a781ce0eb4a22447f81da1a3c1da847e934716c482d499d81e2513a496c15509e5214695b829904861bb433882e705de09ac13988510292037c41f91be8b7b068c49641cd8b3216f4ac88029039a4b124c5cdf31d8a069c73d498383c2451c88292a085470094151421183a208424bfc5232bed25f608d8ec90342069c6fa49779e1a0f8c6de496b888e288a4b2c5691db9244e227891292bf037c03f495b92b6369406b8d9e92b7034c0678e468547008c1514955809e08c403f494f9f2e57047cf494b8d9a408ca9c493f839a07e249dc65d0cb62a1a498c46908c601fa493c6cd0da22bda491d3191fcd247e55484491509244e2248a2092073e5472f84a11f4523f612985a3116923de439929716f521ce4398b4b08962d0a479ced31dba19e477548ef8dca57ac38148eb889e2e22472c61f0c2e2392473c6e30be2599a38fc5a3073a4af234ec32318c1182e305869d0e3e13da46fccc319ae5922468c2e5175208c430448bf8a5e05a48008312852b0a540fa48b5948a27e493f89d291631b5c17c870491570a4437382f924ee5ca494c48318ae220c439348a582e63bfa44dc0730605222e14882f905a1221e2ee928891032924bb18a1c90cf083411782310e0921961aa91ad2541218e2a19344841719b4121820b256e1fdca87809304e521866e08f1307be3c7a42ec237047a0b4242dc46b04fe02dc67e869690b30afc0f94855868a)))) (q (q (ReplayFast.packedGroup 6 0x43fe06880d31ee5171617c888b137a0d142e250878c72421cb9145c5aa664b8c2e24d99a1fe3662a34c5830b0e4c32a21c3bf0079503e1ce83971f7138c60d18e309f7b04e409f8e569f1333447c48e6f1fca3f347de813b281d248649092528b7b16f4774532b876610226ddc3e107ba36ea98dd7171e15499e93f84aea4774ba482045b3935e16cc3194b8f83523a72490cb8f283e24842be854b239619c48eb917ea2b7055c2794bb98192033c6ce49218cea24841d984f302ae40bc49692fb171e52dc8ad828b02fe2e3ca0f8bb8a2b719d4490902f1daa2e3ca5a855123be0ecc49694b725f613cc0ab828b283e456c51492f129065c528b4c30727113aae70d81a71d5544fe2839504924324845c783b7283e24b4817913f291d456e13c92f0a27f154471cd1bf22fd2ee68ad916925e124865c7931b02fa4bec490923b171e4c6c04690930dc21c5c33a93ef291e4694283913f0dae1bfc0bd87fd1b062ee471c9266a27f4bec673870525e64cac0ab802f227e13ca933d04524ce279c8ad531b8dc22e3c98d8920a7130ad419352c3a5863c7a490d0930dc22e3c38b867521a2576439c85070aa2142431086710752339c97d902f12420a241a688ad26561bfc48f8ef0a6571c14361815726554c6eaec87390a064c3224dc345093539ee36a865325d603ec98d8704971f39eca21942d171e15d42bd857d239619c49c4930ca88739ec27884ef171e14dc37085750af615f438b94430f0a48f4a02802b020220241b493d520a651a2a21ce7b0afa152ca219472a927102432a91f308220f241b454739cf615d42be81969cf719d48178e7b296a0ecc279892d085650740ab92fb0516511291dc3cb247539ee37090d31cf5519e1e394b29cf719d481792fb05124c445c79473256239ec2ab92270d56519a73dd3110cde0f1c73d5473a05e4c445c794730a66523e37095d89cf710f473d8dcea45f1e6c20495af092e0ebc917548597e250ec9cfd39f1ef5520e19c8f2aa8e7102434f8196a8d350b491e92a528994b4635486bf0d7a459263dd2d118f543fe06a90fea8b74494141544d864e0662a1dc67528754e7e7a985c11ee1405e0c684089e5f185c80b4e398cf23cba5c7ce390afa2e3c2ba8199285a152ca21819a9c7319d497d902f051638e28ccc70501f60ae271cc675205e3b5498892fb171e466480c86d30a6a51342ab939f076e13cc0a8819517f638e29cfc675205e3b549888eaea33319d48178ed5262246640a8942d09e60edc7575199971e516c2a88675205e3b5498892fb273e4b5c8cc86fb28cf51346e75199a05e4c445c7945b0aa24e7c96b86751daa519c37f9045233245b2a33d02f262219d476a92fb289a3aba490c3af06da13cc36a8920a8b719d48178ed5262214fc5d0945aa2cf14fc8b34e3997aa38e46e75463866a3e32a2dcd830e023eac8b48f76a8a7481449585191301481648e89930a4225d289dc06700dd35066a08ee69b8746646e14ec381ca01ba757d04511e606848d385e50cf23b0a748cc891d9a06bc7484c89834a06a47404bbb88665cf25ced2d7032d2e5e8698282971f32243708191171e2e5686992fe971f32240a88b8f07665d5a5c7cc89171e15142a5857d09de1c5c370942d0cea3abc36b8115057a3a645ca93c10d852e566e7849b004e2eea5c6cb97171a2e5420e8b9c9d5f50b40a886e10232008c6e78bbba1a6030a5c7cc89285a054437087170d3e4bec81784f328a64e6c90283b71bd623cc6c18183031a2e848228551171e2eec74cc6d705821c125ddcf7328a6236c37f913a971f360c6688567171e2e9c5dd81a106e23a6433c8eaea2cf2e846c1cd831fc937ae369832511b5360e7bb86791fe932266f5854b0afa15d464486d32d3e186471c945a9a6b039469a806e99b73ddc72984a31edd32266f584f109de15d42be86e10cea32240cb8bfb01ca550c00d806f0dae360a644cdeb0aea15ec2be854b0e2e065c96b945b0f0a459c7429335191233dc0d18cdaa2cf13bc2bd857d0e2e19d4a3194690cf2519c8b35469a8c619d48b69467a7824cd28b6d16d11e5518e8228d012669516e0cb9443a5ae373a6f5c6e11bd654f4aec4ed5876612126f5d02f25f619d41459443031619d423d902f1bd63b54060927f247a469a76ad2fb28a61c5c8d38785266a3a168228e8511e537aea21818b205e1b8476a8deb21a60302846c6c30e0a0ad489c4ed5a47a49fc48f4deb931619e4485908d1bd61c0419c8ed4a8a719d42cd85992c1a5d2aa26c785029638e400b83b72e95510e33a902f25f60a2c2ab9093216e510c38086fb1c72065c96b94459316242c19c9714a887424c33a847b208a06944794e85834638926fdc91f1fc937ae0d181a11be1262e4c58dfb034606846f54dfb9bf606b47424ed18cea434c191943a9d93037c0374d239a463caa74dce9b2a4e3b4273fc62501ca023a698cdb7144d17962f28ed29a47348c773497d9cfe25f46988ec8a08b411477f54419dc6068475d42bb8576483a7b0c3351ec150fe33c8ef0812300b4048543bab7e275c28d9234a843102499083c7075e3a9c1a08438a7e3023405853efa9a24f529f4c409004e0f34a4253e78a0614fa9f2d3d5031e3c0a9f0c27914514f7e0228eaca7ab1864314840a859718643148412852b416414a82ca9ebb) (ReplayFast.packedGroup 6 0x156c2159444850b1c549ae8dea84df156c5f141d183a205ec13781d1030e41a41429411050a09bc0e881870dca13b438a86d326ba5a7c5fd86170e7e373c25a83e9060d0a16137906903a2061c8e195e5145209e47bc426f83a205ec0e884bb030e083e43e85e483a31b94142849103a2083c2858fcb29e24ee42868169064d083e142901309221c64137820f0a9e12dc2988403287205c4288861d0c4a4e5420a8e51123d105676e8e6f01e63e22201c19702d221cc77841d1850a404c2488719041e1b9427586750da6100cb09935d2d3e45e472a91f3260e14c497986170c3a142c25b84bb069a07440b8917e83a346fc0498075005e074420a4403850a1244288861d2d3d0a16137820f050a2e842018f8d087605c470e443b9eee3e341128e770276377c20b8ee70c36065ca1c843b097a350230dcfe5096e12ec7eb8ebf00920e4c96c81a11c5e50e47954403841e09bc1428ba10c362e846c591670df61b9427686750806065c25a81c328725d9c996878304d237ea30dc1712bc9100e0cb94391a810a1610786e50cea1c549ae969f0da6185c30e828508064c7c21c94390b8b12cc2b5c56b032d100e14286d32d3e4d7438a820f0dca12c425b8cfd080615ae9798f632d49100eb4f8285041e12dc67e83fba872065a142c6e50da64d7438a828507f64bcc191817102d6024c6b443fbad3e185c372873f0646065ca1c8307899629c2142c6e52d3e185c39c855a84df083c142922f272612ec0b8826e850b083c204920327de1b9427691c3050a12ec25a8307064e0fa41f9c6fb1cb90fa694796a0860f1b5c2e296a0850b0a140b891c3287235049f08cd6850b083c204932124064c349f784eb050a45b475384b10976065c9b88307266641145518b8e850b083c98686e5050a1bec184c739052f156c72e4285841e4fbc27593e92406065c37292f302d63d8c25a826f90fa2e3c77f420f89da13ac33a8315268e09bc10780e7276a408c1f9930102f6100c05683db082e404c14286a90dae51348e480bb052e15ac03f82151c6212f475583e90e690a5e25b84bb1d5625f2142c26f0cea13ac10793012026408c1ed83f3276a43f4056840302f6039c27693470dca1c144aa9097050a0c7c14b93590c12019c10a8309256235f48e443099c9e1c6c87e83091c6212f4a63862108850c26809841709da13ac25b84bb0e6a3d748e48eaa852f49ec00f93a0850b0c9c14b804b05090a5e03f92e910b90a16026949312f9083e13784ed268e19d4107847b20265042107c4ed268e065ca58820f08c20a1435386d71ffe05840b28309052e079ca5b8427084202eca8682051b690a5e1c18d68850b083c2309013296213b49a381970dca13ac3828955050a05947b18309096a546405d917e850b118438294b1268e19d47999371046e5284a99861b28424bcc168829102d65004049917e841f13b49a38675250e083c1c193de841f19d494384ed268e065c13786e5050a1b5c1938309041e189414b420f8cea4a1c27693470dca083c79782978e720a5a107c6d50cea4c1437d86a7250e52c427693470dca40241fd95330c6600b414b90d321a2083c2ecd4851fbd0a5e2ad8d68850b19d494384ed268e065c37282a3050a0a5a151d4b1032e1b947b184b522fd0a5e37282a3052e3cbc39c429789da4d1c0cb84eb0cea4a1c1378297070712ec8bf42a389da4d1c0cb8f670dca1c1427586750906018c943826f0ab60a5c93d971f064e222ca00917e852f4dc4372870528964b8c2e48387064e0b44445829720c109be27693470dca13ac33a871523e64d748e1969f22f21b4c811848508f6185c30f976501c2404c8cb931f0706176425d905f04de0c940cb92f305462344538426f83a20a641378866a98f13b4a6354cb8b822fc2a63c04d2d4212d447854b989621e6c2ad54838e2a0c9aa10d421064d50ee17f91c3064d2a4e54e8a8f1526146c54653dfa0264e4c23d4e1da9063dda39ace1d1cee3e347bb8e2f1fae1cd47e24eaba8763aaa70ec0490086387239ac13b01961cd2755ceff1f7a3aaa3cbcd8b0c4518b602493de8c471beca5c42c98c4618b422142bda0e212d436b82c9057a1b0c6c58797145152e699982bd11b5186e30d862d082552c6a6882caa9431b543018704a93707c4193549391fe254c4c9851f12e950fe35295e8a8430ecc2428655132d4c7e372871522f247ccb4f91c30c2e186430e861f087e110c98f83832ec950465d095e4a60f1c548bc969f0c324cca927c87d249d4a1e07094b4a4c318a4310843e9ec71c6c9304e839d0638da555c517186d2a8ea1f8f62953b2a7428b852515452a7654e851f155545b6aa4930d0c3650827ffd1df064d3aae7698e531ee250447b74e8581a64a1a196cf8f065a3de272ecfe7260e3de272ad1f3075e524cadb4e51ac624d826ebc0c901aa382a6ddcdbb1fc237741ef8fc29a6716742cd86290c425ac24bbc9771a6536ee6dd8dd107ba375a6ddc3e107c63eea6dac6170c3e09aa4bbcdbb12ed093612682511b6902469d4809103f10a5611982948553397472a82a91ca10a5614a81fa9cf751047934e31a3023cb2479ce991cf6548c01583688cf341144798e8522da19e471840b197f63ffc0584e159c2a3cb273ccf2d1d563fcc7ec8ec11a7239e2a4ac0cd01b23832a39c3b32dbd)) (q (ReplayFast.packedGroup 6 0x62c6b4494ba5fe074214bc94b052e112c5c94aa38d5a1b5ca1549bd89da13ac03786ad0dae5d521e4c3c92abd262e248960890b73fcc7f385671e591bbe7f28fcd1eb6532c7f44427834a37da16ad3490cea0b54213885b22fd109e33a81d10766255c9a482d522fe012c213943f0d4f1b94276806c86df1bbc84b93a706dd0c1e796832f1f1d0b5633a81d10766255c076814b2662013487184bd097612fc98a83c726920b541418673205602e4130806f0d4e1ab436b8eeb20e20b9ca00819685ab4d2433a81d107664c544ab83c70976052c02684bf097a03b499890e307fe0b5403786ad05ce54340119633017635a216ad0e31a060cbc6a3420fae1614fa0e8c1d1041e062c16a817f19ca34040d08cce85ab083c16a974b03a2062c33a83b31aba00dca6886210c5212a425d8c3d03224cdc1ed8d3b1b2634046588d6b01aa341ca078139060d0b560e8817f0cea0744107904b076e5d9c4aa85990c4230143808191032635146948d1919ca32c4bb582d4841f07440c5820e9297113c14b48f391e606bc0d88df091e737e40d98e808f071e0c45a48f18e82373a164c33f07220dda107c1d102fe0b2410784bb0f5f1c04884420f85921c041074755937a483a3a0c4bb1ad10b260e8818b11e212ec1648f2c860f01243a580610eaa1e7c47942c98cea07443d788f1097a12ec37287411daa11ec07082c9060e45e4471c8e30a7d1d0633a84eb03a21ebc98988f1097a12ec0c884a907b60fe47ec894b1fee3de4a078740929704e47de8cb3060d1d0611380d50092368c97e87410e961d6c3d3875511e6374c13c927491e70cfc98183768f5f07440bf87ae91e307440bf867511e24114718885b121523c63d781a90cea3a040d1918110b637c2449d62526cd21f69ae88738f2e3622433cd5d069e4c04165847a90bb5584796485b88564a1a3cdc4910f35216675f81b31c5d1ebe75784bb1cb91e5e3908ba082071b0408143fb87260fea3c1c63f23d51cfe14c8df28e6b14744a545c38c9a170a350c66710b519e60278cbc8c37010c64545c78dbe171a2f2cbd524c1176609890e48b8b04e471d456b8cca59da26bc4e9112512ce11a88588877051c86644298dca49e220ac6412ae101b61d9806c880701eca3243fb81a61eba1f4c71926c10c2638c935285db1c6c95f42bd8c62435214bcbd908922f02142ce2f1e56068c773426fade23c9a0e8c4ed09d6074438086ff04de0a14ba58d83052e404c8b39493057a061c0bd80af1fe20bb4b508eae857b0a1413781d10e020a5c8099167078e5d2c275916d24060fa4aa4840d1d6a33f48b483fa852f074438082852e961bfc27682970e32584c1838531057a124438c86e5038605c403a8511211a0f5c1ea88f0857b1c048228331171d0a5e0e88701050a360cba5826f0dca13b42759167057a061c96b817b015e0a5c33c90510e2e12dc75a955727122fc4768939e857b0a140e8870104de459c372930d0e7207443808297050b09bc0e8870109da13ac33a9347050a039c811930120a2404c94582ed057a3624a498bf1031a05ec0568d2f097a3d72176c71b1b16524c03f818d02f60bfca2642bd84de074433a84eb050a4c0481184ed268e0c1c15e817b1c610af62148eb505da0c149c4428589da4d1c33a828520264f7c9438382850b09bc14294b105472e846c4428589da4d1c33a8285232e4a1c0e88717060e45fa142c1d10dfe1b9414282c111b61c6ca414285850a09bc276934703a213ac151871b1b162e840cb84611e660bfca4142a384de0a8c7f982bd17410c1e37f84ed244a0b64b5042bd89da13ac0e8828508c24144151934704de1bfc37294931fe201fc0cb9401046a4bcc15e8427012602ec26b906102d6458412181d4857b13b49a3826f032e13ac142846103a2524c03f90510e024a2c37f86e528763d8c25986a10bb10a8e13781d109da4d1c75a9169032d0a16276934703a21bfc372867508f64a1c98282bd050a0b0446d428583a20af41ed86ff05460a1215ec55b1b210a160e886ff0e021b942758403096a12cc2ad819726e23d9c37f87011cf22164a35426f83a21bfc38086e50cea1c548e1935d2d3e47cc30e901b04de124480996130a16144423d8531194e12dc0b8834d02ce0af403a8e3884df1b940e886ff238647cc80d969f0c3a185c9ae87150e0213ac1838285030e2fec0bd8679194e12c425b834d0ba233f439c826e850b074438083072d3e185c3728309060e0744b4f861d0c2e0a14a1c8cfd096e10fa142d69f0c3a185c372828526ba1c5437f84150872171421f44158dca0a14b4f935d0e2a1bfc25884b70ad633f2183c6e503a21bfc8e1969f0c3a185c9ae87150e0213b42758675268e121403a80e1060e100e361908d05b245fa183c4b109664cda15ec6e511e242320e8c6e50cea07440bb8183057a1c64248901320d242dc3cd84bb0c4611ec75742bd83a206340e881831afa0744183818302ee0af471883e98dca0a1427584b107d22e843cb916687d3405c901862311e50c1e37281d10cea0c1c354861929a21c14bb38ed5031a3c1a183c1d1031a07440c181770cea0af41839197250e38c437281d10e2e0af4142818302ee12c43118e99064e25f4768898a860f0af40e8818302ee0c1c71842bd8dca074414282bc860f07440c181770976) (q (ReplayFast.packedGroup 6 0x290c245851f0d922f648e988350f9a12941a7890118760d545e0864f08be0f1c107901e884f0b54030842718850b1616286e517f212c616a8b7e860b13b437284eb29262e8419386d70d4e3b0c327930d180a1a42162c2c505ab0b5419184bc85ab1b9425e8305092215cc38d81e909d64cf40b484b928ee12c42a7873f290e187431282d50c465c2239fc305097a4cf425c84b102d212ec0f486e50e7e012c06f89bd21091cfea3b8dce896312f40b484910ae61c6c2758fcb20d2262c847861d0c4a4ccc62943058ae61b945fc84bd03d21b942b98875060a2e842d5873f053251dc38d87f509763ad417443058e365924258830490eb07a4a3b8874901f38b40d18ee28feb06f4793473f83d212f4a3b831f0ae613b4257873f101e12c43fa83058e365274b4783052665203e2b9873f097a0c7c27681e9095e51dc38d8eed0feb16ac5d08f2b065e3e3239fc1e9097a0c7c27584ed0ab61cfc2ad94771ad115ce25e8323097a15cc03084d92bba4cf45c8457383d2516c03084d9129512f625e86e517f215ca3a0cf331b9d15ce25e81e90dca2e5a25ec8e3097a2fbc0bf81e9031613b437284eb0da60a5c478456d8cca422a25ec4bd064e2b4c58144bd89b22d9418a8aab1915120613e827f00fd07a6372848117f212f40f484810646109e03095dd17fa310418a9197084d12f624086e517f207a4162c06116f507a625e832309021b945fc848100c20c5426c95dd03d2302c5f9851b22fa1fcc3f287430c1507a625e848100c213648928573058a06f42b68c3315d6149491081e88ae706f42b68c330a4a5a1c7f9456d837a1f5c55a44bd890213b437284bd18c215b433187370c9a31bc5f784bb02fe1a5c30381e70ae515b62b6806116c115b624084bd2cde12043728bf90ad915ce0de890a8adb120425e919700c213645ba8b5b0a2e45d40de909f0fe215b48ef88f6897b12043728061097a2fe45b044bd89021b945fc831509b2255c0308b868903281c24091ab097a12042b98c01062a4cf425c8c0f17462b145e8457396ca12f62408a0723561b9424084910e8241bc3fa84b90ae6281c18a8c4517b22f0457886c9097a191439488370f6e203c5218c0318762ab432590a0901f2f049ca8755120211148ec8c3a8feb120499e874196fe15ce2408a070ae612e40de831509b22f8c5e58be11496148c22386490ada1fd43db9683291a3094625457389024cf424084910e32281c372831509b206f42b984b917c61d023aac61d0c4a1a5a3a0c4d917962f8429184470ada1fd43db91d9189601ac404949b0ea915ce50384810c9e0f2c0de84d90a664ce40bd8411088a2e2c29286c90ae62842240ca070e8213642408c0117ee31e428d917d14621fcc3a1880e89030c5419184d9090230dc4ab8c2897c71494b62448189b2122c2408c450d92147c6598bd922522f8a659c51f0d92122c8b98c210fce18fc3e68c3b094a30961a789008903136455581bd23661f5c5f0912909022f2a3a0cb65140e13b437284eb196619343a08b5d0cca1a4c1ac8c248e831d045bf4cb3862a2dfc55584d919175b1c5c5460b8e4e182c3924c798646303a61ec5fb22951d065f7853d0e822de45a98c791705309685d8810980b193c2fd881108ea02bc1b74bf18c9e57ca555c52515552f8e5e086450e5220d43e684a5069e0d544808c3a97af0bfc03f4bd5a22e0bda5cac8110d25281e03084d9140e238c191894b172312e46218c4f181a2f245ef86c923212b163228527088e2a8e0de8830940f018426c91df11c64cf44a5cc4f129630324abc5252d8d252e62196cf1869238e0308b8890432d245038b7318062b123cfc63f1841109e51f8bd7084e30923a0c6af0daa192c15d93fd29411bbe31f88b4897b14a42928bc08973238c80942bb80d61b5448082bb243110e62fd94a71021109e3238c2083a30a0c7fc92672ebd01860e880612e5e109c31486191aba0d3cb858d771aba0d3c35885990b361aa433a84eb09da0a5c8bb85e5131e2e42213c67503a20ecc4ab9197024601821e4cd2f13410e0e06f914f04cd0dbe1e4841085ab156c0cb94b91cfe521a05cc1ab084d018633a81d100c21b9436984eb1ff202e414bc04b1d9102e633a81d100c213ac37286d301720e0c33a81d100c213ac37286d301721d0442e40b99ff203a489d96a880c30a5c21c854d096e12e425d867503a251dc16a84a9097a037c1b792ff04c202e4131882102ee05fc0bd8e950096105c33a951f2a064df46d0821504721c146db86ef1bfa1ab436b8dc100c242bc0ea83270f3e1ddc0b0802f067a50f473585d91d6120860e884bd087212e406f92ff04c2012c0e886751ff213ac551806e897b10e425d81d128ee45fa21cc29705aa10e40bd817f22da404c5ea443983a251dc7188297202219d40e882d5097a0a0c3398439078e2fc239fc0df21724704842895f2662009cb268387064e1cfc4104297972a252c0e8947705aa301425d854f17c60a5c8d34c05972a12440e894772c4a42e46b44b9583a2301425c8b950ab530164a58bf18a7e2f565d08ff292970744a3b8bd5129612441e593930a2212ec5f1d1c122fd252e4a581d117c612e4869855a97c751dc7968d69238206947744bd59296468c0bf894b0a6607440c5855b17aa012c06f8e31097e26f25eac5330ab6) (ReplayFast.packedGroup 6 0x157272ace5505d11e76075904886eb0e4c1ba879d08b139f673e8ec71d11248e4918ee09e0f3eac7d285631f3d39f60d481a51cf9358e1c8839b1ac53c0e84091c703e600b41b24f0187be1a9a77ec64f2b5d3bc610e90749dd712842e54edf8dca13a493e4edd8dca1b4c81480610e0d3b4623385889d9b1b94a4584d29d93187c8804eb98cca241434b4e5b828604ec72d4def8e3657322e2c5c51bdd3ad615081089d5f1a9435584d09d17009c1c34e379aba32ac66f93d31af537be7458def026e38da755c39f08aa43c47404ea789da13ac03f45f18be24032740c39f09c9226e53a8a9108922a02321c0751135096e0f0864304b5261622789848c7b09e431e8e8097d31b7c5f44e819e0215c22e1c6610b8539fe32596b4860f012c0288306839b1b540e64e7988e2193c208481781a654a22fcc595102d17de36b8e7886fb19ac1be85f72b0d081e10385f92a6139e655587069ce705249974e6f977e1c0a735c66b2a6139662fd806b1b461c2a72ad52105dd393e1eb83d5115e00ba71dd1150e46191c45a4e3984860a02713cdfd0a21387609c871e993b327477e4e07805a50ba221c6212e5a110a6fec61d0c4a1a426fdc6b50e0937de35586b30e0920562658814993b32747c08df386723daa6f7c5c51d1639226adc0332462356a6f5c21b044a3d4a6e9cbb9018e380a0e5c1cb1f6d357e11280cb1abd37166ae834f1e05370695485109b6f041c89f4da3846a07ca6cdc07b00e6120a4b2cb450a4e2d8a0e6cdef0399248e4b28ecc8bff248c796456b97e215ac96d95c28bfb17fc2fe807e9b17072ca6b4d83834a3cb26a3c3ad2a55022604280891b3934be02681491fe204aa684d1570d1a1a1ca484d0781d640ea67ecee3035e3aea667ceb9035e3b7a660c6e717ad32f61d88954996751440139460993b0cdc7b04c8b808e010c70344a781da1a3c2534c798dfa1bdc3614c6f8c3e189c34a4c69aa86009486c4c539d9a06c4701432b86620cac7b64c419f5a0cdc7bc4c3383523b02605cc0b2e65244e50c8913147d309638587070daa4d5a605cf91093a127c72c4c0586da0dac03e940a97e7128c7394be387460e5c7e745ad9fda3afc2558fd688831104ae5907283df16b40f7909481234d6404849918dce26425ebc6d726a12f4671381ab1e412e5ebad9665181d2e5607393f095c71b2436386cb15c52e460f582cc8ddf191c3774b6d9b1236042b28d0090cf092c33b47f5a0321fd22b4c8670ad12b167468f1509563c8244bc29105f249dc37396368feb1fd49168b7f0fea48b444b81bd1e562b1418d852514052b160de8f2516c6136c5b64897912e3eaa47dc8fb2169242e4858ff295570c045eb4a078d561acc38145698ad23c9a4dec8110e05255e23a846f00fd254e03d966a8e3f088c38f45699fc215a47f5494b844e42ba47dc8fb1e4a158c78f486790ce342479148678aca159c7ee47f58fea219a48ec0e7011d1fd63fa891d063628a248ecc450ab2242e79685651fdd23de18b8a4a91e315647f548e38dce452221cc6050871225e7d285651e1521d63028c0490cf15647f947f58ab23eb239fc73f0a4a149c5cf473f978e148c60544bd8cca117c25e91288d4f0ab412789de8ae735741f183dd18d114c60708c9c89733d9c9b880ff26bd12c61cb839d1f65109e33391dd0d250c1e3328442860b0c1477d80d11b7d0c1606a80cf1b89083e44b8fb083d30ebc9954061841e07a49ae81e900c2012c026818b02fe31ea162c95313120d5448e4061841e07a49ae81910316083c0bf853d032601840f486bd0dca1adc35486210d7e186427684eb058a0a5c35391650d2212ec3808306858b188430c869303a31c046be406183d235742cc806103a22ff415dcc3906aa2ef20e8c1e90d7a083c37285990d6e1aa419293431aba00dc27593c30c421afc2cd859d00c2048c8cb90a903a20aec1c384bb1b3633046be870115d206e668c8d93044606e438f420f858a13ac0f4862909da1b94107960f131612ec2a693c3060a42dc390817b00c614c4165847c860b188430c86a9031614cc0bf97090c0e31ec16ac29703ce1a5a107c1e9060a083c16a804d0096018ca499311191a33ec0d38cc685ab0c140f486e50d520b1427584ed279e15cca6684bb084e0a5ca3b8c7a841f0c7c16284eb03d24f0c31486bf0c3213b40c585ab02fe083c16a84b908ea4a7c952806705020c0c6be430583d21cfc258873f058a07a42768305084f188430c84268e7f0b142b994cd097607a40c5817f05aa188e0258c7a860b0c146c44573824607a225cc2c509d607a49e186bd0dca14fc0c982d52b86156cba244b1a9263622213c6930e0254746be42d5858a13ac0f493c30c4218a430c86a909da14fc10784750d4e2e52162c1e9058a577409142c583d213ac03084d912960b149e186290c32465c433970b05450b160f4862109b2018427586bd0dca1adc354894b278618a435f8619032205fc0c9820f0577465c85494b5250e12ec031916483d30b140f491ab084d07a627581e905aa0b14213960f09621b94248906f0e324cf415d8c01188a290c5788bc1180630ea15dc06b04660aea213c2c505aa0184aee8c42858b0b1419182d50dca109c25c8bf9180112e621386e517f20b5421384d9097112f6a48843c89730c546148c451966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18640ba841302ee188c358859916da0b1439095d90fe9093610c8179022b0454126819b04320b0442f8115043241c4b218d5d069e18a430c824d082642dc0a786230d621aa4381969f19362e84070897c849b045430c8219031a1ccc42f80e7216e053c31186b10d521c0c5d88b6d047a326c1d5803f185e25b4a498d64822b086442f818f27b6064431586bf0622053c35886190d521c0c5d8872f27ae006469d824f1a52093444e8115159909360238d5d006e01340288cc519120cdc6698c59049a2fd244ecc9b01c24572127cd5d006e353c66c8cf118c6342c6968d1d0736093c0238bf490bf08649ed814f0c4635741a785990c32166c2cf859d10be05dc07c9555054a0be49d6889d27aa4edc3998175058a1c840178ba1010235c468a8c6d1aa234941ef88a0913b08640bc885f8432188c6ae834f0c52166430c859b10be103c44e93b7216e066c160907119f62e842b98bef15b1227642f93bb12de1864354872f04324f6c44e496f8322086242fc2190c4635741a78619031e4f5485b969f0545086642f821912de188c5b68a2b10be2db410c8623033e166435886a90e061864b4f859f2ed22aecb8f86bf2082279a515c6b10d521c0c9eb86192d3e35741a786290b3205ec20982c50e422e846bd8cab09425d34bb98a2a90bf217c6804abb99463e440788cbe933f18a42cf859d0a7e4f9c456830700d2018c23e485f8d621aa4381896f27ae08640bf84b3973234ea10cccef16da186435482190e5e25bc6358d5d0d62167c354819309661c0c65893d7133e34ec55d8cf919a6306cbb78ce9073603cc42f821f0ea12aee0de8cee843325bc3118219032a100429f8c8112de039c35f86a90d7a1ac4ace896f0c461c0c5d88d3b047a527c01f8abb17330cdc6a9421992de1ac4354821927ae1c0a4cfc99f19da034462c421992de188c35886bd0b32166c3548703176208f48628219244e5e74894803f18ae155c6c742198d621aa4381896f17625d3469d8cb1032631ac31186bd0d7e14fcace9111293e5e846448d991732357401b804d22422b1c8ae8219064e03bc3a582a527612e665d886bf0d521af4358959d0c46527c63d496f8c4635741a78d6f12de4f549db8cbb19ee3d9c2b98b99195312742518ca899ef35742cc82c50e4218640bd95b90e6603bc5d08fb31af532ee4b790b71aba0d3c9ea86231c6e4d745d0496fa77625bc0be8f5a92df4eec4b74ac78c561afc189496f92de188c31586bf0b3218642cf8f61062240a46828ac7196f535c8204c239aba0d3c30c859f1f79283e4cf8cf701b233b24b7c5990d621aa438193bb0c561afc30c859f12de0c4468290292e3e283a4b7d3bb1ec1188eba88c23190225bc311862b0c3205dc0ba8d5d069e18a4611817908264ebc310859b0b3e053caaa82f9275a09b487a8c572e5a1ccc17f86b10b321aa43818bb10b1a176c862910f104a24646b28cb70b3648e444185290a3e246a4b7c62b18461ac4354870327ae32ec4b7819f047a2ec42cc859b218a11e42c691ff0c46188467a832706022aac8a68cb71e6533d67c08f889977308c35886a90e062ec42cc859b218a11c45ca8622996f05a42a28a7092df188c61186b10b3218642cd86a90aee14e429d817f0e062ec49eb823d218a443c23c9791291200fc6648cb7123335742cc8919129a0d544b74cb78d621aa4381859f0b325c7c9e78a0f1aa5188e35886a90e0e308c65b814f0d6216642cd86a90e062ec411e90c508f2209401f8622996f1aa435887071846188465b81970aee048e39e8122996f308c07386bd0d621afc3548703176208f401f81090e1231ea644cd631ab931f66ae834f19ee31644bb8cf507f631f2642cd5d069e35246a68c63190a0fec6a54c238d521ac43838f8f184605e42c94c239ec63f34a928f8f27b6158444ec59b0b3e308c17c93ad248e331465d8fcb00ae1ac435487031ade357401b859b0b3a42bc44e87df095251246448cf9196e212467a4c23a0e218ac35f83111cfa2b364ee8c2315993f367c78d5d069e4f940ba8fcd05f20454384924718f53f368388bfb18f53f2e68c82171a5133c667881411a9d3e3e2b08f8f1eb500266b78d5d1a9e3534631800919453ef611a92589f6743e46554fb18d7e2f14a4080652085283e35f90410b3227745668b63141e0cdc60d4f8f8b2605f47c74f919aba353c87c8ca29f1f1584677cd5d19de3602682cd5d1a9e328c9e98cd8913b35bc6ae8037113933166628d04990f4f3c19340438092010c643489dab1a227467c4d6f9aba0e641cd8d6e9f130c7c9e7806700ca0c0a7c0c6b10d7e44ac9e74cdd8d621adc027978322424b42635d3ed27c522766ae80370e9656345af8d6f19ba22746354f679aba35ec6b88cab001231b27b1c5930322164c2b08f6183263d6e6ae8d81073635746c08d77196200246394c1b9aba0d3c60d4ccb9aba0d3c6c08ccb1aee34ec658813d01b208647ed4f2f846e583267dccfb19be06846634d678e06288c3834c8f9ace323a682ccf9026e32da65dc047008a32ea10cc21f04323412791c06900c61212342c98f2ed622d2213c4cb084d10ce21986650856524434b43c38d0a0f0a78ac42b08f53a268708e889e1b255c7644ee18e32413a6f5cdeb1e19314e62981ab034a37e2763c55b0f361572744c5592136) (ReplayFast.packedGroup 6 0x29d2056cd5d069e4f5469b8d431a2a35c46368f01195501b66548d5c8033061c00a40179ade00542cd859f17b647c4bd08017054a0b0493682bf275a332a00bc0150c3205c40c5969f158e0c9a00ac015016216642cf80190d7e005ca6b82cc808335741a78d771ad631cc66883fb1925005e00b8115003a548c05892d30d621aa400c870527ae045400b804b0bca00546ae834f194222a403688b7015a229c9ea8d5d069e18a430c840f0082036a056c0b10d621aa400c870527ae111c6bb406d802e02c435886a900321c149eb811500961794454859b117a014427490bf1165005e05886b10d52006438293d7002a01b405680171aba0d3c9ea86190d521cbc43940ad8d7e5cbc166401781621ac435480190e0a4f5cbaf80150c321cbc08a8d5d069e18a400b939d081e0d2499d814b015a05f47ae401781624b4c03686b10d52006438293d7002a186439781150b36167c2ce801709da054429f96af115a0b1200bc0b100da1ac435480190e0a08ec08a83b72ebe005430c872f0c420b54761801702f241c463d406d81621ac435480190e0a08ec9eb8115076e5d7c00a86190e5e188435f859b0b3a158427484f12d5e0b54b978ec3059a32145e28acc803302c408a86b10d52055c3808239021e4f6c0dc83b301da0064036939b1aba0d3c2cc859b131e0f220dcc1b9022a1c040f3824d022a1c0408793db002a1aa40ab80b10d62086408a86190e02188434880b104725d72126cd010c4218643488d931aee36242b3898c84333b0c0e841e7822a1c0408793db002a1aa40ab80b10d6213a4277829703ce0be409481d102ea31ea0f3c11509de06e408781570162005435886a92a46590c07c8ec3033506e60878115002a1c049ed818f03a1043e00a80b10b32167c35f8cb7002a186408a80b104721c040ab8d5d069e18a40dc8219273a4f541d9801903ce08e4969810f051508660dc80b1002a4cfa0e8cd5d0b32354c6c98c7311fa34620dcc1b9016204540ab92d3002a186411c87011aba0d3c314939d03a2103c1d9801903ce311c087c2811b2a043a0e8c0b10c3204540ab84af25a6005411c87010c421004348907d2902043a0dcc0b1022a055c25780150c321aa43978701037206540e88581133e311a0e8d2d30c321aa439782390c42166c2ce86912a060a2c14185e500ee018c7d88387002e2b342b08c84837308e43fe954300364f2a087c6190d521cbc6ae834f0b32354c6588d19131e25ec1578af482131ac431085990c32166c35486971e5e1c1206dc17d049d02c600a84b31a0102761ee80da802f167c2ce853f115a065200acd5d069e06e400a81d1002e06e430c969f002a09346c44017802a04540bb81510d621aa405884ef052e18ac10c8629013a4f4463d4015816206e408a80611aba0d3c35886a9002a4fbc16593d7002e1c12021d2fb0515005e1d9915b08e2535200ac1b9022a018400a8ce710f900560dc811501621ac431086290d7a186435484f109de08640cb804302121a4438280ed0af608e467a8015002e142c0b54109822a02c410c81b9032e13c435886a909de0a5c30c969f0b36167403096af0e024f5c2f2972f0d7e0b446ae859b190e24646c48573122a244449284a306e23292021c115016213c435886a909de0a5c03080430c5215ec2219472808702c42cc811509de166c8bb8219037213c435886a9052e158430c969f0b3a0184b5780432e5e1884315858f18fa17946cb810f0e42157c49081091aba00dc68a8cab1c3a361a10cc4ef09e21ac43548d3483a3063416540b18432045403080b118e2074210cc115037207441d980b100c2339c279814b043235741a782cb02f60fb47ae4219822a018405881b919ce1864b4f8797043109360bb90fa843306e46c441d18c3218840e88695037235741a793d501625a7cba58d890e7e0aec5fe41d18162045403086210c320edc34b904b09e502c635886a901620744382818d27b60772084c57301b72e7c5d98bc6816304540dc859d00c218a42cc861901b615ec0e880b108e611b40bd86b10d521c1408a84ef1a5e1af435f81090e1216f2058c1d10d621aa438291e503ba166c08a806103a2036c27786190c421a4c2bd80e7016221120e8c1d10229036e31091cb04321ac4354870523ca036c0bd81dc81b706e408a86210c321a5c6ae834f27aa0864ba5824d0e421ac435487050b1e13bc03081970d7a1afc2af85e501b61c246978108849b35742cc896112520d544d242198c42186434b811509de4f020dcc19103710186274806083731ac435481b9043209349eb8704843306e435886a904321c1215dcd5d0b320aea10cc115066e05fc10c43378c42166430c859b2e5e08dc34b960c843306e408a824d0b36167410c80612d5e0b16021824f9aba34046bb8d19196233946a2822119225032126cd7d037305fc0dc41dd9aba0d3c2cc8684837304540dc8581076601848ad41b9822a1c048f28d5d069e18a430c859b0b3a086403096af2f42064cb8581b919ba349c6ae80371a0235dc6588ce518e604e479841b9af42045438086210c321a446ae8037069e1664507974b15d206e46ae834f1ab2166451f8bbd1872335468683550b4607747be8cae84335e0408a404380865e0c6904115aea2217c10c814f022a555417c824d21ea315c6ae834f0c52)) (q (ReplayFast.packedGroup 6 0x97c29c852f224a2c64b598b091626112432e86c92426273a12fc86504be226c93f92570a7629ba44dc53b224a2962362d50902fe3fea2e9c31f20f1097e432825f0a72295c92b8b61233a2d3a169c3191595097e29c851504be495cb3c927f05a61bb42e9919d1135174e5a286c51515097e12f85d28d8b18e48c5919f0fd21b143f087030bb655745aa45d3ad6644942e9919d224a18e48ea8a7291371b24b22882f213e447c53945d3960a1b8444e85d31516467c44d86c70cba2f3244ec93b1516226e31c918b233e1fa436287e10e06176c44d867a892b12541d38271224e579a12fd6b30dc2152490a859104be598c0928495005609c2432c865113a14bc5bc489d8a5e219444e8be71549227643288738a5e2cb2432c8650a7214ec5c58b53233a2d92432c53910e62f9c53f853b10ca21cc5f38ab8912718a4383487d99c2312a432d19d10c921ce29c8b1110ca14ec8ce8b4088c31b948b0846090cb2c8c42fcbe71529206e91a8aa0812f025c1c146499036271a31dc63b0c922922422c5fb00d639648a4870b03da1b9c8fb8f028ffb1cfc42e479781fe43d48f090ec8e7f03848df472fa4361f6a004c0091dc110ce00484328e43002498e43c380120f0a38fc0091d111c260048dee8d9b002473946c3801231e235fc0091a111af60048cc0899f002426744bd801212f235bc00912391ac60048bd68973002425c46a9801250c2353c009177516ce00485b28d0b00248cc424580120912047c009011d18ce00488da8c5700246d546298012329a311c009193d18860048ccc8c33002465c45e5801247222d1c0092d9514c600485308b3f0024973459d80122b4a20fc009083d166e004956888070024201459980125a822b9c0092449159e00490a08133002404c44eb8012577a265c009209912ce004949c88db00247764461801241ba210c0090841099e004826688870024a12443d80124bca15bc009056d0ae600482b8882b00249cc441380124cb21fbc009255d0fbe004905287db002494743c980124cd21dec00907ed0a3e004828e8757002480240fb801203ea1c3c00920d90e0e004863286ef002436143598dca17da1a5c6470c8a28721a4c64f27190cde19f837685970024332861f0c620b2a17ac61f0c4e1a4216ac12d0256008c03980bc859710cc21e42c583ae409215fc24f06250aeeab7968c8547421414bc009070502e605c8ecb03623802127c6ad24a1093600486fd194d08f628c898484773704852421f8d82224a10ccedf1db9027e04f8dd280db04d4036405789d6015a081c6b30205081e3558fe283cf19b410341dd87de351a0e8c6cd082906e62658e5080070e640014123876e234208ac39318fd043e07e834a821300cc79840db806a1c7a058c461077902b63558b5680db086c17a40579d5e23ba020c6cd10c900660a39346802f03b41d990e2802b4814a298bed0a4e246a004c629001235741a780410c3200640318069002e00542c38057132e4fe4bcb830680af005c00a80410b0e006430c969f0012012c026816f216e01b2020c04100ad01b6a498cdf198e06b46464041803235741a793d50012012c00b85e500a200542be8d851ae6323c1ee8910803302c400b862b0d7e00540b9831106b2002200bc057002a1aa43588703001230bc028804d003215fc8e28016803300542b0801900120144025806d03020102036c0191aba0d3c9ea8009009a014461789191aca01b448a83dd1aed006600c80578012344400a4019802a00246178051009a15e429c801799922462004c017002a5dc40044017aea2005c00a8d070011005e00b8009002a1ac4354857f1acd005e00a80090b0a4d24ba880150012161468340098012006439080171aba0d3c9ea86190e660a8a004c621002a00242be81228033005c5e28015001205542c190cd002a06140c480570b3e18642cc86bf20b207e400c86a90e5e2b3202bc70118460742004c0092ea1006635f90591b8a35741a78d2d1946342c6318d490d4e34fa004cd5d069e02b49ea80170c321ccc43986b10d521c0c00a8bdb0c0a08f4b548015015a1c8400b8bc50ac21ac4354870317b647c411e85db1aba0d3c9ea86190e6635bc35e85990b36167c06d81f50012006493693ad248e134c02b91851b1215cc5c6849d1b01015e310862b04d629c200ccd5d006e2b348388f6d1a9e352c65f8d0b1aa2015c10f849d2195002635f80190011036e00a8017178a02b435886a90e062f6c30291f1047a186439985990b3e07d40c08d5d069e4f5435b81530d62188435e862b0d7e1aa4747904317f62b3472189ad1a9a302c136889a815b1ac43548703002a2f6c03b903b0d621aa4381823d002e186439780150d7e16642cf8561030a2f140c4800903ea00668208acc802f005400b815500c200642c3978880331ac435480190e0a006400a86210c324794348818703ba08e4b544019802e018400a8d5d069e1afc2cd85db0e020edc01d810901624f540c181870e420b44056892d0ae615f46998b8d094632c200bd151002a005c35886a914421c1a00bc6a90d621c1c00a8183002e005435480e90d62054c4de94d5259615847ad4017a2a200540c18019002e1afcba682d08163062c00a4019802e00549e6818b030635741a793d5002a0064056857300da05c45828b45256e) (q (ReplayFast.packedGroup 6 0x664357844508f215dc5f7914511ea249476691530e4208fc5fb8c31186e30b45e9865f0c8a17e2492c36d2bda57dc5fb48f58872181c412814504e215dc2fa8199056218141b684e92bee4d8c5fb42718872181430384e904e23abc94a859111fa048441242718c0a10e430386e509d21abc38388f509264a5421c86070be613a42c888fd08ce2094138913491eb1b94274837709a2052416c85988beb4d8c28a8bef186e4d8c2948bf68873176c158936309d2066468f892f12d2261c67089aa833324ec49285f50c0a181c0cc86b30dca1bd4238853923a205bc2c492952d9215bc2af4199924a06642fa86050c0e17ec47a843923a24a540df804d003e014476684d32e3e4e943608e8e887314e447a893b124a17d4302860708e2193c2c9858901c64a540df856f0abe10e4b8748f5924a17d4238864f09e223d4b8780af087123d649285f50c0e23d40578bbe91eb24ec49285f50c0e181427892b909d211c42b7855f1292014447a493b924a17d430386e10cc659ec07290d3050124a60268dce83330664492c5f50bf614e478e41998dce17d42fd84710c9e14dc357892512520134010801d009e14e48e8964b0e021beca9982eb08160a641488633064e0662494c9250bea181c23880af0a724502492c5f50c0a181c94a85390bea019449489252cf6038c23884392a6924a62fa86050c0e17ec238864f252a14e4010944b115e102a492c0e30bea181c14045f58bea11c46fe85391cf2193c3488667215a061c313816f123b0c3c53845f58bea11c46fe85391cf2039432786910cce24740338280923b17d423885390b2613bc6fe8e790c9e03948718df709d2163cb4786910cce42b42af922b14e1246e7348da71cda0fec6f14919893e1382336c6730cda41aa48bc66f2a7a5cacb564915882641ea488c4e9124123f614f858c8333586c284819891df44f435445c981e2128c08842578c8e1724a6f825691b7013489948d18da628dc44587f9143122de5479125180122a6a6485331d8d226e372859a911f45d483b91d8911740cc45a487384f227b413c89c724fe2872428cc61262d1ebe5d687af160d123e3738901101245241a29552820304b4080887283b72d1c0ed92ab14ed076e5d3888f17562eb45a38b07111629dc56a8a15201e20e43a2882f213e06f418c891717ce4adc428815b02f605a40b8817727522e9428d917d13a615c427c8dbf1c963bcc1cf80d3091e04f40ed8750911f2d1c191888b968e29dca408b06812f487404b80c28f5f49fc53b4723837a3b2a317c13301b517263238722887f525406992b11b8d0fce22e861f0a72552c9a580af0b9a18ba1e7c3b71bfa5d22169cd831dd108c6332843e83df223c22b825f09e213a42c085750a7214bc16981ef17ce1b9c1188f2d05063102118c71b02fe0a0c1f941efa85230340f782311f5a0c64575919d15b908c65f3871b0dce05fc14191090dfe1aa471841ef97ce0a6438d86e70dae0be4458831f03de1aa4175927702f208c411585c929d10b4e447845704be1ebc2ba84e909e20f3c38e8a7112420c9c16947af88ae097c2ba84e909e2223c93f83cf25aa1ebc7d643f39c620fcc35442d385a63eb23d7c71d064d0f3e6c887ae83df1c6c17c82990dce1b5c45883cf11161aa42e481ee911f14bc22b825f09d2223c490853916222c8c8ce8b2c911f295c22bc2c50be6115c27e938d0c3e22dc14c925490bf0c6418d89e889fb160423c84771fe21c2a22bc2c5220e31442f986e3053e15d42c084e909de13c49c6869909fa1204b80820d120a381a162c2c510be15d427884ef09d2160422b8481111e0a64373889b02fe20f4116962091370a6437386af2e3a0c4c72a861f0c4e1aa437d8690912f1b9c36b86a9112d223e357871d0f5e27741938fac8f5f1b9c36b86a920c5115e3d78698879f0a6437386d705f2223c35482ea858b217c2ba84f109de13a42c088b70a7214bc44d8481058a19941e780df12be02ec6fe80272d5e5be2162d4cd247a23440bf93a3058a01ac73f845721b10b1645482c491a342146e7448d86e2123245bc85f0aea533427884ef11361204538489b90be1604432c6990e02493a42fcc75053e219442f8b6490cb49b437391490a7614e4432889b17ce227640c8a7e90cb49b437391490a5e14e44108be710c9226ebbd8c1916a521ce923937b20b117f632585fd0d210a7e12f8c75053d1e7e18c879e853f0a7c29d8b40853f14bc14f8b2c87870ac445d855e853f0a7c29c8b651622562c60c429f90e6097c1e1859108ce226c44e829e91670c6c610429f8486199c35792630d5a1ad414f870323f21a3c34482452a1d22a64548b22904f1abc37295e7092a0524385882722aa1c82454d19d16210b1628a8bb717ee28f4616831b18061cac576883724860c7c3ee8179058a4a821e1c3c310e5229eaa284ae8787097c44d83c3113b26fc35692629033306418c831b13d222d436b87f88787097c44d86670d5e14bc1e1855f04864aac93186ad0d820a7c12789350c5247e48fb93a510323a2ca8743c384be090c33386af24c61ab435a82a1053e1c0c84c91f9078609aa44dc539152a467453f486594f22a7c4e78c0314a1097e297853b10ca097c44d889d24ae2dda44ec53b0a5e2caa44dc25f10ca226c93f92570a5e299244dca5710ca) (ReplayFast.packedGroup 6 0x127c2b087710f9252bc7bd876d0f5a00cc26c8d3d1ee616241cf891909525e2c9c3812b1da600ac08d82e1215e37ac5d785af05c60e1a08dc0031eee158496b945f030e105c7b88f6d08aa01247a28d5b07b63dbca0d8bae82173d9403c8dc701c6000474e814700063ddc24f85610ee21f24a578f7b0ece1d4c08584d900b62464254978b1da617e47b98589292a517c7b893870256061c7a28029250a3dbc0fb8cbd1e6e44647a94079801a13e42fc8efe801b1dc43e4876d0eba13640018f7700023a742b08f730b260e7c1f081471232211c2549308800713e43868efe800315dc38685f900f2394c00090ff092900062b085f900023ddc3848f7500f2394c7b98ed300063dc400681811b8e0214052875b21ce2122006c3e10929000e2b085f900023ddc3848f750b1201e47298003001a3dbc769814d086100367b9839f026e046c24e949709c2003419f8cd70fb63dc4a2f8b5f1b8e43fca1340039ee60e7c09b8ed3095212ac7b881811b8e43fc04283e1014a1d843d8843108aa116c7b78417093a1e54001833d29c63dea24ac1811b8d01e67bb872b00023b4c7bb813101ea17e47b9856102221db43ae87091eea16241cf90f7095212ac7b884311ede0f744238dc701c6517ca4a8079092910c69fb81ad1c190006000840d82da394a000c70d1eee17e47b980011c1a206409880f10d45000640c85f91ee615840b7947f1b8e105c0b690ff1ca604c407880011ee20e4c20681731eed10361f084552b460442000c16f28fe10c40008f6f074a17e40b9840d288d20660b9816d1ca63ddc395c49f0e233dd4384c57d1ef100061a7816d00025a6c2c18cda800305b472980f1026217e47b985610e1205bc6e380011eee1c362bc8f788e13105ca3f8e0d1ef215e47bb86a38bea198697294708bf315fc7bc45f582de371a0a6cd3d09f23bfc0a685f51d3a03dc923906520e21ac42618f788beb13e477f816d0b5306bc769457789f23bfa27ec423235113e65c78f79037a13f47ba85a90952130c26484c71ee217d472980330bf20e5402484f90aee51722fcc0d7019e03247b98dc7278e38322bbc4fd0b5213242bb8f651bd608a45d78f7b0b5e1c1a2bbc5a9098615dc69e91e11afe0b647a9821d0d863dea2facd3d248e1ac483845a98aee049c0a481b5249d15de07f81a51da513f60d28ed3283e3de227ccd3d028204fc09981391eea3d9474e8e53248e03dca1682df05b23cfc25a837680f3019403c807b2529125609880f1144e044410a877122461f246138f6e891f4a5c6ec92971ae910a67078f8708323e121a5cf871b92383c1fd8f84858b158c7f742b18c8e22ca138c5290e550936138824d033231d48ce8ade854f192c03586d503321abc61e848f2262483a138cc7504e10a363ff87e70f9a5adc157917084e309340cc827116a60c6414688bb17260d2c610428d8632122c28f8bc321ba20bc588909f0dce13e40ad92b7113909c612683191831093663a86c90e22026c0cc86af1822567cae88bb715da191418c8729106e20d43ee87cd049a30c43518b2d051a123c6168355054e4a82126cbb7130e2bb433086e3150a30b46018a3c8137066427486e526c60ac404d8429126a1c2c35686d7049a09c424a8eaf0b520b14838858902e6062c1868b8b25aa240c5b24495a6c615042bf8699092a2e2c96a8b651832208224ac153095e08e4074857688af2fdc572831912890b16274809b0e1609c40a986e5126a1aac603847708ce11e47f89051220e1252138c27105890dfe29491ce858b13a4372809b126a1aac603858d0b2213f447e427189d21b9404d89350d56301c2149363058a09c403984790b261a640f7848115710b162a0824d09d21b9404d89350d56301c36b842905624d8c23b837f0b260b1461b8afd181e312c61f96b684e31504138824d09d21b9404d89350d56301c38586d708520ac49b18ff1053e164c2228457186e303c6258be10a3a223a22bcb230a5220645e98c2d15da47643db883706322492126c4e90dca026c49a86ab180e1b5c21482b126c606645e18ba317962b7c126863f08ae09c42c68b930a822edc18c8c208aef38e421cc31302e24da2126c4e901361c2c0a99363033224bc126910706fe08bc40f88250d3109369b1819916a6026c214936303322f2c49a86d715be24bc18c82b1178618fc5d184e90e16093440f84771bfa55ec5db8c211726151c1bd96f8849b026c274870b0d32528c23b846708f215fc7f88826813717cc3028577013606641269363176d09c62338a7c849b026c21c86050c0e0ac49b186e509d206645e18ba318ee2f2c31f929508ae17e43bc8b930bee308418c8ade813731dc30384390c0a4a549b1809b0be60b142fa82710bb60ac443e8c0e8137181c21c8605252a17d49b184e9033217e447a87790b26026c34786070c0a456482e8dc28137181437285f7064e1a0c344868f0c0a181c03f85f30d5e023c04d8709032e4174927409ba2aa026c126924e81371b94766870d2bda026c0cb49258c8a2b8c39448f589d217e430286070be648a42c68b9b228517e623396528beb18142f9857789ae15dc8a997028aef4b1c21c846714fa53ac0a380dd102109c630284390c0e4a5421c85f326c613a41388593058a14ec61b427184e2151c2fa84390c0a17cc158936309d2)))) (q (q (ReplayFast.packedGroup 6 0xd4701800b030237940278e09009a37c400f80670112482c0a64089806a380c00581811bca0c540368e1100ca018c00f806700d2368c6f38e0523260abc18d88c08017002cb218d9d006a380c00581851c5e02a470d83e302da37e4044806d1c22013c70482a50586228470240a9806a380c005816d1bf202246ce806d1c22013c704802100d202ac15282c31c0a0d9412983db015102aeb21800b9b3a0c540368e1100a2387c0278e09009a37c4032801f1bca02ac702800b021644bc0fb90331c6a17043da85d7117a0c644d8410b804201a41b48de5009a37c415280070eda1f1c0278e090156381409880351c06014470f806705c216842d88e35043a17041cb884d0bce000407ac6752d51002e0268df1009e38246ce80ab1c0a00d47018063003e019c00582a501ea09440fa800112020a2a005c04d1be2013c70480ab1c0a002c89740f580a2387c70d8391009a37c40988d9d000e1d9c3b687710f4e1d743e4848f01ea38ac25584a109c503d60288e1f067e0e440268df1026203c40368e11009e38242c380f5264e0f6ca11841706e6505c08d8e3481eb014470f839100da38440278e090256339c71a84a90b820cda055c2532415002e0268df1003e019c2d0800b0299027e7628110806b007c033809f029a027c0268df10266014470f804f1c1201940338035042e02ac70d80f52c863794085876d211235b471240f5809e382404f804d1be23674129920b039502ae0278e09042e00d40268df10266014470f82e1072202ac6ce8bb904a6401c3a5920b07c62d7c6f28e2f27d605e46fc40ab8156379404f96428157013c7048217006a01346f8813300a2387c032806300ce01a4085876d1bce35b41ed80f51c49027e0288e1f009a37c4032806300ce01a404f8de501562ee47439089023e379a07ac40101e9047e1ed84011c3603d669c8e2e81570a940268df1013e3794003876d0f4600cc099806d1c22014470f804f1c1200847788e35015638149718e1b01ea1684095835a81eb007c1b340ab854a01346f8809f1bca001c3b68781006604cc0288e1f009e3824032806705c2085c0e2927303ca35b48578d9d0b4238941c894a51c35027e152804d1be204cc0368e1100a2387c0278e09004201a41618e0501ea027c6ce825324e635e43bf83910eb6386ca2a80aa813f01340da809e81eb06d40268bb9013f05d46e7406d809a37c40368203013e04e46f2409f831a3674018806d00a2387c010811f1c06027c07a8397072238d470d92e3289638142d0813e81eb01b4027804d1c1237c409a812f01ea0cd46fc81771c2d047e6ce806d009e0134704821b1be204d403282e1030605b470b8df901ea38cc08f877306660004866857f0afa3894715839f264506360c0818d1c060cd470b406d80da080e152801f00ce590c6f282ad029b07cc702406d829a080c0268df1009e38240a682370f2601b211bc0511c3e38941c9804f009a210c6f88e33095638ac704821b026a0b846b690af1c0615f446a844d08a6114446788dd0ada2332101ce2500a2387c026804f05e237c471984ab1c56382410d81350dce01b41758793052221046b68e030afa34420e5d6431bc905360288e1f009a37c42558e2b00d2019425497571c6504fe0278e09038a01346f8813f1bca590c15293ff0ef61d4cae3413f855a04e63ba85d8823712ac08d412f843626ca095c4a102371c04715410b855e001a005c253055e002a023cdfd2df1000e2e78194800313e477f8003000216a474e40019ef2046c7bb804702163dc427c8eff00063a74000816d1ca604ac7b98393025e3834a1c8f750956127c2b190f6825f13e477f800303663a72095c4f91dfe05b4729811b1eee011c0858f7100063a74bb88f75072a12ac24f944e808f13e40238efe821713e477f811b008e042a08dc4f91149042e27c8eff0bea3ddc27c8eff109638340b68e530236127c7ba84b70215046e27c8eff00063a740988001022219843b68f730eba03ac1d38423295251b2085c4f91dfe00047aa8cda816b038c98840b382a250b492380f720e2419425a86b080f310ac298404780063a7407a80f1081a3b4a006d2df0f51000e00093191c1a051c00081c3268e03140718f731b8e000c0d88ed28007020c059814701fe05cc7bb94710eae1d8c05a8f7928f2330a000c0011d3a000c0068f75027a394c07b81431eca04bc69e81190dae18a47bc400d80061c2477f813f1eca000474e81391ca641c4160832a800715dc38880011d3a000c729814d2859000e2bb8f7900023a7403c814900063ddc24f80330ac234f42bf86291ee60e7c0858ed3258203cca0487670ed2003425487531b8e4e1c095802905b63d4c023811b0ea25c9410b8f7b1f6e3cda08dcf531a7a016421f94951b6a4b5ca2f91190406186479b81cb273d042e2bf8f7300023a7403c80031eee127cb9a810b0a8e08da03cc0031eee127c7b2807925823b4c08d8576846f51fca4a411b82260aac0b88f6c8217000474e978b0952051c07f80031eee15842bf94790a8e3dcca3f8cc32f360f842fa40798aee3d9403c8dc700063ddc24f85610ee21f24a578f7b0eda1e040008e9d028e038c085811b076a2e6c4aa8215046e3d4c79b8047055a4ffc9fa85a11ede0ff4a62411b8216000474e81471eca01e46e380031eee) (ReplayFast.packedGroup 6 0x6e600581b889d7002ca8344e380164ef2268c00b1d8512fe005923a892b002c94a448f80162a12242c00b1445120e00588be88b7002c49844558016208a229c00b10c502b600580ac8077002c01d406f801601ba228c00b11f111360058c9a887f002caf6443180162042212c00b277d1036005922c87d3002c9c243a980164e3a1b0c00b06c10dce005937686d3002c9b9436780164daa1adc00b07d10d160058df48613002c184433780164d3219ac00b26890cce00590148657002c81a430780164c92175c00b25d90b8e0058824857b002c15e42d98016438a167c00b25b90b2e00590908583002c45642ab801640c2144c00b2551091600591ee846f002c935422b801642c210bc00b24bd072e0059160834f002c8b1407f80164502036c00b1fe101a60058bbe80cf002c50540658016207a031c00b12f101460059000809f002c416402f801600ba026c00b00fd012e8db844f0fc500866fb977c8037006c7f7401f97de062c62d401d97de05fc62d400b801631d400e82e30556019c031828905b2237200ec8cb24fe21e200ac52f0299002e025806d001609142c3857f11b625cc028804d002a006e2128fd8802b002c122857f0b0e3fba005c24500ca018c034801d0e2e005428a91cd090611f4331864f0a660fc429e83f9070608fc39e800b111249940e1801b042d002e374806300d2120c48082cb0e26002c4b1895d1266256490f865f078218fc409400b80c601a42418901003e1114025800b004224f44a082370c7e1fcc8ca96da80431114462401f932624e44ba89890c1a22da00ac24500c6014402580690042072c8cb90eb002a12140278993136e25c449088ff003d013e03280630096013403380692baa013a00ac0510096072c875919700420914222845f17de012c005804d1256264c4b88981002a46dc75f909f034e42f20e5c0210396227c93f88e083970914031806917de120a027c1c30e810086010888d24fe2352010c2450042013c4a685250669013e38e804b00ca013481e88ff06650086254832b110649fc469401f80a201342d6401d933600744c3801f1382146c19a822b0396232400f89c113360914222806300d212144dd83f90c7225a451d883700421f8492d804f0bb659844da41cb933600744c3801f1382146c122844500c601a43658021009e26d4115848513760fe4b2286390cb620dc3f0867b0bb6072a115c01f00420074122822b0a7e0fe40e5422b8bf60082027c051009e08ac2f785d4845709140318069090a0fe41ff85f08043266c00e8987003e270428d8245088a26ac31f921f106e20bc3f0909f1e9e24bc4b482f7129215bc4dd96d70455007e00e898713360914222806300a2013c010806919fe007c29e847d125e3c8c1b28969077e1934b1782c11356249c1aa920701423d647dc89730b82425c4da401f803e019c36d91f310e207cc46489ab03c23d3200ec99b048a019400e802100d20b3c183854d05d6117c49783371382193429a962f06ca25a4673811912fd0cde12282cf05d6117c49783070a9a25cc4cd844512d25b84b0b433580960914032804d06674d1c711432b89b614946738fec860f0b3c1e8899b048a018c0348307090a25a4580897319ce431a167c24500c601a423e88a902d2243a122c2cf048a0bae4dd806300ce0a2c438827900010916167824485571bb415542d990a60002122c2d905c6494c44c91cd10fe0bac4428549111a112c12242eb85b20b8c3708899239a21fc374889500960134254892105d61074444816911e50bae2ed85dd0e061b5444842e3915e239427542d990f2018c027804b00ce0a2c13442cf859e0b641718c7500a2012c02689492cb20f444c3852122fe23cc0b9885885c70b3c17189490ade24ba171cbf90dda0b8c2b788cc85c70b3c5fc86ed119d0b6616782d90c9a014402582e3115e159cb2c88ec85c731d445142d9809601444a09659115e227a167c0510096013400581b32d463ac2165c5950b2e2682160d62f003e00848f986d90a7a542a11bc937046e2502156c529116d0aae14c912a8037007400d910a84a3145c3a487fe848b0194031804b009a070c9614237906624ca115c051009e25244da866b2495085e0258928840730645f541f78c8a59b451d41e58cba595a0e5c6532019071614189d90001063601292e915562e420a6c5450a1e143431286b326b504fe1d4930f0e0504e6225865d0c7904d638a853d203e12cc22f88df0b9a0b2a099c3232cb904be1ef881682571b5c3e08df5063e0b3c38d889705f20c7c94c871b0d7a03f493b86e7059e1b5c14c87c126fe187c12486a90b6e0bac1a285f10455025e04b82450179047e16c84d08237245425f923c82171b9c62d864d0bf645242da917900c20bf427940ab8c8a510a044c0ff2465002e005806d809a45fa01ac395280d002e0368e1100c640ec0288e1f0016385c0b88df9009a37c40c18de5031638bc71985610afe15f47128e2b072612aca04400b81560c6c04480351c06002c0c48e2f030237940b780511c3e01346f8806500c6019c0348de710ae0f6c3e08d391c72090c70d800110a642247648868815700d4701800b030237940268df10112062436d8e2f02de014470f806500c6019c0348de707b634e470d9089120e1f0471c8ec9048602a64eb80008113)) (q (ReplayFast.packedGroup 6 0x221cad6928883cb18dc3f0853703ca2dfa01ec1e3038e00f45c5851f171228444d485db0bba56aa01ec2b304ae078c0e3845702b600f452483eb144900f60ad851f0c7e0c74922803d106e184c1e0878b228e09e45ef445784ae4adc58b81e3038e1e7c15943eb8a3e55443f5883925f10f3695b948102b60c5401e42b384ae078c0e38c4f17c22d0452592b702b6082c27f8c4d0fd21f74443425784ae2d0412b81e3038e147c4ff81e1063a491441b882f0f16427c59f900b0c26390212bc0870cc218d42d081c7124e4adca40815b062a095c28f961f0e51095e3fb81e30b42313c525901d25121e9440e8c4f0fee313432d901d0cfa292a0f1c1c7010e2bec56781e304ae2bc415985170caa06f43308ae117520bda159c25715e22b3c0f18afb038e2bf4b68882f213e56540ad92b7157d095e0f18acf038e021c2d089270a6e2bf457d89e9157e082c57c85dd2ec1078e4f480b115f5071e5b28ae5010e2c8c33481c7181a078c2ee8c0904162a520f1cc0f14620c749e441c78cd2303c518831d03c21b3c2d081c70bb6169c3d288351c75071e3348c0f063a078438d86cf038e2a540e8c5a32206090c95b8667079a0584b11802e838f2fc42598275047e095a051c595181d021e0438b53010e2d940e396bd1422021e04380a28267078428e8ac3223a200c0ad87b90fa20742051c0a317960c8c588948114fd028e50e81c7062e2e8c53f8b11256e056c4e94087838e1b3c27a80870cd2303c54a8b23256e056c22b40878266071c159886b10de1794525865710de21ac28e83550c820efc36785a12a72447439a87e90fce077c1d187b70f9a0fac1f281e301a61d2c5af80a3010e317433b8cb48caf0acc0e381332d6e14741aa8641077e195c3d983ea8caf21ac437851d06aa19041df86570f660f9232bc08503be1b3c1d080d301461d6c3a781e32b0a1f2a2f2c51d06aa19041df86cf06321ca40558837106a1f743db87cd25420faca4c81e303be02141d080d317fd0aceb5e81c682671a440e381330ff64a2450e41338d22071c0998b5305660f045c983bb162219d42d08a7f2b76195c2f242b3a13e2e8c2458b5305662f2c34e8bc10a2e13da159c51f05651a4667081c70b2a1a8a099c1c7026617dc34886a3981e14844d48a308d2304cc2cac66916c904ce2ca8ce1179213d4099824d179504ce5e4864d02662d4a2cacce11792165462e8b528b2b071c5e0851717960ace4d48a1c838f071c56f41e3891614741aa9171027a12920e3c64115ca14741aa83bf1186231c2ca87ff19c247a4b5b87e90fce1fac2ed822307461edc3e6883907ca4a348b8844501a604f43a5877d038e0acc33b865915f6078c125d6fd15f9078e3268690838f071c12581e289f7056c27d4321864240649408bcf19d519a633486a318ba3032351c6690646316c8928a908cd70c8c81945f98cea17e2334c6750cd244942fc4669946202c4add8b228cc30f1c2f2465f8636280a30cc0e92a22164a305c1530b250a362bc828c8b9f146428e88b6869311ac2a6432b8b9e01ec2b6428d8aea0a7a143c51b0c1508f629c832b2e1e56bc1b180af009907de35c8dce816319d413c85ba814329c40508a5f232e02c45368a630142297cb598a6703ee29745308619037a18f20fbc0a114be02c453681f714ca5acc533823d14c502c61d48a690142297c0fb8a652d66299c531866f14c2136c8f48a5d0c9e117c894968f069202c414340a183ee2994370865f14ce02841d4893b14d2297453087ff0ff2319c28e87eb0dae29bc41c8a4f051a2492050ca610cbe299c0fb8a65014220bc84f866114de14dc3ff8a5c8cc307dc88f8a64814307dc5328a6d0142293c3308a6f0c72147c51746618cbe59c453340a18cbe299c536891103ee29941e086d125f229bc29b8c612536297412f85db0a3a11248f980a114d1197e0fb8a6514c20bdc3f487e118ea29b432e844b2106271230cd1df14dd07de0fb8a630cbe15442a28a5f14ce186453683a914d206f453084db2d7629748d28a6f0a4a4884b3446198cbe1514533855114be07dc531861903ee248432f854514ce298c0de8f2509b6298230ccc610c31197ea668a6d0cbe029c533465f83ee298c8618a5f0dc24d6c90a862514d60dc48c186691fb118f6b6885252dcd07de0fb919714bd07de0fb8fd114cd07deb078a6d0ac2298420b84910a9e58ac52e847b0dba148c2258fe10a6a05e45378e6d0d92464425081f68c3329bc4368a60847b06f411e460d8a8e133227dd27109f60efc2fb460384463df207dc0fb087a0652174c6ad0d4a0ba216fc953268d0a4614886d7285a1aa416f90588bfb15642ad84c72cb10dbe37986b080fb01f4982836e8bf3272c2dd45f797461b848698a748beb318478f45f1973e31d45d141f18c0607c497545ef8506206c00045e7951a44945fb45bb850600020ebc1d71c81081e10385ba83cb09e40f2418d8af207ba005c00b031904ae005812a8baf002c47e4461801611822eac00b0bf90a7e005829e83df002c0f740178016005a1acc00b06b1173e00585f68b6f002c78645b5801628822d4c00b2589165e0058ea68aef002c737423b801608ea2b7c00b2c8115b600589bc8a9b002c555450f80161fd2286c00b12ad12e600584b88903002c24044f9801621d210fc00b043d) (q (ReplayFast.packedGroup 6 0x89411080051eda3cf47cb82950b42027a041c0111db203cc00180e3001e3e0c0a1814728be03f41708751042a08a48238fae8063003c7c18fa50286004476c8003028e020c7cc84c701fa51e4a16802b01de39849708f9f006208fc1ef8f97063a00143a8403180623e0c7d281432bde0c749fb8005288e385c3a583db2955020e0088ed9010a00c40078f831f4a050c0018147280a3554024839501ee47d4857874d0eb61db43c380a507b6020c0898e612bde5034abc8f3d054a4b2460293a91f5e16847ab85c10bd1044ea168357248d020e0078f831f4a050c1ca8031009203dc857876d00223b643b28e61285a12a404140f780223b64042800f1f06000c0a3822504520d4c0028f6d1f5e033c1558f9e81073e941ca804900623e0c0a1929c8023003c7c180032f16507c0b684a9098e3e9472d8e611f3205bc6e6887702e6385c7d58083018e127c00880191f563e947cf8f0707c2092cbcd40119f4a0e540248e6100663e0c72d85610afe1eac7cf8005019d003e0088e17001e06c476c400f8022385c17080031aaa18a4bc58089283e05b40b9816f098e0b6c7d28e611f5637347cc8f57027a127c1ca800f043a1bf47d7400f818e186c3a88753001e07fa008c0031aaa18a436b88771db200449c3942d256a00a473082db1eae03dc2bc857d1f563e9496087670ea644646d18f3c81ef4c6400140118006004498c40cf9f2e57bc7844011800621dc6aa86290d4a051ca0285790a8e4b5cb0c819d00460ae2001cf0b00063584b9a81a51db100167c182210249000e78580c9095212ec26384c91f4a3e640a08049072a03dc730803300063e0c0088dcd019e0ce40028f6d1f56044c0a287ab09c21f6c17993dc828b3094af74125867e3cf2089ce611f4a0e546aa83db022657bc1fc840507ea3e7c1fd8e1704ce188a089c1410e5e1382067cfa5072a012478581411aaa15848af85651f56370c0e380cf1c2e0f6c1fc946d1f2e57bc3ad87a10459033e7c18e6100663e9425380ed1f5e08a43a6929d0f0e57bcae084ad0b4219d42f64011800603dc25d8fa5098e3e6478584c9019200448af8565278e3eac70b817d03463b62008cf831cc23e941ca8f0b028212a40028fab002257bc2038c24802343dc079817d1db1000e07b8e6109763e942638f99072a3c2c0a084a90006033c0898ed902fa3eac24f8919035643dc3ec8e1700221e9cbbb92d68227033c6aa8629000603dc73084bb1f4a131c7cc839500923c2c0a084a9019250240798fab21ee57bc20386d709ca1f7c37e86d51f5e301443d8f3c819f355431486d7000603dc25d8fa5098e3e641ca80491e1603248af85651f5610040be8ed9019e03fe1988000819f0524073844d1f5e39840898c692bde180c79e40038976355431480cf22be000c78594b70249033e78584bb098e03dc6aa8629033e1ab426484c3032a478c07f80cf024b06ac70b40cf8a065a94049830b290202ec061861f0c4642ec30695f90001032606b80cf01923e7c6e693c71c2d03de0a280f709863554092835786de41c21a9c14501ee355410d822904423d5c7d78f3d0b5e18aa07ec39f01fa0b269708f9e817f3e5c2e580451f5e3e5c2558137072e13141a98f6d072e00c41648d8d0b7e17042ef84171eae4a7405f80c71c2d0d4e1cb803101a2089c94e435184be163219fcf83043608a47ab89a31f5d0c7602482e127ee3e6216ec0791c2d0ace0d48f0a852f199c133869284b705cc76c424b882e1064a3f8e1681fb0e541cd8f9906823e5a07cc5af1aaa03e41258f8301fa10f42098ed904af06bc75240fd85ba121a07cc5af0466355407b80f901fa4d3c13188f284970bc4011802b09c64ea211fce850ec908b619f839106ad07e61198066811f189c04741e58766161c496411384720792002c033093e246487b87db0fbe00143b490af05e6044a0f2c3ad01da00fa0f1c3b325dd077e116806683b338fc0d78e3c839704c40198045072a43a20e3c6bf1e2a536421583ff052d057e369889282bb2ab45bf92b7166504d643685f6821b1b9403096ab09224de431484d2807b2e0c8f98b8a8027021c01e81990b42021c01e8013026a13d42d08087007a004c086845f0cca105c0e381f92ef6193c24585a1124e0f6c5c58b7f159e2424486863f0e5206f441b882f0fae5bfc3ee878b213e137c26e84f70c2605748a38a1082bb19d413a80d90d2a1aec2ed81df0b4d04361e3864f0e36159caa68559097a1c6c2598249048e072c22f864f0b9a0e0426390b32b8600bc0c7817d1d69004e0e3803d03f2122c2d08927010e0f6c0f1823f03ca2b844a3894317c2057c0ae863f144a0c7492281e113522c7441b8835105e0d4c1a8878b0f22427c27b861304b6451cb7b80a5044e1d6c3a78013021a07620f2c23f038e00f40fc808703ca45d211fc03d231a021a0fcc5150a3e145c5f78c4483c700f40e3808703c6007493881e58fd620e412581e521ba2e2c55c81d11681079618c88f683c700f40e3808709ea156c771853d0b42078c18a977b265207e415e8ecf0b46079418c8a5283cb30fc57e41e389ea156c77192710fd620e476b90dd03161c8c622403d838a00f40f195d5010d078e043803d0e2a078c0e38b891422095c11f853716fe546c5358d5716ba0794ade425783c20c5c72087890f4a) (ReplayFast.packedGroup 6 0x5162c981230b2104061488100828707bc2c74131874e181434c4125a4fe534c054c2830151048e2ba828d0af2097ca69818d0af215d412f852f0a760a3493688e3013d0456331873d0e1608e4949828d0c160c0a089c327159a0012027c501009d03ae0759771015904461418649000104269ab95c10d3103f60608665075503ee24b834c81f30bd418880f78d5a37ea079c1f322f600b41b289008107054c04140ef8dae0caa068c6530479002e016800a819310dc064408f8c3e023a067c7010245033638c81b88193037c35340c58b6607ea05fc165005d02d60ca93e7033d027e6258013186d0256327840a810b0de42d4408382aa5b02040c24f0d5a1ad401d870480bf00ec155858880b73a8c0d78ed680b352f43e240498dca0184383400f88424f62006ce931e9212ac7a14005800a003478580c91f59003600280c5016a3e940018ea5001e3eb42558f990092385c9fd945f0019012605a8fa500063a9400784ab1f323eb4254800500b6016407b8e610262033406380cb1f3e37347b6857f09fa108c3ce94c303123e5c64a86750b7e3eac2e4876f1f5d003e00280031d4a003c70b80c7035a03cc6e6400f800a003ca3f816f1b9a034c7cf842b1f59003e002805b016a3e9407b8e611db23eb4006818925ae3eac2158f072811003600280f71aaa37340ce80d301a215e47cf81c71ed9001605a8049000a3c1c8af805f1c2e000c75281ad04b500167d6805f00064c6c0078f99074e0014024856101d611f41ed800d00be385c0018ea501ee39840788131022206b43b68ed90eba51b407e400f800a01242b08fad001a02d47d280031d4a12ac1ca80f7133a3982006c445016a3e9407b8e612bde127c25083ad134e3eac1fc847d129e03ac81993e70329001602f8e17016a3e940018ea501ee398498d81ad1db2001424f800e800b017c00180b51f4a3a940408f990956105c07b8e6101064c6c07580f1026201143a880051f2e00346c64083816a3e941ca8f990103108c7d6405f80be3eb2002c3ad0009017e0248561016a3e946aa805f071e0e7c03c8f9e80bf012405a80831f3202547cf915f1e0e05cc06e8ed90102105c0c48dcd013e017c02480b51f4a03dc73080031d4a00140788131006601140428751017e0cf408a408181ba02d47d280031d4a03dc730961925ae009c0408dcd019e027c05f8005842a00140a9804c817f00cca5e9456813f03749858048812b02d47d280031d4a158407b8d5508564b5c03c8dcd075a0ed4af780be8107012405a80031d4a020c785915f296e027a041c049086a15846aa80dd28be212cb0c94031b9a4acc76c809501060e9c03c4083809202d46aa8f9f1e0e017c3368383080a511a02fc0b500063a9407b8e6102623e5caf783df047d01260018ea5056602d47d280f71cc2017c077849f1f56096c0248f99016a3e9407b8e6100be03bc24f8fab2bde000c7528fad0af2072c0d68005195a385a024c05f00063a9407b8e61016a3e9402480ef2bde127c7d5944707f23e7c1cf84071b9a0f6c09884e502e61f6ca3a8ed8809303dc05a80ef2bde3e94730849f1f56511c1fc8f9f080e0f6c1d283410006355478585390a660654024808320120b1c20b931b1f5a03ec2ad809309820bb49c040ef80063a9407b8e6101e204c408887670ee6176202fc0b51f4a000c75280f71cc203c4098804509523eb42558f9901f204443b6805f28324fd40778f9e80bf000c75280f71cc203c409880f902221dc43e480b51f4a017c27340f9816a3e940018ea509563e6425480f7010657ba05ac0b501f2038a07ec16f1b99038e7d68113016a0424a1c8e1701fa03dc73080031d4a51dc988800101c609dc6cf8dcc821304247cf80d718aa3c2a089c11318aa03f40848f9f00063a9407b8e6101e204c40228751072645bc7cc411382123e7c78580d701fa000c75280f71cc203c4022968507260e841cc8f991f5e3e5c25b92da81fb000c75282b31f5a315407b8e6101fa3eac2518f97075e24b425481091f3e000c75280f1026200cc8b78f99072617644d987770226001207ec0031d4a05cc07e411380063a9407b8e61026200cc02280650e0200047d780d90742252a084c3b302123b640018ea51aaa06b416e8fac82135dc4001931b296e3eb207ec1af1db103e62be8fac81ef02d40b68ed90006095a079c16f1db103be27e8f96816b3c2c00181a91d4902968df819a813f068476c4083a35241cc80492db275639aa029c12924da41c2024c14101ae3aaa018c6ff0b3e046a008c3b31f29000e0018fac801f05cc7d540038006003c7c180111db200c42be84bb2f0a1e14730813b22de3e64024941d1f3e020c02980b51b99020e7c1821b044a08a41108f571eda3ebc07c8f3c80a704247aa8f968063000c01880531b9a034c04140538062027c0298f98813f000c0a3945f28f2385c01580cd0591014e0298f970006003c7c180110312060476c8e611f4a3eac0a18f450107020c7cf40538006003c7c18011006206240c08ed91cc203cc7d28fab093e014c7b692c10ee21f240a380831f3e3c1c06694af1c2e3ebc1d8895e810715fc00c40539cc2014c02d8d5f01b2385c7cf976d08565862018cfa5000600c46e68181000606247d58e61093e004476c8e6101e6003c7c1814301063e6402483950ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2434186c30422025c2da85d71b9e00260b1816903a60022056d64f015a144205dc47708f2145400d81990bee14842f3878d00ca15bc05685110ebe065a056c16916c9018e0338515003606642fb85210bce03cc056847f00c502b60338477249e125430394dc80cf019c3038605092a0514380924f003606642fb851500ce181c302849500fe17ec9ab819c80cf145400d81990bee14842f3878d1bfa1a640c485150d32017c00d81990bee14842f3878d034629c41f488a680bf006c0cc85f70a42179c28a809b00be02ec06688b11bfa1a6409f823905fa02b4033413f9bee1c2c07b851109e248fc9c140cd8176017c37386af013618143038495028a1c0437d88ef132102ee28a801b033217dc29085e701e611e423b806d0176181c23f8495249d02ee23b847900da018e0cf870a80bf1b9c28a801b033217dc29085e701e6026c333848f00be11e423b95c100da0e2c05d870b004209f403140bb88ee199c35781990c0e11fc03184950b1a02ec2849157019902ee34486670e4203ec1ad82410581017e3738667091e145400d81990bee14842f380f317de1abc04d80bb0c0a181c9ab930f092a051403f87010df609fc47787551d9203ec02f86c1270502ee45895f1064e277400240678a22281c27780bb00cd02b637388b1054e1a646fe80f317de066404d8169247e555409f81ad06d606e405d80ac8373164c1dc8494835b1b9c01680fb1caa1ab480d413f8dce0e3409f802d0d5a39520d1c69904720bd46fe80f30cce09fc03f8069092a281c8fb851102ce05c40b690392a1d06760728cd0831337dc385851109e213bc0b4848114e103e623c80690af6005c0d140f38136119c332854318ca3b44a7883cf071100ee81b8e5f1c0e314200dc01b09de00ec0798587092a181c34c40f38076006c0cf886480bf14441bb816706d20844a8740218d32593c010403b80be006c27884ef090203cc0cc95b70a2a026c2b0819d0afa161c01d81df00ca03a4a668189220e03041c581ad1b7606e4251891b02da03e20d6d4cd02de03e607c8a70833b1abc00d81990a2a017c27784f1267e02cc240851522fe2feca56819a817713bc2be858703f200ec0ef806501020cd417a81d480cf144442786ab0d6613440cb405f8036067c27884ef0902145404d8067210a037ca5680bb00be008c2be81271d21019e00d84f10a2a066404d819d285a48fca8b80232a86065c2be8066833b006c0ce851517de0c9c0d6819f038e017c2be917e80bf13bc278809b0b1e017c0c441c78136019c2be855f02d2373a0d6d4cd29a6071a0cec01b09e213bc2408c75063e29c200dc01b033a0bec17e82e30a2a1de421886e70ada1ab417a8bef028a49b421c8112833b14540cc870b03e6164c233847f249d029624f8e64803703cc0cc8515014a1624ae0847708f23b442c6801b0cce06fc21884810e16528c2a6905104da5864011811923f5029628a8bef03320294b5985432b3e34aa0acc5290a3e0c6c50b40a5803603cc28a80a5224a026c2af819d0dae26fc0ac419d97de06648fb836d033a0c542068acc833b47dc3bc866717de1abc0cc819d0c0e10fc24a8c0b0b261a2419386b702d2065a0cecbef140e0674605832702d21444b278dfd0ebe01940cb419d829e15bcaaa819c82b31de433386d705fe0c0417184310396051417a947f02da05c41ae40a58e16181430384950136066400d85150b261c2c344860705c6199c35786b7014a045c0ac84d5032d029604d8199003614542c984790e161a2423f91b90be6093c3338bef0d5e1adc2418327014a109a056c327267d006e0d6847708f202b42a685150036163452d81c78a2a2fbc0cc8545049a2c3c28e8b2a815b1c2c0d68467033211fc927801b835a11dc00d81e50e15006e0d6857f299a11e423b80ad08ce14545f78199013612140a9905100ca441cb27838b0a16071c3d7937b003506b60a281ad03e71c2c30281e58c0e12520e5c14502a6072c35986f71c4d072e3bc856c835b14540a28153035a1de421841ad828a04bea1a869881e722ec2fd80f30e1604ec333809b0a2a1894503812f0752157c288816914e104ee035823512021abca198e7f01da11dc0ee84150a9a26ba079c12f03320ea403584ef0af639fcb5f8667046603cc09d83e914e104ee09783a9078504be0cc890100d617ec28a812f06be04ec0d6819f0b1d071e28e8529186d06b6035858703f25afa09dc58d0e1608d424a412faaa60d941d6858880cf067c0c684ef09e2066404d85610b1e061c0d68481007603a403395e305b208cc0c18189042a441c0358da125660e2cadb8c8b1b7617dc48d834b027606e42518ddd1fc223a4107812e837337447dd8fb507f638620d6c18d0b1e13c434c81c10861068e27884312946593c0c684ef0a161b046fb823520a2075419a419f8136119c2bd81e5033e10b43fe419f81360664277818d0af611e40f281a3032e2fec0cf8d2f0b79068e23c84ef0d5e067c37c854d0dfe18ca0cfc18d0af6026c0cc819f03ca44220cfc1e50d5e1a3434386bf0d6e067c0cb80b30b79067e216917e833b593c288418d98ee160c0f78575299a160428a84d90332026c2978c37181e2f2c60f848b231247a43f38c4b0fa622ec9b28be117d231320c4c6991bfa011c240823101be5c0405d91072681) (ReplayFast.packedGroup 6 0x118403184f308f201bc21894a280c71be437a82cd00ba528a02fc2390c290176076936e80b710c434c40598aa6533202ac3151055014e9b6854307a21c642958653272e461c9a58ce308ba1044a78808d020e0d8c1fb836120ae0904958404780061c2a022c29b2c5100fe61a8013189100ee360811e807309a4a60826a806f57fc79c82af1efd00ceb7a8ff3013a3f1a015c17902ca118428740278a1e05a429f40239d7e06a479540218c9e103a007c25f0b25003605295f68013021c5e1400799a217da001c0030012054c0e084310dc25334077857f022a1a62001c0070012054c0e08431001a0bec1718003222604ba001c00902a607042188007001a0bec17182f50d321b9c38186ad11c601b4001801f0036066404d800f004e00ac0169619270e0084a90803308720c9c011812302e6016a011cea10366384a010c007001a0bec471809b033200240a981c10862000c03682e3001e00ac9c3800902a607042188020801f0e34b0e400d800600240a981c10862003400d8199013647dc25794370f6a4ad434c910700d616142bf838b2b823f0c7ea8ebb1cea3fac7a58eea800f000c0048153038210c436b88b105fe26fc1718699000e14bc0d192b30426003a003c00902a6070421882ff05c60bd434c80ef0d6a026c45886d7137e000c006855f0b1205cc0c587c1208640e453886672a1e04ec01294d6800700240a981c10862281c006801b0332026c2b08675082e119c45d91a10d3237f417a812f00ca0e3c0019659008e0ee45fd826302460dac015833d270e019c01091f7054a49a49b8805f00b2034c22c87c50ed6439c0038e711092399a001c00902a6070421884670d3204bc17a801f0136008c9c392b5053a0be421c83270066000a011c00902a6070421884670d3201941be8039071e199409782f51176105c00d85610cea00dc01f8123086a008c1398d4120b605bc0b8803a807f00240a981c10862119c34c8065071e04bc6fe800d0ac23b44118817304c600840ec8ccf23ee04f41528cf2806f00240a981c10862119c34c8239224600348fd800902a6070421884670d3208e4891806506fa199409782f51176003400d8123086a008c60581711a81008e11c801f004500ce18a84af29022b32011c31504e635046de905b207e476c566400f8012054c11c82e305ea003a010c6e70e061ab4177400f80ca50d4a5d82728013051423c847700da0a7c0cc800d001e1a0c34486af00121adc0cb4009828a11e423b806d001e1bf434186890dee175c2a684670d5e026c04c843d004205ac6db80090d8500860b48bf90abd003e0a2847908ee01b4006800f047200fc14f80210036388a010c14503320a7c2eb94b72ab1003e0a2847908ee01b42eb829f001a026c01094b726f6006ca51964f0066051435781990ac2171473b80371e423bec7948e8d044e03c487c8f110212008c3258305052e003a01bc01b1fda006c0cc85611dce4f4c01b81a11d7900de74d822701aa008c7e24021801a051423c847700da0a7c0198045004100ce00d8199006600dc01c8e63288e3142022c14508f211dc036809b26f5008614f801b1fea0a7c00d8021044e088c10e8f350cf23d42010c01b053e01142e285d7028a066404d85610cea00846eb802300a6530c2df85eb07460e747df4045808a37b2029c29f1bae17142b0862d09623fb4afb90f2804719d4a2381090c5a16845f192bc804317147908de91df637fc1d180cb28ba43cc562944700e1003600d81990136053c006814508f211dc22682e30a9a01b42b78235053e04a403581192aaa0424011802112f900360b681990302026c029814f00361abc33a801f030a1de40c18431140e00343819149057203bc3568c970056008c1b5802100ba2b3402a8ea080bb0c44a518243286901560228f3b1f523e846e58f931c2604dc06380da80431de405e84671da210d434c8239037100360a781850ef210c45038183003e05b40cc81810136014c00d85610cea1ad437386e30dc20c3401c80210d325a446fe8065095e14441c793550586157c20b803b1a8210d4b808e9507720dac19e806700b2017c069806308b201743e287c321ce2d7c006825304460154772400d801a3a047a440679b5e3ab47598ebd1d2e034c2e0837480c7016402f80d30e1e047457f405f835e36ca02cc1af1db500ee79d8f9b1f523e847508dcb01a61164111805880431ad40b6830d003611dc2bf854d159a3e9a00dc01b0a2a06642fb805f220e31442f9944700c614842f3803b0e1613c42778021266211e40ce403b8a2a017c00d81990bee018c29085e718a2441c37186af0136019c047970129d601fc03b80e904fe436c2c9803b0dfe0b5c1bb407f811e441c11786e300d201fc077954100ca444c8fb408f98a2441c357809b08f211dc233806d070a073c1a3841480cf017c883822f0a2a006c0cc85f700c614842f385f318a2026c34c964f294604c423c846700da0e1486d802d29e2144410694b721bd018e00d851517de31d4607405f803614545f7805f1642006c28a8bef00be0494607405f8a2a006c0cc85f70a42179c033806301f211dc23c805f0d5e025c0758a070bae10fc28285070e42023c0cb40978136017c031937b003606642fb85210bce1e3428a80f300ce11dc23c854d01f21abc05d80ad0c0e)) (q (ReplayFast.packedGroup 6 0x5cda090c4a9019e03fc08684db0a2e0484192818502e64a649218b02824301c401e88f0821b1654082c669013103fe8ef80fe82071e2c3f091470c22595207fc10301fe12a40388c750bce136c082810d185504160388103020a03fc63a85e709b61b4c370901b0952048456b8aeb06aa24847e04121821a01c41908b74821b31844909316820b040c63a8071020602442f7927f13e9040e07f8071176e04140818aec820b03fc0388c2d147a0c9436d97210bce4aec28a8c3509b6400c1aa8041089e1f3c00287b704a60f9a081c071185a2edc51e803d054a07840818c35089e09e400090c122f63d1a081c07118ba2de207fc66b00e22de41d491250bdd033e06780fd01fe01c401e8c29002630ea07fd1f300e200f4369918f282603f401e815c81fb00f425480f380e2523a067c03d064a316c06780f306422dea079c03d116e0c9497a80cf2066406428a84a901e61b8403888d101fe013c07e8b0a81ff01c401e8b26819f033c01e8a4325ea2f040388c290b9e22dc07e8c3b064a40ca07ec7ff0fd21edc1aa88672d6d033e01e832518b6310a021c03d008501fe07f8f2c808740bc021407d922601fc509844b143501c638a80cf007a58140a88a710206157458186f302821b4c09e8491235e1cc40308b7f16ba06f429a80fd1422521c5c4817716ca05c40bd82c1027201c4291834116a604347fe84d30caa041403e9765024208aa0a8c6d30dc214d441d414f8dc22a1a0a0c103019e00f42ae859d1605040e08180cf2c0a494c5818a710a6a0c1c39980250412090430b950e827f05a45814103819e1c543699253064629c458186e7027a58245818a71019e1b0424881030de207f45ae803d16ca29ac5bf8b6f06e21b7c83f87d5205904f6318862507ae0f54b1183691c9e12641bb40cf8a6a033a08bc3d10ce60d6a067c9172c0a033c36d8ace81e70c9445540cf8a6a033c48b8bef2c0a2e22067d6050142581408b80cf01e6284208bc03d16fe03ce2a891ba819f19cc29a90132c0a19d41e8811f022e1e640de80f316060bc437386d30e2a47cc383870511de033a08bc7e10fba5814152811f027a29ac4738b83022e2c0a09ed605142209e401e8b7f0a6a221c32d8b832106595432888b9088a2d4cad7817b06b504ee29385250be104de37d844282631b9c38c86d70b3a23bc83140eb829603aa097c44f01f306f407c4129abaa2e0a092c091062e2e2413c800500022e0c8f9818b02fe314ca8f937d2101024604c83170121047e89280b08233032c9a141178fba4a242ed92f7014104565f7853d020f00f462d85fb1202211403092fb075e3c0a082d565020a1574267867305820c22082c89b0f36059c1b440fd807a1c54326801f17de316c00e85350ab2156c37280610866057c6e740f98a32433c8d840f3862e09e419d40ef9f163e3424f8e5681cf01cc07380d4807b14ec01e86d30e5902461918004801b0034afb8bf31f8100f6b3880910e3a004c29d869d0079037606e88f28123024434e8b7881d748f437386a881974e449ac8df681235ae429680910db659ccb02864d17062e2450893752aea2b3c5ae8b6f019629ac050842f1605024629690190a5a5a7c30e90ef17de1b4c075831501de19040b883db0db65814b398b6514222e245678b6f158609e40f087fb100a1e944c187ef0f1e2074308825501422c0c373901b012229acb7285dd16ba19fc222965081231b9c56187a5103a19049008ffd25ee02442ed89b907c219fa077d6052ce62e0a075d6050a6e2d4a06dd5fb06da52ec08440d5a47e02b6a16819680e302b40388f0f093e3912063c579018d033636f848c81975b949f988868113167404440c78aea097a05dc6c1053604141b340ad80e212742518e4881134b1c04d8088814b30cc79640898a5e15049b6901326ea0224a0087bb21e90276379859a8133449405040978cbe2d8a047c51f0bed023625a836e810f1b5c15a8376810722d40098a3c80ff113c4b5405f8dde4832027c04f166e31d459d404f9676434402f807f165e06f40278b3b0106465c2a78b1516522c6c22582f70a2e433a041cb3b164a248479284db163501fe59a865b009e2cec46b88d90ac215142a4854b122205145948b25162a1114a6183c106e210743df841b1e32176c2f085e302821ef40dd929b21e61f9488f8b3880bf2cec0278c611672326402f85450a962ca458a91d51635017e33a8083219a000413c88b4809f2cec8dd8a548057005c0158ec920cd00ae03f80870526017c9c580170e3600ac18893290c3e189c31882491c720bd473f80e51b160b3438086c3028a013c0cd402b80fe005c149817918ea02342fd90672746362c16687011a2e00aa046c01705ea419a043c6e50489013e027810e80ff0a4c820801720ce189c73f8d8a80df1c6c8ab80e10ace03f2036ce1525e1019e2ac84670abd0196091873680c705b481f823520b1005e00b80278602045c83c4017804e0bfc00b86070e15009e00b82930dae1c6c01386e5034e085c44d83770926143438d8165249a1c84218846b07b1009e03194cd05c6143462d801705264d1c013830c80c70b8c14986d70e360194026846500c5019614986d70e3611ac031c557046e0ddc370855c802f0a4c0319059002e1c04a51906680c705441d982930dae419ca7d93a30492) (q (ReplayFast.packedGroup 6 0x245ee412580122ae2090c009183d047e0048b8a8233002459e411580122ad2089c00917c104460048bca821b0024627410b8012292a083c009170d04160048c368207002419340ff80122bf207ec0090a7d03e60048b5081e7002452040db80122e02067c0512e3a08ec18983d507ae0a8401740a98aaa3fca04bc29b0391001e00680068123201c8eb8e30806f00dc1544059a3364acc2c9405593e2270c00489fd00aa147c4fa852913da145402c89f713fe59d40a686712e5501564ff89eb001201644fb89fd00aa025c048882b000a0c644ed802b0526005c03181bf03820a0402d40978012015402c89f713fa0244002831913b600ac3e08017037e070421882f48123002402a805913ee00544fa809113e627f418a831f13b61b2c924819913d9015604889fb00aa4a9c4e1409180b227dc8da89c280ab00240ad805913ee00544fa89fd13e64f143f58839138601544b3401582d2005202cc9ff012201644fd80a9282a270a02cc09713fe0244067901313ea01644f840cf93de27fc04886eb1386033c4fa854f24dd033e06789f0812f27fc04886eb13e2025c29989f5019e27bc2a9926f138501664ff80cf13de016404840cf801227f44ff841723aa02a437783a913f5025e00489f10a2a27f44f6961710721d1404b902713dd025e4ff9197012327cc63a89fb012227d404b80cf09b627c2067c00913fa146c904409193e631d404889fa815327bc04b88390e8a002422589fd13e2149484e4097801227f4b6889f0812324844f8800913fa149443696d109b627bc41c85510e8a3fac8108533089e27b203fc009012d01f6004811280e30024514403d9fe60b147f3401f8826545a00ec0a90013477c01e800900e201f451c801d003e286c36986eb145a1fe44458323141901f607f801c8087145c22588c4807b477c00e8009007a010c025d12513a1010e004801d003e465c33a803d00fa11ec00e81bd0be9007e01e80f3003b0024038803d148628f4518848b003a020c08a801f143a220407c401fabaa284200ec071147a00f45218a310a2e122c97a8a1d2312427c3f89721021900260048595020a00268ef8009003a01c401e804300962dc4038864d2c5e041c06d801f0da61c540de8b7300fe07845a48b6706aa1b9408c8eee80ff01c4326962f020e2dcc0de80db003e2b5c1aa8f128097010c004807116ea09e400480430b7601c48928b788087002462e8043224a01c42f740438012010c0388b2c8087002403880432b762a92021c6e70da601c401e807e801301c401e804300961b4c373800900ff053c2d5883a8013012c021803d0012122c03f95bb155901fe01e85cf18ba1b9c369801d064656ec14189d90122294c18b8f69025e30740de807e81230be494c812b02f205b47af404b8132033c009804b0086002401e848b1706042c04840cf8012012c04c848b2e42024609e80f88097026401e8b7e808700240218091019e5c840258b3e819f024436b80090dc258bc32887f9009d0246067809101fa2af407fcc5d013103f60a8811515f5024600496bd012204540274091819e024459f40cf80860024025c44f04a1010e01e8b33008600f4004801d18c2012c5b48ae7064640cc0998c12809700f463086d300e2465c02580cf0ca258d48f994130432478432191251df1033e01e9125154d012e37086d30ff1010e021803d1665010e19286d3029d002601e80431696012c00e803d03b6465c28b804300122b045a197212c5e45d45a786350fd221cca9d404b96a6010e1918c5d003a00f40ed86e50012010c1228ade808744940884009807a00245e0803d224a29ea004c043003a00f40ed8c5d054a0c5c02586e50da606f45e4800910e62544588807f864656ec14c8283042e05cc77b404b86460c5c08f9019179e3eb2021c09116a50076067801d008631d402582a5002603fa025c2a50096045445a404b81220a9408a8c5d1705010e00e80cf01fe03f4021807f0206312402585948207033c07f807f236e427c3f880fd0a320f6c00e803d02060436440909c820703fc8db87e902062e2459f95bb156d040e18b8279020501fe067801d01fa010c15280ff0012033c00e80fd00860a9407f80130251010e02186d90b42463c8198a1d06460492021c0ff236e1fa431d8519077e194415284a900e21c54021807f09b61b448b5834f167e1b9c0e6407f81fe0efc28c863b236e1fa460680438f161edc152844f148a0f9430886590cb60d3c4738a472b660c5c0eb401d819e03fc25491df0da6043426d80430242007403f892115ba47a4579903306462b2a00ec0ff0a2e136c25487150c9a170c62e801d022a007c0a894cd02722b6c36f848d15a210cc0758dce8243010c08691df019e03fc0908c5d022a05020a8c01315ed0506560813989b647a45644121819e477c086804301fe048403fcadf00962bea021c0cf01fe477c369810d00fe010c090c4db10a1012e28b84db0095010e192971b095224840218c611b860be458684a9064a31840218dc305f240cc26d91e9009d01fe19280cf021a477c2548071007a04848178c5b00863b5403f892d075e0edc8e3962f0c2e18742ac97491cba2f7c5e496bb189101fe2548121064a316c0218071007a156403f4121819e043426d84a9024204e209ec8eb16a504e6038803d0ab2) (ReplayFast.packedGroup 6 0x14a450e96c92b5e56c498686b30ca6292445a8e212dca174452340839fca16b47eb81d9083238ba038c043005a015400a80050e3214bc7f98529143a461ca6486ab0d6605c4b03814306a23cb439f801f2ac10156021802d2e822842021c04300aa068a031c471038206fc0c3930d0ba901560218a1100aa010c0258a31002a306450e8199038a072c4fc92b68097010c5218043034628c400a81bd259a2f548ce880d105e427caca815b1422289450e8a35066e020c32986d500aa198414783452b4e0712021c01d18ea018c0258a0d1412280c0de880d008628148cb8a0080db176c3c1404b80da00b602a804b005a5854050402d805a06f40258015140a488c501404b80aa31d40ae402d80e20154376804b084a15142979185005a4854b09838d1392273485389d480e349fc02a406d80aa534c00e808513ca1b2c03688390e8a015451c89cf2a9e28dc0de85e700e24a4484e8a330896154c50f4085803a28dc0de8055002a0fbc4e790632a9e130c51992230bcd01b600a97231c760ea451c402f802a0012015c1ad002b00bc18a8099002a00ac013871b0dce0be494c927724da22c405983b7012e13cc19b816508c101963278017004e1c6c35e82f9253241540329329066e0af4087849b0815019638d86bd02ca05e40ba84f9030a07a4acb402f90be31d4017406382ba0152017c09902ba00ae18d8054802b07cc04c831906360c5401786e1002a019439b8063005609344f140638036000c0238779086206fc0f2402f862a026442f802f00c607bc04281e505f247840114063862a018a017c1f306320c6c01789e50a3e278a017c099062a53ec18a8099004e1454031806d010a00bc934408582c253b2017c0990492091c230861f03e600bc0f8815907e6157a017c0990492091c01784610c4e187c04c851503e602140ac8473015e13aa0acc1f302b2179c29085f6810b1c6c026855f0756116c0424063852607040df924324d205940b0903f00c6187c123802f009a07d4300835f201901b600d82830132145418a81fd2486370c8f1858f2c2201b20fec31505f23272015c57d005507ce0f98099062a10340b483730a02145416582eb06320c6c0a989df13c627a4b0b96d310725b744f041f381320c54afa41e5a8c63caa04cc0992b15077e292851b0bcd00de01b8a4c83b705a407e40d39c8e034c6dc895a83b35a9c05e41d7901e3c9a0e9d2fb0501073603d807309da0d620e5c51f2505031e36a81990d5e240403585fb22920ebc38282a7242e0ada02cc7e50e860a1a00ed12518ea00740e680a0803b59e449096b300b2031c141801c818f151439d873d0d665a0202cd6b300b259e4063825f285205cc0e3405980b24acc12f401d800217bc00e91ad0c7247540e740c1802a05749348643018240ec8bf81aba3c65a5c8f0415da4fe017a061cb851e55017e14c80150dc21c5c06194e724ae4a94a1481cb062a05dc0b8816102d2507c26181d31012017c0af8bd080bf0a0c02f95f9116e0574a9f8efa80bf23ec22281bd003a017c2f7415d82ba06aa0e9c29923ce06e4039883e835706ac70541cf93962a42061c283002a1b840e795090d8a42ac22a8ffb02e2059406181d2839f0a641418015039e465c2a781b929ce495c95281d582e2074e97895f9029e206c28d8e22839f00540e5d2a5252605a4b1640158396073431c86e121a6461400a85f9050617bc8ea91ad00010736b3c86e121a6461400a90d114ae0a64952883d03fa2a645448aa10b8e2aca0e5c6e121a600720e4ce9f03523c120e3cc53256a23ca0ddc31f005506e60ce91d7062504d62ce83ef0ab903e63f0878b04f2184c30783c1078a096484195930cf9029e5a980a703722d2a053c6e1026a1ebc07c96b31686029c5a796cd0752006c5a48b4d2b425a320dcc1350f5e03e40de81bb03722d3a0ddc1bd026a1ebc07c867507522d3431f85f702765ba209ac0f9038e2d2405381bb169e154c1d48b43169a18fc09a41c7ac1e029c5a741bb814e53345a741b98c7a17da053c0f9014e2d240dc8b4b03761ebc0de880d0bed06ee5a580f90c72465c5a18f170bed06e6b598b4301f2029c5a48639026b47542fb40a7814e2d2c2a291bb0141029e37095db1686029c2a781350f5d06b618f800483472de45968aa529020c5418f8aed147a082c61881a3020a1b2c95b817117ce0a6438d81b9275206b461a82790cb6421c22286d50dce4b3c1f682ef107a0bf4a0285730b1615a461441b9a902082c618831f15da06e40d1ca3d185a068ca8d8c3483730414a40831f15da1b2c51e820b186206b461a97610daa1b9c2ed83ed040e1c0a0d6cb2d154a1b9c333848e834728f40dc8b2d185a068c0d68b788373403c08241ad906e1f745528b2d29f24adc0b28161005e179c8818ac3176d068e15281fb275224fc641419f9d664974754416b82d62f041568138833b090c90e419b8e0e16d43814197822a2a84363863f0d3506262328348830b10241998854825f1b2471d403394120c6c0974009801200ca04fc009013d02d600480b4830300244b2416b80122e5a0b1c0091599057e0048a9282bb002454e410f8012043a0a9c00913cd05460048ba0829f00244eb414d8012312a0a0c009153504f60048aee82730024622413380122d02097c00916f904ae0048c148253)))) (q (q (ReplayFast.packedGroup 6 0x19d41a8401b803600fa00bc017007d0086010803e8007000c01f400f8cea003a02dc05b007d011e023803e80cf019c01f406f80de00fa0c6c18d007d0426084803e847b0bd401f423b8bfa00fa024c6750091026e04d803e846f093401f42358b6e00fa119cefd007d08c638f803e845f3ae401f422d9d9200fa115ce7f007d08a66fe803e844f26fc01f4225902a00fa111c56b007d088635f803e843b31bc01f421b888200fa10cc755007d085e2b6803e842b120401f42138cea4df2108c6752a3d083e80f803e841b19d4a81420b8cea5442104c6a1007d081e45d803e80d701ac01f42038b7200fa100d4a3007d07fe33a8c4683fb10c401f41f798a200fa0fac675083d07ceb79803e8333066401f41f191be00fa0f7d5c5007d07a6265803e83cf533401f41e5896600fa0eac46d007d074ea19803e839f3d0401f41cba29200fa0e3c901007d071663a803e8373443401f41b7a26e00fa0d5d129007d067e357803e833717ec01f41978be600fa0c2c27f007d05d6347803e82cb1a2c01f415d8d0600fa0acc667007d0556332803e829f193c01f41438c9600fa0a0c605007d04de33a8ff8825f11d401f412988ca00fa08cc45f007d0456233803e821f11e401f410d84fa00fa083c46f007d03ee34b803e81df1a6401f40e7ac321d62071cab100262a92068cab103c2294a066d1250506000401f814f04f20032060c6f5026d02ee2c3819a80771ad401d400b80ea002a013c31f004d02de0729540812f02ec10f407187aa03ea024c619051500fe01f8b1f007e303401f927f0506025a01fc03f0092295c03880c1171202dc0b48c34818305745ba95fd014101c660e815d16d500fe060803f0a4a1b2400a8725105e427c0248bd52b2a056c52b80b702ba01c45b540b797124adc55b4071a32e05745ad4049807e01c4060403f81a2012460e80c1016e30d4364801524922f24066803f0ca62e2400682b117be198455b40cd818200ac5c440b797120334297804c8093033406880492af62e22024c0d1186a03340608015000a072c417909f223e2e245ef80b7179201240e240b7a33a0302024c6730a8e19848de80b70ca60dec01f86d70a9a0122068c01d019b2dec598815d1885030608c810d02ba041a05bc0b708d2241202fd249040500de02f80370dc21ce433790d31506017c63a80370dc2434c54c805f006e1b84869801d152e112c01b805f0dc2434c0a080150c72007454b81bd10621494545405f8dc2434c05080370dc20074aec92530512017c37087390cde434c00e80cd018248ac48f40c180be1b84929803712421ce433786250c4e434c63a90d1003a034428192a50626591c06040d19fca366ca61947b0b59033628a804c8183071c95980d080bf1b8439c866f21a6494c63a90d1003a2aa45598a8900be02845e7804c80bf045455081970a362abc06682bb0daa484201bc6e121a6028437090d318ea017c929803709761b8439c862718ea43443cb81ab057d00deaee86e10e7219bc313861721a631d4868801d0e2e057493480e3246e4a8c9d1843d018205b4a3790d71b4a05cc0b7913900ee190c275860902a256442d8803681831b8463a90d305061b8439c866f21a6189c63a80c1249d038eaee86e10e7219bc31390d318ea007403082830182093c18981b924aa0752068d19b23ae469a067c6d701931b9c831926d011a23ba059d545221102be06482a281331b5404f408980c21c2a042d17f283e314a034cee9035e3b02029c085033d00e671981b31d810026004808905f613bc24a400981120024074823900d1002604485870012014c34c40098132022400e857d0b06161c0aa81b516064aac12184550e0247dca1b803904d636d437c946922960db472e8008813350d40448587003a1c0434c81c4812f073c0004089a12601840aa90cd00020ca407140859a260f8c1ee8dac810700540944071802a0802036c187005d018e00d8f8d00020ce479581bf038210c4a6e405580363fca029c701000501360b480ce808740bc0e9402d9d7606a4793401f8dce031a006c00d008600b4518400d808600b438c80150d9200349668271250604bcb918515009a290c50e8a4900a656c400292d702f6018cb6491d11b9e1aac359801e809b290c9b68a1c801b010c01688390e8a00340de8525252228d4508933d02d22874808902714490036021802d002a290c002800d011255ec081400d802a010c0168a43000a21bc41b87e1146a0154512807102460134222857b0afe01b42948a1d079611c452486390cba1a0433d822704f6176c0418085001a05dc5038510810b13f41fe91ed105206dc80383a3072e3f4a041d3b328f501b6521857f0af6048c51a8f2b00da00341d684fd0b5a039c69780ef0e160ce4228800080db50b40bb8d41196616b2026c0710246010c0168a3500aa28942448015000a20d43e987cd106e202c3648083028a13645f48a47009a3f94252834f010a2874224837f14924d9445a404d808600b441a87d3146a015451288371016005400280710246020c0a284d917d2291c2948a1d010a0d3c8d4804d00ea01cc05780d1261a01b4ac34085ae2210240e2817b25ae5b2421781f6809b1f4c51a8a2509b22fa452383af09e2013400d81e70389020e5128a35038206fc0c18171030e15f400691a90106) (ReplayFast.packedGroup 6 0x556405b94b3290e019201fc00f02ae00fa02ec00f02ae017401fc3b303c613cc2bd803e80bb01bc00780090e0208a4033817902fa05fc0c68021016a0174047406f8df2003c0ab83af09e6066406395b680cf003c38080ef045202540478cd101ca4fc2032c1510151017e668808e80a705cc034402d8382037a00ec01b001e00b400e8047000605142288067221100b600d800f00a6010c0f3805f009201bc42e802d03a20244032812f020e0fe41fe8d2f01660352032c043001e079c00d805300be012404891a9116e2f6401681d100de2174a168e291a1e44b424f80930172003c0bf9735247e0194214954502a637ca048c053116e003c02181e70036017c024802d03a201bc42e815f012650b49368153120605fc05c402d808601bc42e800f0036014c0f3805f009200b2037c00f0086006c02981e700be01240a7871b054601bc048815901f5024e793809303ae02f4a204093801e09bc59981d123ad017e45b808f01fa143c18a831f15e21b440d1805f0271014e02188008093053c38d81b703aa198495882228087003c0e28558805b0b5426a80b88037003c024801b2ee2424c0cc818d040e15f404780932b6e36ea00dc049001e010c216802d0332006c0c68115040e023c71195b717f6014c0d48976805b10b40e2871b0ab207c40ed81510059010e024871b001e02bc0699517247a0c4c1e492b70c3e08040e78042815f07147188559003606346914097801e1f0418f8043002e0872049c15517f60f4c1174049801e07142af8049205e424c04b842d0296076405c4049838a157c38d801b031a0124069842d06263b8c0ce81b11c5901262af804919fa1cfc04980e6812f38c48df80c280bb3f1c6f083df1fcd00d6007819b00d6050c0aa824500ba08aa015c14109de011a007c037017e003c00a802b000a003418f8279000202bc36b8b7f037a340c0648b02805702fc007802b16ca02fc00a8639019e1c9c07f800d04f215840008137006a03e40d14035805e14e41e58035012e51ec75f81af035203c477340cf817e003c5b2851f03461c640678b0281ff02fc007808f005603fc2948b6481ff003c05f800d011e00ac07f800b002a18e439388370fc2428c5ae40ff817e00540d18c1916c902fe00780a7063e0494a40813280ab06f42938f2a801f015400a800f0019011638d92b7008a0e1c05f405580aa042c060800f801e001207cc82f213e20dc00a919d01f2402a07acbe7256e5204078c1711e55026636b8098814f00dc08f408f811e00dc088408f806e029c047816901e24adc58840f1806e29fa047c037176e023c053801501e206b401b8015000a003c50e40f181e203d411b85f681eb00ac05340f1806e2edc01b8bc101e220bc84f80a714fe2c4427d92b681e3005496685f6819745fc6b4823b0232156a060c01501fe0c5c0854085810a10b205ed42d173902bea3780f4809b4ab474840358a82025a003c0070a5e013401a40ad9e560a1477381a117f602b475f404d8dae025c2a08719008e006c2be80eb004500d6297804d00f9001e01a80070a5e025c38c80bd02ca02bc00d80c11c4502f601a87010a5e018a01ac0070a5e164c0ba852f0006018a003c0bd02d2025c2a0800b0afe15f42bc80bd02de05b400391a92f1651fc2a2885916a600d475b81b31c4900d61f08da91bb6375401a8db0817b025c2bc857d0afe150438c80cb017a06fc08d800505d6058c08080970afe15f42bc80cb017a002c078800725ae23ca078c0cb0016025c2a08579017a15fc2a2942d03060bac07840cb812e15e42be857f0196040c08d82eb0101046e0c18187000d040e04b857d0a8a0fa49368b0281e323cc96b8cd116a5032e03b80970af215f4005871901760ec438586d5140e18a4b77914f11e502f690b952b2ddd02ee1a18bb50a21025e04b8335005214bc0e0871901764e1c9b6809b21de13a426b861d0c6207d42c440bb812e002c19a80252c3200e204bc0970a5e13a42c64097866a0094297800b012e02f4070858e812f217429783350052545c2c6400b8a8602ec08a8097047e02ec22e846908c6468436084530a5e5cfcba0809709e20b3c06580f1001615340bb82d081e3555407840cb83da07ac06540bbaca2025eb5983d12e825cfcb81978b16061b9c2a1852f2342025c35580bb270600242c44097812e05cc10f40f7ad8608b410c831103161442078c10322b1037e0df81fd008d034e35682990235030e2ac885c8163165c21640a58aba2172046c0a70a460602042c6d7011a046a040c1630009012671681b31d7500d607884ab0ac600d2007c07d04f202c402a8001026e020414c92b717ce05840b48171001e08e40ff820d1ad245fc0618085280a51e4093804918be519c0a8400f826e02948fe82e7008a08141328263041635a4042800f28f216a42ad40a585ca098c8bf408184f2000409b807d00aa02c4257808102d205ec0bb817102fe43d401180a5039245fc55f813303460cbc06f821304224feca5b82f31d06147c0698d311c99020603e8243026e12bc38d8313026e1ab407b80810b32084c6e742479e3e432471240cd829e19840e840558cea033201fc055007d018e031803e803f007c01f4189831200fa04ac095007d06ee0dd803e818f031c01f406580ca00fa0e8c1d1007d091688d803e847f)) (q (ReplayFast.packedGroup 6 0x400e8023001e00ccaa18bfb0449008e00781290026007c0b487192026005c005802700fa1b5c01480eb125a008a014d26d00bd007e007801307a21c64809801d002e002c0139599003e04a403c80ad28fa350200fc0130002404c00e80170016009c056806d006500060078013003a000408b8143017500060078013003a00040c2801f0052050c00b836d2b6e01ec0e188fa8053003c1e881550e32133c13397390581007e0078001030a04340098719003a005c0058027025208841b6806b003e02c40fc8e22800300040078129002600740aa81d306d900060078013003a404c0b38029069e005c005802702aa03bc07d85db2592050c0008ddf0b4a44147a64029801e2e549f895430436082200ec00f02aa053c299801c804f003c0aa85150a4e023c0a7801d83d206ac10781ef03e60984120973b0582045a009c00f0052005c0058015004e06f40aa80650a3601643f9917d0ae21364222822b003a017c93680128053003c005804b0c8e009c0aa8017037a0054002831f00ca146c90684450456013c07a8068804f00f4004402581ee090c0ed8310803f003c0cf815500d6071c0cd822b0e1607740c480c4801700e401d800b014e57c4018400b801e029c00580cd0061002e0058029014e00dc1f684930de6007c0228030803f003c012800b0052026c00b848b014e023c8d887ed0e8e06f417882f900ba01bc03593a900620cec13a82028017002c00b800f004a066400f86e7006e023c3fc803e8017003c2b080250a2e12a402184db00163fac07e81bd2366029c02480268017002c0de91b3004d013e009804e806f00dc04c406f806e0302034c03701c5019e01b80d080cb00dc0d1405f806e2c0a02ec037013d004e01b801280af00dc1184053806e521a020c0370ab900fe01b814c807b00dc2ad403b806e028a01cc037026500c601b8124805300dc0904027806e044a012c0370209007601b8b82803300dc5584011806e2a52004c027001205cc03480110012005c00c8801006e003c0a7946f031605cc21d8147046a03ec0ac891c80330044004800f003205cc21d8147043203f401f85128033002407e801700220024007819f08aa0b4c2ff817f010a058c7d6401180220074007801900ae009200cc01912a600743728009001e067c01886ab099a0e9c23e80ed005100c637287070b3200ec04e80fc80531b9400786ab0dae1334014861d0372454a014c00901fa262c28981db0101006600e8009001e067c299810707e214c40128019006e003c06540259d5e089c8a1401d80120074029801d001e067c01281070a622172012c01d001203f401286ab2c4a516442e4025806e002407e8953003a004400780a50e7e455c07085130d66085a00ec019003a01dc03d81d90049007600c80110012003c0cf85310052052412e89530e1614cc0ae801d097202e2014c019001e067c2988025a47e02e2008d771004d0026007819f002e002442d890b076614c4012801110b90096007819f002e002442d890b076614c4012806110ba12d40188dc2801300940048d070659002600b803d00120cb2012c0250dce005c0de8f2d01d210ec96582e91b4900960208307004a00a485c805d025a00e202ec037027e41a2020c037002e3fcc0ef8132807f1c6435586b309221aa2013c801002f00dc01f800f002e009caf88b7e807f00dc5994027806e2ab200bc037007e1564020801b003a266409c8c29132a305c0068015002e2bc43659249011e22dc01b8139056201245ec4017802a1c6c18f8027002e04047ce8ea31f4643347b580d9073e047413b870f056243ca020c03716fd00fe01b88b70dca04e4614801516fe1c6c006864718422f640aa803f0dae0a4c19b81a702b60794055808e807f00dc09c88b70c8e1c6c0098c3b1666050c36a834507060eec1e68aac8067102402f400b80164bec00781c50066023c0d5804100ba156401f405d878e003c08c814f02aa1c6429982330c42083cb9d9532808304640aa822a807f36440ea40338016424c97d800f038a00841ed80330286071c03583af272a554c34f84f3029600fc02080fd02a215649b88e7a8083008400592fb001e00cc0a1806b07b6071c9ca869f007e0ebc90b81c502aa1c6402086bd1605010638c80c4807f003c0aa871b0ba626bc1c1403387b6003c0e2800b014e05ac00781c5029a0f6cadb8355006600fc8498d1a807f05a426c812b01e612240208be503c2176c09e95a9012d00ce07e81510ab23f0a005c00f038a13640cc800b040e023c00d81a323d2036a010c05d001e055c0048701033e01bc0e3803f047a03bc114823900ca0634817915b273607dc010803329760ef2010c00902ae003c02e8701007e08f40778065031a01fc114806f0dfe1be401080fd00e2019a03fc1bb06260a6425740718472067c03882f900f901c618186cd010e14047184067801e06348ad819f0dfe1be40048701032a100c34282f90a021b34718403381fa023c0c78193297e0c3c00280710472058c17c9039097e022c019954100fe52cc123844716b2020c1aa8fc880cb003c380803f01de071411c822900de071c0cf86ff0df201740ab8009012a023c66880e509a252fc2bb939b00ca100c74c82f90376001436680671fca3fd47e28f2b1e9a3afc31680d70c5d019e046803280cb) (q (ReplayFast.packedGroup 4 0x18c08a847e800b06640034001802600140b4807d002600140b4800100120104248813500bd001600080090082004c24887190022001436b8135039a16647484005801e000400480410dca005c00580130922489c00a800500c2072c00c807706da023c0398075002200340fd801d042a01540de81931de90076007808f002e0004005813b248220e43a2800500aa06f481381912d322a0200cc00f000200640fe80110016004c00480410922489c0478645002e04ec18a8089003a1114551401d801e07f402d823d00fe01f200cc00f0022005c0008013001600240208491244e023c372807b12a613b449188fb03960db400a8005032606944304011801e004c00080090082124491386e505be004400c81c320763694988807b028e1c2c3568ecd032e454c029818b000a00940b14019801e004c00080090082124491382df001603a410c801f00a50046000800900821b9400984910e321b5c09a81cd1b4a166406e40018026000403e813100bd0006009800b00023c6c00e808f006a003403380112e4e0062000c0130002002c1218be702d2580400a80050316013200fc18b005d000600080a1001e00040099013001600740478645002e009c0b4840d00a25664056831500ae06d4b618187028620c4084844500650006009801f02ce) (ReplayFast.packedGroup 2 0x78001000a003c000809b0002003c001802b000e006c010818d00c608540504007801e00040238007021e07f2003c001001e00b40a24003800213c40078001037e06640a28003008e001c08a847f02464422003c001001e06640a28003008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34207 : (runProg 6 (evenMask 217) (s34207,get4 s34207 0) p34207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h47 h64 h78 h86 h96 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34207 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R (R Z5104 u29 29) u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1965,(R (R Z5773 u63 63) u106 106),Z1965,Z1965⟩,⟨(R u124 Z2706 124),(R Z6943 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z175,(R (R Z4213 u23 23) u106 106),Z175,Z175⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5258 u23 23) u106 106),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2080,Z6050,Z2080,Z2080⟩,⟨(R Z2883 u64 64),(R (R Z7187 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4404 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1436 124),(R (R Z5426 u27 27) u29 29),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2322,(R (R Z6346 u64 64) u128 128),Z2322,Z2322⟩,⟨(R u124 Z3098 124),Z7438,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4644,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1802,(R Z5575 u29 29),Z1802,Z1802⟩,⟨Z2491,(R (R Z6686 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3493,(R Z7694 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z5141 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2007,Z5817,Z2007,Z2007⟩,⟨(R u117 Z2742 117),Z7023,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z244,(R (R Z4250 u23 23) u63 63),Z244,Z244⟩,⟨(R u121 Z1280 121),(R Z5288 u23 23),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨(R u57 Z2928 57),Z7253,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z529,Z4490,Z529,Z529⟩,⟨Z1533,(R (R Z5471 u27 27) u106 106),Z1533,Z1533⟩,⟨Z2356,Z6422,Z2356,Z2356⟩,⟨(R Z3179 u64 64),Z7479,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4676,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1837 4),(R Z5670 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,Z6734,Z2560,Z2560⟩,⟨Z3635,Z7759,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5176 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2028,Z5848,Z2028,Z2028⟩,⟨(R u53 Z2759 53),Z7070,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4308,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1326,(R Z5328 u29 29),Z1326,Z1326⟩,⟨Z2226,Z6206,Z2226,Z2226⟩,⟨(R u121 Z2944 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4548,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1689 65),(R (R Z5508 u27 27) u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,Z6510,Z2428,Z2428⟩,⟨Z3321,(R (R Z7545 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z799 78),(R Z4732 u63 63),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1885 53),(R Z5692 u63 63),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2623,(R (R Z6792 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3686,(R (R Z7811 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4157 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R (R (R Z5225 u23 23) u29 29) u106 106),Z1158,Z1158⟩,⟨Z2060,Z5986,Z2060,Z2060⟩,⟨(R u117 Z2833 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4364 u27 27),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1381,(R Z5372 u63 63),Z1381,Z1381⟩,⟨Z2264,(R Z6282 u47 47),Z2264,Z2264⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7391 u64 64) u128 128),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4576 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1744,(R (R Z5547 u29 29) u106 106),Z1744,Z1744⟩,⟨Z2454,Z6630,Z2454,Z2454⟩,⟨Z3380,(R Z7640 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z882,(R Z5077 u86 86),Z882,Z882⟩,⟨Z1939,(R Z5752 u63 63),Z1939,Z1939⟩,⟨Z2672,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2672,Z2672⟩,⟨Z3732,(R Z7837 u47 47),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R Z5108 u29 29) u86 86),Z954,Z954⟩,⟨Z1970,(R (R Z5782 u63 63) u106 106),Z1970,Z1970⟩,⟨Z2715,(R (R Z6970 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z186 1),(R Z4224 u23 23),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1233 u96 96),(R Z5264 u23 23),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2086 57),Z6078,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2897,Z7192,Z2897,Z2897⟩⟩,⟨⟨Z436,(R (R Z4417 u29 29) u63 63),Z436,Z436⟩,⟨Z1481,(R Z5446 u27 27),Z1481,Z1481⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨(R u124 Z3102 124),(R Z7450 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4652,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1815,(R (R Z5583 u29 29) u63 63),Z1815,Z1815⟩,⟨(R Z2501 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3530,(R (R Z7722 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z5149 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2011,(R Z5822 u63 63),Z2011,Z2011⟩,⟨(R u117 Z2747 117),(R Z7028 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4272,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1299,(R Z5294 u23 23),Z1299,Z1299⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R u121 Z2932 121),Z7268,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z543,Z4500,Z543,Z543⟩,⟨(R u32 (R u31 Z1608 31) 32),(R Z5482 u27 27),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2365,(R (R Z6446 u64 64) u128 128),Z2365,Z2365⟩,⟨Z3183,Z7484,Z3183,Z3183⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z4690 u63 63),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u68 Z1853 68),Z5675,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2583,(R (R Z6747 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3644,Z7764,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3942,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5189 u63 63) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R Z5859 u63 63),Z2033,Z2033⟩,⟨(R u53 Z2763 53),Z7077,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4312 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,(R Z5334 u29 29),Z1331,Z1331⟩,⟨Z2234,(R Z6222 u47 47),Z2234,Z2234⟩,⟨(R u57 Z2952 57),Z7303,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4552 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1700 65),(R Z5524 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2433,Z6538,Z2433,Z2433⟩,⟨Z3341,Z7557,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5062 u23 23) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z5704 u63 63),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2648,(R Z6836 u47 47),Z2648,Z2648⟩,⟨Z3696,(R (R Z7817 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4176 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1176 u95 95),(R (R Z5229 u23 23) u29 29),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2065,Z6006,Z2065,Z2065⟩,⟨(R u117 Z2843 117),(R Z7155 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4376 u29 29),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1390 u95 95),(R Z5389 u63 63),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u124 Z2274 124),Z6294,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3036 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4588 u63 63) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1762 u106 106),(R Z5552 u29 29),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2472,Z6646,Z2472,Z2472⟩,⟨Z3413,Z7648,Z3413,Z3413⟩⟩,⟨⟨Z890,(R (R Z5087 u63 63) u86 86),Z890,Z890⟩,⟨Z1947,(R Z5759 u106 106),Z1947,Z1947⟩,⟨(R Z2690 u60 60),Z6902,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3738,(R (R Z7842 u64 64) u128 128),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z967,(R (R (R Z5114 u29 29) u63 63) u86 86),Z967,Z967⟩,⟨Z1974,(R Z5795 u63 63),Z1974,Z1974⟩,⟨(R u53 Z2729 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4232 u23 23),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1265 121),(R (R Z5273 u23 23) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z6094,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2906 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z462 u14 14),Z4472,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1498,(R (R Z5453 u27 27) u63 63),Z1498,Z1498⟩,⟨Z2346,Z6378,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7464,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4666,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1822 4),Z5657,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2505 u128 128),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3566,Z7743,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3874,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5156 u63 63) u86 86) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2016,(R Z5831 u63 63),Z2016,Z2016⟩,⟨(R u117 Z2751 117),(R Z7034 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4277,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1313,(R (R Z5302 u23 23) u63 63),Z1313,Z1313⟩,⟨Z2216,(R (R Z6166 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4513 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5490 u27 27),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2382,Z6466,Z2382,Z2382⟩,⟨(R Z3207 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z4704,(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u68 Z1860 68),Z5681,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2602,(R (R Z6763 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3651,Z7797,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4122 u23 23) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5200 u23 23),Z1090,Z1090⟩,⟨Z2045,Z5954,Z2045,Z2045⟩,⟨(R u117 Z2784 117),Z7091,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4329 u27 27) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,Z5352,Z1338,Z1338⟩,⟨Z2238,(R (R Z6232 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2956 57),Z7339,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4560 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1720,(R Z5530 u29 29),Z1720,Z1720⟩,⟨Z2441,Z6554,Z2441,Z2441⟩,⟨Z3355,Z7574,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5066 u23 23) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1911 117),(R (R Z5716 u63 63) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,(R Z6860 u47 47),Z2660,Z2660⟩,⟨Z3713,(R Z7824 u47 47),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4188 u63 63) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1180 u95 95),(R (R (R Z5234 u23 23) u29 29) u63 63),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2070,Z6022,Z2070,Z2070⟩,⟨(R u117 Z2847 117),Z7163,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4384 u29 29) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z5402 u63 63),Z1394,Z1394⟩,⟨(R u124 Z2287 124),Z6310,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3040 121),Z7405,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4616,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1782,(R Z5559 u29 29),Z1782,Z1782⟩,⟨(R (R Z2478 u47 47) u64 64),Z6658,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3420,(R (R Z7672 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z905,(R (R (R Z5092 u27 27) u86 86) u106 106),Z905,Z905⟩,⟨Z1952,(R Z5763 u106 106),Z1952,Z1952⟩,⟨(R u124 Z2694 124),(R (R Z6916 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3758,(R Z7849 u47 47),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z5131 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1984,Z5802,Z1984,Z1984⟩,⟨(R u117 Z2738 117),(R Z7013 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4240 u23 23),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1274 121),(R Z5281 u23 23),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2910 u128 128),Z7231,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4480,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1513 32),(R (R Z5465 u27 27) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2350,(R (R Z6398 u64 64) u128 128),Z2350,Z2350⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7473 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4671 u63 63),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u4 Z1831 4),(R Z5665 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6719,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3617,(R (R Z7753 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3878,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5168 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2024,Z5839,Z2024,Z2024⟩,⟨(R u53 Z2755 53),Z7042,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z323,Z4291,Z323,Z323⟩,⟨Z1317,(R (R Z5312 u23 23) u63 63),Z1317,Z1317⟩,⟨Z2221,Z6178,Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R Z7284 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4528,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1623 32),(R Z5497 u27 27),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u78 Z2389 78),(R Z6482 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7518,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4718 u63 63),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1865,Z5687,Z1865,Z1865⟩,⟨Z2609,Z6782,Z2609,Z2609⟩,⟨Z3677,(R (R Z7802 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4141 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R (R Z5220 u23 23) u27 27),Z1100,Z1100⟩,⟨Z2055,Z5970,Z2055,Z2055⟩,⟨Z2806,Z7129,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R Z4347 u27 27),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1370,Z5356,Z1370,Z1370⟩,⟨Z2242,Z6254,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z595,(R Z4568 u106 106),Z595,Z595⟩,⟨Z1735,(R Z5536 u29 29),Z1735,Z1735⟩,⟨(R Z2450 u79 79),Z6606,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3373,(R (R Z7611 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z869,(R (R (R Z5072 u23 23) u63 63) u86 86),Z869,Z869⟩,⟨Z1919,(R Z5737 u63 63),Z1919,Z1919⟩,⟨Z2665,(R (R Z6873 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3725,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4200 u23 23) u29 29),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1197 32),(R Z5250 u23 23),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨Z2878,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4392 u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1424 124),(R Z5411 u63 63),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2318 u47 47),Z6330,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3088 124),Z7428,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4626,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1792,(R (R Z5565 u29 29) u63 63),Z1792,Z1792⟩,⟨Z2484,(R (R Z6672 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3430,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5096 u27 27) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1961,(R Z5768 u106 106),Z1961,Z1961⟩,⟨(R u124 Z2701 124),(R (R Z6931 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3782,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z942 u23 23) u27 27),(R (R (R Z5105 u29 29) u86 86) u106 106),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1966,(R Z5777 u106 106),Z1966,Z1966⟩,⟨(R u124 Z2707 124),(R (R Z6945 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4216 u23 23) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5259 u23 23),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2081,Z6054,Z2081,Z2081⟩,⟨Z2891,Z7188,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z428 65),(R Z4405 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1441 u96 96),(R (R (R Z5430 u27 27) u29 29) u63 63),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2325,(R (R Z6348 u64 64) u128 128),Z2325,Z2325⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7441 u47 47),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4645 u63 63),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1808,(R (R Z5576 u29 29) u63 63),Z1808,Z1808⟩,⟨Z2493,(R (R Z6688 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3495,(R (R Z7696 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5144 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2008,Z5818,Z2008,Z2008⟩,⟨(R u117 Z2743 117),(R Z7024 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4252 u23 23) u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1282,(R Z5290 u23 23),Z1282,Z1282⟩,⟨Z2154,Z6130,Z2154,Z2154⟩,⟨(R u57 Z2929 57),(R Z7254 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z535,Z4493,Z535,Z535⟩,⟨(R u78 Z1536 78),(R (R (R Z5472 u27 27) u63 63) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2359,Z6430,Z2359,Z2359⟩,⟨(R Z3180 u64 64),(R Z7480 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4677,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1838 4),(R (R Z5671 u63 63) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,Z6740,Z2576,Z2576⟩,⟨Z3637,(R Z7760 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3914 u27 27),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5177 u63 63) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2029,(R Z5849 u63 63),Z2029,Z2029⟩,⟨(R u53 Z2760 53),Z7071,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4309 u63 63),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1328,(R (R Z5330 u29 29) u106 106),Z1328,Z1328⟩,⟨Z2228,Z6210,Z2228,Z2228⟩,⟨(R u121 Z2945 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4549 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1692 65),(R Z5521 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z6518,Z2429,Z2429⟩,⟨Z3331,Z7548,Z3331,Z3331⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5058 u23 23) u27 27) u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u53 Z1888 53),(R Z5697 u63 63),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2634,Z6823,Z2634,Z2634⟩,⟨Z3690,(R Z7812 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4165 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R (R Z5226 u23 23) u29 29),Z1161,Z1161⟩,⟨Z2061,Z5990,Z2061,Z2061⟩,⟨(R u117 Z2834 117),Z7148,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4366 u27 27) u63 63),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1387,(R Z5376 u106 106),Z1387,Z1387⟩,⟨(R Z2266 u60 60),Z6286,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7392 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4584 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1750,(R (R Z5549 u29 29) u106 106),Z1750,Z1750⟩,⟨Z2465,Z6634,Z2465,Z2465⟩,⟨Z3382,Z7641,Z3382,Z3382⟩⟩,⟨⟨Z885,(R (R Z5078 u86 86) u106 106),Z885,Z885⟩,⟨Z1942,(R Z5753 u106 106),Z1942,Z1942⟩,⟨Z2673,(R Z6898 u47 47),Z2673,Z2673⟩,⟨Z3733,Z7838,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R (R Z5109 u29 29) u86 86),Z961,Z961⟩,⟨Z1971,(R Z5784 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2724 53),Z6978,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4226 u23 23),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5268 u23 23) u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u57 Z2089 57),Z6082,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2898,Z7197,Z2898,Z2898⟩⟩,⟨⟨Z440,(R (R Z4418 u29 29) u63 63),Z440,Z440⟩,⟨(R Z1495 u95 95),(R Z5447 u27 27),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2342,Z6362,Z2342,Z2342⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7452 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),Z4653,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1816,(R (R Z5586 u29 29) u63 63),Z1816,Z1816⟩,⟨Z2502,(R (R Z6700 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3531,(R (R Z7726 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5150 u86 86) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2012,Z5824,Z2012,Z2012⟩,⟨(R u117 Z2748 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4273 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1300,(R Z5296 u23 23),Z1300,Z1300⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨(R u121 Z2933 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4508,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z5486 u27 27),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2376,(R (R Z6448 u64 64) u128 128),Z2376,Z2376⟩,⟨(R Z3184 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z4692 u63 63),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u68 Z1854 68),Z5678,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2585,Z6756,Z2585,Z2585⟩,⟨Z3645,(R (R Z7765 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3954,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R (R Z5192 u63 63) u86 86),Z1082,Z1082⟩,⟨Z2038,(R Z5862 u63 63),Z2038,Z2038⟩,⟨(R u117 Z2780 117),Z7078,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4316 u27 27) u29 29),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1335,(R Z5336 u29 29),Z1335,Z1335⟩,⟨Z2235,(R Z6224 u47 47),Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R Z7304 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4553 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1703 65),(R Z5525 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2435,Z6542,Z2435,Z2435⟩,⟨Z3351,(R Z7561 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5063 u23 23) u86 86) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z5707 u63 63),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,Z6844,Z2649,Z2649⟩,⟨Z3707,(R Z7820 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4185 u63 63) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1177 u95 95),(R (R Z5230 u23 23) u29 29),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2066,Z6010,Z2066,Z2066⟩,⟨(R u117 Z2844 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4377 u29 29),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1391,Z5393,Z1391,Z1391⟩,⟨(R u124 Z2276 124),Z6298,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3037 121),(R (R Z7397 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4589,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1763 u106 106),(R Z5555 u29 29),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6650 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3415,(R Z7649 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z892,(R (R (R Z5088 u27 27) u29 29) u86 86),Z892,Z892⟩,⟨Z1949,(R (R Z5760 u63 63) u106 106),Z1949,Z1949⟩,⟨(R Z2691 u60 60),Z6905,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3739,(R Z7843 u47 47),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z968,(R Z5127 u86 86),Z968,Z968⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨(R u53 Z2735 53),Z6997,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4233 u23 23),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R Z5275 u23 23) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),Z7211,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4473 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1499 u95 95),(R Z5456 u27 27),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2347,Z6382,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7467 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4668,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1825 4),(R Z5662 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2506 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3585,Z7744,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5157 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2018,Z5833,Z2018,Z2018⟩,⟨(R u117 Z2752 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z4280,Z281,Z281⟩,⟨Z1314,(R Z5303 u23 23),Z1314,Z1314⟩,⟨Z2217,(R (R Z6168 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2937 121),Z7279,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4516 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1617 32),(R (R Z5493 u27 27) u63 63),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u78 Z2383 78),Z6470,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3208 u128 128),Z7502,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z4706 u63 63),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u68 Z1862 68),Z5683,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2605,Z6775,Z2605,Z2605⟩,⟨Z3671,Z7799,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4124 u23 23) u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,(R (R Z5207 u23 23) u63 63),Z1093,Z1093⟩,⟨Z2050,Z5958,Z2050,Z2050⟩,⟨(R u117 Z2785 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4332 u27 27) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,(R Z5353 u106 106),Z1339,Z1339⟩,⟨Z2239,Z6234,Z2239,Z2239⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7342 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4564 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1726,(R (R Z5531 u29 29) u63 63),Z1726,Z1726⟩,⟨Z2444,(R (R Z6566 u64 64) u128 128),Z2444,Z2444⟩,⟨Z3357,(R (R Z7577 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5067 u23 23) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1913 117),(R Z5731 u63 63),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2661,(R (R Z6862 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3719,(R (R Z7826 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4190 u23 23),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1181 u95 95),(R Z5247 u23 23),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2071,(R (R Z6026 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u117 Z2848 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4385 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1405 32),Z5404,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2290 u106 106),Z6318,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3041 121),Z7407,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4620 u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1787,(R Z5560 u29 29),Z1787,Z1787⟩,⟨(R Z2480 u64 64),(R Z6662 u47 47),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3422,(R (R Z7677 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5093 u27 27) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1954,(R Z5764 u106 106),Z1954,Z1954⟩,⟨(R u124 Z2697 124),Z6920,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3759,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z5134 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1998 u47 47),(R Z5806 u63 63),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2739 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4245 u23 23),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1276 121),(R Z5283 u23 23),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),Z6114,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2911 u128 128),Z7234,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z493,Z4484,Z493,Z493⟩,⟨(R u32 Z1515 32),(R (R Z5467 u27 27) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2351,(R (R Z6400 u64 64) u128 128),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7475,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4672 u63 63),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1833 4),(R Z5666 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6725,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3619,Z7755,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3879,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5170 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2025,(R Z5842 u63 63),Z2025,Z2025⟩,⟨(R u53 Z2756 53),Z7048,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4293,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1319,(R (R Z5317 u27 27) u106 106),Z1319,Z1319⟩,⟨Z2222,Z6182,Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R Z7287 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4529,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5498 u27 27) u63 63),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u78 Z2390 78),(R (R Z6490 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7527,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4720 u63 63),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,⟨Z2610,Z6785,Z2610,Z2610⟩,⟨Z3679,(R Z7805 u47 47),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4145 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R (R (R Z5221 u23 23) u27 27) u63 63),Z1101,Z1101⟩,⟨Z2056,Z5974,Z2056,Z2056⟩,⟨(R u53 Z2807 53),Z7132,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4349 u27 27),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1375,Z5358,Z1375,Z1375⟩,⟨Z2243,Z6270,Z2243,Z2243⟩,⟨(R u121 Z2979 121),Z7384,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,(R Z4569 u106 106),Z599,Z599⟩,⟨Z1736,(R Z5538 u29 29),Z1736,Z1736⟩,⟨(R Z2451 u79 79),Z6622,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3375,(R (R Z7622 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z875,(R (R Z5073 u27 27) u86 86),Z875,Z875⟩,⟨Z1924,(R Z5742 u63 63),Z1924,Z1924⟩,⟨Z2666,(R (R Z6877 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3726,(R (R Z7832 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4206 u23 23),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),(R Z5251 u23 23),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2077,Z6038,Z2077,Z2077⟩,⟨(R Z2880 u64 64),Z7176,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4396 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1429 124),(R Z5414 u63 63),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2319 u47 47),Z6334,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3092 124),Z7430,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4628,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1796,(R Z5568 u29 29),Z1796,Z1796⟩,⟨Z2485,Z6674,Z2485,Z2485⟩,⟨Z3488,(R (R Z7687 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5098 u27 27) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1962,(R Z5769 u106 106),Z1962,Z1962⟩,⟨(R u124 Z2703 124),Z6934,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,(R (R Z5106 u29 29) u86 86),Z948,Z948⟩,⟨Z1967,(R (R Z5778 u63 63) u106 106),Z1967,Z1967⟩,⟨(R u124 Z2709 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4220 u23 23),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1231 u86 86),(R Z5261 u23 23),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2082,Z6062,Z2082,Z2082⟩,⟨Z2892,Z7190,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z430 65),(R Z4408 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,(R (R Z5444 u27 27) u106 106),Z1478,Z1478⟩,⟨Z2332,Z6350,Z2332,Z2332⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7443 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4646 u63 63),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1813,(R (R Z5580 u29 29) u63 63),Z1813,Z1813⟩,⟨Z2495,(R Z6690 u47 47),Z2495,Z2495⟩,⟨Z3498,(R Z7715 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z5147 u63 63) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2009,Z5819,Z2009,Z2009⟩,⟨(R u117 Z2744 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4265,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,(R (R Z5291 u23 23) u63 63),Z1288,Z1288⟩,⟨Z2157,Z6142,Z2157,Z2157⟩,⟨(R u121 Z2930 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4496,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u78 Z1545 78),(R Z5475 u27 27),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2360,Z6434,Z2360,Z2360⟩,⟨(R Z3181 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),Z4680,(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u68 Z1848 68),Z5672,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2581,Z6742,Z2581,Z2581⟩,⟨Z3641,(R (R Z7762 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3926,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5182 u63 63) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2030,(R Z5852 u63 63),Z2030,Z2030⟩,⟨(R u53 Z2761 53),Z7074,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,(R Z4310 u63 63),Z334,Z334⟩,⟨Z1329,(R Z5332 u29 29),Z1329,Z1329⟩,⟨Z2230,Z6214,Z2230,Z2230⟩,⟨Z2946,Z7295,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z574 68),(R Z4550 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1694 65),(R (R Z5522 u29 29) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,(R (R Z6530 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3337,(R (R Z7551 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5059 u23 23) u29 29) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1891 53),(R Z5701 u63 63),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2635,Z6825,Z2635,Z2635⟩,⟨Z3691,(R (R Z7814 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4169 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1162,(R (R Z5227 u23 23) u29 29),Z1162,Z1162⟩,⟨Z2062,Z5998,Z2062,Z2062⟩,⟨(R u117 Z2835 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4368 u27 27) u63 63),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1388 u95 95),(R (R Z5381 u63 63) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2267 u60 60),(R (R Z6290 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7393,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4585 u63 63) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1760 u106 106),(R (R (R Z5550 u29 29) u63 63) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2467,Z6638,Z2467,Z2467⟩,⟨Z3384,(R (R Z7642 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z888,(R Z5080 u86 86),Z888,Z888⟩,⟨Z1945,(R Z5755 u106 106),Z1945,Z1945⟩,⟨Z2679,(R (R Z6900 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3735,(R (R Z7839 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3791,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z964,(R (R Z5111 u29 29) u86 86),Z964,Z964⟩,⟨Z1972,(R (R Z5785 u63 63) u106 106),Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4228 u23 23),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R (R Z5269 u23 23) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,Z7198,Z2901,Z2901⟩⟩,⟨⟨Z456,(R (R Z4419 u29 29) u63 63),Z456,Z456⟩,⟨(R Z1496 u95 95),(R Z5450 u27 27),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨(R (R u124 Z3104 124) u128 128),Z7462,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u78 Z695 78),Z4656,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1817,(R Z5653 u106 106),Z1817,Z1817⟩,⟨(R Z2503 u128 128),(R Z6702 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3533,(R (R Z7729 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z5153 u86 86) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2013,(R Z5827 u63 63),Z2013,Z2013⟩,⟨(R u117 Z2749 117),(R Z7031 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4275 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,(R (R Z5297 u23 23) u63 63),Z1302,Z1302⟩,⟨(R Z2210 u47 47),(R Z6158 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2934 121),Z7274,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4510 u63 63),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R (R Z5487 u27 27) u63 63),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2377,Z6454,Z2377,Z2377⟩,⟨(R Z3205 u128 128),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4693,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1857 68),(R Z5679 u63 63),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2599,Z6758,Z2599,Z2599⟩,⟨Z3647,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3958,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R (R Z5193 u23 23) u27 27),Z1087,Z1087⟩,⟨Z2039,(R Z5868 u63 63),Z2039,Z2039⟩,⟨(R u117 Z2781 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4324 u27 27),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R Z5338 u29 29),Z1336,Z1336⟩,⟨Z2236,Z6226,Z2236,Z2236⟩,⟨(R u57 Z2954 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4556 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1706,(R Z5526 u29 29),Z1706,Z1706⟩,⟨Z2438,Z6546,Z2438,Z2438⟩,⟨Z3352,(R (R Z7563 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5064 u23 23) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R Z5711 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2658,(R (R Z6847 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3710,(R (R Z7822 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4186 u63 63) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,(R (R Z5231 u23 23) u29 29),Z1178,Z1178⟩,⟨Z2067,Z6014,Z2067,Z2067⟩,⟨(R u117 Z2845 117),(R Z7160 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4380 u29 29),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1392 u95 95),(R Z5396 u63 63),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u124 Z2278 124),Z6302,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3038 121),Z7399,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4596,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1764 u106 106),(R Z5557 u29 29),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2476 u47 47),(R (R Z6652 u64 64) u128 128),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3417,(R (R Z7651 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z894,(R (R Z5090 u27 27) u86 86),Z894,Z894⟩,⟨Z1950,(R Z5761 u106 106),Z1950,Z1950⟩,⟨(R Z2692 u60 60),Z6913,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3741,(R (R Z7845 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5129 u86 86),Z970,Z970⟩,⟨Z1976,Z5800,Z1976,Z1976⟩,⟨(R u53 Z2736 53),(R Z6998 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4236 u23 23),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5276 u23 23) u63 63) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,Z7220,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z472 78),(R Z4476 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1500,(R Z5458 u27 27),Z1500,Z1500⟩,⟨Z2348,Z6386,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7470,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4669 u63 63),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1827 4),(R Z5663 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6712 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,(R Z7745 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3876,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5164 u63 63) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2021,(R Z5834 u63 63),Z2021,Z2021⟩,⟨Z2753,(R (R Z7036 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z304 u23 23),Z4281,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1315,(R Z5308 u23 23),Z1315,Z1315⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z7280 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4520,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1618 32),(R Z5494 u27 27),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u78 Z2384 78),Z6474,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,Z7508,Z3209,Z3209⟩⟩,⟨⟨Z758,(R Z4708 u63 63),Z758,Z758⟩,⟨(R u68 Z1863 68),Z5685,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2607,Z6779,Z2607,Z2607⟩,⟨Z3674,(R Z7800 u47 47),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4133 u29 29) u86 86),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1097,(R (R Z5216 u23 23) u27 27),Z1097,Z1097⟩,⟨Z2052,Z5962,Z2052,Z2052⟩,⟨(R u117 Z2787 117),Z7124,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4344 u27 27),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1340,Z5354,Z1340,Z1340⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7352 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4565 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1729,(R (R Z5532 u29 29) u106 106),Z1729,Z1729⟩,⟨Z2448,(R (R Z6568 u64 64) u128 128),Z2448,Z2448⟩,⟨Z3359,(R (R Z7587 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z859,(R (R Z5068 u23 23) u86 86),Z859,Z859⟩,⟨(R u117 Z1914 117),Z5732,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,(R (R Z6868 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3721,(R Z7827 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4196 u23 23) u27 27),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R (R Z5248 u23 23) u106 106),Z1182,Z1182⟩,⟨Z2072,(R (R Z6028 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2859,(R Z7167 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),(R Z4388 u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5406,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2295,Z6322,Z2295,Z2295⟩,⟨(R u124 Z3086 124),(R (R Z7410 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4624,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1788,(R Z5562 u29 29),Z1788,Z1788⟩,⟨Z2481,Z6666,Z2481,Z2481⟩,⟨Z3424,(R (R Z7681 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5094 u27 27) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1955,(R Z5766 u106 106),Z1955,Z1955⟩,⟨Z2698,Z6928,Z2698,Z2698⟩,⟨Z3761,(R (R Z7851 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R Z5137 u63 63) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2003 u47 47),(R Z5813 u63 63),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2740 117),Z7018,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R Z4246 u23 23),Z225,Z225⟩,⟨(R u121 Z1277 121),(R Z5285 u23 23),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2147,Z6118,Z2147,Z2147⟩,⟨(R u57 Z2917 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4488,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1518,(R (R Z5468 u27 27) u106 106),Z1518,Z1518⟩,⟨Z2353,Z6410,Z2353,Z2353⟩,⟨Z3158,(R Z7476 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z703 78),Z4673,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u4 Z1834 4),(R Z5667 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R Z7756 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5171 u63 63) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2026,Z5845,Z2026,Z2026⟩,⟨(R u53 Z2757 53),(R Z7050 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4296,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1320,(R Z5323 u27 27),Z1320,Z1320⟩,⟨Z2224,Z6186,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z7288,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4532,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1659,(R Z5504 u27 27),Z1659,Z1659⟩,⟨(R u78 Z2394 78),(R (R Z6492 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4729 u63 63),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u53 Z1874 53),Z5689,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,⟨Z3682,(R (R Z7807 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4149 u86 86) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1102,(R (R Z5223 u23 23) u29 29),Z1102,Z1102⟩,⟨Z2058,Z5978,Z2058,Z2058⟩,⟨(R u53 Z2809 53),Z7133,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4356 u27 27),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1376,Z5359,Z1376,Z1376⟩,⟨Z2253,Z6274,Z2253,Z2253⟩,⟨(R u121 Z2981 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4572 u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1738,(R (R Z5541 u29 29) u63 63),Z1738,Z1738⟩,⟨(R Z2452 u79 79),(R (R Z6626 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3376,Z7637,Z3376,Z3376⟩⟩,⟨⟨Z877,(R (R Z5074 u29 29) u86 86),Z877,Z877⟩,⟨Z1935,Z5745,Z1935,Z1935⟩,⟨Z2667,(R Z6878 u47 47),Z2667,Z2667⟩,⟨Z3727,(R Z7834 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4210 u23 23),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1215,(R Z5254 u23 23),Z1215,Z1215⟩,⟨Z2078,Z6042,Z2078,Z2078⟩,⟨(R Z2881 u64 64),Z7178,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4397 u29 29),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1430 124),(R Z5417 u63 63),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2320,(R Z6338 u47 47),Z2320,Z2320⟩,⟨(R u124 Z3093 124),(R Z7431 u47 47),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4629,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1797,(R Z5570 u29 29),Z1797,Z1797⟩,⟨Z2487,(R Z6678 u47 47),Z2487,Z2487⟩,⟨Z3489,Z7691,Z3489,Z3489⟩⟩,⟨⟨Z917,(R (R Z5100 u27 27) u86 86),Z917,Z917⟩,⟨Z1963,(R Z5770 u106 106),Z1963,Z1963⟩,⟨Z2704,Z6940,Z2704,Z2704⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z950,(R (R Z5107 u29 29) u86 86),Z950,Z950⟩,⟨Z1968,(R Z5781 u106 106),Z1968,Z1968⟩,⟨(R u124 Z2710 124),(R Z6968 u47 47),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4221 u23 23),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5263 u23 23),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z2895,Z7191,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u29 29),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,(R Z5445 u27 27),Z1479,Z1479⟩,⟨Z2334,Z6354,Z2334,Z2334⟩,⟨(R (R u124 Z3101 124) u128 128),Z7447,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4648 u63 63),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1814,(R Z5582 u29 29),Z1814,Z1814⟩,⟨Z2498,Z6694,Z2498,Z2498⟩,⟨Z3505,(R Z7720 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z5148 u86 86) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2010,Z5821,Z2010,Z2010⟩,⟨(R u117 Z2745 117),Z7027,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z4268,Z251,Z251⟩,⟨Z1296,(R Z5292 u23 23),Z1296,Z1296⟩,⟨Z2161,Z6146,Z2161,Z2161⟩,⟨(R u121 Z2931 121),Z7266,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4497,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5481 u27 27),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2362,Z6442,Z2362,Z2362⟩,⟨(R Z3182 u64 64),(R Z7483 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4689 u63 63),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1851 68),Z5673,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2582,(R Z6745 u47 47),Z2582,Z2582⟩,⟨Z3642,(R Z7763 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3934 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5186 u63 63) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,(R Z5856 u63 63),Z2032,Z2032⟩,⟨(R u53 Z2762 53),Z7076,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4311 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,(R Z5333 u29 29),Z1330,Z1330⟩,⟨Z2233,Z6218,Z2233,Z2233⟩,⟨(R u57 Z2951 57),Z7297,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4551 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1698 65),(R Z5523 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,(R (R Z6532 u64 64) u128 128),Z2432,Z2432⟩,⟨Z3339,(R (R Z7556 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5061 u23 23) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),Z5703,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2639,(R (R Z6828 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3692,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4173 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R (R Z5228 u23 23) u29 29),Z1165,Z1165⟩,⟨Z2064,Z6002,Z2064,Z2064⟩,⟨(R u117 Z2836 117),Z7154,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4373 u29 29),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1389 u95 95),Z5383,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2268 u60 60),(R (R Z6292 u64 64) u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7394 u64 64) u128 128),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4586 u63 63) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1761,(R Z5551 u29 29),Z1761,Z1761⟩,⟨Z2469,(R Z6642 u47 47),Z2469,Z2469⟩,⟨Z3412,Z7646,Z3412,Z3412⟩⟩,⟨⟨Z889,(R Z5081 u86 86),Z889,Z889⟩,⟨Z1946,(R Z5757 u106 106),Z1946,Z1946⟩,⟨Z2689,Z6901,Z2689,Z2689⟩,⟨Z3737,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R (R Z5113 u29 29) u86 86),Z966,Z966⟩,⟨Z1973,(R (R Z5788 u63 63) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2728 53),(R Z6989 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4230 u23 23),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1244 57),(R (R Z5270 u23 23) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),(R Z6090 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2904,(R Z7199 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4420 u29 29) u63 63),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1497 u95 95),(R Z5452 u27 27),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2345,Z6374,Z2345,Z2345⟩,⟨Z3105,Z7463,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z696 78),Z4660,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R Z2504 u128 128),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3534,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z5155 u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2014,Z5830,Z2014,Z2014⟩,⟨(R u117 Z2750 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4276 u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1305,(R Z5299 u23 23),Z1305,Z1305⟩,⟨(R Z2215 u47 47),Z6162,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2935 121),Z7276,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z546,(R Z4512 u63 63),Z546,Z546⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5488 u27 27),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R u78 Z2378 78),Z6462,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3206 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),Z4701,(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R u68 Z1859 68),Z5680,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2601,Z6760,Z2601,Z2601⟩,⟨Z3649,(R (R Z7768 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3970 u63 63),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5194 u23 23) u29 29),Z1088,Z1088⟩,⟨Z2044,(R Z5871 u63 63),Z2044,Z2044⟩,⟨(R u117 Z2782 117),Z7087,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4328 u27 27),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1337,(R (R Z5339 u29 29) u63 63),Z1337,Z1337⟩,⟨Z2237,(R (R Z6230 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u57 Z2955 57),(R Z7317 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4557 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1712,(R Z5528 u29 29),Z1712,Z1712⟩,⟨Z2439,Z6550,Z2439,Z2439⟩,⟨Z3353,(R (R Z7566 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5065 u23 23) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1909 117),(R Z5713 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2659,Z6859,Z2659,Z2659⟩,⟨Z3712,Z7823,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4187 u63 63) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1179 u95 95),(R (R Z5233 u23 23) u29 29),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2068,(R Z6018 u47 47),Z2068,Z2068⟩,⟨(R u117 Z2846 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,(R (R Z4381 u29 29) u106 106),Z387,Z387⟩,⟨(R Z1393 u95 95),Z5401,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u124 Z2285 124),Z6306,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3039 121),Z7403,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4600,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1765,(R (R Z5558 u29 29) u63 63),Z1765,Z1765⟩,⟨(R (R Z2477 u47 47) u64 64),Z6654,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3418,(R (R Z7666 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z899,(R (R Z5091 u27 27) u86 86),Z899,Z899⟩,⟨Z1951,(R Z5762 u106 106),Z1951,Z1951⟩,⟨Z2693,(R Z6914 u47 47),Z2693,Z2693⟩,⟨Z3756,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z5130 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,(R Z5801 u63 63),Z1977,Z1977⟩,⟨(R u117 Z2737 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4238 u23 23),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R Z5278 u23 23),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6102,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2909 u128 128),Z7223,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z478 78),Z4479,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1511 32),(R (R Z5463 u27 27) u63 63),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2349,Z6394,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7471 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4670 u63 63),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1828 4),(R Z5664 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6716,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3615,(R (R Z7747 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3877,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5165 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2023,(R Z5837 u63 63),Z2023,Z2023⟩,⟨(R u53 Z2754 53),Z7038,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z317,Z4288,Z317,Z317⟩,⟨Z1316,(R (R Z5309 u23 23) u63 63),Z1316,Z1316⟩,⟨Z2220,Z6174,Z2220,Z2220⟩,⟨(R u121 Z2939 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4524,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1620 32),(R Z5495 u27 27),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2388,Z6478,Z2388,Z2388⟩,⟨(R Z3258 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4716,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u68 Z1864 68),(R Z5686 u63 63),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2608,Z6781,Z2608,Z2608⟩,⟨Z3675,Z7801,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4136 u29 29) u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R (R Z5218 u23 23) u27 27),Z1098,Z1098⟩,⟨Z2053,Z5966,Z2053,Z2053⟩,⟨(R Z2805 u86 86),(R (R Z7127 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4345 u27 27),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1369,Z5355,Z1369,Z1369⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7359 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4567 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1734,(R Z5535 u29 29),Z1734,Z1734⟩,⟨(R Z2449 u79 79),Z6602,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3372,(R (R Z7596 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z864,(R (R Z5071 u23 23) u86 86),Z864,Z864⟩,⟨(R u117 Z1917 117),Z5734,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,(R Z6871 u47 47),Z2663,Z2663⟩,⟨Z3722,(R (R Z7829 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4198 u23 23) u29 29),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1193 32),(R Z5249 u23 23),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2073,Z6030,Z2073,Z2073⟩,⟨Z2865,(R (R Z7169 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R Z4389 u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1423,(R Z5407 u63 63),Z1423,Z1423⟩,⟨(R Z2316 u47 47),Z6326,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3087 124),Z7424,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4625,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1789,(R Z5564 u29 29),Z1789,Z1789⟩,⟨Z2482,(R (R Z6670 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3427,(R (R Z7684 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z914,(R (R Z5095 u27 27) u86 86),Z914,Z914⟩,⟨Z1959,(R (R Z5767 u63 63) u106 106),Z1959,Z1959⟩,⟨(R u124 Z2700 124),(R Z6929 u47 47),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3762,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z5140 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2004,(R Z5816 u63 63),Z2004,Z2004⟩,⟨(R u117 Z2741 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R Z4248 u23 23),Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z5286 u23 23),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2149,Z6122,Z2149,Z2149⟩,⟨(R u57 Z2922 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4489,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u78 Z1532 78),(R (R Z5469 u27 27) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2354,Z6418,Z2354,Z2354⟩,⟨Z3175,(R (R Z7478 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z704 78),Z4674,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1836 4),(R Z5668 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6733,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R (R Z7758 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3902 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5174 u86 86),Z1023,Z1023⟩,⟨Z2027,(R Z5846 u63 63),Z2027,Z2027⟩,⟨(R u53 Z2758 53),(R Z7065 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,Z4297,Z330,Z330⟩,⟨Z1325,(R (R Z5326 u27 27) u63 63),Z1325,Z1325⟩,⟨Z2225,Z6194,Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R (R Z7289 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4533,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u1 Z1663 1),(R (R Z5505 u27 27) u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2395 u106 106),Z6494,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3263 u95 95),Z7542,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4730 u63 63),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1879 53),Z5691,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,Z6789,Z2613,Z2613⟩,⟨Z3683,Z7808,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4151 u86 86) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1156,(R (R Z5224 u23 23) u29 29),Z1156,Z1156⟩,⟨Z2059,Z5982,Z2059,Z2059⟩,⟨(R u53 Z2818 53),(R Z7134 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4361 u27 27),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1377,(R Z5362 u63 63),Z1377,Z1377⟩,⟨Z2255,Z6278,Z2255,Z2255⟩,⟨(R u57 Z3013 57),(R Z7389 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4573 u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1741,(R (R Z5545 u29 29) u106 106),Z1741,Z1741⟩,⟨(R Z2453 u79 79),(R (R Z6628 u64 64) u128 128),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3378,Z7639,Z3378,Z3378⟩⟩,⟨⟨Z879,(R Z5076 u86 86),Z879,Z879⟩,⟨Z1937,(R Z5749 u63 63),Z1937,Z1937⟩,⟨Z2670,(R (R Z6880 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3729,(R (R Z7836 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4212 u23 23),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1218,(R (R Z5257 u23 23) u63 63),Z1218,Z1218⟩,⟨Z2079,Z6046,Z2079,Z2079⟩,⟨Z2882,Z7184,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z424 65),(R Z4400 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 Z1435 124),(R (R Z5422 u27 27) u29 29),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2321 u47 47),Z6342,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3094 124),(R (R Z7433 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4633,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1799,(R (R Z5571 u29 29) u63 63),Z1799,Z1799⟩,⟨Z2489,Z6682,Z2489,Z2489⟩,⟨Z3491,Z7693,Z3491,Z3491⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5101 u27 27) u63 63) u86 86),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1964,(R Z5772 u106 106),Z1964,Z1964⟩,⟨Z2705,Z6942,Z2705,Z2705⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34207 ok34207)
