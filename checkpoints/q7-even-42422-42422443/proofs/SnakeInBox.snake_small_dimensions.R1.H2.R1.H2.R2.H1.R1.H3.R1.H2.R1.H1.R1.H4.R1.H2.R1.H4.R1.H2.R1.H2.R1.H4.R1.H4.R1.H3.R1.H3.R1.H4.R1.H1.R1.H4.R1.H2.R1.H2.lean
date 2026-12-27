import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s23414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (node (lf 3959775267) (lf 126458467762266) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644900102929465358) (lf 7674593214670058078230) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584211023)) (node (node (lf 11611021453) (lf 1116994971229945914) (lf 11611021453) (lf 11611021453)) (node (lf 3959873587) (lf 1022421578547707918) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 7674701309857208188966) (lf 122610110882003) (lf 122610110882003)) (lf 2072821)) (node (node (lf 14698111115) (lf 1080958476085526572) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 846767996055027750) (lf 1564859) (lf 1564859)) (lf 12913148743045081579550) (lf 1148555360443547838)) (node (node (lf 1297054836638023696) (lf 9150620988537844842550) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4899528773) (lf 6936615359831718608908) (lf 4899528773) (lf 4899528773)) (lf 136904835915977) (lf 3244337))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 136355548954736) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434573) (lf 8191210135125922136086) (lf 62127843434573) (lf 62127843434573)) (lf 7584210993)) (node (node (lf 13892837519) (lf 16107233392) (lf 13892837519) (lf 13892837519)) (node (lf 100617327796375) (lf 1022424877619511318) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601495359512) (lf 999913472794427448) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 16712130743)) (node (node (lf 1548429) (lf 131952938975276) (lf 1548429) (lf 1548429)) (node (lf 12685025441) (lf 1022439173015715888) (lf 12685025441) (lf 12685025441)) (lf 1144036915261587614) (lf 3211529)) (node (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 8191237151226128269324) (lf 15638012101) (lf 15638012101)) (lf 893003) (lf 3506491))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 12819243175) (lf 9372063008604333998182) (lf 12819243175) (lf 12819243175)) (node (lf 1080978823225868432) (lf 8560081968405024210970) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1007735)) (node (node (lf 14026940559) (lf 9297933719155262193694) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399003) (lf 1022438072027676698) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 8191345268403510935620) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136905708437736)) (node (node (lf 34636696870935) (lf 13690830900) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953832472922519257092) (lf 891816086956720188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 134705812644005) (lf 3162391)) (node (node (lf 1368103) (lf 8486529206778466173004) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 6493974567954688507918) (lf 14698504331) (lf 14698504331)) (lf 1958091) (lf 3342663))) (node (node (node (lf 10403029131) (lf 774706006386376734) (lf 10403029131) (lf 10403029131)) (node (lf 1369155862660448272) (lf 1022425976460066828) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16443449541) (lf 8117414157129253093408) (lf 16443449541) (lf 16443449541)) (lf 2056419)) (node (node (lf 963870386419851398) (lf 117658348077086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107373) (lf 1130525562998865952) (lf 12685107373) (lf 12685107373)) (lf 14832853197) (lf 8389501021)) (node (node (lf 122606352326799) (lf 102266795671606) (lf 122606352326799) (lf 122606352326799)) (node (lf 98530627489893313900199942) (lf 1022438074846249028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870068535266394310) (lf 3359011)) (node (node (lf 7046766631) (lf 136353267253326) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323589) (lf 5903651740395191353366) (lf 130306155323589) (lf 130306155323589)) (lf 8389500973) (lf 3227993)))) (node (node (node (node (lf 286731) (lf 3539301) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 139652607492186) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967751) (lf 846759197344727062) (lf 131405666967751) (lf 131405666967751)) (lf 16175194343)) (node (node (lf 1171471) (lf 13691314252) (lf 1171471) (lf 1171471)) (node (lf 102266796662946) (lf 1022435872199081998) (lf 102266796662946) (lf 102266796662946)) (node (lf 119311441649815) (lf 7674692308155511570480) (lf 119311441649815) (lf 119311441649815)) (lf 8121147495)) (node (node (lf 1319067) (lf 102266124582956) (lf 1319067) (lf 1319067)) (node (lf 12819292319) (lf 1022431475763118118) (lf 12819292319) (lf 12819292319)) (lf 122610245099679) (lf 8523849841)) (node (node (lf 1297054836638023696) (lf 9298077849736501100602) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5436416069) (lf 8191048000041778364428) (lf 5436416069) (lf 5436416069)) (lf 132506789388457) (lf 3424565))) (node (node (node (lf 581639) (lf 3539307) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 139654620758136) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226405969936) (lf 8191345243114743496726) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 111225344864161882050265136)) (node (node (lf 2214731791) (lf 16912539772) (lf 2214731791) (lf 2214731791)) (node (lf 1107989974220161190) (lf 1022438071759241238) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043081) (lf 8191237177614407335996) (lf 136903762043081) (lf 136903762043081)) (lf 16577781975)) (node (node (lf 1302559) (lf 9371981911925203976236) (lf 1302559) (lf 1302559)) (node (lf 104466222547104) (lf 124807186710584) (lf 104466222547104) (lf 104466222547104)) (lf 811043) (lf 3326217)) (node (node (lf 55528894341157) (lf 9372062984415078187066) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 5682272792713718054926) (lf 1663051) (lf 1663051)) (lf 909355) (lf 3547567))) (node (node (node (lf 1384583) (lf 3416479) (lf 1384583) (lf 1384583)) (node (lf 16040468623) (lf 1022395190134030348) (lf 16040468623) (lf 16040468623)) (node (lf 5839151123) (lf 8191210137324945391642) (lf 5839151123) (lf 5839151123)) (lf 811059)) (node (node (lf 14027071633) (lf 1134993975837884446) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550600218) (lf 1022413883174158368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 8560289163674697580624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905574121688)) (node (node (lf 52231030431771) (lf 14630469684) (lf 52231030431771) (lf 52231030431771)) (node (lf 13490495683) (lf 1022435875286089788) (lf 13490495683) (lf 13490495683)) (lf 9003074085041039229092) (lf 3293463)) (node (node (lf 88859811120682653817520134) (lf 9150621000632472748108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 8117288046444081840142) (lf 42336231399437) (lf 42336231399437)) (lf 2056395) (lf 3440975))) (node (node (node (lf 11476787339) (lf 11543085061) (lf 11476787339) (lf 11476787339)) (node (lf 1450153) (lf 1022439170599796748) (lf 1450153) (lf 1450153)) (node (lf 2007237) (lf 8560226086891635212320) (lf 2007237) (lf 2007237)) (lf 9224480056518695862450)) (node (node (lf 3825475609) (lf 126454441230366) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 124805576065060) (lf 16980091067) (lf 16980091067)) (lf 2072797) (lf 1139548161054703804)) (node (node (lf 122606218076311) (lf 7896134305132256542774) (lf 122606218076311) (lf 122606218076311)) (node (lf 127007486189767) (lf 1022435875957178438) (lf 127007486189767) (lf 127007486189767)) (lf 62129454243941) (lf 3162407)) (node (node (lf 3825606697) (lf 9298185947122674466894) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 8117261029244364079126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177933) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 1400971) (lf 131956697071716) (lf 1400971) (lf 1400971)) (node (lf 122609439662223) (lf 7305757412386998288406) (lf 122609439662223) (lf 122609439662223)) (lf 17114718439)) (node (node (lf 9961593097067841052678) (lf 1135020364855738446) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11363716799950764785700) (lf 1044959917650018318) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8191327264458147414166) (lf 8117504237917893689392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523800663)) (node (node (lf 1269901) (lf 8855355984270085161004) (lf 1269901) (lf 1269901)) (node (lf 17114325151) (lf 1044959919260631078) (lf 17114325151) (lf 17114325151)) (lf 140202699579599) (lf 3162371)) (node (node (lf 1319057) (lf 117660227125306) (lf 1319057) (lf 1319057)) (node (lf 7047094345) (lf 8191093036038052151308) (lf 7047094345) (lf 7047094345)) (lf 136905372803241) (lf 3424567))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 9371981942711529554020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595529) (lf 7674566195271317061658) (lf 132505178595529) (lf 132505178595529)) (lf 132506789224625)) (node (node (lf 3288473613) (lf 1144040758250029158) (lf 3288473613) (lf 3288473613)) (node (lf 31339772813353) (lf 1022405086678351898) (lf 31339772813353) (lf 31339772813353)) (node (lf 52233044189211) (lf 8560226102284798001212) (lf 52233044189211) (lf 52233044189211)) (lf 8121147497)) (node (node (lf 52229017165851) (lf 9372080991117006307372) (lf 52229017165851) (lf 52229017165851)) (node (lf 5570650179) (lf 124809334456376) (lf 5570650179) (lf 5570650179)) (lf 1859747) (lf 3293453)) (node (node (lf 95119098552483) (lf 119860458373196) (lf 95119098552483) (lf 95119098552483)) (node (lf 13893214411) (lf 7010438366023221690382) (lf 13893214411) (lf 13893214411)) (lf 109412288176133264657432618) (lf 3260741))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 855780697633505422) (lf 1022407284762116108) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14698602707) (lf 8191345245313766752282) (lf 14698602707) (lf 14698602707)) (lf 2056437)) (node (node (lf 47832447049751) (lf 8412535039611866890270) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029082) (lf 1022421579755667488) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9224371956382669815962) (lf 1007675)) (node (node (lf 52231030431759) (lf 16107044916) (lf 52231030431759) (lf 52231030431759)) (node (lf 13758963909) (lf 1130525564877914172) (lf 13758963909) (lf 13758963909)) (lf 57731273252903) (lf 3408159)) (node (node (lf 12282290339) (lf 9298276018015710412876) (lf 12282290339) (lf 12282290339)) (node (lf 51132727140365) (lf 846754799298215950) (lf 51132727140365) (lf 51132727140365)) (lf 1941613) (lf 3211601))) (node (node (node (lf 7453250302387237781643) (lf 1135001673158066220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 1022401787338113038) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 8191201135623248773156) (lf 52232775721031) (lf 52232775721031)) (lf 8121131061)) (node (node (lf 50031738740763) (lf 139648580960286) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 1022424878559035428) (lf 16980091053) (lf 16980091053)) (lf 52232909938719) (lf 2089087)) (node (node (lf 122606218043535) (lf 9298140897932261146678) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023044291) (lf 1044959921408114758) (lf 127008023044291) (lf 127008023044291)) (lf 108807751456828358694338600) (lf 3309863)) (node (node (lf 11879653543) (lf 131955757547606) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 6936696430122569564182) (lf 1695823) (lf 1695823)) (lf 15906676909) (lf 3539291)))) (node (node (node (node (lf 106663500660870) (lf 3260777) (lf 106663500660870) (lf 106663500660870)) (node (lf 33538393350181) (lf 131956831289446) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297806) (lf 8191201127926667378710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2089199)) (node (node (lf 13892722831) (lf 1080983766396960858) (lf 13892722831) (lf 13892722831)) (node (lf 31339772698647) (lf 1022413882503069718) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 8560289146082511536176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986667575)) (node (node (lf 14832607387) (lf 9298122878036193493036) (lf 14832607387) (lf 14832607387)) (node (lf 17114325151) (lf 1022425978875985968) (lf 17114325151) (lf 17114325151)) (lf 1144036915530088654) (lf 3416479)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 936825693676175372) (lf 14564270279) (lf 14564270279)) (lf 9150634525732254580904) (lf 3359035))) (node (node (node (lf 204817) (lf 3506547) (lf 204817) (lf 204817)) (node (lf 8707709976289488437388) (lf 9372063007504822370404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823360118984) (lf 7674593216869081333786) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1085498367919390896)) (node (node (lf 5436219409) (lf 774706000816341022) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 1022420479841370138) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 50033349713947) (lf 8560181067388035842110) (lf 50033349713947) (lf 50033349713947)) (lf 8120901689)) (node (node (lf 34636831121423) (lf 918836583665713204) (lf 34636831121423) (lf 34636831121423)) (node (lf 14161600707) (lf 855787289937690684) (lf 14161600707) (lf 14161600707)) (lf 107598678076773038304280612) (lf 3244303)) (node (node (lf 1026915284316102818) (lf 131955086458956) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893198019) (lf 5903651735997144842254) (lf 13893198019) (lf 13893198019)) (lf 1941707) (lf 3211591))) (node (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731336846) (lf 846753702403866636) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1777875) (lf 8117360113933724549152) (lf 1777875) (lf 1777875)) (lf 2056439)) (node (node (lf 118209782210711) (lf 9297996769550045495326) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064504365) (lf 1022435873407041568) (lf 33539064504365) (lf 33539064504365)) (lf 191323345494092) (lf 2056379)) (node (node (lf 88521357615255) (lf 1144039658134208564) (lf 88521357615255) (lf 88521357615255)) (node (lf 1026932878649893058) (lf 1044959920871243838) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 131407277777095) (lf 3211553)) (node (node (lf 1384489) (lf 119860592590926) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 8191210130727875624974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389501029) (lf 3408215))) (node (node (node (lf 9887797121270128132100) (lf 1035927978913873974) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 1022413881966198798) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 7010609516003201613862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16980582645)) (node (node (lf 10671579275) (lf 9371972897029367824414) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 1022438072698765348) (lf 69823216705567) (lf 69823216705567)) (lf 69825364418639) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843104918) (lf 138550679928886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466154191170060422) (lf 1022439175700070488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108608659657) (lf 3457325)) (node (node (lf 15637815465) (lf 9150611998930776129622) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 8560009908611962896406) (lf 44535523106831) (lf 44535523106831)) (lf 9298240007367613317292) (lf 3244383))))) (node (node (node (node (node (lf 90119) (lf 3424613) (lf 90119) (lf 90119)) (node (lf 3959775243) (lf 131956025983066) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300615) (lf 6936768487716607623190) (lf 114912858300615) (lf 114912858300615)) (lf 8523735143)) (node (node (lf 13758505101) (lf 1135009369739460666) (lf 13758505101) (lf 13758505101)) (node (lf 12550856883) (lf 1022424877082640398) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 8560145025396877279270) (lf 122610110881991) (lf 122610110881991)) (lf 2007269)) (node (node (lf 14698373275) (lf 1144008871808237612) (lf 14698373275) (lf 14698373275)) (node (lf 12819325087) (lf 1022420480646676518) (lf 12819325087) (lf 12819325087)) (lf 12913288357382309134366) (lf 1148555359906676926)) (node (node (lf 1297054836638023696) (lf 9298194941127789690934) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5436416071) (lf 7674485122781442850828) (lf 5436416071) (lf 5436416071)) (lf 136904835915945) (lf 3260721))) (node (node (node (lf 122887) (lf 3441003) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 138554572243056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396576851988690042896) (lf 8560145016600784257046) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7584161873)) (node (node (lf 7600770206283894702214) (lf 16643981317) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642742935) (lf 1022425977131155478) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248486395928) (lf 7231979464182001549372) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 17114783975)) (node (node (lf 1810573) (lf 136350985551916) (lf 1810573) (lf 1810573)) (node (lf 104466222547104) (lf 1130525564072607792) (lf 104466222547104) (lf 104466222547104)) (lf 827491) (lf 3227913)) (node (node (lf 12013887651) (lf 9371972912422530613306) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 8191291194421656813580) (lf 14564335817) (lf 14564335817)) (lf 892971) (lf 3522875))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 11879637135) (lf 9372081023002843512934) (lf 11879637135) (lf 11879637135)) (node (lf 1728595) (lf 999883785980280858) (lf 1728595) (lf 1728595)) (lf 974947)) (node (node (lf 11879456909) (lf 9371720695450234617886) (lf 11879456909) (lf 11879456909)) (node (lf 32439015923739) (lf 1044959918455324698) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825607806998102042) (lf 8560226107782356140102) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 136905708437720)) (node (node (lf 52228882915351) (lf 981897974504865844) (lf 52228882915351) (lf 52228882915351)) (node (lf 97926681079912863791333380) (lf 936852083230507068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108474179749) (lf 3211543)) (node (node (lf 56627600613411) (lf 8855464088253328293964) (lf 56627600613411) (lf 56627600613411)) (node (lf 8043708269824413548682) (lf 6936696425724523053070) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1958059) (lf 3457357))) (node (node (node (lf 11476770955) (lf 10604306462) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 1022431474018287628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777861) (lf 8191201133424225517600) (lf 1777861) (lf 1777861)) (lf 1859795)) (node (node (lf 2214797335) (lf 8412679154799943008286) (lf 2214797335) (lf 2214797335)) (node (lf 1548475) (lf 1044959918857977888) (lf 1548475) (lf 1548475)) (lf 16980353243) (lf 8389369917)) (node (node (lf 122608365609119) (lf 9297996782744185028662) (lf 122608365609119) (lf 122608365609119)) (node (lf 98531217785703672605851654) (lf 1022439174357893188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9076870068535266394278) (lf 3195173)) (node (node (lf 3288670245) (lf 138552290541646) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 6493947550754970746902) (lf 114912724033677) (lf 114912724033677)) (lf 7315497005) (lf 3277145)))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 9371972930014716657754) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 936831191234314262) (lf 114912858267791) (lf 114912858267791)) (lf 17114734831)) (node (node (lf 9961376916589078724614) (lf 13825531982) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538930286629) (lf 1022438071222370318) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 8191201142220318539824) (lf 135804250415255) (lf 135804250415255)) (lf 8121147479)) (node (node (lf 10805797005) (lf 8855274919476792344620) (lf 10805797005) (lf 10805797005)) (node (lf 17114325175) (lf 1022435873809694758) (lf 17114325175) (lf 17114325175)) (lf 140202699612367) (lf 8523817073)) (node (node (lf 158331889188880) (lf 8043708259921224646714) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973286981) (lf 6936696424625011425292) (lf 5973286981) (lf 5973286981)) (lf 136904835899593) (lf 3473717))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 139654889193596) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 8560289131788860375062) (lf 114912858317001) (lf 114912858317001)) (lf 132507191877809)) (node (node (lf 3288473615) (lf 17046757502) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974220161174) (lf 1022439171270885398) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885001) (lf 7674737350748855124028) (lf 16711885001) (lf 16711885001)) (lf 16577781943)) (node (node (lf 18144022454295) (lf 9150666019036560490540) (lf 18144022454295) (lf 18144022454295)) (node (lf 12752126112) (lf 124807723647032) (lf 12752126112) (lf 12752126112)) (lf 1876195) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 9372080998813587701818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 5903633721598635327502) (lf 5302231115) (lf 5302231115)) (lf 811083) (lf 3178821))) (node (node (node (lf 1646727) (lf 3441021) (lf 1646727) (lf 1646727)) (node (lf 12819193999) (lf 1022399588180606988) (lf 12819193999) (lf 12819193999)) (node (lf 1761491) (lf 8560145018799807512602) (lf 1761491) (lf 1761491)) (lf 679987)) (node (node (lf 14027202705) (lf 1144001175226843166) (lf 14027202705) (lf 14027202705)) (node (lf 94905178115550791936065562) (lf 124805307629600) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9224371956933029675162) (lf 1024123)) (node (node (lf 34636696838159) (lf 1144034160575987764) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758931139) (lf 990895278759051324) (lf 13758931139) (lf 13758931139)) (lf 9003056068993060733092) (lf 3326231)) (node (node (lf 11342766243) (lf 9150666036628746534988) (lf 11342766243) (lf 11342766243)) (node (lf 51132458688525) (lf 8191075022739054264334) (lf 51132458688525) (lf 51132458688525)) (lf 2056363) (lf 3457359))) (node (node (node (lf 13624270987) (lf 11543085063) (lf 13624270987) (lf 13624270987)) (node (lf 1450129) (lf 1130525561656688652) (lf 1450129) (lf 1450129)) (node (lf 1098999269854691524) (lf 8191345248612301635616) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2007157)) (node (node (lf 5972959257) (lf 131951999451166) (lf 5972959257) (lf 5972959257)) (node (lf 1548461) (lf 846766896543399972) (lf 1548461) (lf 1548461)) (lf 1826911) (lf 1139548161054572732)) (node (node (lf 122606218076303) (lf 117659958689846) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023060679) (lf 1022438074980466758) (lf 127008023060679) (lf 127008023060679)) (lf 66527500755045) (lf 3211559)) (node (node (lf 7046832169) (lf 9298194954321929224270) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 8191048005539336503318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175177901) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 136354743648356) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297862) (lf 7674692293861860409366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911055)) (node (node (lf 9961593097067773902854) (lf 14362402902) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1499191) (lf 1022401787874983958) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8191291214212866113584) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800631)) (node (node (lf 1548443) (lf 9150503889449974857772) (lf 1548443) (lf 1548443)) (node (lf 17114325179) (lf 846773493613166640) (lf 17114325179) (lf 17114325179)) (lf 122609976598687) (lf 3195139)) (node (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 8191102043237306908684) (lf 7047159881) (lf 7047159881)) (lf 9150666052579048063176) (lf 3522871))) (node (node (node (lf 139269) (lf 3391859) (lf 139269) (lf 139269)) (node (lf 8707655931444491223180) (lf 9298240002412830916708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595473) (lf 8117288053041151606810) (lf 132505178595473) (lf 132505178595473)) (lf 1085498367919587536)) (node (node (lf 5435957261) (lf 1135039056553410672) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813337) (lf 1022408385213284378) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278171) (lf 8191327249606954909756) (lf 51133398278171) (lf 51133398278171)) (lf 66528305946681)) (node (node (lf 18144022421519) (lf 918834384642424884) (lf 18144022421519) (lf 18144022421519)) (node (lf 13356277955) (lf 124809468690488) (lf 13356277955) (lf 13356277955)) (lf 1876069) (lf 3326221)) (node (node (lf 125905692565667) (lf 9298140910026889052236) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 7674521152677973508110) (lf 13758980291) (lf 13758980291)) (lf 1958125) (lf 3293509))) (node (node (node (lf 109962438246534) (lf 3383707) (lf 109962438246534) (lf 109962438246534)) (node (lf 1071961176731369638) (lf 1022408384273760268) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14430134467) (lf 6936714450018637217824) (lf 14430134467) (lf 14430134467)) (lf 2007267)) (node (node (lf 84022336846697872777953286) (lf 9297978755151535980574) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150619963546) (lf 1022424878290599968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1810525) (lf 2072827)) (node (node (lf 86441664369572614550798358) (lf 16643981364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840344261) (lf 1044938474623098940) (lf 125907840344261) (lf 125907840344261)) (lf 108203214782563847118798918) (lf 3490079)) (node (node (lf 15503515811) (lf 9372062994310682837068) (lf 15503515811) (lf 15503515811)) (node (lf 51132458639373) (lf 7010609502809062080526) (lf 51132458639373) (lf 51132458639373)) (lf 8389533805) (lf 3244369))) (node (node (node (lf 1155085) (lf 1144008872412823596) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 1022405085873045518) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 8191147093527231856678) (lf 52232775720983) (lf 52232775720983)) (lf 8389566565)) (node (node (lf 50031738707987) (lf 8486529181489698734110) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 1022425978070679588) (lf 1564735) (lf 1564735)) (lf 69825364451407) (lf 8523800639)) (node (node (lf 122608365592719) (lf 125356540198966) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023109831) (lf 1022435876628267088) (lf 127008023109831) (lf 127008023109831)) (lf 108807751488355205487591464) (lf 3326247)) (node (node (lf 15637749927) (lf 136353804124246) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 7010483406417541988374) (lf 44535523139599) (lf 44535523139599)) (lf 16980484301) (lf 3195229)))) (node (node (node (node (lf 106501) (lf 3309929) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125265038) (lf 8560136009401529499670) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1958095)) (node (node (lf 10671480971) (lf 15301927012) (lf 10671480971) (lf 10671480971)) (node (lf 34638307581975) (lf 846759199962005526) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 855787287454646328) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 1319053) (lf 119858310889516) (lf 1319053) (lf 1319053)) (node (lf 12819341489) (lf 1022431476434206768) (lf 12819341489) (lf 12819341489)) (lf 1004422578034032798) (lf 3514795)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 999876089398886412) (lf 15638012103) (lf 15638012103)) (lf 9150666052579047833768) (lf 3391803))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 11879669927) (lf 9372081021903331885156) (lf 11879669927) (lf 11879669927)) (node (lf 941365585509941392) (lf 7010555466210603302938) (lf 941365585509941392) (lf 941365585509941392)) (lf 1085498367650955440)) (node (node (lf 9731956877) (lf 6715389548831227346974) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 1022421579353014298) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961290) (lf 8560226103384309628990) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 66527500640313)) (node (node (lf 52229017165839) (lf 12482723892) (lf 52229017165839) (lf 52229017165839)) (node (lf 8338874188302428700867) (lf 1022421581634715708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 107598678076771388835266596) (lf 3260687)) (node (node (lf 125355601207458) (lf 136353133035596) (lf 125355601207458) (lf 125355601207458)) (node (lf 14698537163) (lf 6936669404126758780942) (lf 14698537163) (lf 14698537163)) (lf 1941675) (lf 3227975))) (node (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176328683662) (lf 1022420478901846028) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728709) (lf 8560081971703559094304) (lf 1728709) (lf 1728709)) (lf 2023651)) (node (node (lf 100066162565254) (lf 112160789856286) (lf 100066162565254) (lf 100066162565254)) (node (lf 68723570860085) (lf 990879885596262432) (lf 68723570860085) (lf 68723570860085)) (lf 14832853197) (lf 2072701)) (node (node (lf 88521357582479) (lf 1144040757645852724) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 1022425980218163268) (lf 1630279) (lf 1630279)) (lf 135805324288199) (lf 3244321)) (node (node (lf 2751782949) (lf 9298140911126400680014) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 8560145012202737745934) (lf 114912724082885) (lf 114912724082885)) (lf 7315693645) (lf 3424599))) (node (node (node (lf 9887797121270329483268) (lf 1080963975187660854) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 124804099670030) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 8191201136722760400934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712114405)) (node (node (lf 12550660251) (lf 9372026940224896368670) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 1022439172210409508) (lf 69823216672799) (lf 69823216672799)) (lf 52232641437727) (lf 140204310257855)) (node (node (lf 8191210140627843104910) (lf 139650191573046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489772093574) (lf 1044959922616074328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 136905372803303) (lf 3522861)) (node (node (lf 1044931881915957412) (lf 9150666042126304673878) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 52232238784527) (lf 6936714444521079078934) (lf 52232238784527) (lf 52232238784527)) (lf 1957999) (lf 3318163))))) (node (node (node (node (node (lf 548871) (lf 3457381) (lf 548871) (lf 548871)) (node (lf 1417387) (lf 136354072559706) (lf 1417387) (lf 1417387)) (node (lf 114912858300559) (lf 7010555464011580047382) (lf 114912858300559) (lf 114912858300559)) (lf 7449927759)) (node (node (lf 13758734477) (lf 1144016568994218042) (lf 13758734477) (lf 13758734477)) (node (lf 12282388643) (lf 1022425976594284558) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 8191291208715307974694) (lf 135804653084887) (lf 135804653084887)) (lf 2023543)) (node (node (lf 120407194820747) (lf 100067101294636) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325179) (lf 1022424878693253158) (lf 17114325179) (lf 17114325179)) (lf 122610245099727) (lf 9408965512754617893054)) (node (node (lf 158331889238040) (lf 9298276005921082507318) (lf 158331889238040) (lf 158331889238040)) (node (lf 5973286983) (lf 6936651388628737638412) (lf 5973286983) (lf 5973286983)) (lf 136905372803301) (lf 3309873))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 139654083887216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901283135817486237712) (lf 8191291199919214952470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7584161841)) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 1022431474689376278) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 7674701321951836094524) (lf 14564384969) (lf 14564384969)) (lf 17114783959)) (node (node (lf 1810621) (lf 138550008840236) (lf 1810621) (lf 1810621)) (node (lf 12752224432) (lf 1044959919931719728) (lf 12752224432) (lf 12752224432)) (lf 843875) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 9298239979323086733370) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 8560226075896518934540) (lf 15638077641) (lf 15638077641)) (lf 909411) (lf 3162431))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243151) (lf 9372081028500401651824) (lf 12819243151) (lf 12819243151)) (node (lf 6107619411) (lf 7010609509406131847194) (lf 6107619411) (lf 6107619411)) (lf 974899)) (node (node (lf 14026940557) (lf 837756396002246686) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665770) (lf 1022407286104293408) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350171) (lf 8191345275000580702288) (lf 122610379350171) (lf 122610379350171)) (lf 1121531563521933528)) (node (node (lf 34636696870927) (lf 13825065012) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953940559313576148996) (lf 1022431477239513148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130307497435301) (lf 3227927)) (node (node (lf 10846928731713944436742) (lf 9150611993433217990732) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1679437) (lf 7010483402019495477262) (lf 1679437) (lf 1679437)) (lf 1859787) (lf 3490125))) (node (node (node (lf 13624254603) (lf 1080950781048127518) (lf 13624254603) (lf 13624254603)) (node (lf 1450157) (lf 1022435872064864268) (lf 1450157) (lf 1450157)) (node (lf 2007257) (lf 8191210140623480274976) (lf 2007257) (lf 2007257)) (lf 1859763)) (node (node (lf 3825410071) (lf 119857371365406) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 1022408385884373028) (lf 16980091067) (lf 16980091067)) (lf 16980353229) (lf 114852565098911132447113276)) (node (node (lf 87421577519247) (lf 112162400469046) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821732469624815622) (lf 1044959921273897028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9076870067985174806694) (lf 3227941)) (node (node (lf 3825541157) (lf 139651802185806) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 6936669408524805292054) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175177957) (lf 3293529)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 9372081016405773746266) (lf 1400995) (lf 1400995)) (node (lf 122609573945487) (lf 7010609507207108591638) (lf 122609573945487) (lf 122609573945487)) (lf 16175194319)) (node (node (lf 81605370651179753903570950) (lf 1080977169327194190) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337380) (lf 1022439170734014478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 8560136023695180660784) (lf 122609976533143) (lf 122609976533143)) (lf 8121147447)) (node (node (lf 12684894363) (lf 9371783753541599313964) (lf 12684894363) (lf 12684894363)) (node (lf 1564831) (lf 1022438072832983078) (lf 1564831) (lf 1564831)) (lf 122610245034143) (lf 8389599345)) (node (node (lf 1319071) (lf 113262180548666) (lf 1319071) (lf 1319071)) (node (lf 7047028805) (lf 7674566187574735667212) (lf 7047028805) (lf 7047028805)) (lf 136904835899561) (lf 3522869))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 9150621013826612281444) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595533) (lf 6936696432321592819738) (lf 132505178595533) (lf 132505178595533)) (lf 132507057856689)) (node (node (lf 5435957263) (lf 1080990363466727526) (lf 5435957263) (lf 5435957263)) (node (lf 1107986125593821334) (lf 1130525562327777302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354006221000) (lf 8191246184813662093372) (lf 136354006221000) (lf 136354006221000)) (lf 16577650871)) (node (node (lf 18144022454287) (lf 9298239971626505338924) (lf 18144022454287) (lf 18144022454287)) (node (lf 12617908384) (lf 124808529051704) (lf 12617908384) (lf 12617908384)) (lf 1892579) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 113263388508236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107537483) (lf 6493929531958414721038) (lf 6107537483) (lf 6107537483)) (lf 811051) (lf 3195205))) (node (node (node (lf 1384593) (lf 3473789) (lf 1384593) (lf 1384593)) (node (lf 12819161231) (lf 1022401787203895308) (lf 12819161231) (lf 12819161231)) (node (lf 1794259) (lf 8191237158922709663770) (lf 1794259) (lf 1794259)) (lf 111830139851395718072385586)) (node (node (lf 1812127763) (lf 6863008537417445982238) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 846764697520144416) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9224371956933029609626) (lf 1040507)) (node (node (lf 52228882882575) (lf 15301640244) (lf 52228882882575) (lf 52228882882575)) (node (lf 125907840311491) (lf 1022438074309378108) (lf 125907840311491) (lf 125907840311491)) (lf 9003074083391570215076) (lf 3244315)) (node (node (lf 12282306727) (lf 9298239989218691383372) (lf 12282306727) (lf 12282306727)) (node (lf 51132727140421) (lf 6936714440123032567822) (lf 51132727140421) (lf 51132727140421)) (lf 1663147) (lf 3490127))) (node (node (node (lf 11476885643) (lf 11543830572) (lf 11476885643) (lf 11476885643)) (node (lf 1974449) (lf 1044959917515800588) (lf 1974449) (lf 1974449)) (node (lf 1761367) (lf 8191147092427720228900) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 5973155865) (lf 136350046027806) (lf 5973155865) (lf 5973155865)) (node (lf 16980091053) (lf 1022420480512458788) (lf 16980091053) (lf 16980091053)) (lf 52232909938767) (lf 1139548160517701820)) (node (node (lf 122608365592731) (lf 9298122883533751631926) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393151171) (lf 1022439174492110918) (lf 118211393151171) (lf 118211393151171)) (lf 66528037642343) (lf 3227943)) (node (node (lf 7046897705) (lf 119861129461846) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 8559982887014198624278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980484325) (lf 3473755)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 138553766936676) (lf 12550758539) (lf 12550758539)) (node (lf 8191291231262545068174) (lf 7969840199041750106134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1958119)) (node (node (lf 10671497359) (lf 1135024762902249558) (lf 10671497359) (lf 10671497359)) (node (lf 34638441930791) (lf 1022405086409916438) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 8191345257408394657840) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986798679)) (node (node (lf 1810587) (lf 113261241024556) (lf 1810587) (lf 1810587)) (node (lf 17114325175) (lf 1022420481317765168) (lf 17114325175) (lf 17114325175)) (lf 140202699579551) (lf 3227907)) (node (node (lf 2617548835) (lf 9298140900131284402234) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8117360102938608271372) (lf 13490512069) (lf 13490512069)) (lf 9150666052579048063144) (lf 3227961))) (node (node (node (lf 335877) (lf 3424627) (lf 335877) (lf 335877)) (node (lf 8707709976289488486540) (lf 9372026978707803340900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 8191075029336124031002) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919587504)) (node (node (lf 3288604689) (lf 1135043454599921784) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136309) (lf 124804904976410) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398212635) (lf 8191345264005464424508) (lf 51133398212635) (lf 51133398212635)) (lf 8121032793)) (node (node (lf 34636831121431) (lf 12214255668) (lf 34636831121431) (lf 34636831121431)) (node (lf 13624713411) (lf 138003608223800) (lf 13624713411) (lf 13624713411)) (lf 57731139018789) (lf 3162383)) (node (node (lf 125905692598437) (lf 125358016593996) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698520779) (lf 8117243010447808053262) (lf 14698520779) (lf 14698520779)) (lf 1941731) (lf 3342661))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 1071953479747289230) (lf 1022413881831981068) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698569923) (lf 747685502832132128) (lf 14698569923) (lf 14698569923)) (lf 2007251)) (node (node (lf 84023517438318590189256710) (lf 102265185058846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224218816401005428890) (lf 1022425977802244128) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 68725718605901) (lf 2089211)) (node (node (lf 86441664369572614550798350) (lf 16912449588) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369576645) (lf 1044959920737026108) (lf 15369576645) (lf 15369576645)) (lf 108203214782563847118798886) (lf 3522847)) (node (node (lf 15503646887) (lf 9372081008709192351820) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468941) (lf 8117414147233648443406) (lf 59929625468941) (lf 59929625468941)) (lf 7584194637) (lf 3260753))) (node (node (node (lf 9887652990688889487364) (lf 139647037456436) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 1022407284896333838) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 846767993437749286) (lf 48934106488855) (lf 48934106488855)) (lf 8389566517)) (node (node (lf 50031738707979) (lf 9150611968144450551838) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576148511) (lf 1022431475628900388) (lf 34638576148511) (lf 34638576148511)) (lf 52232909873183) (lf 8523735103)) (node (node (lf 7010483411371519295630) (lf 131953610063926) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7896134315035445444742) (lf 1022438075651555408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132506789404901) (lf 3375405)) (node (node (lf 11879653541) (lf 138552827412566) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 8117288050842128351254) (lf 52232238784583) (lf 52232238784583)) (lf 16980484269) (lf 3293533)))) (node (node (node (node (lf 303109) (lf 3342697) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 138553901154406) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092016033906830) (lf 7305766419586253045782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385)) (node (node (lf 113810124955787) (lf 15436144742) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 1022420479572934678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 999902477677985848) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 16712130791)) (node (node (lf 1548449) (lf 125355869110316) (lf 1548449) (lf 1548449)) (node (lf 12819341473) (lf 1022435874480783408) (lf 12819341473) (lf 12819341473)) (lf 1144036915530088606) (lf 3383707)) (node (node (lf 12013838499) (lf 136351925076026) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 7010609501709550452748) (lf 14027399365) (lf 14027399365)) (lf 9150666052578913616040) (lf 3440955))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 12819243179) (lf 9372026979807314968678) (lf 12819243179) (lf 12819243179)) (node (lf 1080978823360118928) (lf 7674638252865355120666) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1085497268139327664)) (node (node (lf 10805715087) (lf 6862963501421172195358) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 1022424877887946778) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357961242) (lf 8191345265104976052286) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775456473)) (node (node (lf 52231030448159) (lf 1080966172666970164) (lf 52231030448159) (lf 52231030448159)) (node (lf 1613893) (lf 882808887701962812) (lf 1613893) (lf 1613893)) (lf 130307766132933) (lf 3293455)) (node (node (lf 125355869642914) (lf 138552156323916) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893197963) (lf 7010456380421731205134) (lf 13893197963) (lf 13893197963)) (lf 1958115) (lf 3260743))) (node (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (node (lf 1450033) (lf 1022421578413490188) (lf 1450033) (lf 1450033)) (node (lf 14832836805) (lf 846764694902865952) (lf 14832836805) (lf 14832836805)) (lf 2023635)) (node (node (lf 117658348609670) (lf 9298077834343338311710) (lf 117658348609670) (lf 117658348609670)) (node (lf 68723570860077) (lf 1022438072430329888) (lf 68723570860077) (lf 68723570860077)) (lf 16980353243) (lf 8389566557)) (node (node (lf 105014166282391) (lf 1135039055815114804) (lf 105014166282391) (lf 105014166282391)) (node (lf 47834058006599) (lf 1022431477776384068) (lf 47834058006599) (lf 47834058006599)) (lf 135805324288167) (lf 3277089)) (node (node (lf 3288670247) (lf 125358150811726) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301387) (lf 8560181040999756775438) (lf 121510062301387) (lf 121510062301387)) (lf 7315693613) (lf 3490135))) (node (node (node (lf 11610988683) (lf 12483354682) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 846754801915494414) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 8560136018197622521894) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2040053)) (node (node (lf 14698143899) (lf 9372062969021915398174) (lf 14698143899) (lf 14698143899)) (node (lf 1432179320012849182) (lf 1044959919126413348) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 69825364418591) (lf 1148555360443678942)) (node (node (lf 8191210140627843072142) (lf 8486529194683838267446) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486466157489704943750) (lf 1044959922884509788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132506789404873) (lf 3178801)) (node (node (lf 1400875) (lf 9298239994716249522262) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 6936723451720333836310) (lf 52232104501263) (lf 52232104501263)) (lf 7584211047) (lf 3342687))))) (node (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 138553095848026) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 8191147084731138834454) (lf 122609573945543) (lf 122609573945543)) (lf 8523735119)) (node (node (lf 918828891648401546) (lf 927853682484691020) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550824099) (lf 1022431474152505358) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 999895880608186416) (lf 122610110881943) (lf 122610110881943)) (lf 8523817079)) (node (node (lf 981886983952621706) (lf 9297978762848117375020) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564855) (lf 1022425978204897318) (lf 1564855) (lf 1564855)) (lf 140202699612375) (lf 8523849849)) (node (node (lf 158331889238032) (lf 112162668904506) (lf 158331889238032) (lf 158331889238032)) (node (lf 7047028807) (lf 8191029985643268849676) (lf 7047028807) (lf 7047028807)) (lf 132506789388489) (lf 3391797))) (node (node (node (lf 319495) (lf 3506539) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 138555109113976) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540187664) (lf 8560226081394077073430) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7583965233)) (node (node (lf 1140973581) (lf 16644104312) (lf 1140973581) (lf 1140973581)) (node (lf 855784546461073558) (lf 1022435872735952918) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885015) (lf 8117423179721670639676) (lf 16711885015) (lf 16711885015)) (lf 17114783927)) (node (node (lf 990895282853200012) (lf 139649520484396) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12752224416) (lf 103360737280056) (lf 12752224416) (lf 12752224416)) (lf 811075) (lf 3293449)) (node (node (lf 1351717) (lf 9372026955618059157562) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 8191345237617185357836) (lf 15638143177) (lf 15638143177)) (lf 909387) (lf 3350935))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 16040583345) (lf 138001326563388) (lf 16040583345) (lf 16040583345)) (node (lf 5839151171) (lf 8191201130125690634266) (lf 5839151171) (lf 5839151171)) (lf 811091)) (node (node (lf 11879587985) (lf 10603626526) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665754) (lf 1022408385615937568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 8560280156475442823248) (lf 122610245001371) (lf 122610245001371)) (lf 136905708339416)) (node (node (lf 52228882915343) (lf 14362001460) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953940561512599404548) (lf 972880880249536572) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003074085041039229124) (lf 3277079)) (node (node (lf 10847144904496058220550) (lf 8855473095452583051340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132458688581) (lf 7674566188674247294990) (lf 51132458688581) (lf 51132458688581)) (lf 1859755) (lf 3408207))) (node (node (node (lf 10403045515) (lf 94567060111404) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 1022438071088152588) (lf 16174686381) (lf 16174686381)) (node (lf 1810629) (lf 8560145022098342395936) (lf 1810629) (lf 1810629)) (lf 1728691)) (node (node (lf 5972893719) (lf 125354929586206) (lf 5972893719) (lf 5972893719)) (node (lf 12685107373) (lf 1022413883442593828) (lf 12685107373) (lf 12685107373)) (lf 1810637) (lf 1139548161054703836)) (node (node (lf 105014032031895) (lf 8486421108292781178934) (lf 105014032031895) (lf 105014032031895)) (node (lf 113812943986883) (lf 1022431477910601798) (lf 113812943986883) (lf 113812943986883)) (lf 1908841) (lf 3309861)) (node (node (lf 7046766629) (lf 9150611994532729618510) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 7010456384819777716246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980517101) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1532075) (lf 126459138850916) (lf 1532075) (lf 1532075)) (node (lf 122609439694991) (lf 7231970436092025864214) (lf 122609439694991) (lf 122609439694991)) (lf 1974511)) (node (node (lf 9961593089371192508422) (lf 1117005966346223694) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363716799950966136882) (lf 1130525561790906382) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798002144061571270) (lf 8191237171017337569328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800679)) (node (node (lf 14832378011) (lf 112161729380396) (lf 14832378011) (lf 14832378011)) (node (lf 2089151) (lf 1022439172344627238) (lf 2089151) (lf 2089151)) (lf 140202699612319) (lf 211114689233008)) (node (node (lf 10805829777) (lf 9298086856935755857978) (lf 10805829777) (lf 10805829777)) (node (lf 5973352521) (lf 8117288045344570212364) (lf 5973352521) (lf 5973352521)) (lf 136905372803273) (lf 3408183))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 9298194966416557129828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858316945) (lf 7010483408616565243930) (lf 114912858316945) (lf 114912858316945)) (lf 132507057660081)) (node (node (lf 2214731789) (lf 1135033558995271782) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220062870) (lf 1044959918186889238) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 8191291220809935880252) (lf 1794139) (lf 1794139)) (lf 2039929)) (node (node (lf 34636831121435) (lf 9372062976718496792620) (lf 34636831121435) (lf 34636831121435)) (node (lf 4765294659) (lf 124809065988152) (lf 4765294659) (lf 4765294659)) (lf 1859779) (lf 3244301)) (node (node (lf 88255274414891845003001860) (lf 117661435084876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 6936651389728249266190) (lf 6107553867) (lf 6107553867)) (lf 614443) (lf 3227973))) (node (node (node (lf 1646737) (lf 3506557) (lf 1646737) (lf 1646737)) (node (lf 16040386703) (lf 1022405085738827788) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 8560226083593100328986) (lf 1728707) (lf 1728707)) (lf 2023669)) (node (node (lf 5570256915) (lf 100066161770526) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 1022420480244023328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9224362949183415074970) (lf 1007707)) (node (node (lf 52231030431767) (lf 15435874356) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369543875) (lf 999902478013808700) (lf 15369543875) (lf 15369543875)) (lf 1892455) (lf 3293467)) (node (node (lf 15503532199) (lf 9372026965513663807564) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 7010510423617259749390) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023323630321834) (lf 3178833))) (node (node (node (lf 13624369291) (lf 1080958477629521964) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 1022399588314824718) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 7010609514903689986084) (lf 48934106587159) (lf 48934106587159)) (lf 8121131109)) (node (node (lf 1269787) (lf 138549069316126) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 1022421580024102948) (lf 2072765) (lf 2072765)) (lf 69825364451415) (lf 9335178535360133824700)) (node (node (lf 105014031999119) (lf 119858981978166) (lf 105014031999119) (lf 105014031999119)) (node (lf 127007486173379) (lf 1130525565549002822) (lf 127007486173379) (lf 127007486173379)) (lf 66528037642341) (lf 3260711)) (node (node (lf 11342766245) (lf 125358687682646) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 6493974572352735019030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906676941) (lf 3490139)))) (node (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (node (lf 8781587041621250719886) (lf 8117414151631694954518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114718415)) (node (node (lf 113810124972175) (lf 14630838362) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930775) (lf 1022407285433204758) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 8560280138883256778800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7986798647)) (node (node (lf 12684845197) (lf 117659287601196) (lf 12684845197) (lf 12684845197)) (node (lf 140200551833759) (lf 1022424879364341808) (lf 140200551833759) (lf 140200551833759)) (lf 140202699514015) (lf 3260675)) (node (node (lf 87650737709102135901454371) (lf 125356808634426) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14027399367) (lf 8191147079233580695564) (lf 14027399367) (lf 14027399367)) (lf 8855486620552901755048) (lf 3277113))) (node (node (node (lf 598021) (lf 3473779) (lf 598021) (lf 598021)) (node (lf 8707709974640019669132) (lf 9298276031209849946212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579089) (lf 8560009910810986151962) (lf 132505178579089) (lf 132505178579089)) (lf 8892402629997261095088)) (node (node (lf 5436088337) (lf 1144052852877934716) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119897) (lf 846761398985261082) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909840411) (lf 7674737351848366751806) (lf 52232909840411) (lf 52232909840411)) (lf 8121032761)) (node (node (lf 52229017165847) (lf 1135007169977434164) (lf 52229017165847) (lf 52229017165847)) (node (lf 13624729795) (lf 127558583386168) (lf 13624729795) (lf 13624729795)) (lf 107598678076773038304280644) (lf 3211535)) (node (node (lf 94569275629730) (lf 126457528238156) (lf 94569275629730) (lf 94569275629730)) (node (lf 13758980235) (lf 8191029986742780477454) (lf 13758980235) (lf 13758980235)) (lf 2056429) (lf 3162439))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731369614) (lf 124803965452300) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14564352197) (lf 7674638256163890004000) (lf 14564352197) (lf 14564352197)) (lf 2007219)) (node (node (lf 84023517546408279848181766) (lf 8855274911780210950174) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548349) (lf 1022431475360464928) (lf 1548349) (lf 1548349)) (lf 191321265094732) (lf 2056411)) (node (node (lf 86441664369572064459407374) (lf 17046683700) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369609413) (lf 1022424880303865918) (lf 15369609413) (lf 15369609413)) (lf 108203214782563297027211302) (lf 3178785)) (node (node (lf 8486322021408760414342) (lf 117661569302606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 8191201123528620867598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194605) (lf 3342673))) (node (node (node (lf 9887797105876965343236) (lf 12214919222) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 1022408384407977998) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 936839987327336486) (lf 52232641372183) (lf 52232641372183)) (lf 7852564533)) (node (node (lf 10404368998033136959498) (lf 9298185920734395400222) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216705591) (lf 1022435873675477028) (lf 69823216705591) (lf 69823216705591)) (lf 69825364451359) (lf 8523604031)) (node (node (lf 8191075032088930599054) (lf 136351656640566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 1044959922079203408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835916005) (lf 3440941)) (node (node (lf 15637749925) (lf 139652339056726) (lf 15637749925) (lf 15637749925)) (node (lf 61028331806791) (lf 8191075027137100775446) (lf 61028331806791) (lf 61028331806791)) (lf 15906480301) (lf 3342685)))) (node (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 139653412798566) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 7674701301061115166742) (lf 1712209) (lf 1712209)) (lf 7584211049)) (node (node (lf 13892706443) (lf 16107044869) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730988573316399126) (lf 1130506870629826582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601495359512) (lf 936853181466918968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 16712130775)) (node (node (lf 1810593) (lf 126455380754476) (lf 1810593) (lf 1810593)) (node (lf 12819243169) (lf 1022438073504071728) (lf 12819243169) (lf 12819243169)) (lf 1144036915530023070) (lf 3178761)) (node (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 8191201122429109239820) (lf 14564270277) (lf 14564270277)) (lf 893027) (lf 3473723))) (node (node (node (lf 335897) (lf 3449251) (lf 335897) (lf 335897)) (node (lf 11879669903) (lf 9298276032309361573990) (lf 11879669903) (lf 11879669903)) (node (lf 1080978823360086160) (lf 8191147086930162090010) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 958547)) (node (node (lf 11879456911) (lf 94568603549726) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 1022431474957811738) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 8191291225207982391364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1121531563521933528)) (node (node (lf 17044242358287) (lf 1144016568389681204) (lf 17044242358287) (lf 17044242358287)) (node (lf 55530505183301) (lf 1022424880169648188) (lf 55530505183301) (lf 55530505183301)) (lf 130307766132901) (lf 3326223)) (node (node (lf 125355869667493) (lf 139651667968076) (lf 125355869667493) (lf 125355869667493)) (node (lf 14698504387) (lf 8191048001141289992206) (lf 14698504387) (lf 14698504387)) (lf 2056431) (lf 3293511))) (node (node (node (lf 9597722763) (lf 3309953) (lf 9597722763) (lf 9597722763)) (node (lf 1369121227708629008) (lf 1022424876948422668) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1810649) (lf 7231970441589584003104) (lf 1810649) (lf 1810649)) (lf 2023603)) (node (node (lf 117659959222406) (lf 113260301500446) (lf 117659959222406) (lf 117659959222406)) (node (lf 68723570810925) (lf 1022439171941974048) (lf 68723570810925) (lf 68723570810925)) (lf 1810651) (lf 8389566525)) (node (node (lf 122606352326807) (lf 1144052852273938484) (lf 122606352326807) (lf 122606352326807)) (node (lf 56630687948871) (lf 1022435875822960708) (lf 56630687948871) (lf 56630687948871)) (lf 128108608413863) (lf 3326241)) (node (node (lf 3825541159) (lf 131955220676686) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301381) (lf 8191345238716696985614) (lf 121510062301381) (lf 121510062301381)) (lf 8389501005) (lf 3178841))) (node (node (node (lf 13758472331) (lf 1080966174210916410) (lf 13758472331) (lf 13758472331)) (node (lf 3959857203) (lf 1022420479036063758) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 7305766428382346068006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980549861)) (node (node (lf 12550627467) (lf 11543150636) (lf 12550627467) (lf 12550627467)) (node (lf 12819325111) (lf 1022413883576811558) (lf 12819325111) (lf 12819325111)) (lf 69825364353055) (lf 1148555360443678910)) (node (node (lf 1318945) (lf 9150611981338590085174) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 5903597691702104670220) (lf 1646665) (lf 1646665)) (lf 132506789404841) (lf 3211569)) (node (node (lf 3959791659) (lf 125358956118106) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 7305658333195195957270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523751535) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p23414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b226fdc399073e0cea6fcc60d076210626fbc67d089a19a26fac6a10b221b02009c049002606ea6f9c60d085a18e26f8c60d086618e26ebc6a11bad37be0c6832a9bdb09cc11c4deb8a46200429c85670d8136de2968db69bd31a6c6ee4779905e1de26dbc57b0d3a36da6f3c57b0c1218d23e5c82f0f9537961448668900b0a343c5c805105e1e2a6f1c803107e1dda67bccf70c9937860d48aec9bbf076c5884ddd8c161bfa6ebc30905513706184832a9b6f18242b14db58c1e36d2407c6a10d81151e29585468f93203c41f87c88a8f19ec2c285469b67129c2474dad905e201239ac02310821cd4046408f8046023a048c0230121342e30185528ebf1d7c2134723907a1c8c022475f8fae060c3d3875e8fa71f4c02246598cb236b25b7c7df0e8321043a04833909220cc326486785b60b744334b35814210ea591c18315c337043a24781816a062a32cc6590ca236cc6db87810d851cb650484d5137d098e3968d0b04c52ab616d8908951f240c16d890c94d70e2c25147958eb6062a3c0c6310af618743578ddd018a03240608433094e029402386d70daa14641bd8dd714d62cd45918b6f15c22a3c02b81e9005203a43c08aad0266098404587850ff61cf23c0c1e9014a011c13087810f0a20f43fd87950e7a0aec0458293025203826eec6310b22172c2df80531bb700ac01782549baf1b546eb8dd99bb2279427689f69bb313bc27989d69baf1b5c36a8dd59412374e4ec84f913d937460228723107a1e041304dcf9456373650384ef13e9346668c872c9b97346c129493784fe0a0449b4791907e1e426e4c677106b20fc41a864c8f0f21243c347e1907a1f826e3c7571b8b210439a4dc38fc2370641e875a9b7f1d6c0c14dbd8fa236ee421872c9b73031c0294db78b7e36d613686349b6719642df86510b1e18cc1d186be9b6303240294daf810208d26d6c5bf04da18e26d5c79b0f1d1c9602287250fc51f4e3e987229b530e3c07584a308521f843e9c83d0fa51d9639c883d0ec9369e2c286c09b4b03040294da384da0caa13bc27904ee014a6d0c1ff05ba0b226cfc2670c1e095a6cec0e501da11ea669c6d309d2334a6cdcd81099e173c22a8d998416365e10380189b2b0ce4199846a99eb03ec67a4d458daa18646a24d938daa1a8c30886fe9aff1a646bf44dd8dae13726b0cd610dfd1f6e41f87da9043180421085b110420ffa3e6c7ff0f99364606580529b1f1ea43d14d8d84ca094a6c5c26504ad204641788109a4f1b4417b8d269b131b4414082f50589361e66688449aef1b646bb4d8585c6040c6ae4d298a4a34a26c1c0bf014536062e28663099d35fe068829e9afb0d7c2a94d7b8cae0a1c2358d79869600626bbc2cf0cae1ba26bac5e70dd135ce1d883e49ae30e840294d6f8ace18ca668c3b5089a136c2674ccf8db2333c16a8cd1050e34fa6b6c75d0e4a0112667c6d90b9a084c10a8cce9ad71d6c6b4c83d0f29359e0fb859a9043208442487c69acb111423d4d638bd218ca6b0c65f059d357e3078638904b20942d84d4d8bd60eec6a64d3d8c1e094a423c6d90cce0a1c69e84d08e331c644234d5d8db2083c18082d29ab7083c2e74d59814210626abc35707c9354e2fb8d529aab08241738d53810a08d23f3c8530fcd35461b984849a9f1a0427486ea99db1b6467644978c161c0a227c44f0031124624b865d0921353630685ce9a970ef41dc80188aaf14942ab4d498a5a184c1b986a90ac9351e35286fc9a8b0c4c37f481f862a1bfa38ec71d103e16c23f7c26d06511c6e38d87ee9a87021411b4d4190921fa269fc3c11a7b0efc00c4d3b876e0ecc00c4d3988420f5a21ec43d0fd134de2b485549a6b34ac42b4d338a5e14c400c4d3188a2142426847c3905e1f0a697c52d0b721a0c2a44d2d8bde173a695c83f101d336666c85b09a530d7c2ab4d2785020b1226ec68109ba1b9a64cc6270c463262692c7b71029348e3f388531089348630a8d029a3f1a843624797857601143cb872590561c9268ec33306ed346e0f781990375346642187589a2f11442654ccb815e0602356c0db0d5a0372242c6ab1995120624084850cd134262af839b1a1134560cc81b89a2700c419b83b106e934260178d089a23131c2e74d0f840a17dc686c3b50b9d342e421877e9a13075c00b83789a0f00c41cd80529a0b18943138c688ec7210c3b14d0383de00bc0cc81d68f6f21043db4d018daa1a6c67f47998d961e643d0871d0e3621143f784bd097e18fc2d086e499ff186418786fe99fb1b4c2f6867f0dd133ee366869305f61be267cc3a500a5167e2cf86e5108a1c743cc8831058a16b4326459f8b3e168c32682c519ef20d441f879c820b041400c4ccd90a61e6221ec71910a910e621c804f0879328e66684d0973b328c5ce83cf194933d610482e105a533ce2fa82ed046914ee29186770bba14ea678c6d30bea1a0417686e899df14ac2a34ced85a20b4c32b85bb0ddd33ae356866899d309741114ce781e20b32672c0d102a5338e36b84510a0a0eec2644ce18dae114428283bb09a1337e29583570a99337642a879b90921e6a66dc5230a7706a429d4cd99092208266bc2810595335636780f10591334e34086ee99a3133c33382d4999f133c666c4550031332e296861503aa15922cac6a70e09164e2c980510b29) (q (ReplayFast.packedGroup 6 0x216c41885a919f51e663cc851d144a37fc7314e658d261fac38d883510b6169467d49118bc22442731c7071441398635485629cbf0b7c3724e5d8a4a1a5c41a49a785ea269a72dca211cb31c1c5124e5783fe0b746c44d6d810a17dc4fdc2051397099411a47998f3223aa495cd6d03011e66501830f09ce396472b8a2312ea0a0417a8d9309a61e6430c8cff0d0a1a94495866d0d9e26e450c89f10a4a11147118d369257272c4fd892b1a6e081413287eb04a61e440e08d7e9cb31a6c37f86171bfe146a72bc99b05c6392a72ac5cd0469359606886991ac9394e14082c69ca30a343c6864c9c9f16cc2dd88369c9b193c32b86ff0b860b3a725c619041e20da71fc3b51c7d39260ff827f0595391e30d85ce9c8b082416747d3876a138426744258fa61092676c2e919d938ee34e8e3a9c870dcc20945f38aee17ca720c3011c3138fe2fb808507d535761718d5c9c7b159c35f4e3b8aee38da71cc44d08d538de30a85609c6b06740db4ccf82060b8c6674e3386660dd2718ce0f0be638be1d384ac9c5b18443518399074e1582715c6110d4615942b081f30b3938a6225846a8cff0d043da80448bdb17b433f86e69c4f11341a884db08d50d4e2f7835319dd389616b86e49c471c6c4134e21874e1b0a70fc67d09561b0a70ec7710389386e12b8259041a075a23cc4790fb61faa70cc20f059d385e69184be8f470be43d186449c2b06a442045f38bde17ca709c44b06ae139c2354d239a461b92708c2e3059d383e22684db06ae11aa705c7130e6d355e2f78d569bef019c0514ded84d609a40294deb89b636a622684c89b430c3c6cdc6190e0535f61778cfc9ac317bc34185f386ae33ba272c5f309ca1b9a6a1c483095934de22284d51a170eb425d479783d21e5a673c1f90b2d335e1d784ba994709c4137805290bf0eb425f449181b61242429c5d90dc921260fc859a8dfb185c37e44158b821052421c33306f1210633b8dea907f1b5c6cd4821875620822cfc6cb0b3d1e660ff8798907b1b5c651483b816e36a241cc6951af920de36a8d6090631b44673482f8dae37da40fc6d5103d20ae2928d0a904b17ac6f6481d8da2368240cc5f71a850b2636882c88a6f148c29b45538a4a154a0d6c01d035906be00e81ae835700740d54347803e0d1a1a1c01f06850d0600f8340868b007c1a24079803601e203ac01b00e901de00d807680f7006c03d40d5804a035206bc02501ad034e01280d28117008c045408d80460232049c0230125071e01381c68393009c0e441c5804e071240bc6d119ad0d8e014836286cb00a41b2436180520d822aac5250aa91d864298760832f214c0cb480b90a6202a007c82b001d1ec641587b08edf20ac3b747ff905620623c1c82b0f051cee415873a8fab20ac3ea47bd90561ef238ac83d0e291eee41e88168f5f20f43d7476d907a1db23a2c83d0e891ea641e87ba8f271ea43c9478d8f521e323bdc7a90ef51d563d487548fbb1ffc3ee47c58ffe1f123a9c7ff0ea5200e41788248f1320fc3c447fd907e200a3d3c7a70ff91fde3d387f68f6b1e9c3da481b8f4e20723ebc7a70fad1f063d387c08ff71fec40d47858ff61e123b8c7fb0ee11d9e3fd876690531fec42f471390861c4a3f9c8430fe51eb642187ac8e23210438847a590821e923b4c8410ed1193641d864c904f20e43264823906e19323b0c8310c9916c641485b08e53209c2d84727904616c20cbc761032d011639480448e431c9c022471f8e42011238bc71f0089003e38b800e8e2b1c5400747138e26003a3d1c7a30f52217437c47e98bfa149469b464589ee0be407882c70c961b3416485af0c8a16a437c885510921fa426142c58da20b12166c6d105990b1e36882c685971b4416546e58d961b9237cc6cd0df112fe36784be89871b3c26144bb8d9e12ea25ec6cf0979130636784c08a73148c29c433780620cda703c02b1c0d37ee2978dfa9bd31b546f44ddd8daa37726c1c02b1b0537e62168df89be717a46f94d558bee355267ac6d919e9367e1028d9e892f1b5424b4d758da635d26a3c6d51a8d1ab601686ac9a9f1b4c6a74d1d80623472698c6d71a61345e36b8d169a2b07bc68a4d0983e6342267fc6d519fd075e01781d686f300c41bc437d80620df21bbc03106ed0dd6018837486f700c41bd47018daa1c0237fc6d50dfd1c0e36a87028dfb1b5437e47058daa1c122cac6d50b29133636b84cc89971b5c26544d18dae1342264c6d70991133e36b84ce8dd71b4c37541a58a62069219dc52f06751596296856481bb00b406e40df805a037a070c02d01c1028e01580a281b700b406d45498a5615222a5c52b0a95158e29685628ac314b42b042cf8db20b3a168c6d905a10b4e36c82d285ab1b6416a454d8a561532377c6d30ddd1bb636986ec8dd31b4c37446e78da61b9a6c0c02b1c1526563658994941b1b2c5064cd18dae33422a3c5e50a8d335636b8d808f330b74078879919a91c46388800e80d701ac2e7433986f214bc19c86689c1b171c2e280711a65382e06084051c0d0cde201833706ed3826329865b0d7d381e03580a2932b1b3c36889949c0b161435f42218bba06a41104e03940e13dc4774a0d8d9e1b345064e0193c613e44fa4dff8d3e19f46fec4a70d85042e10482e7021608d2364c9e309e6281a363c6c70c9e) (ReplayFast.packedGroup 6 0x1f8c2504fad8bca152270ec0571c39337e2f78cde9c3b029c03b47499c3a1d227cdc3f51f3507160ca81c49f570e640294fa980b63dd23e0c7c100893e9e30e843884730814118422f845e16ec11c4fa58d3a1afa7d1c5430b311ec63d8849c9f43157c0eb4f9f81660f3c03b4f9d80b201da7cdc38306c13e6625888e49f2f23c4477870711d92c8e071812b164603527cac4df1f2711342674f91814e02327c7c5850bca18d27c6c39906e93e2e0fb8d069f0f36ec3d68f869f1311342654f8787a60d0400580769f0b067414440118022014a7c1c3d300ed3e061d180c908750cd619a83589eff20cc40685569efb0e8c203848306e93dee34f869d06f13de64da89ff09aa2852032c6130ac5018e03180650b9d3dde2a1835883df0fec09d808c833307bc0cc4f7587f202327b9c13f10850d8e197855106c53dc634086ea9edf0e04197836106823db63d687b89ed7185c38242498a1a132211fc23f0492173a398c16901b906ae23a80d480f301e439881aa9b87060c6e1849c8a83150468d4f6981c603340958b2301a5103e2078e06835f076c0ca81ae9ecf10fc21d85e907d93d961ca84111c6533e60658cf89ec7016c0454e958bea194c74a4f6188ea2aba7afc0671a653ab60548eac9ea7171c7a94f5d805a00bc75a4f5b805a34cc07c80da9eb302a45434f53846e3ac411a49c98ad227221c8c39116ca0e245bb4ddf9ea6377c57e4f57815e3d5602c80749d6314ac2988eb09ea7079c0f08ae487230e441c68b5c9ea30fc47924f4f815e02dc5314b259e9e2c940ee8b109e9f07ac0f08afe9e6b0e6479a4f49815e01647a44f4d90061e7c1654b6f81aa2dbc24e4f4b9b8a022a7a4c0751a32060a7a3c74101a53d167a28a0f0ade28627a2c56b0ada28427a1c53515a53d0607180d49e7f00a40128aa29e7b196c331852d0a5e1254249840706ed3cee79d86b50d6e2cba79dcb370d722dea04bc09708310c5632d86650a5a14c40eb831505553ce62d784c09e6f14ac29881f703753cd6296852f09060de2799c3df1e630e741ac4f2f888a3972796c5151e570e8c2564f29873a03141f184409e4f14ac296804b0092165a792c0c50875374e27c88de93af13fc4eb4b798de237646e94b6d96da2de423a8aaa9e47099c31a406180c234ca790c7f11b1e0b1a78fc50f11d93c76065843e9e37040400c4f198c2e145c2ca4f1789de2642392c72509393c562d985bb04ad3c4e3de87e29e2306841444f0f8be233ba786c48901bd1ec63d887e2833306640db44e58d021392167c28704260b3a785c54d03ee33ba317cb9f18e2086c645462b8c5e18ac2e748478cce211a784c5cd0426085441e4f0780a616443634e43876210b47214f05876a1322691c6090af618ca31ecd3709aa348a172c2e51ae918ee31e85b30c7520e629288389e07188c1ff4e73860a39ca423c4d10782211a780c3730d52123a3cac7230f291e6635087988a6f0cf429b47998db21e6266fc68319bd3bfe0688c0c9dfb02c412f80750eff36ec3bf4efb8d521582141c283059d3be63058d469def200c4114ef583ee06fa779c3a106b13bc60ff82c48a8f0d5c2a34ce585f63392777c5ef07ca0fb467780c50b1a162c0294eed81de0b32775c59100a53ba621c844101821072773c43f0af60dea772c0a9025a0602751c37906ea344c7514ee386c23b863e0873e9dbf185412943ef891203721f3c3ef0b720f9a76ec28704260b5276dc5f10a913b6600180768e9714f41f0835888371f043a54415882a106a76bc6110e093b561a087b50e653b4e0cd85ce9da3031421f400d81a600340e24ecf889a137c07e84ca9bd70ed46f54ecd8c320c643814ecb80a2013421f473580b61cd2355c123046d1186355861503aa158a157c5b90b9a08c2153c2af0cbe0a9a22bc45708c219a2764c769038d3aae05d8eaa9d8f06740dd47318ece1cc2762c4b11d753b0e00380769d830a640ca81c89d73015c75c4ebf9b761cda113c0870be2173c11385489d7b015c0474eb9811a3ae439b4ebb819a03dc06a87450e993ae66dd80769d6f017c05d80a29d6b199432d82ac9d670eec28684d09d6307d40dd4eaf8d420aa2756c13301c6210c06687390e8a0352755c05f010d3aa627789fe92db1a34345896c9d4f1a64140859e9d4b0334069484380b60232212c1db084913a61ca8842835706540d5422b845606e2262c4e9098a3572751c6130b9d3a8609f8bc49d3f09f472e44e989d2280a74ec30505c60b44169865f0b861bfa725c3131c953a6e13e829c9d33034414e4799850619a2274c4e90f313a5e2fa8e9585da1ba217fc28305fe0b3a749c6130d520dcc2b04e9185060bfc70c459d874e1672747c1a90cee14e2740c5af05991e663cc8e811cb6288a740c4af025237fc28e4e4f821e0c9a722c2e11c891e667408293095e04a427487989c9b0c141728e4d1c9e1ba2746c68910693a2e2d186e49d13081411a4e87840a095a742c2050b9d3a0e07882ca9d0325d473fc6a719fd39f60d4828c9223177c4884e7b8cfa1b0a733c28105ea399a73cc52d0d5219a2721c6131c8539de2d584ba9cbf19d42f08e5e9ceb177c4dc4e738d361c02738c05f003139be34e85649cdb0c04735c26506510f6619e83d89cd3181c67d4d238bbe348a3ccc7991445399e3f8871b1b1e))) (q (ReplayFast.packedGroup 6 0x2840bd4fa18a9a3c2c0db4d598c3635627c3c2731eff17ac31c4f778c1e099c2f586350462159c0d38f769efb08340e881a49eef176433985389eeb0ed40428f538bee0fb27a6c79b05993d2e2f38ddd0c9e1ba278cc6d11e993c5e34d86fe9e27183c10282670bd6094c68d8230850708241414ef9840a17ac2e74ef1890a11841bac39b06e9385e1d684d51c2d1bb637686eb0b66193c37f4ee785b23b9a777c27f05b23bc2775c6770f3e1e746d687890a721adc1464ee784fe07fc162879f0ef2088412e83249dcb14947bf458f8b1e3baa76bc67b1ddd35ee3338d7a9d7f04e47da407983b601e2732c6cd1cc90ce601883389043175441043c387260f0a1edc0a707b52c8e0668b229d7b02bc7c3475589fa1d5275ccf171325339627e8ce49cf703a47724e318d0638c23d1c4f70f4520fe140883e8b070e142c14db1805a36c2736c0ad1f5139a60568f7483df02b40f74363871a0d8a0d5c0e70355399e0538eb8898b13ac2624e6389ee399a170c2e11cd938ce3508e7a9c571c2473141978a52065a54fc6a3153d11a60fb84688a8b0e6c2a2450183ee14023a5c3a50e9510261cd84089c1f0e847bb4df783e63e82124c3bb0491365e2da8f529073181441c422b83ea08aa488c5d3122117ce33d85f29adb0bac6b64d1d89fe39a268cc6831c1d20ae347882a8efb02ac1308f4b0ef90c5e18b8f1899f30e547194337872e0cda32cc5b70cb1306e1ca8d1c982b186c050825a907f07fc17b82c48203021429583b5107e0fb42e78101069a365a609c2671d110bc617886ec982313cc25f4837860a20da607c6a519fd300e1778d748b0b161433d880e970b16146da4a9f8a2a3b5a424c1f5036d122e24580de8f4f0e5c203837a88d30e847d1445b88b611a433447378c363ada395cf130939160e23883f506c1156e01280e70e45153e33d8548849f0844127806a8a8b157c1bb416b818210340b58df68a87186c20b45018a8606ea1e1c1ed044f03b43914005803e1ebc39180050681018e1138be500c6303c1c08c11071a306c1c48c13007a0dfc2808b85022a305c1e983c30a8a0fc42058baf00ae023e70e8ebf011d15160188053087e3d9c2bf83368a03089c0888be4880734640c543db87a63ae2113c063181e0e2c60a838118220e3460d838918260dfc07783c31a0e07cc0fc83db1832100c11385910b0610fc19b811f0816305c2668baf0962051c472830d04a1089e1bf8063181e0e24609838d18360e04608838b182a0f0c1ed8c191e56117c2368c17096215141f8840b044e2ebc39f81470f4e14022a2c37f00c6303c1c48c13071a306c1c08c11071630541e183db1832117c60b84b101de3e242018f2b1f0210fc2f48ef90dda28145048707140d120e18681788807018c607838d18360e0460883c31a0e07e419643db880e120c77384ac8787018c607838918260324065832c844f018c607838118220e24609803d08160f0c02d8bae833b38ac2c941938b66170c118406380c630441c28fc680df1e0c3ae406d8c620cb2031cfc906fe018c19982270e96102454f8a9d032608342e7406386fe0ccc113874b081200c454f8a9d00da2e14031801880db0dfc113806d17ca06745fd803d0086016403783c500ee1cbc395876d1b8a0f0c68e854f0abe2ff40ca81c687870fc4203840b18323f4c5d7406f80da2f9402c8227033a2fec018803d00de0fc4203840b18322ebc0a3808d0e6e36ec03a821b18060cd60fc8cf880df0ccc1bf8359044e01bc68e4193844e0dfc1ed8403066a0cdc037c575087101b6113833300620dfc54f8a9d02222e142318c150726306c204874b0ab6116c0c9801900de01b42e7419386660dfc1ac85330d06089c60a839318361d2c204819d17f62a7c54e8015032619a40d185cf080638cc1e184c70925064e0c985448ab70dfc1998227153a2a7c2318c150726306c3a5840900620f6c2ad47658d063eb22adc5cf00da156610680188a8b00f4021837f0ab63dec1bb854507e2102c6018baf043606b43b28ebc8813156420483768a8b18c4424445787e20dda0cec19d044f3f3c609419d9f960dfc1998545153e2a74113819d08060d5c2168fc903ee3f342cb419d86fe38cc68e844b0d5206747be8fd6833b0dfc7198d1d0d52089c199854500622a7c54e83db1f9a306c1c98c1508ae067400c4fcd866600c42ac85cf03360062113c37f066615141138fcd1faa082c11a80cb03ea00422a2c3e10a8a0d627ebc46309253f561bf8e331a3a1aa42258463182a124c1c98f7d18360d5c77a4fcd844e2e1401e8a9f153a0fc420484070816100c2e78c19175e01b45f281471f9a3ae27e9c14701193f466e2808e844f0ccc1bf8a9f153a3f3c60980c507c60d647bb86830a8a10ec204840300c6089a7e7c38f1f8d3f361e28fcb86660dfc7bb8fc998360e4c7e3c46318293df61bf83331efa3ddc60a839318353f167a587569f871034060843a9f8317a42e7429f85020a7c6d582c49f7f1a946ee4fbd8b5e16a43e5881107fe188c2a94fbb8c320c6437f4fb981fe34ca247c52f0a5a198c32d848f1f6f0e5c1bb4fb581521ce4048464385de353a12cc04f0959094612c85c304a1190632186410b613ece375867912a533ee3858a228eab33943aa885d19f53ec6228850709913ebe28787008fc7) (q (ReplayFast.packedGroup 6 0x423c6b782cc82ab190c3838e43031a23bc0878a0701e2398c701819102fe1bc48318cfb21120bdc3468281052626f41d684c30c8e11144fa8eed124a09cc2f584f310b2215442d8dad0f361d4c418906902aa07f43068089046209540d385391a0513ce2f5827321021be44f185fb0c063e1c31a8a1d086213ca776c2f705021b440ff85e320ce0b344f1879f1006180c50e8e930afa13ce2bf8052821f190c3838e43031a23bc3788cfb21120bdc140844d09be13cc848810f20d63fec7768cd0821f05fc17b82810776043c26789f501de0b342d48754a0d717ac139906901de133c2e685c120d541a62f58273050241a2848c9251dde2552279c4df0d1a13cc15a89549c87190c3788cfb211241d2279c79d1b1e1e4442e829d1a3a03444f18ce313e910f684084f30879246606889189adf17a43cf8d8f0b4e204442e89f521021be44f184eb0c1a10b46b78e42a11f17a430389e3085a1532834c2cd03fa08d42a690691b6914e6304903d0c6a159c50a866f0bb614e2846c0a1061a099430d8e86a117137c68b4e43885a0ec43068e43082628741ad882a8b4f363c42e87a10e36111427786f90b4e130a844c70705de42241758924a1131c1c17782d7050220fc3ce878912aa0ad4338828e9d7711b475d50878ada20e2842c3730931358e3068d62a107179c6da50818c0e13cc37c507f8c0e13e437c507d840a095283dc5b90b8218d283cc6a90c2a158a83bc57d0d5218241b58560a0eb09b4196507381f2026c0bd4fd980fe0edc1f54e9b856a3a6a79cc3bb09913bee30a8efa95b70a0436780f11faa3f6479c400f8a4e14a40078adaa0e31d5c0c2506f831a0cb2630c50b07763184803506d8bd618d2412c5e905d609cc4128634a0d708d47c3863520d30e947924d879b0e0b12833c6071a3a413c42c506585ba395c6c3cd870dc940f6304903ca0c722ac38388a8a057170412a4101a0560402412c27309c202146a98f75104a41861038500a0bf1e24146500989c2402282ec2e31c95362e30c8d8a86db0db419d4cfba0a633ec515505b8bfe181c4ef5059805a00ac0ba4b3585de1ba21efc52b07bd061e0c39057074a2cd20c3c04d012a386a007c00f030d39de4258845106a1f9c73b41878eba06160c28039030d3b963028ee4a0a317942ba8db49ac710b46b14e8ba0a2267a38cc79b0e323a2c162505784a207cc70d503d8bca40f282ac3a50875414e357870d1cb5414638389a09e733ce41664ffb9ff607fc492504f8da207fc7e6c3ab1f993b362758ecca09b16bc2d58cf710611c0e30b85170e053f5617a828101e23f52825c5dd0e5141261368df2a08f09cc6f94de39bc60882822c25d06553b4e3c582909abf0be4777454d84da357a1efc26d0c1e18e41ef83dd0a9a3b4c7d050418bba41026acc0a10c363564821c5cd04ad410613f82d91dde06a4775503f999a200281ec5750c6940ee0c68da2a0731a9c380c6ff0e02185c28d503785d609cc1944ce18a1a3e8a570cae101ad043e671810f19c140d62e18234a067107c20050318bca33ba268c4eb09a10d361a6833a9b0707446c1502f8bd608d2816c265046a3adc7434fe38a4a3f8a815c5c31aa53a461718e90a053180c2ab502789de2382812c56f141d3ec61da8fb0a04713847ba4fc7840a09947e345498a92014a05ec0bd01454086353830b1bb9407e4de89e30842288a80cd019128140761428018a03717c4102860f04ce18e431a82350b0e3c9268bc0fd1a2d3dde1028f76a03325442108944a02f143c7665015877614342664d178a12345a324c79b0c92336208cc4c902321342809cfb10b82351a808c50b1ed5403e0508250a00313f44f64dd38da21e6c800455999aa156426749d793ae13f46e949d793ae2382806c6d70c1e343a21ec43d19ad402e805900d09fe13dc4ec500d941213d44f2500b91e2239427988de9df3183c77c5009810a049a6adc6d50c32356a283c6a50a0e1c02803c50b0df9401628a8700a007194c3744d478a0e351a800c6491065156622a85590b9d3f3e2f4842d1f9d3ffe1338ffd840a354a7fdc1fd1ff3099c6a94e858a2e3daa189c3131c311c162fa8e951d090c6635286190a2a0c643824ff78aea1182746c5251d1919262d6864905893fd61dd84cc9fe719542674ff18c36106229fc53f0bf13a6634c8e989fdf1a742b04fed8bde153a7f5c3ab10051dbe3b7875c9fd300bc018856487af0eb41eb4dbd9b7a108a6e3cdc703053ea634a8525075e13b41af8fa90e513f5e2928fd69fcf0cf41d4807307d93df61428f7c9bcb005c6f24559842215627f2c5250c0a200a7f1c6050e393f8606c81789fbf005c1a68fa09fbb13042d782c89fb7186c1dd85ce9fb31e7426085ab10693f5e34a88349fab1b443f587f1106a363c2d682cc9fa701f409341a5841a074c0d24fcf87620faa686c5e91a19021e06180869f9b178c4014fcb97862fc40a68c6297932f245fa814d18d53f267e48c1902762eba7e4c13702662f5a784c3af0985211e784884705a928fe2b78a3e98c319742684c178aee1a742b14bd597aa31840998c1686e300c41b880189f8f075476f4fb58ada28c20bec02d005605f26c1c2531b06096a2a4cfa100a20e840db85488447175c1114fad9a760faa772c6990a4a0d7c772882705363ea63ee847e9f47) (ReplayFast.packedGroup 6 0x185449181ff04da1b442f183ab17a21ca45098525207a286a2f3c6070c0a0b265148ffb14350926104899d0c2a248c0ff826d0f42213c1dd8df31376178c41e85e50bce284c513867305ba1b94269844d214e133c1248a2901de0b24476483d8c2a248c3d088071b6a392c106821112a60eec104899d03fe229c13f8eef05b20b2c0778c61107a28a428682f911d9392e2b389231fb614ac70cca131b1b3a3c4a94615900e17ac10286151fb614ac74a8a13144e33f61758f768c2b183c7c38d6f074a159c10285eb04da204c45389e11906403430a852f0a6214ac50d8599107207dc0f989f3046609540828eb699073c94175823497a3148c2ed83ab0e511aae1798702853f0a7c2fac20907be267214fc953041226745e8829f144e1bb47a58cfd1b2628845098593143615a47738c831246346c2fa8e970c9e1bfc2e186aa853f2f44104899d12a609fc36882db0cea329c49181ff1dde1e7473f8cff1b3625dc34286a50e0a0a7c4f98a0501a23c7a653c26506492f460e08bd1124631be10287c697a3254c104899d1dde1e7416c827f0da23b9c5098cfd144e19d473f897719fe1a9438289f3140a366c2878eff11d908261048d5c8ba307dc0dc42098412040c50242e98ba21a94859420f97a204cc6044209841e26ec1748a291c9a289c18288a701fe0b8c16780190412329c7ef8c6e994f1a0c637420f85d228a41828e4d144e1354171820f022a329c104892305be254a174c2e909ee03ec47642e985c60c04104892305d2289c2f080ff01de229c16780191c32195c4a98c6f05be19d47ef8e17137531be50982cf041e08244918953037a0b7c0d48c6e85d30ba46a74d298c0a34a26a2cd931435083e67a88ed041e28a417d8e9112ed083e107865f1a89083e179820f1c2135de07d8e9c99eb03ec6ae4c11875e3042670c34f1f4120de30588368f8f18646c647058d4a1a8c4f98f2f1435082617382088dcf0c0c67a4209860208243738a270bea35da373c20905a6392c5148e2b0bd609cc08583288ba313ac27a8f6b13c1165607e84ce8aaf0be427f86f888ab0b141efc6d50da20bcc6c98455090a286c27588ed0a1e1c1428b8a0513e627842228e7f12ee0a04772866b07be289c33a895287bf18141af8695088a0ebc29286d11d2e248c0ff83df0e4e3ea4695829b0aad0f7e74b89230ba217742eb85e30dce284c51083df1375141e302835f0a4a1c9c66c8d2b0f8e3c0c41c448585ea39fc4bb445585e6366a1b5c67505b609fc17989bb0bbe115437284d31f12113426785b90b9a17041b58a290a1e1bfc47686a721750dae1798e2b04da36d42a6836b04ad1156179884d108a115451482f905ee23b44bb818d19c2278430383ab0bbe1b447159037124607fc8278fe30a46286c7fb8a1288ab21343e5884b08aa1214476850f09be132a242c2f30a0e27cc30c82f512ee40842ca8a2109d6142c4f083ab0c0210841ff835b06be121450d445585e6141c4f986d10886197422a8fd720223ebc50d8ef111da42ee17a8976812f10bc04b50b98ad620e2698c44501e2130a609c5eb182504161da81051a611d7e07580b70ebd42de18483269ad735ac15c50b583fe205a164c2f9059142ce27889f2a1631a4c37c47d381fa1f4a857c6cd050233dc6935007a00e2812856c4f11a6d3ebe1888fae9bbb0c3c6ee4eff81c23bfa802c029004e401251bc56d0ad228da6d3c67b0d36369a855c4e119c542a61cc8378a14f0eec28584c8a14b0d2c8114ff985d63fe2817c273205d3c4e1758f12a147047c2355039861640e26d7c5eb1b5d019e0338106a1431134759c0fd1d65427e07e8cd0a13b1a84361509b8ace3a3a702c6830d3e129c70250998bca0ec41ab842d09ce0f92249c44b094e124a84bc413082e028428e400d8e8a1db4006509580ae022a33cc6790dcd424e1d8842d07c912066f5852b1c62120468c48198bee08241738819010a0d5c0d98d3b07d9417e72f82df0352417c4254e47841e391a848c44509da335a674c44d049114de2ee83b1085a3f3c306853700e633a2000c36700021c92847c4ed0c7942262758ee4a0ff0eb44014fdf8bde3f7a7edc6d71fb5343636b8d0ca0531a4483f4e3f89c238fa7e3c3071f8d401634790288e0b1a9480246d38da61c12747c5dd1d1d4216175906b84ca0cb2834c18d0fdd08e61328238900b177474781a91009419e3238f18a0cb15d46b04a358ad628d27f5cfeb1b413fee3518cfe9cbb39743934e6b85d639aa7f5c60b19fe0c3c1368db50a9a1a8c82b836b874a3f0a13cc5e50aea1aa43048e930c6a18cc2b0827906d610ea3f7c30d0fdd20961d1843a85e317d417847f184e620922d6c7eb0fe220d46c785ad05953e8e2f090649eeb0b644984f2385ea0b32412cd530b862092080c6d709c20402787c2eb03660aba54fc311153d2b6e17a8ada9ddb1aa48424e8186660d622fdc79b1a8217ea721c6831e1d35be2f5860f1e45343e0c6830d0a263e8a3bfc77f04bd185636b852d0c2a343a29bc63707ca159c29b4b6f86ae3dd21ecc07307b120c626f8f8886cf039c5b7433b86ce0cea2fdce81098514e636b8d331fb513ce2ef8fea89a319bc14082b503523bbc16c905f0f39055622184d0821f190c383908905ee1bc4346828119f6390c0c688ef021e281c07881551ff6)))) (q (q (ReplayFast.packedGroup 6 0x1a54694400f801e2814104899d05d223b41b58105144e138c17885ed1246284c0a9895304fe19dc164ceef053f06a43ce81578f120a420a9c2d705b23eca082c00f140a137c0078a05059203bc17488ed06d604143a98209133a2294451829f124620743ce879112a609fc19f8e7f0c3210144bb8d4713c227cc07084fb01a21a6414e815302ae0acc15880a90f2a33fc187837f06ba1a8c1bd8c1c867f0b240778209133a0ba4476836b053e248c40e8d8f12a619d413f885d0f3a1e443cf8dad0bc2003c50281050ea622944518a291c5609b423f89771a3a1a4c4f08ce31be627cc4dd80d109fa339414e81570df202a407482b107be1e54509833f19b511fe1368307064a043419544558d1e1be2202d0a70cba401a164c953001e281422a82e911da0dac104899d053e248c0ff8eef0f3e363c7c484eb10ba003c50283b51376177c1dd89e1075208244ce86d10bce13cc32085250df20b2214fc40505d60c3c14f4455801e3e4c5024405880a28a21b5c209133a0be42428a2885d3254c0078a0501fa08244ce82e9144e422c4f9909f09be3e241b590150a1e2784514840512460f5e777831799ba40a2174c4e309ba0bbc2dc8ff30dd509261868e6a801f003c3218a2681eb14b435483730c263bb4334856501b23c42079c07f07d9003e00780f309aa1552079c0f311da003c17580f507ae28a207ac311053d03ce104899d12a60b6c13f81050e3603c40798845199a3a0c32282c70b5e28a417982e9097d03ce104899d01e2003c4a982db0cea041438d86e50b42177c2e984bf1376288427a85da801f11fc104899d0a6e25dc140892304920c5c4dd82dd03fe139c00782cb1b1e21442fa400f88fe08244ce853712ee0a0449184c1144209242f082dd03fe229445180f301e203d4476818d0622003c25d8a1b08aa0ebc25b89e10a2e1aac65e44558bfa08244ce86d110061e7c22a44bb8622041438d86a3153e3a1425d89f288ff14dc4bb89230982288412485e1041226740ff847f01e212d425988ed06223514104899d05021b4429285fd0d2e1b7477b447f8412267429b89771246130451082490bc20b740ff8da10412267414082cb0f3a1e4408287dd0ea61c6c45288a309d618fc4f085170a2223b44f982f5088a1a646b280d11afe0a7423f815302ae077c6ce838501521e5231fc3af0c02419c2614537924639fc12444c1841226740ff82dd049240844bb828109820b146c788510a6e17d672f89528a6f0924104899d204225dc14084c103fe0b74162879d0da21b743828cfe898317d4124c209133a28a41248a2109820bcc17c903b11d9130626084d513761b742698249144228a42f08209133a0b7429b8eef12a514de104899d03fe1e7c6c7885d0a6e27841d786070c2b190484045378ef236b42f48209133a07fc84c8537142513061248a21145208244ce81050e36185460889e109820eb482489ba8983178416e81ff098212fc31f864b0dee361a30aca290bc208244ce82dd03fe1b444a9827f0cea397c6c3884d0de61bdc37a8e770c8e12e440145dba08e27822aacd6d137512ee84889e0862f08244ce831705ba176c491431789aa0eb4082871b0412267418b88ed01e2155218bc4d5097618542228316897713541d681050e3618fc76684ba862f041438d8209133a42444f086ab062e3a9c4bb45db8bb623b426a81050e36178c4f090910c2b0c644f945e386221c0a2edc3ad020a1c6c104899d01e233c451384d50aab42b425f89f309d613d435286fd13c114e6296852b0b31101645383d7140a38ac17587f10bd608146098d6f0a9a01f404083a50a7210ea1ebce2b0bd604143e282eb1ffe304c2a689bb00e6107c2ef84d507ad0f7e301905114350f764268dad1d1d0d3616e883e84931c245144105841226740828643144e38ac514824905ba248c16b826505db0c3c19242498c86289c0828e2b145209244918205061e1f1c0e0834d05da041451088130f4208244ce83df19fe364c162864f0d0a286c68185a90aaa1fa42b38edb142509263d082ed041226740ff82c5069a25dc41f8248869b04143218a271cfe38ac51442ed8412267413f895284930f7c5144105909e08244ce826d020a28141248a130bca15346da83a51afa289c1768923040a254c13f82db0cea0d342d186e509aa3fe44dd434d840a1e84104899d1d0623b48468d6d19050bb60828a050492284c6be8a2704da40f450d89530412267416e81ff0a4a1e8442786d104fe397c33a8eef05960f7c2598a290d1e209a124c26d0c1e201c1a685b90b9a15346da83a50492289c30a892305e20bb474b8cf307ba08c42a08f25080a0952124c807049233f44914249869a0ea40828a0504da213c104899d04920b742f385db13c237cc4dd434d820a28144278807041226741a689bb0bc6248c30a8a2705ba176a30ad0830ace36322edc5db0ce6135437245e3869a26ec2ed8105140a183c42788070da6289c7bb867309aa38921a6c105140a09b4104899d1be627841d785e7049235b449142498a461b440ff904a820b201c30a89230bc626ec2f48db50ace38642f189bb0bd236d42b383b5049227842f3826d0c1e216c4098209133a229c295903d1a1a286c106883913e6351c2288a290d1e20ac2ab835b11da0d3408245e3849227842f38209133a) (q (ReplayFast.packedGroup 6 0x176e0f985da8db709b432d86530d821df418387c706551aae2b5800e856322dc095812d14dd06e636d82b105e606e435581c10e521bf43f846ab85620bcc0dc88b10d56075c6f748b185620bcc0dc87290dfa2c42355c52b05621b6c48188f905e606e448688cb116224bc35588c2925f06e415882f31162171c2da892e921b0ac417981b90b8e16d4458890d125f09941758230921b06e415882f312061b6c17a88b1127e14ac47c86ab121923e64d182f511f1240e15882f30b8e199470848fd8b7a171c476c02b005e096a458c5bd0b8e14b46818eb104a51ca62de85c70a5614b43be825304da1ca2355c1a90dfa1aaa3f8cb37052a2c42355cae915fa0a543be8ae4856716f42da86390192163a158c6db0a5614b415882b30d560c6c13686fd11611aae159826d063b196c295852d0ca61aac36041d78a5a14c40f881d6856706e4159830d11d90ace3f885c70b7a0ac40dc865b0b6a194c159825704aa0c7437e877d15221b0431a8ae311fa04b40998ac31eb62aba47ec8fd0e1a23ea159c1b9056623b637e88ec85670ac415987f10b8e16f46ed82d7037214ac180895b127e240c4ac88cb050217840ff86731b0e134c382894b01e2036c497495b85d60ac23f8c2b30fe2257a45bca95027e29ca159c8b7056206e4295853105c60bac4d181bd121a06a45748aef056a1bf418689a905661df45728299152e37fc070492f9ebe2aec126895a91db16f42e382530efa2d6245bc6fd0a560ac41758a05142d0ace4d582b28dfb196c2da86530ace36d436086fc9163164c5ac4885850221ce0ff8d869083333442047f185de0ac23bec52d0a6207cc0eb42b38cb614ac2da86530d8236d44d48a39125e1bf44f042b191621fc459d8957165221cc0dc852d0a620ac415988b71606075c12682411a0607cc53f8b1515da2d544428a9d0efa2ae40308a5b0436015c77e477d8a56016c09f877d0ad20c3447c48b796520acc0dc8299153a221606d812902ce05740b78ab9159e29fc05488759b8e3d8a439c02d005e289a3f8c52b0b6a1fc4009887519a622dc16f82db10e622123f8c1b90b7a171c2da852d0a6214bc3f888ed1b2e099451a823093570ad459b48ed8cca390447689ab1eea257a4adcab315260a6455a492984ca0952458c52d0fe2290c51488b10a5a24a42958a310a6206f46f0895a916314b445881b90b7a171c2da85310a5e09941188235146b340c7388254945314b43328e4113320b6c4ad4a27953a0a645814a1b94362d9a509ca1315a91bf637e852b0a5a003c51a8a3c944314ac2978f3294372ddc2a88b0894272b1c2a88ae28f8b1f1457148738b8e19942da82d5022221ca403c5c70cca201a502c9e1124d1b6e4bd81b98db606e43298c0293e71dec11249e19d1e40fc77749bb874e26760fc85388de714ac29886f292ef003c2b58a1e92a72bd452883cf15e124c652f83d116b9248e5648219159d23b654782df05ba24fa453ca5b167e0f3c5a2472d8e5a28aa452ca4f1592086c5624873846e21cc7dc484f958a2b2c1458ace907b0e9c29c48079f720b52027c04f009a14e23e3cf5d109d06e67ae86db0cb619943e3826d03720c7441e41b98db609b445281b90b8e14ac2da82ff0462257c40389aa914b1f1c7ae86db0cb6199441e87c70372171c2da831d0462249c4ab82df0236228e5768b150436296a427c65b0cca20f615485bd0a5616d429686390c6a0e9406481f30b1e1662415cb1f15f2086c533480f83ca07a457347c78db6179e1838da283731b6c29585310bce07d413381b88bcf203c36d85bd0b6a1f1c0fb85e6904f196c32986c2901f194c79b880e83f707340fd481d87c60d623eec52d0a5e12241bc47c78b7a16d431a42ab8cb6199415582411d691f167a18ac48f43046c0848e0c8db7194c51286db0ace1f1236dc52b0a621f743d08b370db63a540de8afd05160bbc5aa46db8f422cdc3ee86db0cb6199429583070552346c57e87c705160bac5aa48078f8e24c416c8aec8fbb1b6c2da86530fb91fc62da90028fbb2cd44af47c7947606a449846db8db61e863d0852d0a56164c332863f1bfe375c06e46db8db61f1c3ee85a68fd300740f287948fbb3d7469986531a3e117c231870516fa1cb4079c5c50b6a03ca3e3ca250ca61f1640786fc8e0b14c429787048f43196c332830705550a3613f82db05191e46295852d0ea7013c02685968e53164c32d86530d551bf629686fc8e0b3c6c66a47038226048470646fd8dfa15bc2b48a408dfb14ac2968fb5147108a6295853104521bce0fa81b88dd70a8c12b46d395f214d45b046ab8d860e9c67346478cb6191632986c51e76003a31fc65b0a5614b4329859303e618fa320c3a70b2d18fe71085968beb14ac296804d0866165a2f6c3070655130630784c08bcf18e42edc3a50a71170e2dd85c30c69169e67d8a288b4333ec00745558746369229bc4a70d7d13d680e8cea89e7114478244e38c221a8c7f444dd8af63fba260c5eb04ce367c31c8089206512fe4f884ef140512ee705808c87ab0f541e58802896f1a8441744858532072223fc0311f550db61d8834b06d910160778d0e87bf04b45ec436b889a137c85342cd89de11142d385fb059a0d7642a85a90df10cfe2228f0885e30ec47f842e9872e0de2104c30f1b45054e66e881c820b) (ReplayFast.packedGroup 6 0x118c56c838501262a5423a855b01ce076424f81bb0d5e2b1429c81e715c5024e3b68a4f014e006c044852b0a6200b43818e0d1b2e3d6c0de83c305262b14571845d0dd62b2456381e30389023e04482ad0a5614b4298852f0126023c56a803118360e541ac83c5022e2074203842f149e2b7c0d58e1d1cce0534394872f152a35a43ee8ad90e06036c6cb81bd1596014c149884f01da076415c41178a5614bc1ca8359078a14b460d8031011216f42e28ad708323cd456c838f022e018439a8ab0822f17142da846707d5023e156852b0a5e045c1ce881d06b20f14318808f14c118c640e8089021206ae0188e0c822f0ab404484268127022415681170c62109c295852f073a0d641e2808f103a024c52a810901562074526873f149604fc7b987390e8a06aa39fc0890f8d1cf63b8873c8127042440e8089149a1cc402d80930e721d140d587c714951cc60a2831f14b906ae06681ab08c6299222ec52b0a5a1172113c385044d18c6295852f15ae0e7440e8359149e0f14047c057014e023a22ec63119cd0f0e01183c31595045e15681170e7e2b7422e8731128714ac29783a109ce0d6239fc73f05591f3e16e86e48e7f022420f84278236047c39f411786b6022420f8383055a134c213811702361cfe2e2852b0b6a14bc1f5835900961e8208bcab1022e02b4527805707a236f403b411789a617142de8089083e105c2da8653022e1bbc4f181170ad31b8c567442789a6198c2e280ef099e016c1ad85bd0112107c20b8383015a14ac29787cf078a0d6402583a1128639a439f87d7084e276426a852b0b6a14b432987030dde1e844f489eb0ad22b8a4a1c52f0a560f141ac804b12861c0c3d08ace9287134c33185c501de133c2e386650b6a194c16b82d50dde250c4c780f113b5250e26a898b05b6250a3e7c383015a016c2118fd10f9d252e31c859292631ae40074735815a02242de85c50a5a306c27483f10832108c24687cf05621cd2481c5bd0a5616d42968593133a18e240ec52b0a5e0e7440e41b98372196c331852d183612645bc48fd96da23f42388473154523f65b48477154d237601680608e632b8c56c865b0ca61cc2458c3990fb91fc623a8b228f4f26cc4c480f111b91cc635f82bd8d6a003a156c7f1057a11b41568b5f0e6212345ad83850f4e0454092811f02462af459f8ad314be03ac4ac8f570e5e21863f0849c8f4f0ab44584731855a23f2252c65b0cc600b40188494855b12940178b05057a1fc42438aa10cb6199459582ad053221da252c2bd0fe2121c550873116c2129469980f30f4e2b4c08d811d0f42297c6cb8b3f1f86252c498890e8f4f34cc15e87f1090e2a8423689ab0f4e2af44308a5f015e2c8a430c2bd0fe2121c55080e308da26ac3988d330f4e2af406680d50e8e1cec07984a51e6a2d6c02f8a831cda3ab47a88b5c8f4f044c08880f9167e297c6cb894b117d17d60578f68862b25fc00742bd857a037418a89031d6a0af406e8aa10e6217d43828cd5022604440848b3f14be2b4c4ac89ab1b2e21822fac7f11e6a2d6c18a8b05057a16f42e285c70a5a146c2fa802b082e22742a88b651e4e18c46ed45f5857a037455087311a6603cc3f8851b1e6a0c545828b610cb6194c59582990f4e3cac1d186c10bea163c22047a78b7a171420b805f1262259218ac2bd01ba2a843f8802f0f4e0c54481c2bd01ba23f655087311163198c329846a8e63045439847a78a6214bc3828f1b0e63047c55e8ad31356256a18ac0dd0a3a196c329831500a207cc36084ac857b1fc42e285c70a5614c415e802d02be1cc406f81711a662b4c55e8293150601c4090807d167e06f45788b2b01d239ec0f2828b1ad50af655087a7057a2af23d3c7f101f205b447e8d32857b1fc42e3866501de0af408d811d02c2058c59f82d516ae0b0443e8e0c857b03bc09487f10cc6171c33285310a5e194c56980e312b622c40908b3f05aa281415e8b5d030611ac3ab8f351b8a2d6c7368a83005639c215ecf6901c61fc429687a716b6060c591875b08ea35a45af8f2b0d5e2cac14980e30a5a0a644818b05057a340c1458af0940b14b405b80b501522d7458b8a830f4e00ac0b98b5b066a2d5c1218b6505822c142a8899891632b4c3f88a5f015e3da45958297116205cc5ab495b81c6256a4d5c12b02662af44d18a8292ff14ac2968f4492bf196c331851f0a3205c424a47f18b8a257c5b18b610fe22af42588663099214ac298897f037a2bc44ff89490352246a4bfc7f1157a26ac52f8b63042e365c08e8ad3026225fc7a449ab96c6257c5b087f1157a12c42e28663099216d43298121167e1bbc3718a068fe31fc40888a5e8fe3268c5418b6302122b4c09d87f11b8a41c24d4c0e30305268e0158f5e85d314b429782e892bf257c08f8ad292bf257c4bfc0e91655257e5b18115157a04c44adc12502462cfc52f8f4912b3085c4a5c21f043a2bc43798b16927f0aac0eb492f8436243602c80b100e9240e295852d03b207b40f48b65162e18c41d2859691f3057c07048cb8d5625fa461c1f9018e14ac29685390b1e339a45bc1090f8d22c65418057015e04a47e280e90252332a3f8c0570a5a14bc0f78f9116ba0fc41fe8fb716b51f1e0168e0c8e5303e469946eb8b7a171c375877c8dfb02a405a8a788db71b6c2da8db50a9a))) (q (q (ReplayFast.packedGroup 6 0x90c5368a5307d62984197855100de292c4d18a4d019a04ac06c836508363d0206cc3eb14c2014419e85c508ee11d45348a65081a0e8c22f8f6680df02bc03080a9149200ac7af8061015e06e40548a490486294c7a7835914da0fac53085510b8e19942968a4d00de296c16a89990582091452e406f80de018405781b9015229241218a531e9e0d6453683eb14c21544028822914a214d418d8a4d0a5614b452e812f013623ca030c06100be0d9a030c531037214ac11580a900a2196c329835900be2a4453a853508062a1420581af1512109c01781d704822a0403088dd14e21b1453d8425025e1aec4f388f506be03644fc406195022a24542817f0cb6198c2958a6f092a11d409a88e300c205d2213c0a900be06bc5448403150a01440dc8359152214c4295822b14ea14d432d852d0ca629dc2a884270d7e28b2213c3590d6a2a42212ca891522196c295852d0ca61b1453d86bb145906be054805f08062a1402881b906b22a44298852b045629d429a852d035e29bc49f8a770aa20aac53d829912f906be1d180510152017c2018a85065e06e41ac8a910a6214ac1158a750a6a00f4052802d00a629ec0f88a770aa206543d98344832b065401e803b0ee21d9c3fd81c9035e0ad42b8440b80a202a402f8403150a0cbc0dc8359152214c4295822b14ea14d401e80a507e2102c01684250746014c1a281f10f5629dc3db8362884b017c29881b90a5608ac0548a750806102c01683f1150a0d64548803d014a10942138a77086307c4029442780a20cbc29a83630f721eb41a24425886202a402f81b906b2127c548440b87e202a454280a903720d6454880a914de01440dc803b127e29dc1b185510f7e1dc47608a7a84bf00e401e825e880702a40dc805f00a20d6454885310a5608ac53a8535072e0d8420381230062014419e86630ca6100c3ee846a88072a340bf852b14de04dc1558a7b03ae29dc14c88d100c205da1f5c40b06c10e0e349828105990d86296852f1f6d0d661d2845c84bf097c06a42fd85820bf2156c74901a5097e3a387bd06c106e637e85db00bf00ac02f8d3282c714ac29881d903c606ec57c4051855a118c15680511286191a047c52b0a622c941158dde80df00b46994051811e0ab4295852d0a5e191c1d08359078a3cdc037881d0222020c02881b90a72165c683802d0056008401786af0c3a17441b3816316e62bdc5b48a8916160e0c00e83f90849058e41d8abf16ce1fc4552406f8c8e14bc156852b1e6e0e841ac808f0b8a16d41f5842708ba176c037825f163a2b9c07584030efa058c0ed8afe82c70e8422e8b1d0a5a1df42478aff1e7a2a6401384e902c62c62201c2ad074216d4295852f06b217141f5845d011e176c1e285311eba006402a840300ed097e037808f0c8e0ab41d085b50a5614bc1ac85c507d611742ed83c50a62097c016801900aa01dc6dd875908d2062a12fc2ad0c8e0e84295852f06b23cdc2da85c507d6156c037808f08ba176c21383c50a5a3cf42e884e904be2bdc10d807b8efe01ea2adc45d101e078c574425f9e7e097c10d8a9702c62bca12fc40300f501be0478647055a0e842da852b0a5e0d642e283eb08ba176c79b84270a5a299452a8a5101d6078c0378f3d149613a40128a6102c70e142ad406f855a0e8422e8a551e6e29440f1808f01d6176c213802d02c61c0c52d8219031601bc12f4163811e03ac15683a108ba176c296816314c200a41c28794891f14bc298802d00323d6c06d80df1c1a02740b8848e812704ac04945db816a02bc52a45d181d6038c553455b88ea1c9224fc65b0ca625fc35f800e892300a40138b0680a3014402481b888d303ac0748b2e884f007400d8a5086cf02dc7ac422796f63d845b841b98a5616d429783591fb234ca049c0cd06cd023e04782ad012629cc0dc8427103a293c00d852b0a5e0e741ac83c514422b74296845d159202c4234846315b2268c5588f550e5e1ccc3fb84d709622b7c2068c1b15aa00a479b8ac503c6089c56544698a5614c410b85d1114906e621384630371109e32d865315c62b2c36082b98d6e003a0dcc3a1104e240a049c2ad08c6024a0b1c40b1835045e384897881270ab40498647022e14bc29583a106b2194c0848cd108ba196c29686c30b26176c216852d1836047432d818d064a3774183851f01b6124447e81b9155625a45998299161d045e1d085c50a5616d4297835909ce045a049c5bd0b6a0fc415c839d0192118c0b18093005610fc13b863482c70ae4231852d07e2306c0b18a850a5a1e84252889d06be224a0b1c0c9073a00ac02981d90a5a0fc4295852f06b210fc2c784691346334422e881d183606341f8865b014601546ee895f02c629a457d8b2104363bf21e1c02b04ed0ae623182b8857b196c32986c08573196c32982b90c8e1b0c48142b98742191a08bc11b07d5024e5488e09057a2a22047c2ad011e045c04941e78c660c5208bc2ad0112045c21341c58cb616f418f86fe83572ddc1fc8b7082c70fc48054117855a207404488b7055a118c29683f11836045c47e86630cb6125404488930f41045e231852d1836198c32d8495144216f42e28109099e146428d81630dfd024e29683f118362b541fc8ad70a5614bc1ce8359078a20745278e1d0e5e1f8440e8a4f014e006c1ce852b0a62) (ReplayFast.packedGroup 6 0x16ec2d988ec84d306640df826904a521e62ee8e1490e737646ea458f97d604cc5df424b849636042e742e58d020b920c7c18f0b1d214e0f48794909f03bc7c948418cd211ac19e805090770e2c1a2436184fe0d8240fc4ef140d2076253800e901f189c05c8428855b14941af8820801b3e7c1e78ed4801317c42a7400783ba003439c808b000e00241564809890e20160af80dc90030334239855a8fef0fec04847f1814e371c38f46bd8cbe1b5c2408d610d7a34623eec69d0aee19ec360464b8c960b1a13cd06504f11f3e0c690b688ab180c22a47c9874a11023e3c6cf20fd1f161828de88f7b06442c747a19da614ea279c4eb09e51dfe32f86c28ecf19cc429475f820a34d48144749874636423a2c38f0ebd100e2f08402878f1b2c1e342cd8d220b3239fc0e90315120634184808e6b19d482f44cf8842133a399c6d91c8d06e60ff81b8851b19d414647318bc21f3a394c6f119f5155e3038556812f0ec404b445389e235921b6c45306d91c961878c6e8e3f029c84a4645861e19122cbc44b0b2d1bf61838269039a0942375c20520591b1673f8fea820317bc08046478cee2012270c4e116dd19161028d8a88bb0e9c0fc8db880070f3c002872f00ee000c005845c867315042af83388c630994837462b99be069c14845db8e1222a22e8c70b001d16c6307854d04da16ec6ed4597806200b4253869f0929104e6b18df303f210b430683b11bf2104c05f8d068afb121c070446581d6060a11dc5e9084a36dc29686591bce348c232823b1a2618aa2b9c21d121915a66c080a3087e10ec034860f1f81156e09580d48aa70cbc1c083448a970e2400f80b701d21c7a29bc44b0d3e36ca1ffc5530f920ffa26ec0e90301133e1d5860107fd12f634f867d0a6d12c613281939d0e09446908192893f0b6413f81a90cee055c425449984fa0ad41e4448f81ce035223fc421131906ee1178235033606ea23bc05303f21b02234c3350d8111962f48609086a15f4319445d803e0f3c1c4867e88b31c3400744279dde06a442043cb8d4e207a1e4c6771cf907162ee81c4878f0b7c2ef852303520f2c29d83c71cbe21343bc83c910050f1e1e383d313e616c21e5c2df0bbe200440487fd0e3a1dec42582250796397a1e4c3c90449109630484dc85ff0b8c17f441b84fa0d82205c67b0a95100e17b82dd11090f0e339863c86cf1a4c857436389de18f2115c22b07d90d862918dc885d3087463642c18bbe385a158c147027e2fda155cbcb02862eaa12fcc2f1d422fca12dcf210979090634d8fba84570ec421f41d78bc221ca0e2c5230e3a1dd411041b99d1e0b646f141af805e00ac2e685c104b503661ca8e8080df05147b1405f88b21194334403b80c200ec02f811b1529017e01d806100a20cf42e285c70cca16d4329811b0222048c0908ab115ba1bbc56782d500de017c56b83e5015a0f34539856913120b040d7405f80c200ec08d85310a5601bc11581111562048456785b50ca6048c3778add00a20cf41ac87c500be29cc158805b01b21b8c55882b10a5614b447b8a2f02ea090450940d980c200e41748361080e11b47628ade80df00ec030811b159202ac02f8a7280770184028833d0cc6194c01d80b100de03648518ac8835f091456840d981b201bc0b0c65b06b2191206cc06f007602cc5968b730cb6194c361893080df196c3298161073200ec059806f01622c6c0538a8704862c24015806115ae2a942958b2d05560a644618b7701b21b0435b88ca82c300ec05380b300de2a1c015806115ae02c458d8161074e230a0b0c03b016202cc58d80a7150e090c5bb8a1b01b300ec05980b11636029c543824316122a94028833d0b8a16d41f4852b0a5a2cb4155829912fa259c29a8eb112a501be0528051067a17141d1806f01b23e042738f6681b3014406c803b0162029c53c83eb16322a641f8840d164211dc7b783d308be2c7a06cc06f0076029c05280510a560d6406c83eb14de2a441558a7b03ae29dc14c847f03ea29d429a897281b303641ac82ab03ae05845488a850aa229da06cc359074624fc06c816180560d641d1865b0cc6194c6dc86c1095a12641e1840d1d95036615580510a5614b45378a9114ee29ec14c887912fa14d46dc81f514e901be01d80b1014e01845398ac907d60d641218ac714262b8c54a865b0a5a194c56582ab0d820a6435b8980807700ec530803114960184527803900a20cf4331852d0a5e194c08f810914ce29342358f35073234cc534837900aa12c40a18eba8077292c01e803b014a014419e85c50b6a01bc236847708ea29a453280d9149202b40558a6314aa0e8c7958359127e1abc536845f14a615441f68f6708820fc430e83631a4a15ca06cc46d00c2293c05285c50cc6268c06c816114c6047c05c84cf14aa071428e406f80a20cf42e285b500de0fa453180ad149202e452a824314a601845278a4b00a2047c53383cd14ae0aac14c896480df01845278051065e292c01c803d00de29240558a5506b229b40848a4d019a1cc406a87470f7a0d942a88a53005e3832037c061149e01441978a4b13462934066806f04be0fc408f8051067a171433185b50ca60fb47c0846a80df268c526802b025205040a18a5d14d2103408f830f0e0a147a030c03d014a014405780a9037201847a78a4906b2)) (q (ReplayFast.packedGroup 6 0x4ec5da417d82fa00622e4cd69057516fe2df85c90839276e2db85c907d9272633d858d0d811d1e4de8709137d10662e285bd08311cee3a3873b0e3d271633e86c08bb7176c45548c39932230c66449c18e1223c24c4c51d0a420eec7c94559a0861562471c8e3124d260e4c18cc5174e0f3c660498593de3aa450b4271938209c24c1c98317420f345d1498387a20f4c65f48d18b6616ec12941b5836a28da464c0a9015e2e02462c2df05b22622144cf850512068c11848b99a7e3e4a004c1b500111c064c984d5133d0686018806506de068237fc6ff14ba04c409b8be88dff30cc5fa814318d509c64e489c48297052c6d0426f84e209bc00846fb87460f9a0a5c14b021233fc37d83270226052a353c1f71d8d17d64ad85ce8917188c3138c8c856301443ca82b107022d9a176c9b513c2261a15cc69b12d1067646488b905ba23120a5cd011e560bb40a58cd120720384680848b09ce146c272861d14ae06742fa8cff0d461bec08d8a2f057117d6680814b05da13944f3448b8296139c680840f9e56118c1f342ed8622052c27382411e5a118c1f3812102360c9a12fc1df18f9052e22f814b04be0c3c193425f9a023cac0a58d4f095a0e7c74e818d04be0c7c08d86ff0d4e279c132845912f22554492899f137a0bd416c8b9c84bf052c1764259911222a426a88968297097c06e82591a023cac717811d1cfe0c6c177814b0486279c53a82b99496319c5fc814113d1097e12c8d011e5604a428b84ad1c5e28d41bf8e2d06220c8409082ef1f7639fc24581750486097c2078a39146228a415c801b015e17d44958c3903c2313a15ccba505722e622fac01b015e17d44958c2703c23002207c459081e28c463489830ada2612207c9790c4628b212cc6431a023cac717845f14ca096453c80dd11a2103c630897d023a1c02468ca7901ba34047958e2f11a204744ed8a6113cd29e608e8a7786220caa53ac4590c4628c44bc414b8296279a538c04b095928e622c89bd0842278a517c459145d1c061878a3913b51bfe37f87010b823e4a51cca390c4a292a532ca6514e129ce58f862716e929963138a7294c329945304a738c46325a538cc910c4a331a537c1f71c692996096812b0c4e2eca530ca61025a04ac5d64a61978204fc5f74477817e11da52fc7dd1a05276e68289da94bb31440958c289497292c625812b1845295e1d88d5694ab1134853400781ca001a529c3e502460fa2038c3b700e10f962da85c507c929462da85c507d9001e14c8006921b07e44864a4b825e04d45f64a499e6a105a521c3b11ea508de2da85c7046d29062dc8e54947f16cc81a49c18ade15b44e04a2d98ce28b45fc437b87320dea51ec1ff1e31066e0cd81bc802300440834a378d063b6a460cc0919360a6c63a48bd917a0b6c4604a2f946e28fc5174015802a041a191c2eb064528ee1d38d66947328e4097812b180928e661d813517c5103e28d840f1f2506761d38a35033900161e98004946b0e646a14a319462327c60f8299190128c65188c0b052a3002518c297053631da516c297053631524bec8db145a23920a5c97d029528b626a88ee9453038c0748c0a944f14bc6f24a218332390c68d4a0582762ea20d0c1a100310ac600f80b71441097e0128a048297097c1588bb902962f82391c12b026a04dc624467f81c62b840c04005800a289c005c01f0e461cbc1e98f83001619fa513c72f1db128861c48794943703641998ea2940b00a40138bfe886300bc21849f9888a2b6a4f9c4591151279e22c88ee8a7f279c00741ef80ae07ba116c22d0a7d2436015890c93d702944f5802b00a525f6158897d027204d45d449eb93d627cc05980ad16fd27ce5c680a7178d27ae05780b701522e0a4f4cc370c4630c205dc02b0176014a4f3c56d2049276e62b862318b50dde1d0833301b215dc1bb49b38ba6175c438422b845611022fcc32d0322014a29ec53d0bf101ae108806b04a90f8e1f18e0e8fe304cc3f845d1801e1c344bc45a78c3a17442d349ab8bd2424a4d1c5f1131f19ec677498b9b6a09b478a462f8c5e255a4c0c6d50dae14721f4c5b50b8a0fa23f4c0e90fd11cce1808733059e352a0dcd045037125fe5e18c2d027e2fc24becbe7185e04cc5de42b185620514097814117550ac612f812d02562ec2155c14d056204ac0988bb6829b053415882aa829b2ee45f0814d1869000e1c4800292d3186437f4479888a11e484849678d32111426a8ada870703c41c1495f840a14ac2f885ce8aab00ac2aa495b833606da4acc6570cce11aa20bc5c50b7a105a4a9c0eb1b85132622683bb09be1322158c12d0561253e30d909692873ef4283493f99ba20fa471c8e3123524e60ba817901421462499c933050224e247ac27f11e924c61c784a2921b02fc02949038a3a146c30b8f1685d30ba447889f709e2282247ec33d1de601446f248f7805a00bc15348f584fa2582479c02f03e6014a0b6c51d02da0c9a476c455129d238e27789168c5f2524277894685d30ba480088e485d313dc81342198c5e0ba410c821f172d0ba61748b9091bb108448a478b87921e2c29d44938d3e124a23fc99b08fe261a468c8d10c4e189462748d1987a188c62048cb81423c52461c625192522de45b897b11e20bd44d048b7916e0bdc17d88d4916f258417c88ce910b) (ReplayFast.packedGroup 6 0x1b02139c6550cba1b020a0ce1f11e62712096c141025a31920a7c163185e053c5f0426f84e641b2131c051067a0fa2124c6530cca198c420420b92be08146e541e383d23bf20cec0b103d206720d1c5890b0e014a0cec21d04c615ca048c091033901c61088070828304b40a04139874223ca097c139025e0f7a09ccc4902722efa096c12d0e462fac09e8be6830b174c73a416d845e17c43534163828605245f9412d825e04ac6104107825a04ac5d74091917a0b6416f88d880cf019c33286530cc6198432d884080cf3dc40338301064d019e0b680670122058c0838f89014221ca0b1c2e91fea13ea083c17b02ee0c2406f409182da041c6318cb301d6019c6238091024e058c09481850eb61f840d186af196624c42518a6b195e0dfc65480c51e0e3ca20d1cc4718c6058c83485a082c703ac5a780dd183204ac06688ef11e2238446a88bf118e061433a846f03fe1d5c1b38f46820f2a0c048c067024e05b40428f890122311c65a8c63020e03744be812b18310246033816d012231446358163025206143ab87a50906037c149830905fa32f20b1c0dd0dfe2a02048c16d00ce3e2409380850122041e24186fd01bd02463808a8905b6297423f8a8080cf041c1fb8a0d01de2a0c048806714ea18bc471827f03fe0b2c3cf879d199a36b40b185a1034627dc5158a09088a19d47eb8a1f0d3a19f42f988791309068e25f87091b99058e471887313560cf429d90991309019e0838a8302da318c0338129030a1d6c3f087590fe603e465980eb196a02441e283f7141a03bc26c84d70346058c0f1800f14d6128c11d8ca9070a13a465641e395062d3c336870713ee26844f28957088a1a2c1d7827f106a242a0d1c16d18c632cc0758b510b421abc535862d094632a4657837f070a0d5c1a583e1195a006450d8f7b0346116a0b1c3f10c3a10b43a28cae80cf041c0b683f71506318c65980eb01ba04440338c19173e1fc45eb4091820e2a0c1fb80ef02da024453a862f11c609fc0ff82cb1b1e21440b18e5f1b9d058e077810707ee05b404882e901f221cc0b1833b0b1d058e3f782e881232a0c65a8cb318c61cb43808a8901d609fc0b18129030a1d6c3f0809103c610e465785a10d5e24c20f1c129030a1d743c18a830c3a09b464580b504c207740f18c7b033231c2048c129030a1d5c6e28a8307e204a40508bd7015202420b1ccb50e0203bc4be82f9151a1c1c0078e3301c2019c517410784920fdc17480ef02da09bc083820b196a058c396897d0e022a2413f82f9151d09be00a80850bee34ec1038fad11f609ba105ca8101de11fc033820a88ff1cb43808a8904fe0be416d8a8c820f09cc08343f781fa03bc83a89cb02da2a0c6d48deb07520eec49e84fb0b4232bc5a78cb318c61abc53f847f2032407c2c0862d19f209fc48887e5195a28f4414905b07ee27a438749cb82da36a42dc85cd0222272a49cc5e5170913ee4eb89f711e213ec4f2416d9ee205b2485c7eb09852376493890505ee24222c0c90f11ba24821b4c5810d3a0da471b46fd84ca0c1c194453d821e25ba0b6c16d0a7a1bf406f890b061a24e2549c2730659242e29e816d0dfa037c0938cd104923aac18681748dfb1f3c29e433b8612028419d453d931205b629e816c8b1f1cb43808a8902c609fc384811705ee2a3219dc6fd134e3df46a58019089e0ca46f68349067514f608880fd0a4214f47e7832d1216168229ed06b098e0cb419386d704da168453f86c70a7a163a547c709151b281c16689f4951325544a484d512812a1e4aa89570e122542541ca8715060b7c5564a8792aa24ec16e88fe9507249416c899e9503235447782db118d050661a814117ed269e0cc895b1829082e09480dd0555081e2fb8a411aa60fb410582071af1041e2f58111046a082c0834289851219a247dc39d07d91f263e488fa927b0ed41dd84389233186c4af48fb92ea269c47d490b8cfa389c6f647c992ea0bdc3e4490792160b7c49e48d79232241a3e4c2fb11ad072e10681ca8c6f3bcc798863686c31b441b047538ea61f2253fc67d1c7110de383800e886b10dc21a805294f71134265c989099529e636b8d4c94eb3ae44d04a399472267a412c0c11049298e7458707147328e45154a4b80a20f4c1e68a6282c7288c50184d5137101d65338b1f149601d40b1826294cb215c148c78903520a422b4c0c10ad11c06380898694c3183c82b863494bb281c07888ee94af0e9c1d18636883b183420e4a4b949631640588b8e949702d40578b9484ab0e9c1d1863a8397072c12a46fb873e1bea524c051071a0e045b84a39821e25e251bc4770aaa18e251ac02b00621052502c5b90b8218e2213c5dd084d153e14681a70a9d08fe703823e88ef00ac23b411988a204624f4c9e50e12278a2c7c23d048e173a155cbc913d230a40998bde828f051c5e2414d855605342c78137140928c63ab87590e8236ec76180d48ab703342ad40b3894e0bbc60785a6800702cc001481989ce2062517cfc91f950aae07782aa87070bdc1c1462d81d624c2116c62d04591fde05687f6900303ac400463185d618c22adc0e30ab528b60ed8ec089031b5c240441988b2396a073ca49083100262c680088003039c00040f58a2603d21ffc60507fd28a64f28421137d1cfe3ad873e822f045c4bd49e9826e))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc0f380188017004c005852b0a5a14c42978593009e41540368703013e0062005c16100ea004c02885c70b6a14c4297800d15c62b5c4dd804f074e08a44798389079a21440ec81f7158e2b2c5628027003201540ed8a4f114a08cc0058079056e244a0edc12100fa248c487400d80a20cf429685310a5e01840ed839116ee0f3400c805503ce29b40068ebd065e1f445b884230732115a0f3c0b30b6a194c090807d0dde09245aa40758026058405981e7074608ac5be852b0a5a14c429783150a7e006402a826304ee02cc295853104e206f410b807484e302cc028833d0da60ac2131c0b30b6a194c090807d0dde2d34124c8071505079e0b0822b01662df400985bd0b6a079a11bc013001e14ac29689b50ad626da115c0b315ba01840098051003e14ac29689bb0b26013c1d38229163e187447981d916622c3407480271ba202cc028838107122dac5ba8f3507d622c41558a8b000e2aa2114c013107906ae0158031082e02cc028833d07ca004c05e8b7715220f340d58886844f18cc009852d0a5609c44e186ab138d076e00985bd0a5616d429689bb1295058633082490167117c0598013017a00c4016852b0a5a12944498539044d013e009804e816708a4059845f02c102ce08f85b50ca6049437482291d6208a40928807024602cc11b85bd0b6a18cc54181da8167004c2de852b0a5a26ec2c9899d0c3a3e1c36d839b0de620440918a83159e01840594229823e0494196421f9c5618b2059c80f00a20cf445388410165076e131801300a20cf4295852d114e039c5aa8271138502ce05981db03161d743ea84290fe102ce028801f008a1e543eb842915ad004e1ac82290166014419e85c50b6a19e411583ed0212335412c822b063a365c29582290026171c33280b302120b5443e83590b6a19e45a68a6715f2219c10f88708457046c05941d785ba075a114c28b0ca6196c0598827045211a406483a30d82014419e85b50566046c115428b8452196c32984690166209c114865b0ca61b041598790845302cc32d8653104e0f0c1ac831d100e209c028833d07ca16d4059865b0b8e14ac32986c10452159c118832505e6046c1458a4b12820bb4487428b8b8e16d411885bd0c722d345988a7315f220ac1458900878711743604359823e02ca18ec11d01650ac62e3852b0b6a08cc415891c81cf0144576853516a902ce059865b0ca61b041ac82b100621244413802b01ce00b401d802100a20cf4758845f094e294c2c8803100a214b4449889d111622241af83cd16cd0ac6059865b0ca61b0441383a704ee0c72059c0b3065908a632d85bd0a5616d429686530c721fcc36040b380a20cf409282b10166048441381250a5a14bc25390a905ae014419e865b0b8a14ac2da86530cf208a41d180cb045610ec2348477083a044c2758cd5078508a632d86530d8214b42978827094e42a42488125016604844088229074e07e448689eb0b22292c44487028b232b7457c87e916611246028838107122d9a15ec3a300a20cf42e28f67104a011c38140b38cb6194c360812500a20cf405982b182422942059c827024a16d433c80b3074614b432d85bd0a56194c3a98591146e0ac415e82590e050af6092811319a90ac60928b1f104e129c56e865b0ca61b04028852d0a5e42a45b5838100520184357801f166203a43cb81e9052624ac3be8129161a038414c8aa881670af4428812500a20cf41f2852d0a5e209c25390a90b7a14ac2da86790c72190431f81d909220ac40908a4b137202cc3a342b180a2007c56e8b3101d20ac23c8c3a30f22139c22043c3912622a444d889707862222408c81104861242460c265150522f624680e090a3018456b80b91591076e56281db158d210656780eb1691204601480231509203e028838907162dca3f9c1f70c811fc658481db15e91fbe0258047088114e6007889b0ad6227205ec04b009214e2034cd491dbe01a405e4439881a10e23f6c5d112e91f9636b8d108f4b17947d0420f841e31723cccbe502662eea3c1cbd3181a04fc62245998c7218ec30485988abb15742c940b38166052a3a2c51b1f7e147a385c22f20c208d22e5c5cb04691bfe4f388ea837f256c69681be8917122c658862519111ae63eb880e89431ae42504297852e2304606829918f1176e2ed88a08dfb418c00746b587fa210a12fc1ed04bd036624a80d908d50a5e4608297052a2ff2000c02500011a9e2bb898e8cc700940118bae8cbb003c4ab8935021e24ea0ddc5f7037517d677a81f70bde17d2112c1a90bba089232ac1ff0da23f8a325c67714c916b62d689e086fb0dec1be43538cf6162c1a9462f8d32106a1becd9506f918b64e6870b13a117ce1af8942889f19f422787988b5b0bcc0dc458f86c21e7226ec75709b911fe2bb847f1c7516261d585d51a7113b63258fdc88f3111434584ed06be335c23c87ed10221ad441c44478a4e111c41a458788b2266a258c30d0961136626c84c28b0319d4160457387820efc0d7801887ff0d7c1ff44e984fe0b3226cc6d10b5912fe05088cb14c1128e1368105107207042b388d11b69092632d8248890709b47c7447f99f2268a237c6750ce62532216c699050220d21fbc60f1f0d0fa60ff83c687c31c244cd43df86ae3b5a1a5c4ed13bd0cee2558dec800f02ac00342fd8cbe) (q (ReplayFast.packedGroup 6 0x84e34e857b0d810686085807f12723e5a09dc10b00fe04ec47385471f2d04ee08588f111de03fc46a86731ada22fc16e813b119e0a0441f829f118d04ee085807f0bd2218c7cb854d0cfa37d421a410b9cfe231c07f88d5119e0a0403f860b0de21874477886305b619d40858213034212bc26f824b078a04ec7d881fd046e361c45f84d70fea20a414188e709a21c3a141cda71c61092e03f824b11ce1794362424b919e068426f8a5511de01fc085867501fe235416d82810c16092c16488be84973e1c137905503220a22109c67501fe235416d85a30bbe176416288db11ce1e743c4862a834323bc03f867501fe235416d88e504da0c3c6d08c0f09d61d140d088e0821719d407f88d505b61b54179826d1bba125c35284eb0456238445f85e1021623943a281a18c7a37cc46d410b81fe235436a822b117e07fc6ee86a311d2149435288e10da2137c52a88df0c0a128c406879b19b2205c1d4884e80ff23bc47589c11a021bfa038c07f00e103fe6ae81a105ce33c408588eb063a393c6ae80ff10c606841738cf1021623ac18e82cf00323914333865f0cae0a0c08188eb11de279c384870d11e2092c40e80db1b2a1252085c1a11aba099c2f5810b05c1068646388bf0342233c6ae81030426190c47782df058223ac6ff864311de092c4e042c1918e190c47786751aba040c47286cf01fe03bc43187c505ca239c17f82c111b6139c19788e10a3a111431784130fd60cfc46f432f8d5e1b64124881d1af50bfe6ff82e885cb190c47788e50a8e381446d82e90b01084e17188bf0342233c4638d5d01fe040c431800f05fe0b9419c88e7067a084c197433d8d0600641a787a4867323bc16f82b504fa191c39a856712fa17a46da42ff8c861bfa0d0cd5d01fe218c17182ff0b76084c66981a11f2e408437f432f906e3e5a18ec8ef060a270218ac38f01da1c82176cee31085038e14c80e31d4903ae0758393125505862068160841708bc51f8a4104150b561d288f28587101c67c42bd869237ec4ac42b784ca3552103c4e71946081a159cd1b20f90a6e066829b01a50ac66128ca10532321214ec29d0d6611ea113c0d1044d0aae34c89f885530b0c261428b903a384a138c1b904c737fc00741b98c8606e428a86af057e06342d085e714c506e613186af0a26142428a86d113ca28ac504895704fe0b6c0c685a104e2287c13c8a170a461764144892703fe127c0d490410e623bac17982cb037212cc35886b71ca10a261758a9284e31abc2d08a2b0d1209a449382eb20d109a63028525075e1b442f081ff147a195477b884509661cc2131c66d0ce2255433786711afa253212cc1290e9a03da127c9a7033207d4807424b860a240c73942498d3e19f422580bc847f1cf438f4237a14a3662096cded0bd901d632b82a880a304b403a8050846703c4276422b87ee04c46c08d9e8453149472e42278d1a3a6a047c9d5011e273a0f3c93f08a9078613e8e6483b71a541ff400b80161f920dfc00b037d06f600585f48357002c14441a18016113a0cec00b14f1066e005873280d7002c03541638016092a0b0c00b0ad1017e005805e82a3002c25b414f801613d20a4c00b2019051e0058d5a828b002c7ed413b80163432098c00b1df104be005824e81e7002c22d40e7801620ba05fc00b0b9d02f6005866881670cbc1b2409f8ffe1f8a04ec3770929023e38689d280fb11544cc40798d2a17ca03bc00b017e08fa028c12d00a2053c3918be680eb04f40a7406180c201d40a4813d02a22ee203ac061025e30d40a28bca80c3018403a8147185d01d6098813b177901860978c6480ab195c3bf40518262058a027c2811e4500ee78a85588043066c134401387360ce2006c65f0341002e32985b50b8a014419e80b300160034009811d0212046c3778cd507da0962009c0b3002600340b08a7108da02f40188a49005a00ec017802100a2007c5548b0d16d62df40f0832f0aa20d943db871701ca2cc2006c0b30e0a0154005804f00a20cf42e285b5023a046c6cb880707da003202ac00b009e02cc02885b50ca6047408d8d970dde201c02a83d31506296a02ac0b300a20cf42e285b500260584005811b07da047440386530dde365c11481f71376250448788c51145013e0b08055009e16f42da86330c6a0e8c13b40558166013c5be80130629013e00580b3002614ac29685931376187458f8b31023a042408d8b4d15820674533400b802614b4005802f006202f40278a131139013e00580130a5614b429c8013001602f40188a49005a00ec023802f004200ac02580b300a2007c19e85c516fa2abc54881ab01c604cc02a83f1009e3d9a02ac013017a00b4557802b152204cc071802f01662df40188a4900760084028801f07b629b4027c08f1255002e0598051067a002c0798d328017013c02a8075001602cc382856702c2014411b83d3149e01844038d9700190186298852f0166006438282bd0e06044c206809d149a29a40988f9880ab01d400585670b7a16d40278a4b044d013e298852f016601d400580190e0a159c090807d100e0036298852b037a194c05985b50dde2a0c0738f78801701d40b080510a6214bc0058ae300c2006402a800d14da0f4c03b872f1b761ebc3ac804f00c2062a027c0510082038c1a08aaf065e22c45b8400d8a62) (ReplayFast.packedGroup 6 0x1494009843100562c040ec81f916a60c14764881480270e3c00185270a4a0e841ca8b5316820c1440a87b706ca160c23688f9169d00160948952800701045a38b27052614a429280031602077c0e4877310360c145a987690eae1dac6dd8005167a0e840098acd0212046c55b8a590036009c0fc81f7162624bc5754027852614a429280031602077c0e48771004e01045a3802b1b62029418a8b42802700e43c0818b162602940fc804e800b0a4c294852500062c040e4876b0f5a01045a385270a4620ea001c041168e291c29385250a460a841528b2701e62cf41c583450f661eac3d687fb0f6e1d641828b530006150405e844b01ba004c0948b4106ca11c45a7880502e22b3453e80a908c9000e0208b47164e148c29382a1054a291c0798b3d07160d143d987fb060a2d4c3d687590f6a007c1518b3900722bac0f28003159a00140528045030200a409e8159168212345a7400583e6341c16a8b41168600a42a540038072047c08d8b4b14b2001400180a505aa2d0a182c5250a461aec0f683930ae10c0e2938523068907c60f8803085ff12245a080290072017c1c387c082b304a406e40ed816e02d45a18b1303e2084a02fc5270a4a11b42448b41070e0d92020c293148e14a429385250a4603b40208acd023e2d2c02f811b08c62c0452c8b3d03920f4c3b587ad068d03b65938a4703be017c5804041852600e452385290a4e14942918463167a017c58081c90ed61da43d68757068a154c01e8b41030204a41f7403980722b340748b268073042401c403f82b2036a01cc03f007201042938ab7164e03b40728b471536202406d80df169e04a40ad846d091229f45a082ed87fa0bb201fc03f168e03b4593403f807e2a6c0728b2685df0164172c11b14b10b8602d808b82122ada01fc293007200fc294852505c204a40ac815b156e29f402d82e51602072439e808a85cb291c02fc2a1054a017a170c041007e291c293852501ba0fbc356846d16820d943df877105c22c04150805e85c314a429281c6859b15ec25e42c1883e18a2159c4f11a610abe1ee8e5e8557190c4cf41cf84de0e947c341a18c1215fc0e78e6081330dcc04c401180220682080c0110201081e0088206825b0044096428980220cea143c01107bd068e00881a280cf00440334277802210d212dc011117100ee008803a833700440cd424b802217e20c7c011031d08de00887bc842700443a441bd802211720a7c011029d06be008881882ef00444234175802215220a9c0111a7d03ee0088cce81eb004478d405380220cd2027c0111ae1012e0088dec808f00446514031802236e2017c01104ed00b60088d3a8033004400c402b80a60046017821301ea1bc40168893112e13bc0238877002221f407d807f0a3a034417d83011841004602388770426224c07a802f112e13bc2228011037a00c444e85250d22190c45486f10d9a00ac016838305ee0a0403f8455059a063442b885501de20d46a0879b02ee19cc69b834d0a32226c444813b10d900be0178877008f0c1c47b402f808e03d4109889302ea01fc27e8011037a00c444e82371f2a040c43e82f908aa21543cd80ef0c86054c017802b009e07f430d8928808f03d4109889302ea01fc27e8011046e3e5407781bd0c8600c4081887d05f2054c023804b035e10fa11bc04700960eec1da843a82eb0c340ba415391522274436815308a9084e2cb81bd837a03d437886fc837b0044272868105de35d43f74031808e00c40258425037a184c21f41bd806200bc73741af840a099c3078dda828f14942f9882281eb22ac0088047009603d422084e51a0227cc4504049a13e14846f54011802216c432185da802316c4018802b037a084c125888b0c2e142c2888049028e012c094804700220f2c0d7802d10fa224c44b887701e203441878be6837b16c40d784e3006200ac024804b061e340467f81bd110a166c3278b351142116411b825b115d0a0e0c6807e84b715445ed83f9197508de65b86231971051e1828146835f0bcc11b8147835e22140a3424b911601fc28b8a34846f0bcc27186d5006200ac024804b035e221430c89691b36150c05f864f0d4a1a6c27581fd040a166c59a8237116622bc4418891112a22d44d9856d0da20d7c6618bdd07e6141a11bc2f312d21a6c0d780310056150c11b824b10fe1c34440424b85e606bc30c86d5110a02fc10289690d361a1473f84e3001e096c12582dd0e1a21ba12dc70d1159092e33682f30e1a21ec43782f5050221941348175113108de446870d111d06f6018802f005606f2109c415111505d60c680fd20b103ee015802d031a0c0c07d8174837b2f3c63f83f9190103d6810860b09c600ac024826d061e386a04cce93074e35240f986a90c263fa4029809908963bb474984a70d52184c7f483a71a9207cc0298d51086610bc2aa859d1dd216fc34183b9077a036c05e8019050e03d204cc099082906ee1d8813b1ac206f466f41a18212019a0b1c60107561084200413b810a139c1ab8a42820338fc811839d010a3b2c78e81010375042e078844505020bd415586df04b503fe05a8852814701ac05140d98896036203fc643034223bc09d88db021601fc7cb88f10cfa196410988e90c06231c13688e70c1e03fc46a83e9117e0bac2f58f131f0e04c40b182b3055d))) (q (ReplayFast.packedGroup 6 0xe3c01c80050fbe128459340278052004c56680031536009c53e813f011500a60098acd00062a6c01480cd011500a60098acd005229f4013803f02120bbc55b402780062a6c2398027169d00fe0018a9b004a14a4293848f0e8600c438940299686004c56682e1005200c600d82e4805302b40038b3d00062a6c01280390a52149c38980290e860fc41fc80d5168211b467c40298a52149c25d401396860e3c0018a9b002604ac0998135156e29f459c8115048a2d2c589811114b2006c1e886b9007d009e0038b3d00062a6c23684751eca2d02009c0131685007e293852508ea0d92009c0b7071e004c03f817f0936001c59e80031536119c4a9846d08ea019c5a0851719f1004e05b838f00062a6c5a7847312a5001e0038b470a46149c009883a803b000c0148a9a800f2c9c00e8acd0a4e148c009800716a60e341a1801f00062a6c29281ed00622c4c0138b430746032c109843103ea2c0457586b7145a15c440d8772803b148c2938013000e2d4c1c68343023629641e9801c800f004c2938523000e0d12018c0031536009401c80fe804f0f3c1e68a5902462d2a003c5290a46010c01e838907022d0c5a080531626001c566802701921dac7c5876315d606b410d82e4800f000c54d8007005304ac0998137156e29f40b58b4e800f0e9c0038a7d01822c9c018876909b9001e0298b13074e000c54d802911e62c9c0038b00805314a429280c514b200a4580823f038d00a60628a5900ae000c54d803900520fc40468dc509ba2c9a014c55f0a8a0dec00b846d1bee0a4c39d80d68027000c54d87b30f561dc46e28013159a00a41bf804307120e345a18b53006203040628a7d14b204cc38f403180062a6c294852511e62c9c2428b008053004c56687ab0e821ed400f8003153600a45a3803f008203b40188b01156e038c5934041803e1ed40098acd007e1eb43ac800313522a6a01fc0031536009401c8133026a29f459c8245162602d402281dd049a2c02018c0af02222962014c01f0f561ed40098acd00522adc0098acd0f5a1d6401c811114b202bc0c540298e82000c54d8025007214a4293855b02560334400846d08ea034c3888b4f16820a4c02d805914fa29642088eb702e62ce414d8b01048634245898b53016a07ac022402780062a6c2928389071a0e045a18b531682032416a8f8b00472c045938a2d15d5004e3d5801f000b000c54d80250a52149c08d810914b22adc02c80cd0e21000e01c85270a46000c0098b3d01be11b40028b411e1a2d1c1c587b10689007608f8b4a800b001400180db02b629f406f846d025200745a7803f156e004c59e852707020bb405382e4803b00140098b3d000614940af88bd01c215f45a0846d168e0e140598f6d060500160098b3d003a2d1c1c580030072149406f846d0046000c06f8acd000a02d405b8b1316860e5c01340058006037c2368013167a00745a3838b008200145664023893a2d043ef87b70165007600180df008204a45668013167a149c292852308da121c2448b4f16820e0405987b90f521eb439c87f906860f1400e8ab7004629f40b78b3900521bdc281402996820fc41fa88251685008e05486b4803b004c59e83810a4a02cc3d48041159a05940b38a7d16720ff475f40138006036c0098b13003a2d0c05c8003007204a4011803f02ca05a45668a7d169e371c3fb40238252004c589801d168602e401c8ab700462d3c0af8171159a21d453e4023803a2d0c2318b47071e04a400180390046056c53e80310fed008e55b8023168200745a18463168e13ac1c7812900262c4c05c800300722b34014816f14fa0fec02d808d0063037c39c846d10c100a65a1838f02522c4c05c803903121d6c3f0849d08da356467c4023803a2d0c2318b47071e00e4293858308e21caa00ec01d08c62d1a00ec39d00060134011801d01b5008e00d8a59018a00aa00ec01d16a6004c58981eb025201340188acd016a0e7401580c114fa008c075401d80622b340098b130006291c02f806f1602013c5a0801d005207a4593401d803a027c57580170a0100a601480b5000600e429385250e2e1edc1b2846d01bd027e00e801b15d60f8c52c404f866610243a5804e80df0774037405f8252004c5898031159a02d40018039148e010c1c28b41066610243a5804f00be2c02027cdf70abe067c19b80be809b004c5898031159a02d401c85290a4a01340ec80410252027c5a982d5009e2c0204fc129016a00e459383050f7636fa037c129016a00e402fc5290a4a013e0e3876f0311010600180da80630e740018db10192036c001803f156e07640098b130a5214940ae815b167229f4055806f0e721db43dd81c7160204e4593830516a5004e00180df00260e74013c46d019600e4029802b08622c9c5a981d903ea2c045758027168e1aec1c9809f0609004e5938013006201042368acd16862d1c1c780b7168e2b3401c849d0fc21cfa020c00301bd00c60098acd164e2d0c001839f00622d4c0fc890d009e29f40618a5901be149c236848709122d3c5a081ef1dc23e6a018c0b7000607b40208aeb03ea00ac0618a59003600c2020c1ed00060074018c2ff01bd004e593800300262d1c1cf81bd006207c45a9825f03ea2c0457580df004f0074292852300be0bfc0ca87be8027031c5938b430a52) (q (ReplayFast.packedGroup 6 0x7464e8b9b1886087402c8efd03b200da013c51d05d2042408f811b08c6322c61f8c95191e2e5c37183d303063ff407b401d8d5e147417480dd08c607a400e8b9f188e30640f680590532078c63d8217004e086200ec1e905d21474231801d1712314462680b1043a0f4c03d401d8a3a0ba406e81ef170e2e9c371801d042e08640138b93053200bc0b080f102bd007637180dd05d214745c38463006e07c460981c9003907c601a80f7053208bc5c981f7144107be10e805903c5023628e82e9023e046c231808c83d70634084811f0236007c231898910620ba40f5808d895a3cac2078255011907ae174829301ba118c35786a1004207ac01581d9138a07dc11780f703db2e7c6238cb5193a322c6548c1901620f4c7ce80e50b921cba0f5c3a3074e1bec4c188c3137102364c1808c80d7183c2f2806a8133118c04c41e7837a277a0efc9570e0e05420eec50f0a12019a011c64300450236321808c800f190c00340358c8600d2017c643005d076e3218a868063190c01841d38c8628e20e4c64311ad071e32187008387190c74541bd8c8627a2020c643008106b63218746822f190c08b419f8c861cb20cbc6430fd90656321822c831f190c40f41898c861ca20c1c6430f4d06063218f7882e7190c70141718c8626520b7c6430d9105ae3218a0c82d3190c70041678c8624da0b2c64314290586321896282bf190c4b8415d8c86288a0adc643140d0566321895c82af190c4bc41518c8625520a3c6431439050e3218a2a827f190c4fa413d8c8626f209cc64313c504de32189fc826b190c519412f8c862912095c6431349042e32189248203190c49640618d06018207fc643145603e632184fd13e903de3218a8281e706a433b87a081db16bc15440eb9f0a02f2071c5cd0b820f046c1857280d3136c03440cf89be0544142825a80df337c6b0806f09c229ba049c0fd1f29017634786030352177433b852305b207fc13f86cd1016333438e8761200a0b2c19880cf0972017407b874d0e9e1c543c281970386024c0ab8776812708940498220801b00342b040d784fe0be416340d58a4a180c3e3406199be3f7c03040af8d9e02ba05bc6af016d032630380c8813741e477d81d306e101c607c809b00e1034e1758100819b02dc00740cb8c86169a064c1ff075e1b3477786491b1e215430a40c785f203c427440c599ee3a0a061c35f06fa307205bc6430b4e1c344aa8671016e030c4cf86d104fe3684607830f19fe39fc27589f512da364c32f8a1d0a4a03144f1835f210e203440988330f9a11142678a07137a137c03740c58c86169c73f85d10e1a303c4b689f51b42030c4cf86d112aa19c42f1850b13ce02bc50340c38c8641742d340b78c86169c82e80b681730ebc2228146816f190c05b82d70b4e0c3c01e40b78c861c3450a80b70b4e187432287251b42099467f855d05d635b421c848a816f1c343218955133e09fc2b785a71506249432382b51cfe174205ac4f10d321b2c08586dd015d021e04282eb024e007c7fe4047808e021a059c0f91fa502be14082f5088a413415984451fa902b632185a08133044c04c40ab9c52019a054c5670b59029617a8226813f249c0078905021e242204cc11500cd024e058826080d70844035812f04ad0246128873704a5023e10282350b6e082a019c17b0065023610f808e81170bdc0f340759ac20d5c2f78d5707da0e94768406f80d21202030c19900c101a61da828680c315941ba856280bf1ff43c48e8f0d6e0f2202dc3ab03b5008602d860f0bce0c1c2c2826d046e008431d86c7131607ec2aa405b8cb20c1c6b785e7031e08aa027c2e30079013632b82fc808b1b4421640438d060a2a020c6f114c500a63418028807f0264780403d864a007c193403b80d2094201cc6d7007500de255802a8067018403f402588aa283a00fc26d004a0c8400f80331cfe353c3f640339a02007e01280c7063e00cc321801f006a1a840a08eae806b045c4ba40338642353c2d0403192f210dc4bd402f91a6233416e88ba80530d540d19030804f297c68a4025804a0c8418f811f0212009c16782d305a233b42e682150cce007c00c85a1057a00ba013c18d00fe0c846a7818d063e0a4c06d8321004e230414b4027863e0634084829301b60c841328243150622dc3c14025863e047c149818d01b6042474e802506420a5c37688c0804b0c7c19086ed0526036c13682651a02090c37f8a830f060bd42c3899e8047287c3848a1c803f015432b865f037a1b0200ec6430121006e3278074802702141034007924e1c2449240058d3e37f2001c5ef0d060d5c7858d610762139c1f68d73018a0e940154001800e2cf42318b47002600140038b3d00062a6c01c8a470a4a007c52c8001159a0074057801b12a619fc0c18b4107260a4c3ab8a3106662d4c0278769078a383c0114001803e296404580130002001c59e8005073a000c54d8025148e14a429380cd00b21c4c3a1848f0252050c09f8b4f02c229f200fc01300062a6c0888ab7003e046c566401388da004a00fcb23007a024a00dc3850e56007a009c005000e2cf40018013153500060028007167a000c54d801b006a00dc0198a5902362b3400e8463168e0004236801388e611d45a782c3168100160028b47000e118c59e40059686004c56680270062) (ReplayFast.packedGroup 6 0x7cc5128075015a0bdc4f881db03ce0f5c4904047831a280c175803781fa402426f88311f2a077409380b30b7217341df84ab0102011c1188019036200da03aca032116361405680d50a0a114414980eb0d3e19f425386bf00ea137c53f80db0139033e858860703cd01d605680eb0d3e0354282802d01ce09ec067815d01a601d4512807f13be25444908a110c963472075c0cf01c903a606d849281cb10640ae40d5819e057406a84930831035614980da819f137c80940c59bfe1062060c15d0bb206140168a10815b25d418380a7807a047401140838d3e19ec01e86c31392002c053406180160cb202ec30b0571014e171805c809b0a0c011402d800600b4062805319be35840fb804d0b3602b4351861100c1013666f8d6103ee06dc06280531c62003c1ab815d074a15e427383e70222048476e8075009a266a029c053005b337c0d9802c80eb241c16d82dd1201014e66f8d6103ee06641a9835709ce01d4015808307ce014c0608124818b031436c844b1ac2337c3418e13035e129c51d8a6f1cf1031622580c4805b00b4273813b00e9031634185ef19be35841ab84e71c2607dc1d384a7147600ac354808307da276c1db83b3029e03aa05cc67d094e112c34f8e290356048c2e540a78952092a04cc6d1088a0312034c5771c76305c23f8cf90332102a031c0ef0321015e17d8ce50eaa1d442d48f4c80831c2450440358a4a283a005c30d001500560208142801709b40f4806900fe0c6c00f80b901f602e4034807f0636007c1228a2f006a040c0fa82650602091c11e8849002a1b5c263800b037e06540674035803e01a403f831b0172091410781e50cc637fc06a826d0d5e0c3c02b88c901d2062c3f4875b006a018a02bc01f00d201fc18d80b9048a083c0f2811517aa37fc06a826d0d5e0c3c5c58bc317e2039402b872f006b35a415d80d10069015e02b80a71f06026462f410398a62f340998bfa81f7091408340d580d201fc18d801f048a044408380b99bfe0372034c265060203da02ec0fb020613140bb405185be248201ac16d13e1008e011803c80671a5405c402f801e3a440e140278de200d474881f080470cac00dc31b005e014409482e300d2008c45b86a1003609ac0a04023805e008c17189a1005e007c18d80691b46076c175803300a204a402e802304ba0b5c3688a25000e009c0ff8eef0f3e1de41118221142e1f7433d8a1f000a14942fe852107aa186c0dd89be804f09fc0a18a25004e001a034c02f03d5006e00d82a7000a037202ec651000a2602011c0230636007c6d182e303e1008e011826d0311008e02e8051005e00cc275831b003e097416b8069001e368c0ed81ff05f2357c3cf8d8f0ef22174110845501aa008c3ee816481ab04bc3ee813480d30174175810a80bb0c6c00f805d0e12368c175892080bb07fc02882f9005e00cc275831b003e097416b8709001e368c0ed8d5f0f3e363c3bc885d0442115450c87dd14210146136802f015a01fc171806900a2266c1758921005e007c12e82d703b6017450880cf0b16012a067c2890d8d01760ff889f0b5a08842b38775199a017441f8a1908c200d2028c2e3005e007c38482ab00a2129c00281db0d8e19ec2b3816505d616b4003405185c61c24155802f00660c6c16b82eb027e001c0ff81db00a2143407e813902be033c01a40518e120aac13f800703fe175c12e815b0a32093c08f866b0cee05943ee80510512008c0d6909d01aa07bc3cf8eee823f1c2409f815b088a001c2eb86910bfe1b3408081650fba008c2928fd7104620b408f80d50359047e33d83b11fbe0d4c7f683790ace0b044a741018a4608843bd864c80d301fc0178033003e097416b8143144a0b8c36589a104e20bac49381ff12ae19d413f8069142e06d411085670c3e1dd43bc8273038a0f1c666884d137e0b2c39887d3096a2822034c9f70fba287c0348051137d01a60a186cb144a13ac31e82ad141214340f3405180d2000c28c402f80a201fc06f86af063609b41328c0f12d239fc08f8179019a00bc17a8101124227c44a88e571b56089a080c2f5026e04040ac82271b563bba0bcc6af032d037e680800e80a3014400f820880a3340417180330a1e0bac2f1831b1b260b5c066800f005e013650c89df02ba248450189510d1219b413f82688067368413681ed063601440bc80330486037c00d80ad1bae1a84026847682f3014418d801f022605e2028c1ed0636007c03f80dd022601420f9c9a103e30f8415541ef8556050c17b815683db37fc0f54033803e0c6c089803283d709b405640418082003a0f4c30f015904be50c8455025d078e068816d93ee1c2409f41258b9a40aa008c4df0996044c00840bd8cfa11ac05e8125024605b40d541df8d32208a0ecc1ff02bd015622283ad0451013602a83a7009907260ef800e820f25fc0838798836b249c50b85ad1341064626f8a7a830709d46d7416988560bc20b0c6a719f238ea0afc2f7062e349a095c2dd04d1047e32f82e30625046e01683ec8053064401481a3036a00aa058c0fd019d0236212869d0cfa129c5138f8c803b064400e407b82d2050a00ec11d007a047400e405994060d2c4f8401d82123574187801c805f161c09540278cea075a00ec18d0212047c53d818d03d6042408f811b003e0ba428e808d004e)))) (q (q (ReplayFast.packedGroup 6 0x28c0ad801b00fe008c82e8111055603440ab4023981e251c0b980a30ce2008c60789ed20ba044400d899112d623d403f82db056a0bd40788e5301c31e7402bc789051d008e0b9813f0d4a049a00dc173004e063453b40078262007403f805701c2001c089814c800f03340708131025e052c03f82e9003a008c179805700360b8c842814b0936001c0df81df02da3bbc3ce8d8f0fb621741268307023e078c08b8625036618846158453216227842aa858d1415038600e80e1019a12ac0964131825e052c28e412f8296064400e811300ad04961838022810f37fc04341198776141408c4109899204e207cc0f900fd03ae36584450d32388c85640c18a0a132202ec67b1f49014609e805100ba01fc0c680c1004e29da060c05d00fe014412080cc80bb0174028c051137d02d605982eb00da06bc09781bb1e490176060898701d6303c4d7805d1a02044400780d112c901764d780cd00ba02d44b240eb82fe26c2060c05120ba26fa028c04f00a204f4056c709004210da028c987027a1c2405680c101ae25044b289ad05b60bdc01386070212243c04e82eb00b226dc6ff89af09f240a40af875f10b207f42d781c10f96060c09880b3061a03ac028812482130bdc09e867505b6178441f840307ae03246c784d3135e26c442e8d171a3a01fa060c437027902b609e8707001e04244c3813d0e1202b44a0896505b619d40d189b500da243c14f883e80db009c056815d05d606540a7806c811b19f422686d70d3a030404686be83c7078c08b41a58a7a28220bfc0a302e73404066404f8602013a099c7090215047e6398c87180e0a6408b410d85e6008a01ec2e305e600f200bc1730285003600b8379001a0692023c0c10266101c02340d189e203c4222868b050202bc06882f50bf61e3c3ec829c8213261c13f893280df01bc83e40a3861e049c352864f089a028c08f810d003a428c084817e821b079c08f81270d4a193c0518023089a0074851810d02fd047e09386bd00ee047a02dc987131a264402d899882ff33447ca85b9077e007c0bf41b3822e189c158419b9b02062a055c4eb05d23ce427d4087819a1b9c173809d01660c040cd86ea80270bac04380130572002c7fe408789ce0424043401385d619f4273801309560d44055411b89ce02142fb8cdf06ae06cc08d41ed924e10dc08541e983a60b6c0e141e7804e0ca2071c30701c500a60138029064507962fb808509ce1c2c52083ec81c7081436b80eb0312038a0f0c44d0021034e85580d2818b187406240d38c3a034a0efc61d03e5009e136802680d701ac01341dd8eca009a014c029004d023604680268307060c013405980b2009a0edc599004d073e6d18026838b0b3401340218042009a0dfc61d03b506ee0e780268343068401341b79272009a0dac22b004d06c669e8026835f0fdc01341ada0ca009a0d1c483004d067625f8026832f068c013419584de009a0c5ca05004d01b60368026831306740134185a05e009a0bfc637004d05e613b802682ef295c013415d9efe009a0acd049004d053e11b8026829309e401341418476009a09dd07b004d04de2e18026826b41dc0134133884a009a098c4c1004d04be6098026824f37740134123a132009a090cf13004d047e3628026823b052401341158a9a009a088d021004d041e30e90528207406c01340fda07a009a07dcff7004d03b67e7802681d704c401340e79bce009a072cdf1004d03766f9802681af196401340d59b6a009a067c497004d030e2ba8026818315ec01340b38c1e009a056c60d004d028e3058026813b17ac01340818bd2009a03bc5e5004d01be1338026808f18ec013402d8cae38f41574027804e417403b802d0252011c257802700de40e44ba815d016a266a03bc9f100df303c013400d8cbe0032030c4e700dd01661368de680a301dc0514027944a05747158051052600b40238dff004e27c4063895080a3014437880c502b90146016812912ea016402384af0de2147427b815d13e203441c1899b05c603844a882b700a2306202cc02d008e13dc0ae89f11372111485689510cea0782022c28103bd00b6016804500fd00fe289803e80af018401e401385d6004a022c15d06320312016c07f02ba00b44dc89f100ae2894022867503b501160ae804709aa11142778d0b0e36216c3f5869106c60b5c3e7897501021be42d2804500b1020617b805999ea266a02bc15d008e00b44dc84d513e2178c4ef82410622003c6c98479143100b602389f1095e00b450880570bc601640408d771335020602385e313be0ebc0ae86730a46111406086cb04820c440078d930d16286430290b9101a350466c80ed1065015e0168a1113e2063467a899b00ae25d403ac3090045015e512804709de05743398523088a011417b879d10ae0d34067908d1241014e84f807e808f011c02b8053140601d405684df06d6037403f89f11336034417a89df00ea27c467f830f0c9e1a8c0618a18808f011c07240539406011c007815d202e3962023ca030102014c023408180fe33d402340579b0a280a023cd0103e628940568293008e1f2403a89f100fe13f405680d10d260a04501844d02ba0644077805702fe00444a8849b0cea0b6c06b879d1b1e42143ed885d124211f422a829106b6286471d8a10808f280c12080472142) (q (ReplayFast.packedGroup 6 0x15a005c01b086e255c02789a1001e002c04f800d00fe033400d908b034a25ec13e868d0cda006c0138149143e04ac4f2830d0339003600d89a103fe0b6c4bd827d056a19b40708d888017006c007804f0cba07a421b801b009e19740668027001e19b44fb800b124e046c028800d211a27948478a0901263c3c0a9400d803627dc4bd8699134201fc45b80af014a28243c7879b00c6394a005c01b001e013c32e897b056a27dc34c89a111ea033433686cb042e17840ff800b00fe00344068283002a069422280110246067c086859e8023006c4fb88730a32004200ac01b004e428404989e5075217342e08015058a0bcc12981c1033204140ee80c3143d005600d80270f3e3f9407e8a1e8023006c4bd800b050601fc33686cb1d9e069400a84450c7a1e747468010802b006c4bd800b00fe07fc34c866d058a392417980ef02f620c405081a513ca18f4095801180a206b450f400d83fe01dc013879b0f0e0b1414682f3034e02cc06a80fd022a337c0c3400b814a36ac72b4001801200940db87090001000e22680108003006c000897b12ae19d400189f70d32002c504800d009e2684057908d00fd003600d800313ee002c504897b12ae09f433a8001036e174c365847f13ca37640198a1e8017006c00189f712ae000417585f1036e19ec0058051002a11fc4f28fa71452287c1af804f13420b6c0068cab09a60df200ac6d700020eec48c400b9ada0002001c001036e000c0698003000217c40db867b009e006c02884510dae1a7c4ab82eb13420b6c00684d31a2e338c45b8fa7145206ac0058ca4801b006c16d86750ba61b944268205002a05143e180730b122792001c01b12ae19d400082eb0be206dc2e986af1412000c6b68051075a021c4d082db0dca213413280150f860f6405c40019bfe0002001c01b0086067a000c01b036e045c0db8709003606dc4ab892713ee19d413e82df0052000c34e85771c760da4032836f0c2606647f68d2f00a20004006805d0126001a006c01b134201444fb8a09033e259c31e81d700fe0a0c27582f320e600340be400180360b8c67a8d85000201fc0758a088007006c001804f1341000e00d81b7143e249c0148003003607fc15f85fd12ae09f433a89f70ba61b2c0288055141200f474f879d10963bbc39888b709a633a201ec01b08863acc008c12f002100a600d89f70d32255c16f827d0cea06dc2e986cb13ca180401485b30b7217bc0348051143e423c1d5852506be282402789a103fe3c644108ef701de0552014c01b036e279430089f70d32255c16f827d0cea174c3658161143e149402789a1025607fc50480291dde0b2c45b80ef007a212c39387310752134c2ca84cd0886422201ec7891a56041441c82950ace153a014c5250f3e3f340308050804b006c004846f142e25cc3498029007a009403c89ff009a247403689dd087a11146ff89ee809b006c50b804d001101e600d8a17001200d448e804d8806013c4cb402592e600f4014894d0012013c370804d004a247401ac11d0169009600d894d12e600a401e804f0012285c4cb86e1009a134c013834d1b1e2174226803519c63acc26480ab008e009201ac01b001225344b9803d00f2014450b804f132e0d343cf81ff00521b8402686cb13ba023430380351f9901e600d8029009e002450b89970dc2013416d84d3004e020406e80e713ba283c1eb808b09e627ba026c01b0012265c16d8027142e27fc0c080dd13ba004c064891c807b006c50b8709001100a600d8a17007a0bdc4cb40098012059200ac2eb13f5002600d8015019a00a40ab815102861b3402782ab03de0024186807f010606f427f8d1d10b221543e5879b1dde04cc1758d6d00a217541d584cf06b638ec0a380790099020e00d8009061a01fc014804f03de0aac00a80cd0286055c34985ff02a2024408580f71dde1e8c6c7815b10ba1be407c81190105024600d8009061a01fc02782ab002a03340a881430be20bac102814502b6031c026c083027d002600d8015019a00a40a88143009a04cc2f882eb040a00241328e6b0472064c11a818d012202ec75b83691a05013600d804f03de0aac066815702861a4c2ff8eef1b1e217437c84eb009a04a407480fe8053005406680a70612005433d909d000a001a00ac01b002a3a4415580a302b6050c18380fb028e180c01483070166008400786870d063a4403b802701ee1e8c03f80bf04ae06c404a81d1039a05d205fc683042208346708018802b006c0db804f0029028e03581b700f7006c0078d8503a501ae34186d700ee009c183806b00f61734102820d1f2a338407a407b81661b5c05f81b1077e074400c406f816601ba011c15b02ae05440b38165027e008c34985230cee11146e9835d06cd012600d84df01da012200bc01b09d601fc00b84ff0211008e00d813f09d6063c264807a8037037c0b980a30daa008c00d807f20ba044c08880cf1292264c052878f0f36395c48d830f0369033e088905d02e6009c00d807f0046034406785230a4a265c07e8998819f044482e8173003601fc01180d1127609f415a8445022619b40518171004e1a2c23680eb0c9a01443c980dd1d32146c17980ce8223044c33681730222417400d807f00461a2c051896112de24d407882db04fe111427884d90b5e16ac04c411382e6) (ReplayFast.packedGroup 6 0x176433980050502000c0b58523124e07fc16e800913ca0ebc00889f710e61a64222863d0256193477b8051143e1e343008141001e12644ab40118036001c493800505260afc000801105e60bd445b828304e241cc4ab85ad0ace12f404d89768023006c003800913ca0ebc0a182dd03fe00042ec8673000a0a04001816b0a66148c0eb82c5033e1e7c7f28803143e180409a81a1004e02040e2817903b5002600d8007000a0a4c15f800100121a6434b89f7143e112c749803f12ae159c45b89e08013006c003814305ba07fc0008673000a0a04001816b0a4600240cf8011058a1e746668835088a27dc0ac801b019a06fc33e869f10f1004600d8003000e00240cf814305ba07fc00085d90ce600141408293057e05ac29188b7002227dc2228045106a36b43ce90b5096a1c9c0ac89570c3e3a3a008c0710c360284138836d012e05a400c802b0096072a004c01b000e050c16e80010ce60014140800302d6148c3988fa31096211403f8835199a111485a840513ed001e00d800505020afc001816b0002148c08782f70d26003c0038673001203dc38480270022420400a80dd00a213541b184031bfe245a00ac2bf01ee000433980050502251416489148023215c42a88350f361c6425982c68013001c002810f001e004c00a400780360014087800f02a21a4c17b8293000605ac000800705d6004c0288009027205bc840885910ae1f2c20d80b502c611142678089027e0d6c258851f0a6d0026002810f001e001c00980510cfa0a4c0008533211a01fc00b80f10706398c42f813f09a61a7c25380db01b1001e002810f001e054433e82f705260afc00180010a66042c07b84270d3e008a002c00502ae006c0a8800302b6050c1838125031a007c14180c7000e04fc0a381d50075001e00d81430d1e180c18381510006056c15f80010a66031c3d1813f01ee37fc0668120800b0014003801b12ad001e0568934800b001400380ad12d61c1c13140078036001400189f712f628240038927001203140104009803625ec183801b019600042998120800f0b6c13f80010bb207fc0d48dff001e410477582f31c923a0c077807f050606e47f0400580360b6c13f80010ce6000c0b58523000a25ec5048445000e249c0ff80110202026412e800880230004342868b001e19f421382f3014d001e00d80031412111400386951f8e287a003c01b05d60b6c000800306c2212c3b3819f0026021406581eb030a079409b4005800a02b400d82db000219cc001896f120a0d8c0288013006100163488001000602b44b78005088a163a002c01b1dde0b6c72481ff0d2209fc00085d90ce6000c0b5852312de111401488230ece1bd425a88028007006c002801103fe000c15f802501ee09fc0008677000e0a443bb879d109608947248eef01de07bc668876700a20f4c07940118036000c00282bf003a001c008810b124e237448b8709004e00bc8148915089a137c85084c90156011c22a891e805f006c0018011122e249c3488007000a0afc46e886b10d2241401280f704fe000433b86d1095e215c42a862f088e1e6c22482c51ca6080c10080ef0e2a09640c840258036007400380030022001415f844d09be03dc49a8957128e054447f82f703b200941a68945004e363c85084c9008e217405588ec803b006c0038005057e197400d800700f6001415f8003013e0b74000800f002209fc02f801b016e09fc16e81ff0eee212c112876700e600c402482b500a20f4c3c540078036000c0088005057e000400380270042003c07b801d04fe07b402f879d1c9203bc7ca819102760634054402984fe0a44425401d8036001c01081c8800f03340088029000e007403a40298022006c05881e0801301fc1418dc08007000c04e82eb002200d40048129005200748424029803600440f040098036137c008807f050600240334003819a00441758003031a00da001c01b000500468458010804b006c0df40158e1202d2008cdff0036137c00282bf0002003c008801501ee00940a18957124e176413f80b703fe06a401390411dd60bcc16580ef01663e540cd8038804b003c21b807f05f200040a890410215005600d80cb01c5004600d800f0182001415f80010a6622dc008897b0cba134449382eb019607ac04e8e8904723adc68d806e802310dc03d4005803600140078d850385002601380930b8205dc2564005809e006c15589a10e12006c004800512c224ec00089a1004e020406e811d131a2424029800b9a3a21646d6909b01a9002600d800512c224ec13e89a100020024013800b00fe22dc22684df016a03dc484864b1a3a263406084c90156011c03e400b8012009c00280931d9e422c850813b031613ac0468567083e016a004c01b03bd0016002801b005d001600d8e9113420aac384802080030024000800b00421c2400d80010016285c33d8021213a029c0028309000d002e00d800f0022285c0048107004e03f450f868900ee00044ab8e91134209fc336800b01aa01ac49381971412039409589e480170bac0054011886e0022005c307194d000600d80090002003c0058707142d003600d81a51325002e00d80090002003c336843712f6255c02789a105b6002c175811b019601442ef863100fe00343ce884b1b121b940fe819f0312040a006c27d056a))) (q (q (ReplayFast.packedGroup 3 0xa4c15f8007001a003c05a801b0006001c020815a8013000c0038009031a0044842891a8023006c001800505260afc003800d001e00040ad85d90ce628240b581ff05ba100c1a6870909a61e7c013808100b203746d68779129228044ec853b044a3f9c7f240098036000c003815b000a2824349807f1ada246c1a687091b1e009c06e885d0aae2762003c0091ada006c00482eb0002001c0a185d90ce6000c2998051033e255c16d86e5109a09943e18011211a0c344f28121011e01cc2c440118036000400381430bb219cc001819f12ae0b6c3728845199a1f9c0028293057e01fc45b82328013006c00080070286) (ReplayFast.packedGroup 2 0x12f447e80bd005a2422005c01b000a0024010804f12c224ec4d08011004e0004009808101ba2424005898c80230024141807f061a073a006c005009e0aaa004c01b000a013c0ef4007800600140278992800b006c0018001000a0a040038a0902b619cc004891b05ba0d343ce8291129100260048003000a)) (q (ReplayFast.packedGroup 1 0x3c00281c280030044000800d0ce600240138007000a000c29985230d5e19f401080d7009e24ec4b088f5001601440e380eb1322112c34f881d0492) (ReplayFast.packedGroup 0 0x27801b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23414 : (runProg 6 (evenMask 217) (s23414,get4 s23414 0) p23414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h87 h92 h96 h106 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s23414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1041 53),(R (R Z5818 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2001,Z7221,Z2001,Z2001⟩,(R u53 Z2809 53)⟩,⟨⟨(R u78 Z268 78),Z4412,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1248 57),Z6066,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z7599,Z2216,Z2216⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u78 Z634 78),(R Z5084 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6409,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,(R Z2423 u48 48),(R Z3260 u128 128)⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5500,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u4 Z1822 4),Z6721,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2700,Z3547⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨Z1098,(R (R Z5847 u48 48) u112 112),Z1098,Z1098⟩,⟨Z2033,Z7262,Z2033,Z2033⟩,(R u64 Z2868 64)⟩,⟨⟨(R u87 Z327 87),(R (R Z4660 u48 48) u112 112),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1381,Z6202,Z1381,Z1381⟩,⟨(R Z2267 u48 48),(R Z7720 u92 92),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u121 Z3029 121)⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z5174 u48 48) u112 112),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u96 Z1646 96),Z6482,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2452 u112 112),Z3352⟩,⟨⟨(R u65 Z851 65),(R (R Z5571 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),Z6860,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2724 53),Z3595⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1160 87),Z5867,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2082 u112 112),Z7341,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u68 Z367 68),Z4919,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1450,Z6278,Z1450,Z1450⟩,⟨Z2320,Z7812,Z2320,Z2320⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z717,(R (R (R Z5356 u48 48) u90 90) u112 112),Z717,Z717⟩,⟨(R Z1734 u42 42),Z6541,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2601,Z3422⟩,⟨⟨Z917,Z5693,Z917,Z917⟩,⟨(R u117 Z1917 117),Z6934,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2744 117),Z3651⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4052,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1207 u23 23) u32 32),Z6002,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u106 Z2176 106),Z7449,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z544 u76 76),(R (R Z5022 u48 48) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 Z1528 96),Z6340,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u78 Z2383 78),(R u64 Z3172 64)⟩,⟨⟨Z740,(R (R Z5424 u48 48) u112 112),Z740,Z740⟩,⟨Z1787,Z6614,Z1787,Z1787⟩,Z2660,Z3477⟩,⟨⟨(R u4 Z980 4),(R (R Z5735 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1962,Z7173,Z1962,Z1962⟩,(R u53 Z2762 53),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R (R Z5822 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2009,(R Z7238 u92 92),Z2009,Z2009⟩,(R u117 Z2833 117)⟩,⟨⟨Z281,(R (R Z4488 u48 48) u112 112),Z281,Z281⟩,⟨(R (R Z1282 u73 73) u90 90),Z6082,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2224,Z7646,Z2224,Z2224⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5108 u48 48) u112 112),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u96 Z1585 96),Z6426,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2440,(R u64 Z3266 64)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5530,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u4 Z1831 4),Z6776,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2705,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,(R (R Z5851 u48 48) u112 112),Z1113,Z1113⟩,⟨(R Z2056 u48 48),Z7287,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2882⟩,⟨⟨(R u4 Z339 4),(R (R Z4668 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1389 u92 92),Z6218,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2276,Z7745,Z2276,Z2276⟩,(R u121 Z3039 121)⟩,⟨⟨Z705,Z5186,Z705,Z705⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6494 u92 92),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u57 (R u53 Z2525 53) 57),Z3359⟩,⟨⟨Z882,Z5585,Z882,Z882⟩,⟨Z1871,Z6901,Z1871,Z1871⟩,(R u53 Z2729 53),Z3620⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1165 87),Z5954,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u57 Z2099 57),Z7367,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z378 68),(R Z4950 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1471,Z6302,Z1471,Z1471⟩,⟨Z2342,Z7840,Z2342,Z2342⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z721,(R (R (R Z5390 u48 48) u90 90) u112 112),Z721,Z721⟩,⟨(R u106 Z1740 106),Z6550,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2608,Z3428⟩,⟨⟨Z941,Z5699,Z941,Z941⟩,⟨Z1931,Z6942,Z1931,Z1931⟩,(R u117 Z2749 117),Z3683⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4161 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z6018,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z7477,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z5037 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1536 78),(R Z6358 u92 92),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u106 (R u78 Z2393 78) 106),(R Z3206 u128 128)⟩,⟨⟨Z744,Z5455,Z744,Z744⟩,⟨Z1797,Z6634,Z1797,Z1797⟩,Z2667,Z3498⟩,⟨⟨(R u4 Z987 4),Z5741,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,Z7184,Z1973,Z1973⟩,(R u117 Z2782 117),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5839 u48 48) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2021,Z7250,Z2021,Z2021⟩,(R u117 Z2843 117)⟩,⟨⟨(R Z306 u23 23),Z4548,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R Z1313 u10 10),Z6094,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2237,Z7674,Z2237,Z2237⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5134,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u96 Z1589 96),Z6442,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2444,Z3317⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5552 u48 48) u112 112),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1837 4),Z6803,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2710,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,Z5856,Z1124,Z1124⟩,⟨Z2062,Z7301,Z2062,Z2062⟩,Z2904⟩,⟨⟨(R u4 Z346 4),Z4708,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1396,Z6234,Z1396,Z1396⟩,⟨Z2299,Z7757,Z2299,Z2299⟩,(R u64 Z3057 64)⟩,⟨⟨Z709,Z5192,Z709,Z709⟩,⟨(R u1 Z1677 1),(R Z6518 u92 92),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3378⟩,⟨⟨Z891,(R (R Z5680 u48 48) u112 112),Z891,Z891⟩,⟨(R u117 Z1900 117),Z6908,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2736 53),Z3637⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1176 87),Z5974,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2121 121),Z7392,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z512,Z4960,Z512,Z512⟩,⟨Z1496,Z6314,Z1496,Z1496⟩,Z2347,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z725,(R (R (R Z5399 u48 48) u90 90) u112 112),Z725,Z725⟩,⟨(R u106 Z1749 106),Z6560,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2623,Z3462⟩,⟨⟨(R u87 Z954 87),Z5705,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1939,(R Z6982 u92 92),Z1939,Z1939⟩,Z2753,Z3690⟩⟩,⟨⟨⟨Z225,Z4184,Z225,Z225⟩,⟨(R u96 Z1222 96),Z6038,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z7528,Z2194,Z2194⟩,(R u57 Z2950 57)⟩,⟨⟨Z615,(R (R Z5041 u48 48) u112 112),Z615,Z615⟩,⟨(R u78 Z1546 78),Z6370,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2414,Z3211⟩,⟨⟨Z749,Z5486,Z749,Z749⟩,⟨Z1805,Z6646,Z1805,Z1805⟩,Z2690,Z3505⟩,⟨⟨(R u68 Z1002 68),(R (R Z5798 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,Z7192,Z1977,Z1977⟩,(R u117 Z2786 117),Z3741⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3797,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1087,(R (R Z5843 u48 48) u112 112),Z1087,Z1087⟩,⟨Z2027,Z7254,Z2027,Z2027⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u87 Z317 87),Z4636,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1349,Z6186,Z1349,Z1349⟩,⟨Z2241,Z7685,Z2241,Z2241⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z688 78),Z5163,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u87 Z1599 87),Z6466,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R Z2448 u112 112),Z3331⟩,⟨⟨(R u65 Z840 65),(R (R Z5567 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z6833 u92 92),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2716,Z3589⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1128,Z5861,Z1128,Z1128⟩,⟨(R Z2077 u112 112),Z7326,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z353 4),(R Z4905 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1415 u32 32),Z6254,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2313,Z7780,Z2313,Z2313⟩,(R u64 Z3071 64)⟩,⟨⟨Z713,(R Z5328 u90 90),Z713,Z713⟩,⟨(R u65 Z1700 65),Z6533,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2582,Z3385⟩,⟨⟨(R Z913 u66 66),(R (R Z5689 u48 48) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u117 Z1909 117),Z6917,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2740 117),Z3644⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3884,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1180 87),Z5989,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z7430,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R u121 Z2935 121)⟩,⟨⟨Z538,Z4977,Z538,Z538⟩,⟨Z1505,Z6330,Z1505,Z1505⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z732,(R Z5407 u90 90),Z732,Z732⟩,⟨(R Z1761 u66 66),Z6594,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2645,Z3470⟩,⟨⟨Z970,(R (R Z5725 u48 48) u112 112),Z970,Z970⟩,⟨Z1949,Z7006,Z1949,Z1949⟩,(R u53 Z2758 53),Z3718⟩⟩,⟨⟨⟨(R Z253 u14 14),Z4352,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1228 96),Z6054,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,Z7588,Z2210,Z2210⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z627 78),Z5046,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1569,Z6386,Z1569,Z1569⟩,Z2418,Z3237⟩,⟨⟨Z754,(R (R Z5492 u48 48) u112 112),Z754,Z754⟩,⟨Z1815,Z6678,Z1815,Z1815⟩,Z2695,Z3531⟩,⟨⟨(R u68 Z1015 68),Z5804,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,Z7200,Z1984,Z1984⟩,Z2805,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),(R (R Z5819 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2004,Z7228,Z2004,Z2004⟩,(R u53 Z2817 53)⟩,⟨⟨(R u78 Z269 78),Z4416,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1274 121),Z6070,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z7603,Z2220,Z2220⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u78 Z635 78),(R Z5087 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1582 96),Z6410,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2426 u48 48),(R Z3261 u128 128)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5501,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u4 Z1825 4),Z6725,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2701,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3805,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,(R (R Z5848 u48 48) u112 112),Z1100,Z1100⟩,⟨(R Z2052 u48 48),Z7263,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u64 Z2876 64)⟩,⟨⟨Z329,(R (R Z4661 u48 48) u112 112),Z329,Z329⟩,⟨Z1384,Z6206,Z1384,Z1384⟩,⟨(R (R Z2268 u42 42) u48 48),Z7733,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R (R Z5175 u48 48) u112 112),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z6484,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3353⟩,⟨⟨(R u65 Z854 65),Z5576,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),Z6871,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2725 53),Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1161 87),Z5868,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2083,(R Z7350 u92 92),Z2083,Z2083⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z372 68),Z4920,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1464,Z6286,Z1464,Z1464⟩,⟨Z2321,Z7821,Z2321,Z2321⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z718,(R Z5365 u90 90),Z718,Z718⟩,⟨Z1735,Z6545,Z1735,Z1735⟩,Z2602,Z3424⟩,⟨⟨Z921,Z5694,Z921,Z921⟩,⟨Z1919,Z6936,Z1919,Z1919⟩,(R u117 Z2745 117),Z3675⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4096 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),Z6006,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z7450,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z551 4),Z5023,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6342,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,(R u78 Z2384 78),(R u64 Z3174 64)⟩,⟨⟨Z741,Z5429,Z741,Z741⟩,⟨Z1788,Z6618,Z1788,Z1788⟩,Z2661,Z3489⟩,⟨⟨(R u4 Z982 4),(R (R Z5736 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1963,Z7176,Z1963,Z1963⟩,(R u53 Z2763 53),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),Z5827,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,(R Z7242 u92 92),Z2010,Z2010⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z302 u23 23),(R (R Z4528 u48 48) u112 112),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1299,Z6086,Z1299,Z1299⟩,⟨Z2225,Z7649,Z2225,Z2225⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z680 78),Z5111,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1586 96),Z6430,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2441,(R u64 Z3269 64)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5534,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1833 4),Z6783,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2706,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,(R (R Z5852 u48 48) u112 112),Z1114,Z1114⟩,⟨Z2057,Z7290,Z2057,Z2057⟩,Z2895⟩,⟨⟨(R u4 Z340 4),(R (R Z4672 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1390 u92 92),Z6222,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2282 106),Z7748,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 Z3040 121)⟩,⟨⟨Z706,Z5187,Z706,Z706⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z6502 u92 92),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R u121 (R u117 Z2538 117) 121),Z3372⟩,⟨⟨Z885,Z5586,Z885,Z885⟩,⟨(R u53 Z1874 53),Z6902,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2731 53),Z3632⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1169 87),Z5962,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7368,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z379 68),(R Z4951 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1472,(R Z6306 u92 92),Z1472,Z1472⟩,Z2344,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z722,(R Z5396 u90 90),Z722,Z722⟩,⟨(R u106 Z1743 106),Z6553,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2610,Z3430⟩,⟨⟨(R u87 Z944 87),Z5702,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1933,Z6943,Z1933,Z1933⟩,(R u117 Z2750 117),Z3684⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4163 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z6020,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u106 Z2183 106),Z7483,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z2946⟩,⟨⟨(R u4 Z564 4),(R (R Z5038 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6361,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,Z2401,(R Z3207 u128 128)⟩,⟨⟨Z746,(R (R Z5474 u48 48) u112 112),Z746,Z746⟩,⟨Z1799,Z6638,Z1799,Z1799⟩,Z2668,Z3500⟩,⟨⟨(R u4 Z989 4),Z5745,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,Z7185,Z1974,Z1974⟩,(R u117 Z2783 117),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R (R Z5840 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2024,Z7251,Z2024,Z2024⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z307 u23 23),(R (R Z4596 u48 48) u112 112),(R Z307 u23 23),(R Z307 u23 23)⟩,⟨Z1341,Z6170,Z1341,Z1341⟩,⟨Z2238,Z7675,Z2238,Z2238⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z5135,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u87 Z1594 87),Z6453,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2445,Z3319⟩,⟨⟨Z811,(R (R Z5559 u48 48) u112 112),Z811,Z811⟩,⟨(R u4 Z1838 4),Z6815,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2713,Z3579⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3835,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1125,Z5858,Z1125,Z1125⟩,⟨Z2066,Z7303,Z2066,Z2066⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z347 4),Z4716,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1397,Z6242,Z1397,Z1397⟩,⟨Z2302,Z7760,Z2302,Z2302⟩,Z3068⟩,⟨⟨Z710,(R Z5315 u90 90),Z710,Z710⟩,⟨(R u65 Z1689 65),(R Z6522 u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2560,Z3380⟩,⟨⟨Z897,Z5685,Z897,Z897⟩,⟨(R u117 Z1903 117),Z6911,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2737 117),Z3639⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3881,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u87 Z1177 87),Z5978,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2123 121),Z7401,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z514,Z4964,Z514,Z514⟩,⟨Z1497,Z6318,Z1497,Z1497⟩,Z2348,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z728,(R (R (R Z5400 u48 48) u90 90) u112 112),Z728,Z728⟩,⟨Z1750,Z6561,Z1750,Z1750⟩,Z2634,Z3465⟩,⟨⟨(R u87 Z956 87),Z5706,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1942,Z6992,Z1942,Z1942⟩,(R u53 Z2755 53),Z3691⟩⟩,⟨⟨⟨Z228,Z4188,Z228,Z228⟩,⟨(R u96 Z1223 96),Z6042,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,Z7575,Z2196,Z2196⟩,(R u57 Z2951 57)⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨Z1553,Z6374,Z1553,Z1553⟩,Z2415,(R u64 Z3218 64)⟩,⟨⟨Z751,(R (R Z5488 u48 48) u112 112),Z751,Z751⟩,⟨Z1808,Z6654,Z1808,Z1808⟩,Z2691,Z3506⟩,⟨⟨(R u68 Z1006 68),(R (R Z5799 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1981,Z7193,Z1981,Z1981⟩,(R u117 Z2787 117),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R Z5844 u48 48) u112 112),Z1088,Z1088⟩,⟨Z2028,Z7255,Z2028,Z2028⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u87 Z321 87),(R (R Z4652 u48 48) u112 112),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1358,Z6193,Z1358,Z1358⟩,⟨Z2242,(R Z7688 u92 92),Z2242,Z2242⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5165 u48 48) u112 112),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u96 Z1634 96),Z6470,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z2449 u112 112),Z3337⟩,⟨⟨(R u65 Z843 65),(R (R Z5568 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z6836 u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2717,Z3591⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1156 87),Z5862,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2078 u112 112),Z7334,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u68 Z361 68),Z4906,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),Z6258,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2316,Z7785,Z2316,Z2316⟩,Z3072⟩,⟨⟨Z714,(R (R (R Z5333 u48 48) u90 90) u112 112),Z714,Z714⟩,⟨Z1706,Z6534,Z1706,Z1706⟩,Z2585,Z3386⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z5690 u48 48) u112 112),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u117 Z1911 117),Z6922,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2741 117),Z3645⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1181 87),Z5990,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z7432,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z540 u73 73) u76 76),(R (R Z4995 u48 48) u112 112),(R (R Z540 u73 73) u76 76),(R (R Z540 u73 73) u76 76)⟩,⟨Z1507,Z6333,Z1507,Z1507⟩,(R u106 Z2379 106),Z3158⟩,⟨⟨Z736,(R Z5411 u90 90),Z736,Z736⟩,⟨Z1765,Z6602,Z1765,Z1765⟩,Z2647,Z3471⟩,⟨⟨(R u4 Z973 4),Z5730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1951,Z7007,Z1951,Z1951⟩,(R u53 Z2759 53),Z3719⟩⟩,⟨⟨⟨(R Z254 u14 14),Z4356,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,(R Z6058 u92 92),Z1235,Z1235⟩,⟨Z2212,Z7594,Z2212,Z2212⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z628 78),Z5053,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1572,Z6390,Z1572,Z1572⟩,Z2419,Z3256⟩,⟨⟨Z755,(R (R Z5493 u48 48) u112 112),Z755,Z755⟩,⟨Z1816,Z6682,Z1816,Z1816⟩,Z2697,Z3534⟩,⟨⟨(R Z1018 u92 92),Z5811,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1986,Z7205,Z1986,Z1986⟩,Z2806,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5820 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2007,Z7229,Z2007,Z2007⟩,(R u53 Z2818 53)⟩,⟨⟨(R u78 Z274 78),Z4420,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1276 121),Z6074,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,Z7620,Z2221,Z2221⟩,Z2999⟩,⟨⟨Z640,(R (R Z5095 u48 48) u112 112),Z640,Z640⟩,⟨(R u96 Z1583 96),Z6418,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2438,Z3263⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z5506,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1827 4),Z6754,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2703,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R Z5849 u48 48) u112 112),Z1101,Z1101⟩,⟨Z2053,Z7280,Z2053,Z2053⟩,(R u64 Z2877 64)⟩,⟨⟨Z334,(R (R Z4663 u48 48) u112 112),Z334,Z334⟩,⟨Z1387,Z6210,Z1387,Z1387⟩,⟨(R u106 Z2270 106),Z7735,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R (R Z5176 u48 48) u112 112),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z6486,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,(R u57 (R u53 Z2518 53) 57),Z3355⟩,⟨⟨Z859,Z5582,Z859,Z859⟩,⟨(R u68 Z1863 68),Z6872,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2726 53),Z3606⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1163 87),Z5871,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u57 Z2095 57),Z7353,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z373 68),(R Z4938 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1469,Z6294,Z1469,Z1469⟩,⟨Z2325,Z7837,Z2325,Z2325⟩,(R Z3102 u92 92)⟩,⟨⟨Z719,(R (R (R Z5366 u48 48) u90 90) u112 112),Z719,Z719⟩,⟨(R Z1736 u42 42),Z6546,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2605,Z3425⟩,⟨⟨(R Z938 u23 23),Z5695,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1924,Z6937,Z1924,Z1924⟩,(R u117 Z2747 117),Z3677⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4108,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z6010,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z7458,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z5029 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),Z6350,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u106 Z2391 106),Z3183⟩,⟨⟨Z742,(R (R Z5447 u48 48) u112 112),Z742,Z742⟩,⟨Z1789,Z6622,Z1789,Z1789⟩,Z2665,Z3491⟩,⟨⟨(R u4 Z984 4),(R (R Z5737 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,Z7178,Z1971,Z1971⟩,(R u117 Z2780 117),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5837,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2012,Z7248,Z2012,Z2012⟩,(R u117 Z2835 117)⟩,⟨⟨Z303,Z4540,Z303,Z303⟩,⟨Z1310,Z6090,Z1310,Z1310⟩,⟨Z2233,Z7650,Z2233,Z2233⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z681 78),Z5114,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u87 Z1587 87) 96),Z6434,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,Z2442,(R u64 Z3275 64)⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z5535 u48 48) u112 112),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u4 Z1834 4),Z6787,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2707,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3828,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,Z5854,Z1115,Z1115⟩,⟨Z2059,Z7297,Z2059,Z2059⟩,Z2898⟩,⟨⟨(R u4 Z341 4),Z4696,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1391 u92 92),Z6224,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7751,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u121 Z3041 121)⟩,⟨⟨Z707,Z5188,Z707,Z707⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z6510 u92 92),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,(R u121 (R u117 Z2544 117) 121),Z3373⟩,⟨⟨Z887,(R (R Z5656 u48 48) u112 112),Z887,Z887⟩,⟨(R u53 Z1879 53),Z6905,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2732 53),Z3633⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1172 87),Z5966,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7374,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z398 1),Z4952,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,Z6309,Z1473,Z1473⟩,Z2345,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z723,(R (R (R Z5397 u48 48) u90 90) u112 112),Z723,Z723⟩,⟨Z1744,Z6554,Z1744,Z1744⟩,Z2611,Z3445⟩,⟨⟨(R u87 Z948 87),Z5703,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1935,Z6949,Z1935,Z1935⟩,(R u117 Z2751 117),Z3686⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4164 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z6022,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2189,Z7509,Z2189,Z2189⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z5039 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1541 96),Z6362,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2412,(R Z3208 u128 128)⟩,⟨⟨Z747,Z5479,Z747,Z747⟩,⟨Z1802,Z6642,Z1802,Z1802⟩,Z2671,Z3501⟩,⟨⟨(R u4 Z990 4),(R (R Z5789 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z7186,Z1975,Z1975⟩,(R u117 Z2784 117),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z5841 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2025,Z7252,Z2025,Z2025⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u87 Z315 87),Z4616,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1346,Z6174,Z1346,Z1346⟩,⟨Z2239,Z7682,Z2239,Z2239⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R (R Z5141 u48 48) u112 112),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u87 Z1597 87),Z6454,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2446,Z3321⟩,⟨⟨(R u1 Z814 1),Z5564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z6825,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2714,Z3583⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3837,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1126,Z5859,Z1126,Z1126⟩,⟨Z2068,Z7304,Z2068,Z2068⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z351 4),Z4724,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1398,(R Z6250 u92 92),Z1398,Z1398⟩,⟨Z2304,Z7763,Z2304,Z2304⟩,(R u64 Z3069 64)⟩,⟨⟨Z711,(R (R (R Z5320 u48 48) u90 90) u112 112),Z711,Z711⟩,⟨(R u65 Z1692 65),(R Z6524 u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2576,Z3382⟩,⟨⟨Z903,(R (R Z5687 u48 48) u112 112),Z903,Z903⟩,⟨(R u117 Z1905 117),Z6913,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2738 117),Z3641⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,⟨(R u87 Z1178 87),Z5982,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2126 121),(R Z7412 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z515,(R (R Z4972 u48 48) u112 112),Z515,Z515⟩,⟨Z1498,Z6322,Z1498,Z1498⟩,Z2356,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z729,(R (R (R Z5401 u48 48) u90 90) u112 112),Z729,Z729⟩,⟨(R u106 Z1752 106),Z6562,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2635,Z3467⟩,⟨⟨(R u87 Z961 87),Z5707,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1944,Z6997,Z1944,Z1944⟩,(R u53 Z2756 53),Z3692⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4312 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1224,Z6046,Z1224,Z1224⟩,⟨Z2198,(R Z7578 u92 92),Z2198,Z2198⟩,(R u57 Z2953 57)⟩,⟨⟨Z619,Z5044,Z619,Z619⟩,⟨Z1565,Z6378,Z1565,Z1565⟩,Z2416,(R u64 Z3220 64)⟩,⟨⟨Z752,(R (R Z5490 u48 48) u112 112),Z752,Z752⟩,⟨Z1813,Z6658,Z1813,Z1813⟩,Z2693,Z3527⟩,⟨⟨(R u68 Z1008 68),(R (R Z5800 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,Z7198,Z1982,Z1982⟩,(R u117 Z2788 117),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z5845 u48 48) u112 112),Z1090,Z1090⟩,⟨Z2029,Z7258,Z2029,Z2029⟩,Z2859⟩,⟨⟨Z322,(R (R Z4656 u48 48) u112 112),Z322,Z322⟩,⟨Z1364,Z6194,Z1364,Z1364⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7694 u92 92),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5172 u48 48) u112 112),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u96 Z1635 96),Z6474,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2450 u112 112),Z3341⟩,⟨⟨(R u65 Z845 65),(R (R Z5569 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),Z6839,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2718,Z3593⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1157 87),Z5865,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2080 u112 112),Z7337,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z365 68),Z4907,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),Z6262,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2318,Z7791,Z2318,Z2318⟩,Z3086⟩,⟨⟨Z715,(R Z5336 u90 90),Z715,Z715⟩,⟨Z1712,Z6537,Z1712,Z1712⟩,Z2598,Z3388⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z5691 u48 48) u112 112),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u117 Z1913 117),Z6923,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2742 117),Z3647⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3886,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1182,Z5994,Z1182,Z1182⟩,⟨(R u106 Z2173 106),(R Z7434 u92 92),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z5000,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1509,Z6334,Z1509,Z1509⟩,(R u106 Z2380 106),(R u64 Z3170 64)⟩,⟨⟨Z737,(R Z5413 u90 90),Z737,Z737⟩,⟨Z1770,Z6606,Z1770,Z1770⟩,Z2648,Z3472⟩,⟨⟨(R u4 Z976 4),(R (R Z5732 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1952,Z7020,Z1952,Z1952⟩,(R u53 Z2760 53),Z3722⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z4396 u48 48) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1239 57),Z6061,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z7595,Z2214,Z2214⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u78 Z629 78),Z5055,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1574 u23 23) u32 32),Z6394,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,Z2420,(R Z3258 u128 128)⟩,⟨⟨Z756,Z5494,Z756,Z756⟩,⟨Z1817,Z6694,Z1817,Z1817⟩,Z2698,Z3545⟩,⟨⟨Z1023,Z5812,Z1023,Z1023⟩,⟨Z1995,Z7217,Z1995,Z1995⟩,(R u53 Z2807 53),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),(R (R Z5821 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,Z7235,Z2008,Z2008⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z277 u66 66),Z4472,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u121 Z1279 121),Z6078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z7640 u92 92),Z2222,Z2222⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z651 u73 73),Z5100,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6422,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,Z2439,(R u64 Z3265 64)⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5525 u48 48) u112 112),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1828 4),Z6761,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2704,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R Z5850 u48 48) u112 112),Z1108,Z1108⟩,⟨(R Z2055 u48 48),Z7281,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z4664 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1388 u92 92),Z6214,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u106 Z2271 106),Z7737,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z702 78),(R (R Z5177 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z6493 u92 92),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,(R u57 (R u53 Z2524 53) 57),Z3357⟩,⟨⟨Z864,Z5583,Z864,Z864⟩,⟨(R u68 Z1864 68),Z6878,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2728 53),Z3613⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1164 87),Z5914,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u57 Z2097 57),Z7359,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1470,Z6298,Z1470,Z1470⟩,⟨Z2336,Z7838,Z2336,Z2336⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z720,(R (R (R Z5383 u48 48) u90 90) u112 112),Z720,Z720⟩,⟨(R Z1737 u42 42),Z6549,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2607,Z3427⟩,⟨⟨(R Z940 u23 23),Z5698,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1929,Z6940,Z1929,Z1929⟩,(R u117 Z2748 117),Z3682⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4128 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1212 87),Z6014,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z7459,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z5036 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1534 78),Z6354,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u106 (R u78 Z2392 78) 106),(R Z3205 u128 128)⟩,⟨⟨Z743,Z5449,Z743,Z743⟩,⟨Z1792,Z6630,Z1792,Z1792⟩,Z2666,Z3495⟩,⟨⟨(R u4 Z986 4),Z5740,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,Z7179,Z1972,Z1972⟩,(R u117 Z2781 117),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5838 u48 48) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2018,Z7249,Z2018,Z2018⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R Z304 u23 23),Z4544,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R Z1311 u10 10),Z6092,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2236,Z7664,Z2236,Z2236⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z682 78),(R (R Z5131 u48 48) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6438,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,Z2443,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩,⟨⟨(R u96 Z792 96),Z5540,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1836 4),Z6789,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2709,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,Z5855,Z1123,Z1123⟩,⟨Z2060,Z7298,Z2060,Z2060⟩,Z2901⟩,⟨⟨(R u4 Z345 4),Z4704,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1392 u92 92),Z6226,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z7756,Z2295,Z2295⟩,Z3052⟩,⟨⟨Z708,Z5191,Z708,Z708⟩,⟨(R u1 Z1663 1),(R Z6514 u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2550 117) 121),Z3375⟩,⟨⟨Z888,(R (R Z5673 u48 48) u112 112),Z888,Z888⟩,⟨(R u53 Z1885 53),Z6907,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2735 53),Z3635⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1174 87),Z5970,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7386,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z4959 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1495,Z6310,Z1495,Z1495⟩,Z2346,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z724,(R (R (R Z5398 u48 48) u90 90) u112 112),Z724,Z724⟩,⟨(R u106 Z1746 106),Z6557,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2613,Z3447⟩,⟨⟨(R u87 Z950 87),Z5704,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1937,Z6962,Z1937,Z1937⟩,(R u117 Z2752 117),Z3689⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4176,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),Z6034,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2193,Z7522,Z2193,Z2193⟩,(R u57 Z2948 57)⟩,⟨⟨Z599,(R (R Z5040 u48 48) u112 112),Z599,Z599⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6366,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,Z2413,Z3209⟩,⟨⟨Z748,(R (R Z5481 u48 48) u112 112),Z748,Z748⟩,⟨Z1803,Z6644,Z1803,Z1803⟩,Z2677,Z3503⟩,⟨⟨(R u68 Z999 68),(R (R Z5796 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,Z7190,Z1976,Z1976⟩,(R u117 Z2785 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5842 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2026,Z7253,Z2026,Z2026⟩,(R u117 Z2846 117)⟩,⟨⟨Z316,(R (R Z4624 u48 48) u112 112),Z316,Z316⟩,⟨Z1347,Z6178,Z1347,Z1347⟩,⟨Z2240,Z7683,Z2240,Z2240⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z686 78),(R (R Z5158 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1598,Z6462,Z1598,Z1598⟩,Z2447,Z3323⟩,⟨⟨Z833,(R (R Z5566 u48 48) u112 112),Z833,Z833⟩,⟨(R u68 Z1851 68),Z6826,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2715,Z3585⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3839,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1127,Z5860,Z1127,Z1127⟩,⟨Z2072,Z7305,Z2072,Z2072⟩,Z2908⟩,⟨⟨(R u4 Z352 4),Z4732,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1410,Z6253,Z1410,Z1410⟩,⟨Z2310,Z7776,Z2310,Z2310⟩,(R u64 Z3070 64)⟩,⟨⟨Z712,(R Z5325 u90 90),Z712,Z712⟩,⟨(R u65 Z1698 65),(R Z6526 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2581,Z3384⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R Z5688 u48 48) u112 112),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u117 Z1907 117),Z6914,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2739 117),Z3642⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1179 87),(R Z5986 u92 92),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u106 Z2164 106),Z7428,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2934 121)⟩,⟨⟨Z518,Z4975,Z518,Z518⟩,⟨Z1500,Z6326,Z1500,Z1500⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z731,(R (R (R Z5402 u48 48) u90 90) u112 112),Z731,Z731⟩,⟨(R u106 Z1755 106),Z6570,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2639,Z3469⟩,⟨⟨Z967,(R (R Z5718 u48 48) u112 112),Z967,Z967⟩,⟨Z1948,Z6998,Z1948,Z1948⟩,(R u53 Z2757 53),Z3696⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4344 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1226 96),Z6050,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,(R Z7582 u92 92),Z2207,Z2207⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z621 u14 14),Z5045,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1566,Z6382,Z1566,Z1566⟩,Z2417,(R u64 Z3221 64)⟩,⟨⟨Z753,(R (R Z5491 u48 48) u112 112),Z753,Z753⟩,⟨Z1814,Z6666,Z1814,Z1814⟩,Z2694,Z3530⟩,⟨⟨(R u68 Z1012 68),(R (R Z5801 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1983,Z7199,Z1983,Z1983⟩,(R u117 Z2789 117),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z5846 u48 48) u112 112),Z1093,Z1093⟩,⟨Z2030,Z7259,Z2030,Z2030⟩,(R u64 Z2864 64)⟩,⟨⟨(R u87 Z323 87),(R (R Z4657 u48 48) u112 112),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1367,Z6196,Z1367,Z1367⟩,⟨(R Z2266 u42 42),(R Z7699 u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R (R Z5173 u48 48) u112 112),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u96 Z1640 96),Z6478,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2451 u112 112),Z3351⟩,⟨⟨(R u65 Z849 65),(R (R Z5570 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),Z6845,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2722 53),Z3594⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1158 87),Z5866,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2081 u112 112),Z7340,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z4914 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,Z6270,Z1447,Z1447⟩,⟨Z2319,Z7805,Z2319,Z2319⟩,(R Z3099 u128 128)⟩,⟨⟨Z716,(R Z5339 u90 90),Z716,Z716⟩,⟨Z1724,Z6538,Z1724,Z1724⟩,Z2599,Z3390⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R Z5692 u48 48) u112 112),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u117 Z1914 117),Z6929,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2743 117),Z3649⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3891,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5998,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u106 (R u74 Z2175 74) 106),Z7445,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z543 u73 73) u76 76),(R (R Z5005 u48 48) u112 112),(R (R Z543 u73 73) u76 76),(R (R Z543 u73 73) u76 76)⟩,⟨Z1518,Z6338,Z1518,Z1518⟩,(R u106 (R u78 Z2381 78) 106),(R u64 Z3171 64)⟩,⟨⟨Z738,(R Z5417 u90 90),Z738,Z738⟩,⟨Z1782,Z6610,Z1782,Z1782⟩,Z2649,Z3475⟩,⟨⟨(R u4 Z978 4),(R (R Z5734 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1961,Z7031,Z1961,Z1961⟩,(R u53 Z2761 53),Z3725⟩⟩,⟨⟨⟨(R u78 Z263 78),Z4408,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1242 57),Z6062,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z7598,Z2215,Z2215⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5081 u48 48) u90 90) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1580 96),Z6402,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2421,(R Z3259 u128 128)⟩,⟨⟨Z758,Z5496,Z758,Z758⟩,⟨Z1818,Z6716,Z1818,Z1818⟩,Z2699,Z3546⟩,⟨⟨(R u53 Z1032 53),(R (R Z5817 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1998,Z7220,Z1998,Z1998⟩,(R u53 Z2808 53),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23414 ok23414)
