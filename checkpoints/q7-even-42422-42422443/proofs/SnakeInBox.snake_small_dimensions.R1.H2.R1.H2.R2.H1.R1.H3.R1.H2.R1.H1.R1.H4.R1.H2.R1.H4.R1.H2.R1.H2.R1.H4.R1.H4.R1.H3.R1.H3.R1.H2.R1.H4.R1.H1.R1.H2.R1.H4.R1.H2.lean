import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s26023 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 119859250970682) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019321196232862) (lf 1080989269927788644) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394310) (lf 7969849215037097885734) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 10604306486) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 1035947772606201900) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 1022413882503069718) (lf 14027399367) (lf 14027399367)) (lf 15906480301)) (node (node (lf 10134659219) (lf 1144013270325116980) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1008923976355463220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 1022424879364341808) (lf 123709085556881) (lf 123709085556881)) (lf 17114783975)) (node (node (lf 102815008776339) (lf 126458870685798) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 1026940574290968634) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331868826) (lf 7010483402019495477262) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260687))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 15034171550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1450145) (lf 1022399588180606988) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 7969876248729490063420) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 783720902088310828) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 6862999539014284247086) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794251) (lf 1022425977399590938) (lf 1794251) (lf 1794251)) (lf 1958063)) (node (node (lf 1237015) (lf 112162669371450) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 9371981916323250487348) (lf 1466419) (lf 1466419)) (node (lf 729109) (lf 1044959920468590648) (lf 729109) (lf 729109)) (lf 16712016089)) (node (node (lf 103364831690900) (lf 1144039658134208519) (lf 103364831690900) (lf 103364831690900)) (node (lf 1531963) (lf 1026938376475672662) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 7231952420594004721684) (lf 17114587355) (lf 17114587355)) (lf 3211553))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 1144050655398183032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 1022398488803180558) (lf 125907840344261) (lf 125907840344261)) (lf 892971)) (node (node (lf 11745239183) (lf 1116987274514333740) (lf 11745239183) (lf 11745239183)) (node (lf 26941189349415) (lf 9150422825756193669166) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027415751) (lf 891800693793931296) (lf 14027415751) (lf 14027415751)) (lf 1666396739890462770)) (node (node (lf 5972893719) (lf 1144016568994218042) (lf 5972893719) (lf 5972893719)) (node (lf 11363464596172608782372) (lf 1035945568885194806) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119311441748119) (lf 1022431477776384068) (lf 119311441748119) (lf 119311441748119)) (lf 14093884494345342271550)) (node (node (lf 7010483411371519295630) (lf 119858311446572) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548349) (lf 1144040762880540774) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 7010609509406131847194) (lf 15101272225) (lf 15101272225)) (lf 3440943))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 981886984891351084) (lf 11879653541) (lf 11879653541)) (node (lf 15503777987) (lf 1022408384810631188) (lf 15503777987) (lf 15503777987)) (lf 2056395)) (node (node (lf 5436219409) (lf 1144009971790233646) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221903) (lf 9371981913024715604014) (lf 131403519221903) (lf 131403519221903)) (node (lf 184725470322760) (lf 1022431475628900388) (lf 184725470322760) (lf 184725470322760)) (lf 16712114405)) (node (node (lf 14564139161) (lf 1035945570965700694) (lf 14564139161) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 1117019159478976566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901657) (lf 7674485122781442850828) (lf 8120901657) (lf 8120901657)) (lf 3383707)) (node (node (lf 15100813471) (lf 119858848317492) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148527) (lf 9150666042126304673878) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644037) (lf 8560145022098342395936) (lf 134705812644037) (lf 134705812644037)) (lf 3227961)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 88255274414891845003001860) (lf 1080966175754420282) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819308721) (lf 1117019166458445926) (lf 12819308721) (lf 12819308721)) (node (lf 9076870067985174806694) (lf 7674692308155511570480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885902347) (lf 117658348478550) (lf 2885902347) (lf 2885902347)) (node (lf 6862972516324592599178) (lf 1026943871886327852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 1022425977131155478) (lf 14564270277) (lf 14564270277)) (lf 7584210991)) (node (node (lf 10403111059) (lf 13691297846) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1144034164200161332) (lf 11879702701) (lf 11879702701)) (node (lf 712787) (lf 1022435874480783408) (lf 712787) (lf 712787)) (lf 66527500640313)) (node (node (lf 10805797013) (lf 139653010145285) (lf 10805797013) (lf 10805797013)) (node (lf 11511025036863824265240) (lf 1144034164602814522) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 7010609502809062080526) (lf 1826911) (lf 1826911)) (lf 3277077))) (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 136354072871032) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277955) (lf 1022407284762116108) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915977) (lf 7674737355146901635140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11610988683) (lf 94567060127788) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577765) (lf 9371756733043346669614) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1022407286104293408) (lf 114912724082829) (lf 114912724082829)) (lf 13577312605488510992432)) (node (node (lf 84023517546404981246148614) (lf 963872583899070522) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 119859250151478) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022425979681292348) (lf 1761367) (lf 1761367)) (lf 9187586568371679461560)) (node (node (lf 88521357615247) (lf 1117019160485757030) (lf 88521357615247) (lf 88521357615247)) (node (lf 11584834534455804051482) (lf 125358956970084) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967038111) (lf 7969849205141493235732) (lf 14967038111) (lf 14967038111)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 7896017206044386557996) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878448541828) (lf 1022408384407977998) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13355938164704931299370)) (node (node (lf 11745353871) (lf 95666437537838) (lf 11745353871) (lf 11745353871)) (node (lf 34637770711055) (lf 1026940573485662254) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040845521) (lf 972865487086747680) (lf 16040845521) (lf 16040845521)) (lf 2007251)) (node (node (lf 3825475609) (lf 15034056839) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740197) (lf 126458467762230) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1022431477910601798) (lf 119311441649815) (lf 119311441649815)) (lf 2089209)) (node (node (lf 8191210140627843072142) (lf 1116987276192055340) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4094074925) (lf 123159933796438) (lf 4094074925) (lf 4094074925)) (node (lf 827491) (lf 8560036935707285307424) (lf 827491) (lf 827491)) (lf 3211569))) (node (node (node (lf 1646727) (lf 3441023) (lf 1646727) (lf 1646727)) (node (lf 15637815465) (lf 9150422824656682041388) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 1022421578950361108) (lf 1646665) (lf 1646665)) (lf 1941613)) (node (node (lf 14026940559) (lf 98965106638900) (lf 14026940559) (lf 14026940559)) (node (lf 105015105872015) (lf 123157382348852) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1022418281623388198) (lf 14027432137) (lf 14027432137)) (lf 8121147495)) (node (node (lf 155032951603210) (lf 125358956388452) (lf 155032951603210) (lf 155032951603210)) (node (lf 31339772796967) (lf 119860459159610) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 7010483400919983849484) (lf 136903762043081) (lf 136903762043081)) (lf 3260681)) (node (node (lf 1843361) (lf 1144013272002838580) (lf 1843361) (lf 1843361)) (node (lf 1432213954964701238) (lf 136354476015736) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9003074085041039229124) (lf 7969786163542802956324) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 14631403678) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564833) (lf 1144050659827368056) (lf 1564833) (lf 1564833)) (node (lf 57731273498697) (lf 8560172052492199690288) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476770955) (lf 15033680007) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1144037462198173740) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 1044959918186889238) (lf 15638143177) (lf 15638143177)) (lf 16175194343)) (node (node (lf 14161240211) (lf 15033491510) (lf 14161240211) (lf 14161240211)) (node (lf 11879702673) (lf 1117015864970772532) (lf 11879702673) (lf 11879702673)) (node (lf 14698569923) (lf 846777891659677752) (lf 14698569923) (lf 14698569923)) (lf 13872496543862660726840)) (node (node (lf 12684845205) (lf 1035953267547095140) (lf 12684845205) (lf 12684845205)) (node (lf 12416622761) (lf 1117015865373425722) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 6789122476433113088020) (lf 123710025195679) (lf 123710025195679)) (lf 3227927))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 88859811120682653817520134) (lf 131956429013104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 855760901658624012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9150666052579048063176)) (node (node (lf 112711552868493) (lf 119858311241772) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 1035923578652377134) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 828750299010629664) (lf 130306155323533) (lf 130306155323533)) (lf 16175145169)) (node (node (lf 7895918115861830975622) (lf 119859250782266) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 14631403574) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1044959920737026108) (lf 48934106488855) (lf 48934106488855)) (lf 25502253116)) (node (node (lf 105014032031895) (lf 1144040758250029158) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399648923) (lf 125359359623268) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025179345) (lf 7969714098252183502870) (lf 123710025179345) (lf 123710025179345)) (lf 3309861))) (node (node (node (lf 204807) (lf 3473785) (lf 204807) (lf 204807)) (node (lf 7046766629) (lf 8486313016404165951532) (lf 7046766629) (lf 7046766629)) (node (lf 12027664485213765386246) (lf 1022424877082640398) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1941707)) (node (node (lf 2214731791) (lf 963865986829303854) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 1026943872020545582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966907023) (lf 1044959918857977888) (lf 14966907023) (lf 14966907023)) (lf 2023603)) (node (node (lf 10805780631) (lf 131955086631024) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 125359358771254) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1022435876628267088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2040033)) (node (node (lf 158331889188880) (lf 837765198806204462) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548475) (lf 1035951073959657558) (lf 1548475) (lf 1548475)) (node (lf 1892579) (lf 7231916398394055458848) (lf 1892579) (lf 1892579)) (lf 3375413))) (node (node (node (lf 1646725) (lf 14630838277) (lf 1646725) (lf 1646725)) (node (lf 3154485291) (lf 123158993928236) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 1022435872601735188) (lf 7047028807) (lf 7047028807)) (lf 893029)) (node (node (lf 14027202705) (lf 123157382996020) (lf 14027202705) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 1008908583192444980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 1022425978204897318) (lf 15101206729) (lf 15101206729)) (lf 8523800663)) (node (node (lf 10671579275) (lf 131956026171504) (lf 10671579275) (lf 10671579275)) (node (lf 31339772698647) (lf 1080976073238118458) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570648) (lf 7969732107153134878732) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3195149)) (node (node (lf 11208532131) (lf 14631026742) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1144039664308437092) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 8560118002699601379364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195197)))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 139651668230270) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548449) (lf 9372026979807314968678) (lf 1548449) (lf 1548449)) (node (lf 66528037642341) (lf 7969876246530466807864) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 136350046134392) (lf 13624270987) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 8855473077860397006892) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 1022418280818081818) (lf 1679563) (lf 1679563)) (lf 1958119)) (node (node (lf 10268876947) (lf 139646432886789) (lf 10268876947) (lf 10268876947)) (node (lf 11879686289) (lf 9150611980239078457396) (lf 11879686289) (lf 11879686289)) (node (lf 5973368901) (lf 1022424879901212728) (lf 5973368901) (lf 5973368901)) (lf 136905775456473)) (node (node (lf 12684894349) (lf 1117018060839911524) (lf 12684894349) (lf 12684894349)) (node (lf 136901614280857) (lf 9372026955618059157562) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321375) (lf 8560027921910960783380) (lf 15101321375) (lf 15101321375)) (lf 3162395))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 1144039660281905252) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953940559313576148996) (lf 1022431474018287628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9150666052579047833768)) (node (node (lf 1215980696489771014) (lf 1026915281966759980) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8707709976289488486540) (lf 981886985025568814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1022421579755667488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 1035930177937129530) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 139651667968054) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 972881979761164350) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720444884563640414)) (node (node (lf 122608365592731) (lf 1144050653250650119) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029082) (lf 1117018065604640868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025113761) (lf 7969840199041750106134) (lf 123710025113761) (lf 123710025113761)) (lf 3309863))) (node (node (node (lf 335889) (lf 3391869) (lf 335889) (lf 335889)) (node (lf 11342766245) (lf 1026915279751790636) (lf 11342766245) (lf 11342766245)) (node (lf 12027736550504384708614) (lf 1044959917650018318) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1958091)) (node (node (lf 3288473613) (lf 1035923580733145134) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510351) (lf 8486529190285791756334) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 1022420480512458788) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1859795)) (node (node (lf 12416393365) (lf 139651668025470) (lf 12416393365) (lf 12416393365)) (node (lf 134702322458773) (lf 139653010145334) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1044959922616074328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443)) (node (node (lf 10805829785) (lf 1116988375703683118) (lf 10805829785) (lf 10805829785)) (node (lf 1548469) (lf 8486529212276024311894) (lf 1548469) (lf 1548469)) (node (lf 57731139018789) (lf 7305766425083811184672) (lf 57731139018789) (lf 57731139018789)) (lf 3424567))) (node (node (node (lf 1384601) (lf 95668115906606) (lf 1384601) (lf 1384601)) (node (lf 11611234467) (lf 1008923975818592300) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 720658410395402262) (lf 5973352521) (lf 5973352521)) (lf 16175177933)) (node (node (lf 1812111379) (lf 1035926877187244039) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 123158993993780) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 1044959919260631078) (lf 16174948497) (lf 16174948497)) (lf 7986667575)) (node (node (lf 14698111123) (lf 139652607492101) (lf 14698111123) (lf 14698111123)) (node (lf 93696104730988573316399126) (lf 1008923976758116410) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066955) (lf 8560262104693537964044) (lf 122610245066955) (lf 122610245066955)) (lf 3326221)) (node (node (lf 12013854883) (lf 136350046027830) (lf 12013854883) (lf 12013854883)) (node (lf 105015911243935) (lf 1117024663613931632) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798886) (lf 6936804525309719674918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 55528894341157) (lf 123157785854010) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341489) (lf 1117018066946818148) (lf 12819341489) (lf 12819341489)) (node (lf 9076870068535266394278) (lf 6936804530807277813808) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 102265185673274) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 1080983768879988780) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1022418280549646358) (lf 14564270279) (lf 14564270279)) (lf 1080994217999302828)) (node (node (lf 10403094675) (lf 1144013269854748679) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 123159933517876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579089) (lf 1022425978875985968) (lf 132505178579089) (lf 132505178579089)) (lf 17114783959)) (node (node (lf 102815008776331) (lf 131956428808304) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279136297) (lf 1035947773545726010) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331803290) (lf 7674566188674247294990) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 125358956593252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295642878112) (lf 1022401787203895308) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108807751456828358694338600) (lf 8560262131081817030716) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 810742499852582956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 981883686490636334) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 1022431474957811738) (lf 1663115) (lf 1663115)) (lf 1974385)) (node (node (lf 47832446984211) (lf 963872580610506757) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 9150666023434607001652) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 855787289937690684) (lf 5973254165) (lf 5973254165)) (lf 16712016057)) (node (node (lf 103364831690892) (lf 1144039658738401380) (lf 103364831690892) (lf 103364831690892)) (node (lf 34638710399003) (lf 1035945575730430038) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967070879) (lf 7969822183543728963604) (lf 14967070879) (lf 14967070879)) (lf 3244321))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1008901985585709100) (lf 1384489) (lf 1384489)) (node (lf 918844288368394372) (lf 1022399588314824718) (lf 918844288368394372) (lf 918844288368394372)) (lf 909411)) (node (node (lf 96217938911371) (lf 1144008872278605868) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 9371783754641110941742) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966988999) (lf 1022425977802244128) (lf 14966988999) (lf 14966988999)) (lf 2023669)) (node (node (lf 2214797333) (lf 117661435486294) (lf 2214797333) (lf 2214797333)) (node (lf 11363464596172608782356) (lf 1117010363385823286) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122610110881991) (lf 1022435875822960708) (lf 122610110881991) (lf 122610110881991)) (lf 17114718431)) (node (node (lf 8191075032088930599054) (lf 123156846329900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504365) (lf 1117024662674407536) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101206689) (lf 7010501426313609642016) (lf 15101206689) (lf 15101206689)) (lf 3457327))) (node (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 12416524453) (lf 1008908582655574060) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1022413882368851988) (lf 127008023044291) (lf 127008023044291)) (lf 2056363)) (node (node (lf 9731956877) (lf 1144009971319816199) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904807) (lf 9372026949020989390894) (lf 105015105904807) (lf 105015105904807)) (node (lf 184723389874192) (lf 1022439172210409508) (lf 184723389874192) (lf 184723389874192)) (lf 16712114357)) (node (node (lf 7969822190145161576596) (lf 1080981567373705302) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857884217955877012) (lf 1144040757645852726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 7231790286609372577804) (lf 123709622509769) (lf 123709622509769)) (lf 3178761)) (node (node (lf 1319065) (lf 123157383200820) (lf 1319065) (lf 1319065)) (node (lf 69823216705591) (lf 125359359737956) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 8560262115688654241824) (lf 134705812644005) (lf 134705812644005)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 1116994972773449786) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819308705) (lf 1144040764222718054) (lf 12819308705) (lf 12819308705)) (node (lf 1908841) (lf 7969840213335401267248) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 14631026821) (lf 5033385995) (lf 5033385995)) (node (lf 1417261) (lf 1035951071141085228) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 1022431474689376278) (lf 15638012101) (lf 15638012101)) (lf 8523735143)) (node (node (lf 12013723795) (lf 117656804573238) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 1026943872423198772) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 1022439173015715888) (lf 14698602707) (lf 14698602707)) (lf 1693419988264484952)) (node (node (lf 10805797005) (lf 139653010202750) (lf 10805797005) (lf 10805797005)) (node (lf 94300641405253634983526424) (lf 1026943872825851962) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 192422991355990) (lf 5903633724897170210836) (lf 192422991355990) (lf 192422991355990)) (lf 3293461))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 139652607754366) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1022408384273760268) (lf 13624713411) (lf 13624713411)) (lf 136904835915945)) (node (node (lf 13758472331) (lf 837764097616855084) (lf 13758472331) (lf 13758472331)) (node (lf 103915728511117) (lf 119858444812334) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1022408385615937568) (lf 112713566560397) (lf 112713566560397)) (lf 13577312605488510795824)) (node (node (lf 118208171548823) (lf 119859250151429) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 123157785034806) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 1022431477239513148) (lf 48934106587207) (lf 48934106587207)) (lf 2089211)) (node (node (lf 88521357582479) (lf 1144040757645852677) (lf 88521357582479) (lf 88521357582479)) (node (lf 11584834534455803985946) (lf 131956026736752) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140202699579551) (lf 7305793440084505690132) (lf 140202699579551) (lf 140202699579551)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 981883686356418604) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878649892996) (lf 1022413881966198798) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1958125)) (node (node (lf 6420178585566483398790) (lf 95666571755566) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 1080983769014206510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14966988943) (lf 1022435873407041568) (lf 14966988943) (lf 14966988943)) (lf 2007219)) (node (node (lf 5972959257) (lf 125358016864356) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740181) (lf 131956025983030) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1022435875957178438) (lf 135804250415255) (lf 135804250415255)) (lf 2089201)) (node (node (lf 8191210140077751713934) (lf 1144008873956327468) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423171021246464044) (lf 1026940576170016854) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 843875) (lf 6789194540624220913696) (lf 843875) (lf 843875)) (lf 3244337))) (node (node (node (lf 1187973) (lf 3473791) (lf 1187973) (lf 1187973)) (node (lf 15637881001) (lf 9371783753541599313964) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 1022424877485293588) (lf 4899528773) (lf 4899528773)) (lf 7584194661)) (node (node (lf 11879456909) (lf 112162266718260) (lf 11879456909) (lf 11879456909)) (node (lf 131404458745999) (lf 1144013269854765108) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206733) (lf 1022420480646676518) (lf 15101206733) (lf 15101206733)) (lf 8121147479)) (node (node (lf 155035032051730) (lf 125358956404836) (lf 155035032051730) (lf 155035032051730)) (node (lf 31339772796951) (lf 123158994042938) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043033) (lf 7674566187574735667212) (lf 136903762043033) (lf 136903762043033)) (lf 3293449)) (node (node (lf 1335331) (lf 102265185058870) (lf 1335331) (lf 1335331)) (node (lf 1432213954964701230) (lf 139653010899070) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 9003074085041039229092) (lf 8560081973902582349860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 15034056862) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685090993) (lf 9371981942711529554020) (lf 12685090993) (lf 12685090993)) (node (lf 66528037642343) (lf 8560181059691454447664) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 126454441500774) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 8855464070661142249516) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 1022405086678351898) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1974511)) (node (node (lf 7748434236364146507923) (lf 125353251864630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 1144037462735044660) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 1022420481854636088) (lf 14698569875) (lf 14698569875)) (lf 16712130793)) (node (node (lf 12684845197) (lf 1035953267681312868) (lf 12684845197) (lf 12684845197)) (node (lf 12416622745) (lf 1144037463137697850) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 7010483405318030360596) (lf 15101321431) (lf 15101321431)) (lf 3277079))) (node (node (node (lf 565253) (lf 3375473) (lf 565253) (lf 565253)) (node (lf 88859811120685952419553286) (lf 136354475524216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613893) (lf 1022421578413490188) (lf 1613893) (lf 1613893)) (lf 9150666052579048063144)) (node (node (lf 13758734477) (lf 119858311258156) (lf 13758734477) (lf 13758734477)) (node (lf 6936768500368374268044) (lf 1080959575597170734) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 1022418281220735008) (lf 130305886822541) (lf 130305886822541)) (lf 16175145137)) (node (node (lf 963853893275631750) (lf 123157785649210) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 15034056758) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641470535) (lf 1022424880303865918) (lf 52232641470535) (lf 52232641470535)) (lf 2089087)) (node (node (lf 122606218076311) (lf 1144046255673950320) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015911211163) (lf 126458871251046) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321433) (lf 8560009908611962896406) (lf 15101321433) (lf 15101321433)) (lf 3162407))) (node (node (node (lf 598023) (lf 3187075) (lf 598023) (lf 598023)) (node (lf 3825606697) (lf 9371756731943835041836) (lf 3825606697) (lf 3825606697)) (node (lf 12027736542807803314182) (lf 1022425976594284558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1941675)) (node (node (lf 3288473615) (lf 119858445459502) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122137102) (lf 1080987067549089838) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159878) (lf 1022408385884373028) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2056419)) (node (node (lf 12416393367) (lf 131955086647408) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025317) (lf 126458870415414) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 1022439175163199568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1974497)) (node (node (lf 19327623192) (lf 119858445664302) (lf 19327623192) (lf 19327623192)) (node (lf 12685107381) (lf 1080987070233444438) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 7010591498306157215776) (lf 1859779) (lf 1859779)) (lf 3424565))) (node (node (node (lf 1253521) (lf 126452897726469) (lf 1253521) (lf 1253521)) (node (lf 3959791659) (lf 1080976072298594348) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 1022439171136667668) (lf 5436416069) (lf 5436416069)) (lf 7315693613)) (node (node (lf 7674638256168252850316) (lf 123157382332423) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 9371783757939645825076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 1022431475763118118) (lf 16174948553) (lf 16174948553)) (lf 8523800631)) (node (node (lf 12550660251) (lf 136354072666232) (lf 12550660251) (lf 12550660251)) (node (lf 34638307581975) (lf 1117004870257147962) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 7010555458514021908492) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244301)) (node (node (lf 11476967587) (lf 15033679926) (lf 11476967587) (lf 11476967587)) (node (lf 12819226783) (lf 1080990369036763238) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 7010609514903689986084) (lf 1892455) (lf 1892455)) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 123159664902230) (lf 125906229502117) (lf 125906229502117)) (node (lf 12416589985) (lf 9372063008604333998182) (lf 12416589985) (lf 12416589985)) (node (lf 62129454227529) (lf 8560262128882793775160) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476885643) (lf 136350046150776) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 9150620983040286703660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 1022420479841370138) (lf 13758980291) (lf 13758980291)) (lf 16040911023)) (node (node (lf 12147925139) (lf 139646903238710) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 9371972909123995729972) (lf 16174686381) (lf 16174686381)) (node (lf 5973368853) (lf 1022425979412856888) (lf 5973368853) (lf 5973368853)) (lf 16712114409)) (node (node (lf 12684796045) (lf 1117018060974129252) (lf 12684796045) (lf 12684796045)) (node (lf 16711622825) (lf 9372062984415078187066) (lf 16711622825) (lf 16711622825)) (node (lf 14967070935) (lf 6936768486617095995412) (lf 14967070935) (lf 14967070935)) (lf 3195163))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 1144040759793533030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342723) (lf 1022435872064864268) (lf 112713432342723) (lf 112713432342723)) (lf 9150666052578913616040)) (node (node (lf 9961448974183116652550) (lf 1026915282100977708) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 1008908582789791790) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 1130507970812559392) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 974947)) (node (node (lf 1677910037) (lf 1080966174076698682) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 119861129429046) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 1022435875420307518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720444884563640382)) (node (node (lf 105014031999119) (lf 810742501530304556) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150619963546) (lf 1144039663368912996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321377) (lf 7969849206241004863510) (lf 15101321377) (lf 15101321377)) (lf 3457325))) (node (node (node (lf 598033) (lf 3416479) (lf 598033) (lf 598033)) (node (lf 11879653543) (lf 1035922479140749356) (lf 11879653543) (lf 11879653543)) (node (lf 13490512067) (lf 1022399588717477908) (lf 13490512067) (lf 13490512067)) (lf 1958059)) (node (node (lf 5435957261) (lf 1080959577006932014) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155303) (lf 9150611976940543574062) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065127054) (lf 1022421580024102948) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 1859763)) (node (node (lf 14563877013) (lf 139651668041854) (lf 14563877013) (lf 14563877013)) (node (lf 6936804533563976614036) (lf 1035953265466703926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1044959923018727518) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 10805829777) (lf 1144009973467955246) (lf 10805829777) (lf 10805829777)) (node (lf 1548461) (lf 9150611998930776129622) (lf 1548461) (lf 1548461)) (node (lf 13134568226422340206660) (lf 7674701306558673305632) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3473719))) (node (node (node (lf 1646745) (lf 98966650789940) (lf 1646745) (lf 1646745)) (node (lf 12550774955) (lf 8412679162496524402732) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1022405086409916438) (lf 7047094345) (lf 7047094345)) (lf 16175177901)) (node (node (lf 3422724115) (lf 1035926879402246196) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688749) (lf 1080976072835465268) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 1022420481317765168) (lf 123709085556937) (lf 123709085556937)) (lf 17114800375)) (node (node (lf 12550627467) (lf 139652607549566) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 8412679170193105797178) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 7231790287708884205582) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 12013887651) (lf 139648580960310) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 1144046261378203760) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214755541699262988326) (lf 8560118003799113007142) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1026922980225876026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341473) (lf 1144039664711090276) (lf 12819341473) (lf 12819341473)) (node (lf 8781695141208057757862) (lf 8560118009296671146032) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812045835) (lf 102265185689658) (lf 1812045835) (lf 1812045835)) (node (lf 12550758563) (lf 1117012565899018284) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1022420479572934678) (lf 15638012103) (lf 15638012103)) (lf 7584211047)) (node (node (lf 12013707411) (lf 1144013270459334708) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 1080983769416859700) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609772716176) (lf 1022431476434206768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16577781975)) (node (node (lf 120409073901723) (lf 136354475319416) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136281) (lf 1080983769819512890) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020317460381850) (lf 8560009904213916385294) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 126458468221030) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 720652912837263372) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404901) (lf 7969876249829001691198) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1206973497100812292) (lf 810742499986800684) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511141) (lf 1008905284254859310) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 1022435873004388378) (lf 14698504387) (lf 14698504387)) (lf 62129454063665)) (node (node (lf 10256632912558071889926) (lf 963872583764852794) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959857203) (lf 9372062981116543303732) (lf 3959857203) (lf 3959857203)) (node (lf 565269) (lf 1022421581634715708) (lf 565269) (lf 565269)) (lf 16711884985)) (node (node (lf 103364428988556) (lf 1080990363332509798) (lf 103364428988556) (lf 103364428988556)) (node (lf 34638576115739) (lf 1144031966787518550) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202699612319) (lf 7231970434992514236436) (lf 140202699612319) (lf 140202699612319)) (lf 3277089))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 9150368781461153497132) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 1022405085873045518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909355)) (node (node (lf 10671480971) (lf 1144008872412823596) (lf 10671480971) (lf 10671480971)) (node (lf 26941189316623) (lf 123158993944622) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730823) (lf 936836690067718176) (lf 16040730823) (lf 16040730823)) (lf 2056437)) (node (node (lf 3825410069) (lf 14631403653) (lf 3825410069) (lf 3825410069)) (node (lf 11363446580124630417428) (lf 15034171446) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881943) (lf 1022439174357893188) (lf 122610110881943) (lf 122610110881943)) (lf 17114587327)) (node (node (lf 8191210140627843104918) (lf 1026915283644481580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094124085) (lf 1144046260438679664) (lf 4094124085) (lf 4094124085)) (node (lf 1013431976446263456) (lf 8560027928508030550048) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522863))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 15637749925) (lf 8412553061706957799468) (lf 15637749925) (lf 15637749925)) (node (lf 15503909063) (lf 1022418280415428628) (lf 15503909063) (lf 15503909063)) (lf 1663147)) (node (node (lf 10805715087) (lf 1144009971924451374) (lf 10805715087) (lf 10805715087)) (node (lf 96218744414351) (lf 9372062977818008420398) (lf 96218744414351) (lf 96218744414351)) (node (lf 184725470322704) (lf 1044959919126413348) (lf 184725470322704) (lf 184725470322704)) (lf 16443547829)) (node (node (lf 1269787) (lf 15034171525) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424645268) (lf 1144046255204073526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 6051207673089068548108) (lf 136904298930391) (lf 136904298930391)) (lf 3211529)) (node (node (lf 15100813465) (lf 1080962877219536948) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705583) (lf 126458871365734) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 6789194542823244169252) (lf 128108474179749) (lf 128108474179749)) (lf 3309881)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 1144016570537721914) (lf 125905424130211) (lf 125905424130211)) (node (lf 1564857) (lf 1117024664016584816) (lf 1564857) (lf 1564857)) (node (lf 62129454243941) (lf 8560136023695180660784) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 14631026823) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350187) (lf 1080987067414872108) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564335817) (lf 1022435872735952918) (lf 14564335817) (lf 14564335817)) (lf 7449927727)) (node (node (lf 14161207443) (lf 14630838326) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 1035951071677956148) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (lf 1693419988264484920)) (node (node (lf 12684894363) (lf 139653010145287) (lf 12684894363) (lf 12684894363)) (node (lf 11511308765289750265880) (lf 1035951072080609338) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025195735) (lf 6789077440436839301140) (lf 123710025195735) (lf 123710025195735)) (lf 3162391))) (node (node (node (lf 106501) (lf 3457387) (lf 106501) (lf 106501)) (node (lf 88858040197222780681601030) (lf 125359359246436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 1022413881831981068) (lf 14161584323) (lf 14161584323)) (lf 136904835899593)) (node (node (lf 11611021453) (lf 963864884028997637) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577741) (lf 123156979695662) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 792721501991600160) (lf 130306155323589) (lf 130306155323589)) (lf 13577312604388730732592)) (node (node (lf 118208171532435) (lf 119859250765882) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 1116994970222805046) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 972880880249536572) (lf 52232775721031) (lf 52232775721031)) (lf 2056411)) (node (node (lf 105014166282391) (lf 1144040758115811430) (lf 105014166282391) (lf 105014166282391)) (node (lf 11584825526706189451290) (lf 136354073247864) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 17114587295) (lf 6789122477532624715798) (lf 17114587295) (lf 17114587295)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 1008905284120641580) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 1022418280012775438) (lf 1630279) (lf 1630279)) (lf 1941731)) (node (node (lf 1187857) (lf 837765197128482862) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 1117012566033236014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730767) (lf 999887084851019808) (lf 16040730767) (lf 16040730767)) (lf 2023651)) (node (node (lf 5973155865) (lf 125358016880740) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995749) (lf 136354072559670) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 1022439174492110918) (lf 118211661586583) (lf 118211661586583)) (lf 2089185)) (node (node (lf 1318945) (lf 810743601041932334) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 1117012568717590614) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 6936768493214165762080) (lf 811075) (lf 811075)) (lf 3260721))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 8560118009301034123428) (lf 963882481986748460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 1022425976996937748) (lf 5436416071) (lf 5436416071)) (lf 925805)) (node (node (lf 14026940557) (lf 963869282075574277) (lf 14026940557) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 7896044232040197341236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 1022421580158320678) (lf 16174948557) (lf 16174948557)) (lf 8121147447)) (node (node (lf 155035032051722) (lf 126458468032614) (lf 155035032051722) (lf 155035032051722)) (node (lf 34638441930791) (lf 1026932877709574202) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454570696) (lf 6936714439023520940044) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326217)) (node (node (lf 2617548835) (lf 13691502646) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 1035953273251348580) (lf 12819325103) (lf 12819325103)) (node (lf 8707908163813707907236) (lf 6936804524210208047140) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 131955086835824) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 9372026978707803340900) (lf 1548473) (lf 1548473)) (node (lf 62129454243913) (lf 7010609525898806263864) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 131951999623280) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 9150611975841031946284) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 1022407285701640218) (lf 1663051) (lf 1663051)) (lf 16175194287)) (node (node (lf 1220629) (lf 131950321729590) (lf 1220629) (lf 1220629)) (node (lf 132503030849681) (lf 8486529193584326639668) (lf 132503030849681) (lf 132503030849681)) (node (lf 981902380672499858) (lf 1022421581366280248) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130777)) (node (node (lf 10805747853) (lf 1080989263820882020) (lf 10805747853) (lf 10805747853)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 7231844334202947633172) (lf 123710025162911) (lf 123710025162911)) (lf 3293463))) (node (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 127004935774371) (lf 139653010407550) (lf 127004935774371) (lf 127004935774371)) (node (lf 55530236715075) (lf 1022424876948422668) (lf 55530236715075) (lf 55530236715075)) (lf 8855486620552901755048)) (node (node (lf 7527046280383705464964) (lf 123156846125100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1116988373153005614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 1022420480244023328) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132506789224625)) (node (node (lf 963857191877664902) (lf 123157785665594) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1482805) (lf 125358016593974) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1022425979815510078) (lf 47834326425623) (lf 47834326425623)) (lf 69826975096895)) (node (node (lf 105014032031887) (lf 1144050653250650117) (lf 105014032031887) (lf 105014032031887)) (node (lf 102816351084699) (lf 136354475901048) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (lf 3211559))) (node (node (node (lf 598021) (lf 3219847) (lf 598021) (lf 598021)) (node (lf 7046832169) (lf 119858310594604) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 1022431474152505358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958115)) (node (node (lf 5435957263) (lf 119858445475886) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 1117015864568119342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999913480043151502) (lf 1022413883442593828) (lf 999913480043151502) (lf 999913480043151502)) (lf 2056403)) (node (node (lf 14563877015) (lf 136353133142136) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025301) (lf 131956428636214) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1044959922079203408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139654621692128)) (node (node (lf 19327623184) (lf 123156980547630) (lf 19327623184) (lf 19327623184)) (node (lf 12685107373) (lf 1117015867252473942) (lf 12685107373) (lf 12685107373)) (node (lf 1859747) (lf 7010609512704666730528) (lf 1859747) (lf 1859747)) (lf 3522869))) (node (node (node (lf 1384593) (lf 94568604278828) (lf 1384593) (lf 1384593)) (node (lf 3959808043) (lf 1144026467081895980) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1044959918052671508) (lf 5973286981) (lf 5973286981)) (lf 892973)) (node (node (lf 1204243) (lf 123157383012404) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 963882482523619380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079633) (lf 1022435873809694758) (lf 16175079633) (lf 16175079633)) (lf 7986798679)) (node (node (lf 14698143899) (lf 136354072559623) (lf 14698143899) (lf 14698143899)) (node (lf 93696104730989123407855654) (lf 1144026468021420090) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9150593986187843141784) (lf 7969786150348663422988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3260685)) (node (node (lf 12013838499) (lf 125354929586230) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 1117019166055792742) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 6789194543922755797030) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1026938373388664918) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1515697) (lf 1022395190134030348) (lf 1515697) (lf 1515697)) (node (lf 66527500738633) (lf 7674701321951836094524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624369291) (lf 139648581017726) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 9371981911925203976236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 1022421579353014298) (lf 14698520779) (lf 14698520779)) (lf 2089199)) (node (node (lf 12147957909) (lf 139646432886791) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833297) (lf 8855473082258443518004) (lf 132503030833297) (lf 132503030833297)) (node (lf 680005) (lf 1022431476971077688) (lf 680005) (lf 680005)) (lf 16712114393)) (node (node (lf 846764701211852940) (lf 1144039658134208517) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16711622809) (lf 119861130395734) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 7969786154746709934100) (lf 140202699612375) (lf 140202699612375)) (lf 3244315))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 1117024659587399792) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907571876035) (lf 1022439170599796748) (lf 125907571876035) (lf 125907571876035)) (lf 909421)) (node (node (lf 96217938927759) (lf 1035922481221517356) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 8412553062806469427246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 882793494539173920) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974899)) (node (node (lf 2214797335) (lf 1116994971095728186) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 123159664312374) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 1044959920871243838) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884563509310)) (node (node (lf 122606218043535) (lf 94568603631660) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224218816401005428890) (lf 1080990368097239142) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272273) (lf 7010483408616565243930) (lf 15101272273) (lf 15101272273)) (lf 3522861))) (node (node (node (lf 598041) (lf 3441021) (lf 598041) (lf 598041)) (node (lf 12416524455) (lf 1144008871808253996) (lf 12416524455) (lf 12416524455)) (node (lf 15503794375) (lf 1022405086275698708) (lf 15503794375) (lf 15503794375)) (lf 1859787)) (node (node (lf 3288604689) (lf 1116988374025961518) (lf 3288604689) (lf 3288604689)) (node (lf 97318524477583) (lf 9371972905825460846638) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 1022424878559035428) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1728691)) (node (node (lf 12416458905) (lf 119861129814102) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 1117018059967332406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901719) (lf 5903597691702104670220) (lf 8120901719) (lf 8120901719)) (lf 3416479)) (node (node (lf 1319071) (lf 98966650142772) (lf 1319071) (lf 1319071)) (node (lf 12685058221) (lf 8855473100950141190230) (lf 12685058221) (lf 12685058221)) (node (lf 13134568226422340206628) (lf 7969849211738563002400) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3178809))) (node (node (node (lf 1646761) (lf 98966650806324) (lf 1646761) (lf 1646761)) (node (lf 11611234443) (lf 123159933452332) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1022407285433204758) (lf 7047159881) (lf 7047159881)) (lf 15906676941)) (node (node (lf 5570207763) (lf 1080962875541815348) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688745) (lf 1117004869854494772) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 1022421580829409328) (lf 132505178579145) (lf 132505178579145)) (lf 16712130791)) (node (node (lf 14698111115) (lf 139652607492103) (lf 14698111115) (lf 14698111115)) (node (lf 31339772813353) (lf 9371909862027747311674) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 7305586271203111387150) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 8338730055520019054755) (lf 112162669576250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866527) (lf 1144050659424714872) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563297027211302) (lf 7010609516003201613862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591))))) (node (node (node (node (node (lf 155659) (lf 3162443) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1035930179480633402) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564861) (lf 1080990369439416422) (lf 1564861) (lf 1564861)) (node (lf 9076843046387410583718) (lf 7231970450385677025328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812062219) (lf 13691502727) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 1144034163663290412) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 1022424877619511318) (lf 14027399365) (lf 14027399365)) (lf 8523751535)) (node (node (lf 14161191059) (lf 102263507337270) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 1117012566435889204) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 972874283179769904) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 8043618172539877081226) (lf 136354475335800) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524279119897) (lf 1117012566838542394) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 7305658328797149446158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227925))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 131956026359920) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 1022405085738827788) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 7969930293024530235454) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1206988890464952324) (lf 94566925910060) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 97318390243469) (lf 8412526041208705155118) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 1044959918455324698) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510992464)) (node (node (lf 10256777027746147745798) (lf 963872580610506759) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3959873587) (lf 963872580610506806) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257321074708) (lf 1022424880169648188) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 136904835801273)) (node (node (lf 103364831641740) (lf 1080990363466727526) (lf 103364831641740) (lf 103364831641740)) (node (lf 11584834534455804051498) (lf 15034171596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 17114587351) (lf 7969840197942238478356) (lf 17114587351) (lf 17114587351)) (lf 3326241))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 9371729710346070769708) (lf 3288670247) (lf 3288670247)) (node (lf 1026930679425286276) (lf 1022407284896333838) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 811051)) (node (node (lf 11745222795) (lf 810743599364210734) (lf 11745222795) (lf 11745222795)) (node (lf 34637904994319) (lf 123159933468718) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027382927) (lf 1022431475360464928) (lf 14027382927) (lf 14027382927)) (lf 2007267)) (node (node (lf 5972893717) (lf 15034056837) (lf 5972893717) (lf 5972893717)) (node (lf 11363464594523139899412) (lf 125358956118070) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415303) (lf 1044959921273897028) (lf 135804250415303) (lf 135804250415303)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104910) (lf 1080958479173025836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094124077) (lf 1144050658485190776) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 7010510433512864399392) (lf 1859683) (lf 1859683)) (lf 3178801))) (node (node (node (lf 1384583) (lf 3408255) (lf 1384583) (lf 1384583)) (node (lf 12416589993) (lf 8855274919476792344620) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1022420479438716948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224444023323630321834)) (node (node (lf 11879456911) (lf 98964972421172) (lf 11879456911) (lf 11879456911)) (node (lf 105015105904783) (lf 119858847465524) (lf 105015105904783) (lf 105015105904783)) (node (lf 1513271052884049936) (lf 1022413883576811558) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 8523817079)) (node (node (lf 1270046982567772170) (lf 15034171527) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 34638441930803) (lf 1144050653250650166) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509721) (lf 6493974566855176880140) (lf 123709622509721) (lf 123709622509721)) (lf 3227913)) (node (node (lf 1319057) (lf 1116991674238566452) (lf 1319057) (lf 1319057)) (node (lf 69823216672815) (lf 131956429504624) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705543946405) (lf 6936768495413189017636) (lf 134705543946405) (lf 134705543946405)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 117661435674710) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564849) (lf 1144046261780856944) (lf 1564849) (lf 1564849)) (node (lf 66527500755045) (lf 7305793455477668479024) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 15033680005) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 1117015864433901612) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 1022439171270885398) (lf 15638077641) (lf 15638077641)) (lf 8523735087)) (node (node (lf 12013756563) (lf 15033475126) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 1080987067951743028) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 1130531061630828592) (lf 14430134419) (lf 14430134419)) (lf 1693419988264353848)) (node (node (lf 10403094669) (lf 139653010219134) (lf 10403094669) (lf 10403094669)) (node (lf 11511308765289616048152) (lf 1080987068354396218) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321435) (lf 6493974571253223391252) (lf 15101321435) (lf 15101321435)) (lf 3211543))) (node (node (node (lf 172037) (lf 3539307) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 126458870874214) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 1022420478901846028) (lf 14161600707) (lf 14161600707)) (lf 136904835899561)) (node (node (lf 13758505101) (lf 963864887317676076) (lf 13758505101) (lf 13758505101)) (node (lf 103915460010125) (lf 1026916379263418414) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1022413883174158368) (lf 114912724033677) (lf 114912724033677)) (lf 16175194321)) (node (node (lf 711652314142883974) (lf 119859250151431) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 1144016568389681206) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1022435875286089788) (lf 52232775720983) (lf 52232775720983)) (lf 2056379)) (node (node (lf 87421577519247) (lf 1144040757645852679) (lf 87421577519247) (lf 87421577519247)) (node (lf 11584834533905444192282) (lf 139652608131198) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9371954918371161194654) (lf 7010483406417541988374) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260709))) (node (node (node (lf 139271) (lf 3449251) (lf 139271) (lf 139271)) (node (lf 3825541157) (lf 8412526040109193527340) (lf 3825541157) (lf 3825541157)) (node (lf 56630687899719) (lf 1022420479036063758) (lf 56630687899719) (lf 56630687899719)) (lf 2056429)) (node (node (lf 1140973581) (lf 112161864065070) (lf 1140973581) (lf 1140973581)) (node (lf 91277957880799342247591950) (lf 1144034163797508142) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966939847) (lf 1022439171941974048) (lf 14966939847) (lf 14966939847)) (lf 2023635)) (node (node (lf 10268893333) (lf 126457528508518) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 139652607492150) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1044959921408114758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2040049)) (node (node (lf 158331889188880) (lf 95668115259438) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685107373) (lf 1144034166481862742) (lf 12685107373) (lf 12685107373)) (node (lf 1876195) (lf 7010555469509138186272) (lf 1876195) (lf 1876195)) (lf 3309873))) (node (node (node (lf 1384581) (lf 117656804573189) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 119860459044908) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1022431474555158548) (lf 5973286983) (lf 5973286983)) (lf 7584194605)) (node (node (lf 14027071633) (lf 119858848112692) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 981886985428222004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 1022424878693253158) (lf 14027432081) (lf 14027432081)) (lf 8523800679)) (node (node (lf 10671579283) (lf 131956026155120) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930775) (lf 1035940076964331578) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 7305649320498383061004) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178765)) (node (node (lf 2886000675) (lf 117658348077110) (lf 2886000675) (lf 2886000675)) (node (lf 12819325087) (lf 1117018066544164964) (lf 12819325087) (lf 12819325087)) (node (lf 9003056068993060733092) (lf 7010591500505180471332) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 136353133346936) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548465) (lf 9372063007504822370404) (lf 1548465) (lf 1548465)) (node (lf 66527500755017) (lf 7969840217733447778360) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 131951999639664) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 9371972904725949218860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 181424452288522) (lf 1022408385213284378) (lf 181424452288522) (lf 181424452288522)) (lf 17114718439)) (node (node (lf 10182836929063844724740) (lf 136348368306230) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 8855464075059188760628) (lf 11879686313) (lf 11879686313)) (node (lf 729171) (lf 882806688678707256) (lf 729171) (lf 729171)) (lf 16712130745)) (node (node (lf 12684894357) (lf 1080989263955099748) (lf 12684894357) (lf 12684894357)) (node (lf 136901614280873) (lf 9371972912422530613306) (lf 136901614280873) (lf 136901614280873)) (node (lf 17114603743) (lf 7231862348601457147924) (lf 17114603743) (lf 17114603743)) (lf 3326231))) (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 1035953269224816740) (lf 127005338427555) (lf 127005338427555)) (node (lf 6778593349) (lf 1022425976460066828) (lf 6778593349) (lf 6778593349)) (lf 9150634525732254580904)) (node (node (lf 1171471) (lf 123156846141484) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 1144009971319881774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936861435992506508) (lf 855771896774901792) (lf 936861435992506508) (lf 936861435992506508)) (lf 16174948529)) (node (node (lf 963857191810515078) (lf 1026922978548154426) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286643) (lf 126457528238134) (lf 33538930286643) (lf 33538930286643)) (node (lf 52232641372183) (lf 1022431477373730878) (lf 52232641372183) (lf 52232641372183)) (lf 69826438225983)) (node (node (lf 122606218076303) (lf 1144050653720461432) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029098) (lf 139653010784382) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321425) (lf 7010609507207108591638) (lf 15101321425) (lf 15101321425)) (lf 3227943))) (node (node (node (lf 204817) (lf 3375485) (lf 204817) (lf 204817)) (node (lf 7046897705) (lf 123156845477932) (lf 7046897705) (lf 7046897705)) (node (lf 12027736550504451858438) (lf 1022435872199081998) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 2056431)) (node (node (lf 2214731789) (lf 1026916381478387758) (lf 2214731789) (lf 2214731789)) (node (lf 97318524510375) (lf 1144037462332391470) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074081079438) (lf 1022418281489170468) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2056371)) (node (node (lf 10805780629) (lf 136353133158520) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 136354475212854) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 1022439175700070488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 158331889188880) (lf 1026916383156109358) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685058221) (lf 1144037465016746070) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 7231979448788838760480) (lf 1876069) (lf 1876069)) (lf 3408183))) (node (node (node (lf 1646737) (lf 94568604295212) (lf 1646737) (lf 1646737)) (node (lf 11745468587) (lf 981902378054369324) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 1022401787874983958) (lf 7047028805) (lf 7047028805)) (lf 16175177957)) (node (node (lf 1543675923) (lf 1026919680147488820) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 119860459110452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206673) (lf 1022439172344627238) (lf 15101206673) (lf 15101206673)) (lf 7986798647)) (node (node (lf 12550627475) (lf 136354072682616) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 981902378993893434) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454455960) (lf 7010609501709550452748) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3293453)) (node (node (lf 11476983971) (lf 131951999451190) (lf 11476983971) (lf 11476983971)) (node (lf 17114325151) (lf 1144040763820064870) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798918) (lf 8560081975002093977638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1144031963700510806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1515681) (lf 1022398488668962828) (lf 1515681) (lf 1515681)) (node (lf 66528037642313) (lf 7969849227131725791292) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 139648581034110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1022424877887946778) (lf 13758980235) (lf 13758980235)) (lf 17114718383)) (node (node (lf 810731505810817156) (lf 139647037456438) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8855234388183685070992) (lf 9150620987438333214772) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 729157) (lf 1022439173552586808) (lf 729157) (lf 729157)) (lf 16712114361)) (node (node (lf 87971266199692) (lf 1144039658604183652) (lf 87971266199692) (lf 87971266199692)) (node (lf 1116994424494424216) (lf 123159665279062) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245099679) (lf 8560081965106489327636) (lf 122610245099679) (lf 122610245099679)) (lf 3178785))) (node (node (node (lf 122887) (lf 3391859) (lf 122887) (lf 122887)) (node (lf 1035923583082487942) (lf 1144046257351671920) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840311491) (lf 1044959917515800588) (lf 125907840311491) (lf 125907840311491)) (lf 893027)) (node (node (lf 10671497359) (lf 1080958477495304236) (lf 10671497359) (lf 10671497359)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 1022424878290599968) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 811059)) (node (node (lf 3825410071) (lf 1144016568860000314) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 1026938369496236086) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 1022425980218163268) (lf 119311441748167) (lf 119311441748167)) (lf 1720444884026638398)) (node (node (lf 122608365592719) (lf 837764099294576684) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227823600260169882) (lf 1117019165116268646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622460577) (lf 6936768489915630878746) (lf 123709622460577) (lf 123709622460577)) (lf 3359023))) (node (node (node (lf 598057) (lf 3473789) (lf 598057) (lf 598057)) (node (lf 15637749927) (lf 7896044227642150830124) (lf 15637749927) (lf 15637749927)) (node (lf 14430036163) (lf 1022407285298987028) (lf 14430036163) (lf 14430036163)) (lf 1859755)) (node (node (lf 5436088337) (lf 1144009971319816197) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155279) (lf 8855473078959908634670) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1022425978070679588) (lf 1712209) (lf 1712209)) (lf 9224480056518695862450)) (node (node (lf 14563942553) (lf 119861129830486) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424759956) (lf 1144039658134208566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901705) (lf 6493893502061884063756) (lf 8120901705) (lf 8120901705)) (lf 3547567)) (node (node (lf 15100813471) (lf 837768497341087796) (lf 15100813471) (lf 15100813471)) (node (lf 1564735) (lf 9150621006130030886998) (lf 1564735) (lf 1564735)) (node (lf 13134568224772871192612) (lf 8191210140623480274976) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211577))) (node (node (node (lf 7379454317793767374980) (lf 10604290102) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 1026940573351444524) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 1022408384944848918) (lf 13490512069) (lf 13490512069)) (lf 15906676909)) (node (node (lf 1812127763) (lf 1144013269854748677) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688721) (lf 1144026467618766900) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353741) (lf 1130507971886301232) (lf 132506252353741) (lf 132506252353741)) (lf 16712130775)) (node (node (lf 14698373275) (lf 139652607565950) (lf 14698373275) (lf 14698373275)) (node (lf 31339772813337) (lf 123159933567034) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331868874) (lf 6493974567954688507918) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244303)) (node (node (lf 1351717) (lf 963872585442574394) (lf 1351717) (lf 1351717)) (node (lf 140200551768223) (lf 1035953273654001764) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 7969840207837843128358) (lf 128108608413863) (lf 128108608413863)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p26023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47a097c049025d17ae2e785ea8bdf173c2f746078ba2181a302c5d10c09180e2e886028c031744300421d80720872112c0390449088601c8220844700e4111444580761112221c03b0885112601d8448888f00ec223444b8076112a1dbc72f076d0ee639783b887771cbc1dd43bd8e5e0ef22f6c5cf0bd917c62e785f09eb300e47ac4ef58e5a3bd2768c04b1da11d5e3ab800e8133032c04b80990ccd3dae23385d3085e1b7a7b4c6df02263d927b3c50d0a1e00aa7b2c65f0cba027c7624f63834e068404780b49ec31a2c2fc4f5f8ce6080c14b44a3809a1542062c4a3018a027a7aec693093213627adc56b0aa13d66033801d04413d5e1ca835a9eab0f941f0891a9ea3229c45083e111553c862e5868d0dee3d4245ec8bd114e228445585cb0d1a1bdc11582751e413d4e1f28f4c9ea308ac2fc4f4f86360af27a6c68f10c53ace75982cc8fa319c42e488190fa2177c29283469e9719c439842b7863609ec15b47bb90761eea751c035007613fc25f4e3984ea38e2431c7311d46218a3f3c037006a069a3b0c7610fcd3d2613a83e1074d3d1601b80391e893d1e01b803906520f4c1b14f45872a3d0e1ec835a9e4317e479083a69e831f0c3f64e679cce1b023dfc8650f7d3cfe1018cd89e7b091467c4f2d80c23cb40534f3b8d22180a40fc83b103d1dee01f88530ef602e279cc68b0bed1d9e423876700c11e9e40781d10fea1e9a78ac4e71e2a018279bc6710b920d841af81ff078217743988f35903a213c42e42db85b608ea799c5430a9207223c6c8530f1920fe42d883f0d8124e649c83c511f53c8e0e88f230f211e1642a87849e630f145314f2f94a60f145354f2d9e3e1d92795c0f7024d1dc60aa812e82db05b43b84f2990d21f6642787d89083213c42086c09e4f1e7c792c8530ef53c8e42387a29e43209c3f64f1f90aa1dc211fc313047d3c76023804d09ad3c6e1e383c511453c66077807e9e2f25ac4b4807e9e2b1d9c423880a863b0c7403f4f13808e0bda3d6c8470f59268e4cf89a300fd3c46074807e9e1f058403f43ab84e60f1c1d54f0d849a0812752c4a11d493c2e396869d09421d1c367857e9e133bd42c286671e0f144c288827d1e0b09e40154e5582e63952781c331065e3b2a780c3e31db9204e42788128fdf1fdc3f748279076209a77fc3e31d51218e43187e70e761af41d34efd9cbe215a77dc3d102fe3ba277cc3d11dd13bde377868b0e713bd632e86d90b093bce25086669de313b426b4ecf893212d2716c48b00fd38ae3978e2b077a38b419783311d9d1e6642987989ddf1e943b4c76900c138ae3978665050a0a1c7154eed8f461f8642387e08fcb205c3f24eeb8d0e1ce2416c82d0c913b3639786dd065e0cc4766858690b31cbc0bf85830b02199436e83be8ebb1d7442c47618ec2215c3984ee98e5e0a041f683ba9dcf0a043334ee581921362771c4eb0b893b7e3408ede9dc309ec1ea8edf81660ae276ec6f30e793a760308e9d071d3b6e1bd857185f2108a2b6c56d00f615c22abc72f07fa1d1a2a8c5570d9e154276cc68f0de60f9c39d4ed78dde1a2c39d45fd8b9617f276ac5d10d32119438286089da7097c12c85ea9da317442ea823a9d9f129c766c4a500553b2e24f849b00553b2630685f89d8f20944344ec58ba617540154ec38a16167c2c34ec190b2216c41a4def84ae09446f74ebf9c5e20ca75ec66f1d621aa43df886510653aee3408e8c9d731a1c39d4eb783f2090275ac0c905020fe417947c59d46218a3afc75f0f893ace3e08825909e2092758c27105f60b32757c31b05693ab61ed82b49d5702cc15d4ea9864e0e9a753c275064e0eba752c50b0afd3a8e43288568f8720ec3e14ea18202047a74fc38d00c23a763f1876990621da21b2c03904b207c4110435b86b61b2c1b24e9b828603e408b81d30f0a05b642a87a082d705b4003816a82cf035c0e74105820e041436f4003800600140b34e9986520eda74bc1f1043e0874372835e9d2b07c410f4e939bb211c46f043b38cfa19e431a42e385c60ecc748c1f705113a3e23f848109693a36397827b0ccd3a2e34c8e898932199a743c00900020a3c1024e858096097403f4e8384a60e22740c2770d0239fe24e86669cfb16cc73dc6b10a0939e6026848500fd39de24787230d6218e23d5c8550f5539ce12c8e729ceb002400082050ce60822739c04b03e208f2738c2db047f012c12d823e8ff7214c3fd4e6f89f601fa736c39b073a01fa735c48f00fd39a631f86410d820e9c733c841109e1faa732c3ef1cad3906396858f1c81398e039856e9cc31a8426e4e5f90ca1f9a72ec3270de60ebc72dce3f0e7518ce31985869cb3117c0154e578e5e395613d83cf0775394e06482f29ca30f9434782750e7e38fc1d54e4b8e5a392a727c32906c5392e0ba85a31c9517a62e785e89c9b1cb424e85849c9712842c14e498192071a719c72d1c65391e1ca835e9c8b10fc0154e438e5a142c2cd8e41894215fa71dc72d0a16166c25085869c6f19d41e487308fd338ec3b088571c6e1fa43ae88670e7e18f43984e3f90ce38f642d87e89c771f9c43183a90d7a1cf271cc325074d38de1d586410e6138d639783d1076d38ce250850b0b0d38c619383ac9c5f21944314e2d8b0a1b741de4e2b8b0a18ce2888513005518c6318807d0c65) (q (ReplayFast.packedGroup 6 0x37646eb8de11cfa11842ff85f31b8e0dc422385d70bca370c19e81ed041208c43d987a89cf716f473d800d200d402e1b881ed0461401e390856c9fcb10a473e8627088d39ee02d84691bc23a4c23b84c71bae360421484430efb12bc6b484598106402a087cf1f0ef9025e08b8fe5024d003603985671cf615ac29481551b5e056c6c980f702c2374c03c805d00b6404c6eb80971bb612bc6b4800d1d26131c6c080832012210a006c4ed0a52017402f8469202218e431d8dd90be6175c2f28dc3067a045c3c187890ff61ebc22c800d0411025e24c90131bae15ac0ad8d9302c2374c0aa8daf00ca01b403c8469197232ec236847b1bb2378429f85470a8610a42329007088e0ecc31c86df0bca1a4c7858dc30cce025c19e81fb0056043c19681c5047a371c1b889dca02715ac03c846908ee11ac2398de11bb2376c808c46509da18e273dc4692026404473d8ddaa02311a4236847320223762809c4691bc23a4c23b901188be110c6eb500f810602ea806c08300b6402e05c86bf0ef91e76390863882d303fc0b481270f221e72804c6bf0f1d401e2f084468d7f3c7c05246bb8d761afc802c73b1c7e0e9a72ccf671fda153c0968e58a0070984110500184c6087a716c03b1c593ffe2f2844a9ffb023405a4ffb89323e1a7fcc50b0aa53fde408870c9feb1dac4244f359e6a176a272c08701711386270805b09c93fce23c8d549fe3352c67a85f51ab13fbe33a87309fdb3d9c2a94feb8dde3b5c763883c9cfb11fc73e4fe9902221a27f3c1ed04090a9e153821e9fcb1e143c745158d1e1d02217c42f0a292c3e5878c0104062a327f1c10902613f8634c870508ca18027efc4910c753f7610185dc9fb70c8c4204fd98b92210271cc3c51c713f5e38d86009f2b0f3c7ca4fd58dd22102179c27705e53f4e13b8666952719c433a8a929f6f0f4c7db4fd189d63f3e24c8f8f8d323e3a7e6c6e50bd13dfe3708f7e9f9702340154fc98dfa182256fc68f15bd3f1e1f68fb29f8b0c8c7dc4fc38aba14ea7e0c14f025d3efe10d85ea9f7b19d45394fbb9d8e3c827dcc5cb0dee21027dbc32907713ed614383ba9f670a047c64fb190221c3a7d7c0b30d0209dc18482b89f5b1dac42b4fab81be3bbe77781ce9f5309047004e478dc6391a7d3c66505713e961158dfc9f471a743954fa180e614127cfc32906bd3d861ea8f609f3b086c33f85f09f3705fc7154f99893a3e1a7cbc17f1c993e5613d83b69f2709ec7c64f91893a15fa7bfc6fd1efd3e3e23284d29f1b0f3474a4f8b885a110a7c4c3ed1e713e1e34080b309751fde3fb880a9f0b182c22686009eff189c30086070c961a6c7618f7f04713e0e3e287309f0305fc1e88e2a9eff07c42f543a98e623bf41d44f7d815e01fa7bdc25f0471026604c84d69ef320344244f778cfa11042f44f75907e219a7b9c09501953dc63ae884a9edf09ac31a4f6d8c1e1c327b0c27b07793d4613586389e9f0f4c1de4f3985020eda796c0dd1e571d943e783049e1b13ac24c84d29e130c44186807e9d7b12842bf4eb184d218d2755c319062e01fa183c7650f9e0c1a753c50b0afd3a5e13a83ae9d0f09a431c44d58cb2135273ec42908cd39760a48e9e917b157438548659ea222f242dc02d1e5921563968f088133011c04c485385f63af2319c72d0c65213e01c8e96909b123473e484787c63972422c5cb1ec1210e0208f2a907b172c79c483b8cf63d3a15bc67b056d0b6e02582da907300c478648318d123ac2417c6811d5520b61f08ea69043093474345fb8b9617ea2edc5c90bb5045e01781168bef172c2fb42078062081a104c031041108160188204887300cc21c40a3805a028a052c02d0149029e01680a68253010409441278082049a092c041024902ee01f80ba817300fc05c422f808608ba118c043046108b6021822c8467010c1194453808a114a22ac04508a91146022845088b3011422c4457808a115a2fcc5cb0bf1206e42d881a8ed721943b5480d90ca20823d7c8310f5d1dd641887748f9b20c43e6478190621e02400c83110191ffe41888008f6f211c3db4791908e1e423c3c8470f0d1fde42387fe8fab1fdc3ea47bd8fee1ef240ec83b1059205e41d88389023213c42647d3909e1f4a407c84f1021201e427881c8feb1fd440748058fea20123e7c8170f9d1ee640b87b88f63205c3d847f990aa1fe23f8c8550fe11e6e42a879a892f214c24b475790a61d5a3f9c8530fe51ece42987b28d832114360476d90861b023b5c83d0d8119264178648892f201c24b40618eda01823b2c76b00c11d8e3b280608eb71d8c030400f8eb6003a3acc759001d3d760ff85de9d931a142e58ec88bbb17242ee45df8b92177a3b8c0490ee13cee2e88f3a9e1713b47ae4ee18d023b82751c6791d453a963968ea49cab1cbc72a4ed38b423c2a75bc04b1d6d3b0e2e78ed29d4300dc7504eb58d423ad274cc72d1d853a563978e989cef096474a42e381360b8a3a3c26b1ced08e602582388477012c11d423d809608f2120c04b0481119e02684668e571cac3a3421f8072087a2c1c72d0b0516063968580877f1cbc1df45878e5a161a2bfc72d0afd1616396858483fb17540fe44318ba610c2304c5d10c1104c60248130826701240994137809204da09ac0490269032e02380ca816b00d405a411f806e) (ReplayFast.packedGroup 6 0x126435084c08eef179c3ad476f8c6a3f2431d44bf897e194425b471981be1e9c271462b865e0a141de422f8bea08ba2ffc447088619f474445e78f1a04922f1c6530cca12ea2f0c351023d175e37285f089b720143cb44d589aa136a2a6c6970e550c0e3b287cf0605151e0788504898b192c32c84ba89831a047e9444b8c1a2f7a21ac0870ef508ee238876683d7194433282b4821f0e442114105895212c433340e984d61244393863a80a7051c07b85310251003624c84ba801300246e7800d01d635a4073900d1b0100360048dcf001a11a40298dd708ee11ac2398de11bb2376c13486b51cf200d407484c5098e130425e865307661a042ff82f7063d03a60298dd708ee37840048dcf08e6376c35a810f1bba11a4058c5bd0a09014e0048dcf001a00ec0298ddb08da11ec6ec8de104d239e2029c03b0012373c006846900a609a403f8469021e377400f800d088613ac3da4053807600246e7810f1bba00342348e93009a10a403f82610f6612b40f58446801302c46ec846d1bb600246b4846b1bae12bc0768053021e3774426823b016237642368ddb001235a42358dd7095e03b4029810f1bba00342348105009238b4225862f01d10416234810f1bba00246b48053016237642358dd708da376c2578105001a03a2082c7191f161562058c0091ad2014c0878ddd08d2041411d85430a9210d403a80ed01c6376c0e484731bae10a422184ab1e1602c426c86390d4215944ea8a3105f6270a21ac10f1bba08ec2a48daf0a8600340048d6900a600d417c8e7904be09ac6e38dd306e23a9421a8193084510d60e289f0847700246b48053021e377400684690e4215ca082c0091ad2014c01a810f1bba003423484650ae63f943158dd71cf211cc0768dda80bb038c7fe405388d23784749847b08ee376c6eb84af0bc100260878ddd001a11a40298d9300123784749847b08ee376c6eb8429088608ec3be805b010640240878ddd00ba14a42a488431b5d00260048dc30072043c6ee800d08d209940828dd71ffe017c00f84291bbe01fa082c0530a4a364a02fc5e5088d014e02980091b8602840878ddd001a11a465c8cbb00be375c23b846b1bc2376421a8105023e0d5c0d1410584ca009408283590bc6088221ac7190a8e15ca02fc0091b86043c6ee800d08d232e465d805f1baa0d5c08f8027088e110c2f285e71bc23a4c082847b0a8e376c11dc4eb0add017e02980a10782068a02ac2590471014e0048dc305f20034081811f03220d4421140098522016c05387771bae08ec14880090bae364c2a6825f1b8e07b4006805500a6017c3b9876f0f5a20e41038335086a047c07a81030eae02146de477784760a4400485d71b26153412f8dc703da09ac17c800d00b6017c3bb8027023e0cd410287ad0ee6028c0428dbd0322108a3bbc05b00be11a473d454d806e00342348e7900fe3764025846b1b8e375c0f6854c8baf08ec004800d0bae07b46e3804b04be38b42928dd68baf08ec0048291001a175c19e8dd304d614946eb854d1c59175e02e805b00be08143d8878b0eee001e08b80070145153602d805f08d2011c00f8d81088e020c2eb900689f31c9c1cf423b9d26378423b8dd7085211ec6ed81ff021e37740068469088e110c33e81eb8bd61b84074c5bd0aed00260ff810f1bba003423480091bc23a4c23d84771bb6375c2148447088619f428085eb0dc215da004c0091bae11cc6ed80e91b02020c148805b1fd601d40048dd708e6376c0748d8103d6002c2358dd90522017c23482070bae08ec2f985ff0a9a371a11dc07509f218d20f5c08308d63764148805b00be028c3b987770ede1eb43e78f252022081c0f581ed1b8e17fc11d82bf201d40462358dd900b60154029805f08d2175c21a875703d607b46e385ff047618d415f86a306051e76294856e80130a4402d805f08d21e7400480831b0203a46ed846d1bb210a473dc4470bae081c3d68773014d1e763ce810f1bba00342348447089610a46efcdd908da376c28087b48f3b01d4148810f1bba016c02f84690bae39ec05187730ef21eb43fa820703da371c6ef85011bb611b42708dd90d4617fc3ce4e7b88d2110c2148dd91cf611b46c080e91bb5401e1038feb8f5a1dcc0514e7b85f2028405b80f309ee377e0878ddd001a11a43dac7210aed043e2378dd9009a11d46eb84791bb611f46f0800d00b6131c6c087b5095e13bc6b48e2d0106097c13282691b8e370c6e782c50522403c08780a28f6b11bc6ec84751bae1ece23485e18852110a2a6c05b00be0b14041822f01463c7c3da400d801a377423c8ddb08de37643d9854d0986131c2328ddf0bc236bc0e4852f143517860068ddd029e14846c9454d8a9a00346ee84751bae11bc6ec842908f2376c23e8de100ca01b403c8469197232ec73e84c1098613142218447095e12b480885e10cce1bfc36f855303f6042c0a7802b0136067a2a6c54d1b5e1b3c3d9800d1bba11bc6ec84791bb611f426184c7098a377c39581c90a5e28d450d84651fd628ba3bec4c71b0115363d9800d1bba11d46eb846f1bb210a423c8ddb08fa3784039805b08d2153473e84c71b021df4282862508891ece0068ddd08ea375c2378dd9085211e46ed846909d6110a006c05f08d205540b0815b1b5e374c6c9800d1cf6376c236847308f6))) (q (ReplayFast.packedGroup 6 0xa9a7dec66d1f792a4e3368a929f5f0f6c7d748458dde2112421c13b108520f6377883c85b7096c16d47c781a60c1481887c6a0bf038c82f501d88fe4072876c489207d1536380854c9f3b1b947ce4e77807239da72dc3e31cb63bfa875c27307c60e9a196c7011ef507c619681f0a1d33b2c781817707793c167c1900690ab02cc2e7849d10aa12f4333817902fa10fc78241db82ca21520ecc1db03b201fa873c6e5043620bc808827d04f200ac196811b06c518f631e8641200943960b98ee8a1c712442bb4f0f84ce3c3a870c2610439437e24786b504d218ea85ec443217a111a86ec48d0ae5436e02081410ecd3f3610e8fcd043d436612585d903da081a86bc6e10bd5435635084d69cd7039c7b9409d84d239aa04dc09d0136199a869c0f104d21ad418f4f198b8215da0f8c32b005501560f8805482a3054478c4e8d9ec23a3417ac17b02ee3b12176c2f50cb60bb2868c68905a1433e436873e896f12dc25d867d203932ee3358cbaa19b142c2ce857ea19719b43e750c984ea211a753c59f1d4d431e26a8e7d2156126434c84d8a18b110c855842b09a5430e21485fea183183c1c750a5895e110a1c5c38b214a049285fc083019e029285ec67d0bd50a8e1518666a177074421ac4350f3d42e600d801302b6123403f50b78ef20af63fa84e285670acc32982bca16b04a4859c4db08a942c63c987ff08a113e60b084f8a15f12d45d350ad8916111a242c48508cd42ae214847f088542a6244856ea14f021405245a78e06169c7d14f23827a3c8c09350a58fca1e5222cc0cf08b1428e04190a1819e02e284fc7a1039d427608081bb02610d4e1328e788477011411d401983ea0cca008c011003201fa1a4c35306921b7a84dc46d09c5001e78f8006a13320fc41185fca12f09ac31b434b823e0d2c1aa86de81271a6430140918122024c3335095891a05542a2856e80bf122c02f501984b24062849c4250bea114a848c1b51ee5423e04180a281631234058508d89aa126426984c520bf1a8482f42e18b4615fa16cc2d905c2199a7f1c1b31fc5422e07c833d022d2efe1248bbe8ecb010c3b287e5071108c63dc8230a113111c013811ea10f00a4012844700f6047a842c13d01fe3c8c092477182121dc2731c0771cc5420e2508584a10309140f68208a0ff03747774e6b81e239aa83ec03308ea1da283dc087017541e663085f518d941de2988c909037177440d8822a0eb035c42d5073812a3b12835c65f20d541c602481091d8a05c4097506fa0b6335c689833f18c941b60688c54a0d70aec59182b8a0d31a94663506798ba051c6654bc38676051408b4bbf86da0e225dec48d0aed2c662e88b19178618345df4b198c32183c5de4b178b9e174458a8b190c262c5a82bc1131d89414e8298d4708e6355279ed0571e7a3392832c33f1fcd1ace3598630a0c7052c0a18c70a0c3038c82fc08d0195417601c803505752f8606b8bdb810a028a591c5cf0baa400a225c5cf0ba22f842258bda963f2c8c58f505ba0b6319c19c8c5ea0b70cec19e8cd8a0b333ac19d8c60a0af09441258cd2a0ab00cc0188cdca0a711ec23b8d40a0a3035c06f8c38800f1e14003504f8caa1974269435186a23002181c6a506053dbe7b78d0d048e33e27b7c2550496339a2a1c4830a852f7e35a8f6e97bb173c2e88bd917be18645ee504d98d2148c6994b238c1a2c8a825c60f163940c679280ba980f035c042816d814605b40e84c018b9e17548184bff98022ffc30c8c069803183c3098c00a093176465f5047827a049a822c04500823222821c6cd0db215542618552a083173c2ea8265044140fe2e785d3088d150e2e885d30a86119a181c2c5060540f61b88c7aa05f00dc817503b99ca31d419e8d20a073121c2235037890e03b42578504a06b335c2ec8d18a06708f4177503184c608826abc8691dad323e6a68d570a62323a817c103011e3b12816c5cf0ba240ae03d80790c6940a60be81790055409e34386e70e751e5e37287968fef11443fb84e2a04b07e4199502386ca406433f85e8a04305542a4901f890615ca80ec429088d097612e823ca03704040a781329d43053c750501983e2087280bc25b04d2181a80ac32f050a0eda7bdc6091ef61802809c5f104ca17a2808c67d087e17c2804c68105753f5e37e8fd70dbd072e024804703953b360c28ecd2011403624e8582a013061480483be9d9b1b7476650098cca0a141438632a00f1bcc39d4fff9f061ce27fec69d0b5a155a7fbc4651fc23fa42ac86090ee2097c01282389fd716743954ecd8b0e129c7664fe988ca1c142a74fd38c321c2a745c5d11d153f2643488110e153efe24e8e988b1b16347c84f8b81b20c040518f1f0f9136be6d7870a9ebb1cec32283a68a371f4c40888410686146c3874f0b8e1a204441b4ecf8e0a1802752cfe90e753a4e7c584430852153a112c26504493a26191876a9cf7189c3944de184e60e9a6efc60b05f21aa26eec4eb1d9d376e368835c909b21344354dd9843619fc15a4dd7903620d26e7cff710d1371e30c85dd1b5e1c326dec6190bb536be40d884a9b270cb408d835e997718342ed484d902e1aa241cc6cf0e511f3e1e287308f6b3afc39c47b388663d723d3c165075d1e5e33f8fbe8efb03440e7477b9d16119a086c1330217043408586de8983) (q (ReplayFast.packedGroup 6 0x19942c251fb82fe38ea8fcc039006e0d8a8fbc5a11f453fae3818fea8263053c09851f58b922ec28f9c68f1f0547c68cc885ca3df18947f051ed958e126477351eb845617f2569cad30c322b428f4c68f0e75476e77a91db0b09479e343866d1f05479630c8dbd0a3e1c2a8f1c7eb23c51b0635d86c110821fbc8f1c8691eb91aee32386ba9dcf1a5477350f78d2a43da8c0c0b30345154633c803b006a475a287c5530aa21b5436c850f0a1a01348c0409b8136061a8a0c17f1f6d16962d283fd030a45028f0ca571222243c42a8b50a3ab0f748ea51df8b4a45828eec49d1c9a3bd48edc5110a2646068c08666a3b319e4276800ca3af13b424c84b8a3ab0c2c13b8ede9ff713b47fd51d387ba0ca413d8e8d105e083c87451d182ca06828e7c5ad1f4547368af84bc87f70fec79c4e898dda3a2234fc6eb1fea22f21ffc7030d3e0ffa8e5c5ad0a990ffe2d583fea39300ec01c85f0a38f07340ce51c58d52182c7f043ff87fe1caa8e1c49d0975470642e88112251459e8b3885ea37f1c2c28f85daa37b071c750805d03393f562e58fd48fab1f5443051bb82e63eda8dcc65d0dbd46de0ba9182a277166489d51b58d3218028d9c1f10dbd46c628486f4a35f12842c151ad89be17128d5c6ff1ff146a611b8ddea34f00d401b819ea34b11ec77750138dc2404a41cc6c910713d3e1948f4ea347182c21985e8a09b413469d513b89d644ea8d0c043007e0b4a8cfc6cb0da21ca28cec70b0a3236f28cdc04b009a18228a1c6852285466637683230a35465e1158830a32b1a1430986e90bf1464e1958213096d4646551879715913c9e79381d0a31f04f438c518d8cfa17a28c5c6130dd21c328c4d0ff1f0e461e2db84fb2202111a37ac5cb0de946160b291838942163c2c15181850609fc015517f894e12940f8802b041e0d728b6c49d22d945f605780bd01e545ee1ee91798166178c76f517782ea16442c0484f909e0d6a8bac50b0dbd45ce014843f202545c635084a10b1e440c13f907c9de71a84779516f888e12fa8b6c4eb0b1e1a8426948bd8dd622f28b5c0df1e4545a606f90848c7701ec03c863aa2cf1eec14d46ad8c321c2c428881f102e36f4356843309be12d28b2c59122c305d4806514da29a0d0a37ac6f51081408681084d48f6302cc0f291608eb31ec43ac51638d2e1c043014e198206047a0f2c3dd03ca04748a34da19c3236828b0c6810cb61314804905d042a39ba2cbc5971f45457e32886650575457621984be8857173c33f8f9d0856454a25bc27f046e07f223fc4d3097e11fc25b515b807200d41595159830e040c0d35157815e02ac06551518bae45442f55155885a45427e1c6eb1f8544ce0f89132a2a73e743cb91518916110a8a7c027030d39fe33c8e7ea29b14843874fdb8dda3f6a8a5c0eb0169452610782ba9c3314842928e189b4708541ad4da19b42147c6d151478166069a8a2c22b1ef1450e30986a885030a041dd4e458dca39126d4c5251b5145061df865b0cca1cac3678586895712ac25986669b8f19ac6e3513f8cd618646de913d9bae1aa289dc4991dc910ae2158666a273192c32c84b4a26f122422351358d121aa2899c21306b944c6313912f8dfa180a896c1a701d63d8a722c67d0bd239142f542bd857a0182895c6e10c4e3dfc2f585ef08fe10a433e8442a2531bac2ae870ea24f056c08f4463809a118c01551258cb2161a891c4df097d203640688328133196c32f8665013141f683e857ea243184c60942258d3608dc0fe82250c05447e02480470391447631c85eaa237404c03e848b043a17aa88cc17307713de637486850c2617e47bc870ca22f19bc14d5115897e12ec01d8ecaa22716647244e4584263912809c5f120260872772c6a11dc9444614083f9077d1f6e13a832704560dd416687c30fb5376e3618ddaa21f207c40b85dd051e1aa26efc69b05de377c301510d8c161aa2885c0bf09a904c60808130a21302cc0ef81a2a20f19c42ee51058b22440e88090290b02160c28984a70055440628884a50afd43fe24e80b321fb1a0425e50f180560134196507d8db2199a737c5011cdd213687886dd0afd0bfe1ad81eb0566063c2c242fd909a409c17e82ff10d641f43e18043007e0b52878c5830afe1b24288835d041e40a283ed02710d6207c6de88691022213430c86e721e21c2c0a6907d0fc63a0a878c6191b9e409a759c22b1d6643c287dc26b0c752136343866b204e186442650f98c1e3c8287bc2770cf6199a87ac4eb1ff51636285858ca0071a04804900305713c2e78586a8903719ac306881b21e13d7e1e4827105f638dc7af87bd8f7a21827c1cf830e7543ce3e78efd1c7143c63068f209bc30c941e18de0a1df0e04376870ca133172c84c4e598b523962782c66d1e09430e23f90c2871704fc1c5434b82b20d2a7ebc5d11fad3dae0268f6a9cb71bcc72d50e787ba439a791c0ff1e451df60a4877c8d77190c35d48538d12214a74dc02f1d35213e12c884ea1d70c9c875432d8d2e0cb2803c687200d05460248150a1170514845509388ee424a847c0d5211d41961229064980f04f4603422f849608ba7f2c48b1fc93db63748f6ca13b053c84e50958b62425227cc26b09f141ae25082e09fcf09147f34dbd8cd636f2818c64d20d517860ac85e0a01f033c80742a784c2) (ReplayFast.packedGroup 6 0x2b1c1f3822b1dae3ca41ba498197ca40547ca8f3914fa2b1c12083c907ce3e9249ac6771f6e3e340bd81770cca00ac722843f0d6212d2436d1fb02451d0609187070eaa1d0409191fb10da19e45d3486d82460ca419086ed17c62c0c2e4838110da19c45f2860f1eda2144425881f107e14742ed486d82460f4480a886d174d22de0bf91fd077521b6368869123360cc436e86db0e5e3e5c4b28f031dce199c7bd828708c51d061e883b9223205fc51046f58702451235dc2fb238914f61c083e3064e1b9c8f186bb233114ee1f183270afe16142c4816524661cf2270d229204d11361398e5a87ff14245e4429d90d21d0211fc6130dda2094408919506da1c320eac5091dd621a4409881109c1048e091823f053a2d14091823f0a76075414e8a2123961bd41ff83e10a7a2174226922f17c91e1e1ec835e8deb0f84563453da41a3e145d3453b8e960752270c6ed0aba44a41b7853a83ab0a745a2829d07c62faa0e9c1d300ae075214eced30539113642e881110be209c5e88bd3232a0db4905429d89c20a7459e8b590a12157437583e5155a27cc37a885d102612842d180c91cc2113429e812103ba072237ad20d14ae3ebc599429d8e0e13842b683e317ae1d541f183e115ae0c4c14e8383a41a2a447d78bb6853b1a8c2ae850907c626344c483e1064e1bb442f885d0f76204c4088841225222f42e486470c7e341c1b7838507060e043058c050a7a2c4c3cb867708e21b945488f2b0bd60f1c06c81ff053913867f584e10bbf480c4f944e187c6480c51a423f847e3b4c5bf423f97262dfc595812307ce2aec35e8a02826f09fc8d441239a463b4c38386f50ada177c5bc855d1a7634e42848b2b0dda348c396875517261284349813714c619ec87b8667157609e4347873b10d2204491a8fdb2252048c1b48fa8826f1c1c3aa85df16561bd42b68b7917261a4c2ae8d390a121bb49168123171a3b5c4348811246a2dac89488bd0cf213b41b4860b1c0208fc35c41238bbe2cac38386f50ada2de45c987550aba348c5b584e101ea048c6dd8e4b026d138625086a30aba2cac3768933126a1cb433c84ed1d1612d4713843309c2202c3c3886d10d23b7439d85890d1e440c13f8aba90db1574284880f1022149c8948385022d1ece38387551ff62daa37ace431a451af60ee92228d5f142c2cd8e3b02ea3fa22efc7071a463b4c3aa86bd0f661abc34885d1247a1bb43968e430ada21b41ed86f51ff62e7c284855d0d8234e41e288410d3e1dac57c885d10d2182c40c873b0f2e1a3c2ef84a1243d1bd64c78bb71f5e1bd2436c7070ada1bb43968a9114f229c4284855d1cfe34e413788410fd621a41d78f0102ca162480646f587b60c6c8ad867b0d221cb405990ff1f32215441d901d0d62015430246afa47a390c3f683db0636456c37a898117663ebc76f8f070d5d1bd64368bb7173e3b5c28486f490db0c6c1ed8faf1dbe1abc13e82790a0e144c2888fd51aae48023f6ca91151622dc53c8ed70a0e1bd637a88688d5f456c33d872d1f323e447268edf0d5e16240b2826f075e1fb43f7882710da3c044c78c0b15ae215487c8c04916f1cb454888b7116a2a2c538868b1dae3934433816502fa05e471e8847105a3b141378a430d2a39fa3d9c6bd0e0e48f452b8ed30eaa3fec59946bd864e1c1c7698b590eaa0c9c1928ae907b2244448786bd0e5a2ccc91b8b530ba21a4473f87b30e7a1cec2c4868f220609fc55647b38cf21cb44358867103e1d749068a5723c243fc05986710f6548de1ec8911121e3b5c4358867103e1d749068a570166439c41d8b5103fe183c8834d238e0e2d146918755246e2dfc8f8d23d14fa3fec5d34d23968a1d2c91b86ed16fe2f9c336923d14fa48e41ed8b0307020f143e78d2323e148e691c8be6a33b18648ce523987b248f453e896512ce2e9c91c90e724762f8c28b923f8a3a36ba91ec273078e483477e83a69b5f18646d78dbca47719b44b289670eda210441f881f10ba212c9068a7d21ce2f8c30c91bea47325944b385c91a462f8c1e390e714f948de1938b7ea46b14242ae8d39108148ce71f83ae9fd31c142328fe90ee31dc42ac523184564652917c81123620d9c894522d9c6e3a2442b4eeb8dce3baa34fc5090d3d48ae75081c4a3471574284880f1022468c293500587ca1a3c13a9004a347468c45e47e387121f8c40084e2a45318642e486e710d621a440f8811233a2102913ce5f10313fae7f58659219948961e38a90a44705d4910c5a31c912b4e32d82b88bbf2aec5628ad1241a19c452190ff016610cc2ef85db03fe20ec569521fa1ee1d5290ecb791602286c5cf83c5064a05d472685070d81486e231843f08610e1e2b083870e1d48660be84a70b0d485e32d8edea2330f4488c45fd8d1617f290ac3d10772484e0b98a209ea70f1c13986751ea51ece3d9883a9f0b2b1c7d78a7c8a731bac2ae85091026204429c8f8511794846750819c9a5b14242ae86eb1a5a2102907c8110dd2184c7ea85170e153b6e309918b1db61aa2906c3c71fdd3eb61928fad0f9d482e894918b17a1482633a90f2a40f06840d3808f030d447653e8be3158e3d7c581511b843a446c88e52058d8e173c73b835ca40705d42cf4e338942168c2c1459f8b3e38ca1d5cefd075548064c7898b005547fe1a686dea3fb)))) (q (q (ReplayFast.packedGroup 6 0x3b2c90d802a8f6702ac24f84ba87e319f476583f10055177e1f9911283ab048c0ea84cf82fe460a1fac6851db5082e309883c83ab048c0f4820b03aa0f7c2ef41d58ea6459450691650b1a07a4396870707ce28244ff8885110627440ea8faf0b123e4488186c90dba1b3c13f84eb22e245b42e2867d09063dac80f82250726056c1af420b8416392c4fe420b87ea103409187530dda16348b284011f5e133c5cc893f12822df453585090aba163c8068f9122061b2436e820b15e60e041e48d112459082e4a0893f06be0d740c7811d0426082c5cb8e6f22ba36ba267d165093a2824813886910221ecc26788bd110a220c3058619140a19f43b886e50b6e17ac10991028f67409c434881110d6205c40f86870b1a127437689251252297c1ff866d079247945768b7b0dca364c3b884df0b6e1a9c806860b02fa39123b8c6e51b2619f425d84b5015610fc899802a87eb048c1fa8b750246459450646f5886e3bba1fac3f503d2177e2ef89fd02ea164491581a08bbf27f40ba92030b2216040d081c50a26047409943f583d21d4c376858d22ca2824813886910ce20443ae83f5099e2bb4493838121de0e1c71b870f0c42187c52f851701663f6c6189075196d133e894838113bd0fd63a9858d22ca28248138869102207a444289ff110622f43058619140a19f437285eb0bd2468c109843f022a40a40d043f1887e12d2091c017168a005c09185df07e22cac1fa8aad099e0f7c1ed83d914ae482457445df802e048c26783c107be2d6437386f51656177c59e85090d820c941ec8ae88deb0f041ef83ed079e2ab452b868f0cea3e0a267c0170246133c1fb89f2899f005c5a280171222243c7cd80170e0e1d540918b331222392c26745df802e177a319c8110b9218ca356c63d1f051a7e42b86451cbe3bfa324c22b10a62a42319d19d1081167613882fb053114e634d8ece892b006c45b4017802e0f4409183ef1442223c4488f9a87071e7c0e9432d878a2a9200bc123065a0fdc00b8a20865b0cb41c18017064e048c1ef91f08707005c5bf434182ca20b2196c7070ea9005e09187070682005c1fb875485ff04548d140178682048c1ef87070a720f6c1c183f514060c9c3568017146219b424a86330f2e086c8a98f9d091600a42888429065a3d4474382fe892b28b42e486190d3e2e7a00bc12307be142c381859d243228c43368495002e18ce4ea90f313c5005e285879722a63e742458017003e00a425287710c6512565628bb10d1209d4336859d0a1617248668581092a059432487ef10591ab609183f50dda0f7c24e90ff219a00ec2198a310cda22444ea8a1b21e615744f18daf21ce28b22a8d21710a90e0e29c83db0682048c2008faf06122edc0918b6b064e100413b83831bb228c409183df200e48a45d843ff8d0e3c121b5c619221d0d0609184070dda048c1ef83ff06820fdc0ba81dd06d646049018bb7243a14245b583270d820f1457c43838aa2280a1a0c74b0a720c6c33d83ff0246100413b82b503fe1ecc193855107062c4c42e8381078a1f4c1a0455193c614f61e2853c8a73048c1ef8a0307f6270a267c551099e10021ffc1230dea0fdc1f9817503ba0dac8c0920307fe2edc376898115890ffe376886910222e7c5b58509117a0c9c30588410f2e47d21b5c12307be0ffc09183df0d5a05d424e86791c9a403474c81a10d92141c3678589022a3b7443488670eba0dac193920d0fda29e4348853886d7204440986ed16f244a48d18fc317160dac7ec46f582460f7c5018327247a270c7fd8a128d5b2e4c34ac3fb1521133e33c86950e5a47740be81790cf2127434a872d1d8a39fc173827f205213b425a842921a90ffe5b58a7107f70c9c91e4123824621b45a2412382460f441ff812307f63e543688fa302460ffc80a83fb1f263e5436d83311cae1d2c4c6817b0d5a133c37a48b780ca047a37acbe516062b1c37a8be6899f1a5c19684cf08c23aec4a390f08d5b0fec7d7898d174d0fee4c68ba717a21ab4091870707f62f4c33e901507760ee432d82870d961b4419888b697a7048c0b9898d14412626101881a87f70fec4c68bd10d5a44745f343fb931a2f443568123202a0ffc38383fb1dd21b2c368833102f626245f386ed14fa2c0c5f183810406371a4c6c12307fe05fc1dc86d123ed1ab60919141174e1ab409191411f6e26345e8832902ee3a5414386650ca63f1c80a86ed23f2259c53e8be7158e19b40158e4505f61a2421f860b1e160dec25e818f06bd1ab6091914117a22e9c0918e950cca194c7e386ed17ce1ab45634bd18e960ffa4c6c1231d2a3f1c1ff86ed0dca1d2c5638ba717ce199432986ad8d1229f45f18a9305f644fc28f86ac926b01cc18f48b7a39245cc45b4771a1561dc474948b7926a22da4c4cfaf0cfa45cc45b91c90d3624d68cd802a88bf117c21848b78cfa472488d917300ce00aa3a0c049008e07021ffc7070eaa1bb4091872f0e820ffc2e7867710da2fac5e488b716060e0489488491c5e26048f68ba687ff048c4368be317920ffc2e488b716060e047448849225122de194921490db048c1e8817f07721b7445b474182461c1c3aa874110da2fac49a8ba693030f9c8f4493592ca259c33b85cf07a240548f78981126a2c0a4c0cbe512ca259c376872f07020c8c4c08f031dce) (q (ReplayFast.packedGroup 6 0x15744af8bc511662eec4e385911431271e372895912b6440488191530656084c53a835d241a0dec8e0495f8266162c312895d07b20c9c24e916512be16cc2db8f87139648341e38d2d10b9257e312858b22ca04cc4ae855d0ea60f6437683271f22403436486dd0a2605f48fc895f116628e444f90e71c8a272c30589c5a41a3dc445e495fa2ca28fa4aecba522ca287a312c0170266162c5e7855d07b2189437683270ea607a45d78bfb12fe25ec459866d12be2fc4323895d0dca439c33e885d10ae2a1c8d18e5f078e04548e88e30931b168475e498188c23dea312c509179d162e721858a8aa3456c39685508bdb18942f6497d819239824bcc133147d24461f08aa88b17190c2c548b3a47e244240ac0b30565190e3a681228b17005c3a9801702662fec33689810b922fc45d7895d10be217440b88110b922fc432181e912f225f429486ed1456165445982830ab6157c2b0851f0c42171426f86ab20fe333465e858b095e205461280d90ecd260609981e917f619b43768327175e257c28b851d1b5e2fc44ae885d102222cc515495d92fe25ec3e7920d12b922ce4bf897b0dda22ca4afcbaf0cda25fc4bd883f0ed6212c40c885723ca1f3c9068bf112bb2a1c8738b0891671c3c38583810c162c241ec88b292a70c9c7a449279cbe0eb2492c5931dc524462e48ff51fa5243e0ba81c2812f03dc04b48b784ea0e9a29dc7050a7522ce35d850e915f0fcc06481c0912b07741f985a91c91223e0ee817507e64882436c6870d4d214e26486669027126425e480f82ae047a3fcc72d1de51d66018875921011e568e881fc8d5b07740ba81a08b9b1d4c09141338b9a0e8409941db8cb6076c0fe469f8f2a049a179c0c907e60c2435082f28bbf07842ef463d8cca0bc22e6c3c10dda149a29ec0c905e114ee23285588a4f0c9c1f1863d0e621a7c356443984ee0bc2154c7050d36180a039c07500e60e7a14fc29f0552199a1a0c1891b4601fa09bc103224d04ce39981230ea604dc19383e30a760d04409902710a60f8c19386ed0d0e13848138869101e204491e853d0a1222f4420861f0c8e211c0b285cd0aba1424091870703d2068408a811b023a149c09984390ff21e840e98cc918f216cc80f8ccd0a6e330229ec95d12be2f2c53b90e717390d063a9834110da14f4582486d87c60c9c813885390ce38f491e853d14962bdc0f48faf016621b4551434190a60f8c81388670cda0c9c91e8e3d10d22044435881709c21a1c37681e906822ea45378a110f2e16543058282868307a419a86ed111e165435d82830c1622547d791090682464244ac8b31162143c53f488f9116223451190e7138121b61a081a290a71d4c409c32707c648f45418a2717563ebc8848acb0fcf05940fe453b8e6604dc09187531c8614ec42983e3204e14f4193923d10d2204440784e10d0e1bb409181e9102614242ae88bd22522104310861f070a191c2e6884702ca068408a8ea10fce149a409ca4915ea204c2db8f9890a714f44f2916515f514ee39981371c8614ea409c32710a51dc620e82b48a770c9c1f1923d0dda048c0f4886d0d0e19b4270902710d621a440b880f10221dc429d85090aba22f489488410c42187c1c286470b9a211c0b281a1022a046c08e852702661f9e01984390ff21e840e98cb718f2332420780410b7a32b43b180e119891dc61f183270dda214c8b2849d03d216cc2db87e710263e1c91a8877138a10343b8486d864e0f8c91e875310da28544a8895314e616440ba91050b02160c012820f0d9245fc20e81ea90db12748b28897112a271c873918890a73e44806850702ca21043238846902707a42db87e7102514ee3438a6d1742454c3cb8511094a182c29d86a904de0be46ec4813893a3e1c53d88af0cfa1dc425a84bb07260e442208f7c83fb1a3c86441d58b263f4209bc1d502461d4c09b8b89170a2ddc0fe83e714022ae41a2d13b16d107f649689310dda401c435886903d2280440f881116d2479489488bd0d762e041bd83810c162bbc72286e51b2504de0ea8123026e2e243a983e703fa1a1c5008ab9068a2da21bbc1710186071a1a2c3df06890dd60b7812d03890d167d78a610dda0d145778381064638dc1e4885d0fa620448a643459f5e29840f086bb0b2a24b4498866d068a214442588170eba1cc41b58b810a1e182c35386a909be0be42e2810f22fa158c2b3807e868b078435d8595125a24c41a28b810a1e182c385870d0ab60dec2e28423013a04ac08e8162868b18648f28dd7050507f65048abf22762dc209bc1d502462e243a98b85204e219c3ae886910221f643e9886b102e207c34381e90dda19b48f28b69170224c449681370b2a0a0c305861317061c1435d850f15de0e04191870f06ea0ddc2ad8521044e04841a286030aa63fb40ff865b0dba07f235dc0ab02e2068a287c67d0dca17a421f85eb042639147b381f1023605bc0968112826f2da43368811026e2bbc71b90f514c104de33e892d126207a437686e50b2604dc20684011b26481c08e812f0506182c3098e451706127c3d987050d3616f428742838e161a9c2ad91ac826f164c498892d21ce29840f483f5170604dc35d8ab8826f1c14372867d03d204dc409802105061ecc9038ddf09f6140408e8ec300fd204e7b387ed02363fa40d047ed9ece) (ReplayFast.packedGroup 6 0x219c3ae8f4b1c7a1b2c00083c113ca0fcc5a68b87159a0f1c4168a8502ca44223dbc45d0f620f7c00047b18f621b8c22e8bf88f631b8c1aa87330ea91406343873e86b309c417d90d086ab0d5437183590e9a2fa21acc3550d9226321aac3590dc629021a4c0b30d921b1c36286c321fe39347cc8341090e0d241c9835486b31b0c1ac85010dc62ff22d0c1dd03391406364906a846b08d437186e516ba1b8c11a86e517de1b8c11a86e510422e5436485a1182e140456d81fd02ca39345dc45018dca08d43718821172a0c9c2d08c1707c648f454a86c70a01168637182350dca1b242d08f9117711e5637985268a03266c6018bb90f962fba1acc3f7239d0d061ec80b31f3243fc2438341034e0d6408e83559d560aca1a0c3d903c6079c1a04235824608d437386e506aa215c71785010d1e3b6439d83e513ea1b2c36489e50f6d14063ca86e50d96140455e89e513ad14063ca86e5002e2aba1aac6c91c820d5227dcf9921fe079427d850100764074223801f0f6201fc304825f0c010d5641086e506aa2e049068a7e86ab208437290f506a92026340880890431b941e986cb0d9220844f28a2290433e5c0bf894d129638aa11ac643046915361fb854c8fe31a647fb42358dca08d43f886e5104228e21d5c3ab241920868dd86e5046920263d891d28bfb011402185fc8fef1b2c4f247f187de28e204dc7b101351f2e1ee8a7a8f2b1b943648fc70f2a1f2c00b9177168d1f2e5b6916517011ede8bb8b808f2b281400b89f48c4b0c4c35c4497802e281a22ec6c91c81113e4358869103e204457d4427a03a135a1e5c6c900023af42c7800086ab2db43128b34851b1b9c6e78eea846b2d7c00b8b9681d33afc39d40018cda1a8c37286c30002182c14686130c322ea44b4896b17da0f2c1aa8359023604740f780e9046a0be453f80a1031e3edc5c08273241a0f1c8b343cb83d20f6436586c3034e451c05783cb03de0d6c4278261084d0f2e37286cb0d860e441c98b471e2e005c5c08f891f1a4054329865b0cca3a3c7bd428d8002182c3a686e30dca1b0c5f78bfd12ee2eb44b983d903d218341468bf507960d541c88393169a069c057807f089e1174300444f87b2196c34d8f8d159a1e545c343cb83d20f6435186e50d8607bc1e5835b034e451c73b826101d6109e301869b063d0f2e371897312ee1b943618359023604740748a85046a02840c783cb1f6e217c5c387bb04e60f1c88b4235884e407425f82351cde192c12d8602884f180480b8e6f098908d625e84bf0cb23b2c73782350c0503a61ec87b10d023aac059915f1d1e1802000c66d0e9a1b8c35186e5000225d45f78bfd12ee2eb44b983d903d21a1c14686a9106e20d4403875d0bb6441c39884330a3e10dc29281ff01d210741ad811d079612fc2de90df1cde386c6bc8de30486035c14a814910b50f2e059818f150a3edc160d20d170d03a637281ef06aa367c0748d9c851b1a1c0f483d90dc61b2c17c81ef06aa2d340d0914702ca2a1417d8acd1f122e1c1398846845b1aa489f88370a3e20447e940018e9a08b434386e70dca07a400088bd0e1a1c2c1bd855b0a3e07bc17c913f175224945e5400183d20f6434386e70cda1a8c37286e30d8621444258849104e205c3ae8e2f0d521a9c398873905f2137c2c481ef0b8a0e4c0748001051a0b047c9917b16d2005c59842c195023f8434c901f0c010a3633686cb05f60f1c1b58b811f122b22116c6cb0d8e1b145d783d9045a1a243428acf17ee13047c481d5150e2e244e28bce845b2ebc3728bf10cda08b4428884b102e1d7435486a70e620be426f910f22f62a1a116c6e517e208b4386870b06f6147c0f782f9227d08b63768b4e83df0f641164001a32a000433686e503de0be4116c1e9084507be30986e90d0a1aa47858837100e204490791e5117a0da459a8b3f0b1a2d1a000c6130dd21b942f986e30d4618c43368685066a1b2436386c50d860dec1aa8349083e462c78588511096091c40b875d00021a9c39881ef051a0b0407083010f961f243db87f1045a005c1e540018dd219b430986851e16462c42888170d4e0384425875d0e62209c2fb85cb103a109c7bc824700861fdc22784e3101620243fa87ad092e000441080611b8a050c6cc47f78cda1a142e586e92316184c7858851104e205c40e85f70d4e109c23680e10fed2bee37391e495eb3e6487f90e7230d29ee3d88a48940f29ec5034aed8906119a565c6ff0e512a8e1ed831b1dbd2a0e795825304aa1c320c3c095030d25f6250897c94f72e345c1916516dd29de2c88f908ff309fc3fc4a75864620fa16bc25b03ee0b5c11c4a738df61caa537c135025e1bfc0854a6d89da12d2185c27706160f746ec4a5f8db64812524c72d1d01286633e9172942b1cb473f45fd8dde17f24f2c3ef2231276e33c91d6938f19cc7ee49799cf201fc02384d48eef010c3bb476580621d922c5c3910b15257e0ee842292bb183c60a409b83d20f6c0598681228e068c081809a91670f844ed458b84ca0d6a00bc95f002e04cc2c5895d174a18943a98aff11662f124aec95d12bf1d3400b495d8c4a04cc091875312ba45944af8979116627a24afc58b0266287a4aec6250b1604cc5848bcf17f622ce1c091c12195189600b874d002e0f64312858b02661bb4193875312ba))) (q (q (ReplayFast.packedGroup 6 0x2252165c2d30c8a0b2a315c68d0c551b160ed86c517f11fde1e890e48d8b46dc51e467b9dae3b1c42246338902119a0edc1db17d22ed48ef8a328b0f0004396865d094e46ca2a8c72d2372161a197c0ab09790ca63b083ac861717442e78636815b02b415941db83b619d4547867118062ed43348633181a261c18d83db0aa22fa20edcc110c6630341858b5706522e441e28b11078e2a3c5f48bb50cf60ca45c88987130a4754551849d03b62b52185cc1106522e443fb832917220c2c1978a8f07f62d5a197cc110d1e0cba185c633181a30441948b9110c60c2c42b8e2f0d8a1cea185c329172209cc547827515aa1f3c185463398222d5c343832917220c9c1f186f30e7621a44338e3d0eba432c588882d151e213c60185c90c662102427c987130a439c5da482d878e43aa410c3e3200d1fde1f18b568f8b19b439847b18de63d72185cb1106163d2c601462b87c2254c1158f4105990cbe56a82f314650ca63fb83d1065e0ca441083b8865f2c443fb83d11dd22b545ab832f181208ac31582410f8a1ec45478821079237f21b3c265043d0cbe41087f707a218ac7748987130a0ee41dd86d10662196c1438366850b0cbc14283be90430fbc5194815887e12f23fbc17314651f8e1018cda8f8b28cc3e28b1107be46ea3e2ca3313ca1b443e28ffd18211f165ab87b1151e0f2433a83df130e261437983e715aa3ad41898c0d0d0e3ffc2c48ecd17d11ec651987a787de39523b2c08f00551b8e39691748d8b1bcc5ab46338a122f547218be88b9b000401c803706c1158677e88b687970c841e5454d9b4e149471044fb9402005c4f8400180021d34410445d886e18742ed43cb84ea1e9a1a0c3dd10290bf6892872a846b1a048e6422d898610c20eac017078e2972000c5cd06820bf400082350d92075409184fb08ba005c116854d07962dd22a6c58d0a9a3e5c5be454d8f6222f2116c6ed1e960f040918baf12fe25ec5c48809150e08b47e38ace88bb0bf422e8b4e89f70bf400086c9178a2fec7cb867883ab00042b0854d0682217440888bd0b9a1b8c3aa84fb05fa18cc0ea8a3a8c670bf450f4561846a000442e88110682217c40f86710dd246fa2a6c2350ce20d0442f881f0bb610dc883885d1022205c41385cd05fa000419a8bc50a9a2f0437486851d923db438586330d521a9c1b482450ac203843b2469183e60a222e6c5cd0001160624e84b489f71b2400082fd0b021b2c0918a77169e005c4f28b8886830d0411a80010c1e0bf45e0854d0683000434884fb046a183c30582fd17ee005c5c48fc706822b3a348c4fb05fa2d3a1a0c3411fc22f3a27dc001046a183c30c82fd09f630643a982350002183c17e84fb181519e65b28017173113ee361860b236a000411a861905fa1b2427d8e4d02ea28fa27dc6e5203a128433c8a6c868313ec1a083d90d22000437582fd046a1b144bf897b024608b44048a868d230bf45c4434189f60afc1a0422d8ce2186434482fb04590d0600086eb0aba0bf411a86c90f6222f48948fd30c160dec17e86c90d8e1b0c7cb8e4d02fa250449f8b9906821a4479d8e9114291ec6425875d1e960f040918a77113e283444e8f9a89f708d417e80010dca1b0c00b8b4f0f62212c3ae8f4b241a0f0452e84fb02451ec600086eb0aba0bf411a88bd1fa6182c5b284ed10591b162e68bfa8a9b0bf42a680010d8a2dd400b8b388b0316045d7454d8d8a00042a689fd002e27b22a6c5ad0a991b1617e86c907961b143a68ba68d8b1b243d843cb8f622eba1b3c98100550bf622e82fd13e208d41b382fd0002274c76c86c502450d9e7e382fd14020bf4000813313e10bf600086e7046a0cd41e5813305fa2aac3e28f4b10be217442b881f102e204471781230ea60d9c5a547c5878e29547d78b3085fb000411a83cb02660cd4347827507ca0bf42e68b4a86cf0d9c31943cb8fee213c55c83f30002048c1e587c486cf19c437386870c3236f435486a71fa6409c883870d086e0934070856106ce1f8a427c8210fee000411a8b291db2113c3e2482d8cf21b1c36186911e76285416b86b88b0305d42c085910245208609180008f9719c4373860f1dee21ac434881f102246fa362c44f0d891f163a98b848f6305fc8fe8f4e8e7f05240eb8eed07111b163a98a2688bb000422e812286ab0fcc4af43498f8a1cfa000c35500021b8c1a4875318210d2637183490d8a2a3c5ab86f30f623f1c5c88527878e149a3d8c6e30f621b1441043498d8a1b8c1eb8985130e1f2c1a48be890432b5476c8b568f971b143718bb48f6f2ad41f18ac08f63219c3ae82350dc63d2c1e086c5130e26145f48bb51f020d245c8920d151d1b163a9800086ab1d2c00042c182ea393204dc59909a900063718001145200043718b4d013600043718bf906aa401c4338be9175a43d43ae87f705822a1204dc00106aa1b8c5a683e707c61f2a000c0010b121b8c364845d0942161c0ba8a3280030d5439986e30eaa1b8c22e8bad0dc611741aa87b10d0e08d42e486cb00022f3437885090e7221a4420809b13ca2e1c1938b4c81371b8c51440018dc611744b9897706aa1ec434382350cd61edc39f886b10ce1d747a583c10002026c542910f0c1a07545fa409b8d8e1b14404809a8f972e1c7e38acc80031b8c22e823506aa1ec434387b70e7e) (ReplayFast.packedGroup 6 0x1b6c32685d10fc640c417a8f8906120ad4739853d13d202cc1e28b7485eb197c36d8aa9078a0bd456147e38cbe1b6c57f8f8905eb0bd41de477d85aa252c36d86c706ba1df4063c6c712961b6c1ae87e3130e20a42e886c712961b6c1ae8e730b9a195432f8a6d1b262b0c76280c705e1231663f8c910bea3222414c7e310521b1c4a586db06ba261c2e88e730a7a0f1c523453d8caa197c29e48298fc60f1c4e547e38d8e252c36d835d03fe197c326861707d20ae23eecc9718ee0dc464c43e98db6173436383e88c2f173c2e882f906120c6c56e8ae3178a19c450f86168efb174473986550cbe173c2ea8067008e239410f830905e11d7e81e8caa8c2f44f488344358ba20b5457084351a4a0fcc53d44358ba21b6c7c48a07135a26c44a5865f0c9a1b1c1e383c5153a2c8418487dc860f080c66b42d585aa17442ea82bf0482173c183822b19da103c2038435172e185c0ff881b17321d4c5c9443599d6339c32f86db077a1d7c21a8c2b0526231221acceb129633a436d85cf0baa1b1c21a818f06be088c529828f19a51d7e36d865f077a252c674864d0516417415c84350db6197c1de894b0d8e24140c78f9e886b063c82c430785aa17444d889ad140e0c1c21a461d990a0dc467544358ba2173c609865f0db617547c68f9516422a7411187e2875f197c36d840f082e0eda183c40714d90b5630e830704ea0c9c2e885d5057e09044a5868d04563c846748ced104620a420784111c7a1d7c6738cab075e0b5406e84350ef918762e8801718361d4460546179296197c36d864d0d8e33ac15a835d15fd0c1e3058327057e252c366865d0cbe1b6c2e7864d0ba21b1c18387070e52185c5bd822b182626b433890f316420f641af8d9302b643b4762923d153a2f040548edf0972123475546178ba21754120894b19d233b412b840f0822101c6738cab19d603740a483c5071e3bb40e743078ba2175415f82411296173c4c6895d19d233b412b840f0822101c6738cab19d603740a4861d0c2e26d460b89b90c220c1a30bc60f0c2e26744d083068c3b26342e785d1135626bc6098c1b0c3a0c1e1e3830692bb0afc2e880171775252e2e785d1171a103420a8bcb17aa2abc58283e11a4a33b44ae839d07260564600894b18d20cfc66d4b059796195420e865f171a103417785cf0ba22f145708add15f71d3c3078ae4955f2f2c36d84150cbe10341db85cf0ba22e5c503860f0c1a2e6c3a78b9892bb2f5436d84150cbe10341db8655083a2e3417785d117a22f4c6928bd117aa08ac2e88655083a197c5c6840d05de1b6c20a83b7179e2f2c557895d18320e541e28a14955f10342e88655083a197c5c682ef0db610541db8bd117aa08ac5e78b7b15f6193435c83c7078a2a745908b0509e62aba5eacbcb0b9e17445af8b630c1e18345b3874f16c92f4e1f08bce97a32f2c32a841d0cbe2e3420682ef0b9e17445e28ae115ba1d3c3078bba979f281c1158ac297971b6c20a865f081a0edc32a841d171a0bbc57d8cf91a62343469e82c315862adc47083a306e6329c648815320e12f162e785d115c22b8c3068adc9777306c5b3822b15c92ee683c8c74974b2e946a44bb59742330a4aec98d0b9e1744362895d18312ebe5d7847d08f635425d7cff31ab12e966aa85f519e52e8665585f519a12e5623b847d1a852e4666e908119dd2e362e885d504b92e0e69f85d919bd2df65ab911096f7247c4d8822b11c92dbe51e8cd096af06040c18ec495f71c8c57d4a6d8cbe1b6c536491192222bca59fcaeb078a2cba59cc6550cba3c7259ac5cf0ba2123c5ef4afb8ba209ac2e786310c6e253457d806900e21d4c54041d5953e07545354b2596722f1c00b8b74938f271c9138de0930f173c2ea8986962332bc1478cb496131d747a54aff95fe3cba582c65f0c9a3aba57fc3c9078e2bca57dc5cf0ba209ac57d49058caa197436d864d15e624147468a5295f7122c31b42f591c2239417a4adb984e32bc1488ca8918b231446182f495ab32a4659833919692b3e83783c9032a336467d8291185d2b2666d8d15067a31a2560c6cd0d8e1ac43944abd99d217d468d4aaf8072197c32682b9042a03b403f431d8b9e175401c8261063a087a551c5d10ba615242334a8f99a617646774a818cba193425a899b174d29ee2e88a3a94ef0f2479f4a6d85ea0ef251ed04919510d9e36d85cd0cbe173c32685d50d8e0f641ae8d9306ce3b1405482b8942b173c2e88a148f0f1b6c3638786946700c41278eee865f1974326832e933717542e9899a943f1a243428ae0942b2c6c3068b2093af037439f49c580ee01d431a498d8ba226324cdd0291de926364c686190c1a306a4c6c5cf0ba2448460b42a58b9e1754152898784c2087a4baccd120d232ba4b5c65d0b9e19342e98969890e257e25d84488fbb0ae41f4cd9301523b121c6c10920e50b3e0a48e9f071a034406e87dd05960b3c3f9827507d12536247830a92972c9458d860f164125062468f10924b048c0ed489f82e6070244ec67f0c4e435a44ac48b2189213e2858f90908b01a42b7470180d201942b746938d26013402384991de11a5e34b870123350d4e01c83528b4b44c433f862700aa435a17ec1850b4a1b4436e82fc901f04047e046458346203c0d244af893212bc21484d680e701cc21142d382ca)) (q (ReplayFast.packedGroup 6 0xb1c06383c10fc50ebe1ab81b1058e0b5406382cf01760f7c4a586550cbe1b6c113837306da0bdc1838c83035e0efa1abc1b1058e031c16780bb07be252c32a865f07422bfc1ab822706da0bbc20b8d1286af0b1c06383a115fe02ec1ef81b105aa195432f831b05ea394a18dc1b101760f7c32a865f075e0bba0d8c5d5018e173c1638223059e02ec2e8824106ae334c18d83a107c206c448843578baa031c2e782c704460b3c05d894b06da335c21b85d116f60b5416780bb07be197c36d8bd304560efc4d68b5686370c6c2e885d50482031c2e782c704460b3c05d8cd307a224442e6820314d50c6e2e885d504820b1c06382cf01760f7c32f86db076e2bfc5e78cea858f031c16780bb07be252c36d85d10baa3e541ab824112220c6c5618bcf19d20dbc63f82c70bf6334c19c83af882e33aa18dc0bb059e0d5c2e885d50482252c1f088e111ca17e41d78611063609a418c902d1c5a027421a8a808c2302ec06382cf06ae252c1f085f90ba2175412083af2082197c3268eac8bf30d5c2e88ae10b9e02ec16783df0db63e542fc85cd972e0f8456e435781760f7c063861085ab173c05d82cf0b9a28e406383df129617444f48a3b141a22cc1ab86171396080c66b82d507021834520874f147d185e05d83df018e0b3c2e68a0d116618461ab865f0c9a0c2475645cd81760f7c32f86db1c6910de0d88aa886cf195432f804700960bda1abc6550cbe17447398b2305dd031e2e885d5086e09044a582cf01760f7c32f85cf1f1a17341b3836f06da31fc2fd8ce7058e2b8446f8add11c60d5c21b85d10baa090432f80bb07be3e34167836706da0dbc63f85cd009217ec16380c719d50d5e12986db0d8e0d5c20c8c611e6e32ac0a286110c1a3cb2163cce7059e02ec36686d90db61b1c1f082c7141a31240d781bd0aa22e222fdc1ff059e02ec2e785d1130e0c6c30b83e1140e2e5c40d8b9886cf17340ff865f01760f7c7c685d10baa10dc120894b059e33a45e983670c2e261a1b3c4370b9e174432f80bb07be3e3416785d50482252c6748bd315ba2b841b383af0bf32bec5e243678ba210dc2ea8241129633a45bd83668b9b252c36d86c70b9910de05d83df1296195432f86db0ba21b1c21b82ef1ce617361ec835c886f02ec1ef894b0612105c21b453d8d523b043e2447386e6320a183ca6b0b9e2e5c4a585d504460c1c57944378caa197c36d86c714be0d744c382ee875f34841b68cf885ab335c672836d035a334a167c2cf082e0ebc597843716ca0c6c52e8987078e0b5221bc2cf075e105c2e88b63086e2adc34685cf16be19c417c894b0db61b1c30686a9106e20d4403875d220e3d2c0ff835d167d10de167894b0db61b1c1848a5d130e105c1d7835d167e0b562e78b5f12961b6c363835d0b990b3e16785d116c6246448e85cf16be252c2ea843716ca1d3c5b3860f0dd23484686853d044e090473982bf05aa0f0420c8f4b19a2217c42e814901ba209c4088a830bf611bc3854437859e17445b18919123a173c5af894b0d9a1b1c3068d211a1a094c29e8e7308e60b54374841916ce334439480dd1cba43b421b8d468a7b0b3c68680bb07be195432f82ef19f20b0c55b44738ba22d8c34285cf16be18341138e730bf20b5441183c116110b3e167853c886b173c2e887510ea618c2167c5cf16be19c432a80bb07be197c0d682ef156e182c1e084191e96217c40f87c3102e441c2ed861d0ba22d8c34681ad0c16246448e80bb1296173c5b286310d521a9c383824d058611cc67482cf195502ee05d84350ea22d6229ec53d05a910d62e780bb0ba22d9c21a86310c3b1d4c5ac42d58b9e2d7c4a5865f0db6193436382d48b9b3cfc575453d923e252c1b39040886b174405d8b630b9e2d7c307891b123e252c69e8d21080e103c2088d311a1a334412980dd14da2cbc1e2873e85ab0ad41ae8a5d14ee2baa05dc0bb082e0b5217ac5d10baa096c11e42e985d2012c17a43f98ebe32ca17ac6550cbe0fe478982e98db62df216ac2e90caa197c16a83f31ca50b5605d82d507b227a216ac2d5066a02ec2e785d507a20f6c5cb822314d6080c17a437d806e17542e98095020600aa16ac33501760b544a585cf0baa0f6c111837d080e33f45648cdb1bde066c0c88c33193a0a440428f8a86fb02ec1be84071a790df62e780bb07b60ba40d6853d1396271c51c42e981760f6c17482d50b9e02ec1ec8aa903620bd62038cda85d3173c05d85d507b2088a0d8cadd0406291a0d6c5d10baa097c11e40bb85aa10d417a8d251296344c30e86db0d8e0ba464281b10b9a0d7c4078101035a06ec7628cb5189e02040a480d11e4e02ea0d8c1b115520fcc4f442e98362252c68986db0b9e17442ea86c700820dc409f8ceb047a09041748e711ce6090c12f8c4f19f60d7469880d311fe2c6c50a86111e5506c64a58d130c3a17442ea837d036233ac11e824105d239c4739825f189e33ec66c906f1a621df464d902f185e0a440418f8a8efb173c04387c70c1a0fcc51c41b19296344c1c0837f066a173c2ea8371190a1df40d88079029e088482d477d866a252c68986cd0b9e17442ea85d30d8e040482d9041044234c403e85f51a52119c551812d0e5229020d8c12f036206b40dd8c9b196a313c0688f2720f51876024804b0c390bd63be82d50cbe) (ReplayFast.packedGroup 6 0x30d462885fb006a064c02384cb071a41bc6a28c870d66025a053c0071a32051405381ce8173173c2e8824304ae094c6a38d010d6a123c31a40a7800e34642e387a30f4a1f340298cdd01720cd405340b9800e346408a85fb1a02094c0a2802f0b9e1754820822306ca351c1458cef04760c0469f82c5098e3142053c0071a3204542e3805319ba17ec68082530f461f843d08785028a00bc08b838f0712001407b80fd01f61bb43b38c87107e157c30b884b0e15014e3d187e10f421eac3c28145005e093c19e8117071e0e24002800b01fa03ec3768767040a08243b5867310321172003c5d1014e001c6808053197e050c21b87a301721d1c6a341478996314205cc0071a0209540298cbf01ba050c0ae802f0f221d9c30b875e80a7001c68080b9014e014c78f865d0db219340c6818b1a4e30d425e829301b2028c0418c51099615fc2e18ba6800f02e402987850b9e17540038c35006a023c153819319ba349c19f818b197e050c08b80f501ee3b140248c86800f014c78f826b000e314404180a30516261c1618cdc800f09ac0a380530efa337420d8cbf0286001c161c2950f1d09ae06b840a82a3063465f4147866a300466e833f0f1d02e60a38cbf00a63c7c64f80b9186a054420d8d0082a303641228bda828f327c05c8c3500a63c7c0a18be102a209141ab8d268173327c07c815d014e014c3c28147197e050c08b83351802337413580b9049a09446808b351a8d09ae053805b04d61cfc6a3861708e21d7c69f87930f02131c2728c5084d703b401a8d43172a0c6c2378d4702a634fc1358e7882bb010c1614147875e34040a383b702a303e40298785022e0cd419f8c0119b9051e0ae80a701da00d402987ab028e04ec6a18c87091a3a140a88cef04c633740cc8d27051e41921d7c0a7006a03e4029878504ce0ebc08b81470276350c643848d02a10ebe2ea85cf054e337419f83b68173327c07c80530f0a32fc0a18117066a300466e833f1a4e02e41abc4131a010b0e5c68cee817300bc65f814320fd029e05c8d01171a33bc017804300a61eac22b8247014e32fc0a18d4105861a9478a43059016139a053c0b91a02014c3d58b8d19de115c78f865d0c9a029c61a818b096a3bd429085f9174d029e05382458b9e175414582912002337205cc0530f562e3467784571e3e0c14628861d186a020c05c8cbf01460a2c4c383af19b902e61828c510c3a30d404180530f562e34677845700860b0c78f802f02860d5c66e82450ece1dfc05c461d882617542e782a719ba2e3467780530f561e14693833f20ca0a2c30e808f193e03e408b81430815187632e864d096a452a182c0530f562e3467784570f0a011c3be8cdd060a32fc0a1861d006a023476280f50556349c1bfc33f022d0aae32e864d05560dfa30ecb8d19de014c3d584570efa337461a861d0f1f104c693477d808e099c0298f1f0b9e175401c8c01043e0a9c19a828b186a001c5ed813b193e0e34643430580a61eac5c68cef19ba0c1461a83af875e349c30ec29520c90ebe61a80530f562e3467784571e3e06348538c9e860b06641d783051a4d115e6a085cf0baa038406a80db01be34046288c35197e066415383af1a4e3374182c28b20c90b0e234830480a72e343c7802f19de010c1618c87027618743af876300a61f1c6a0405399de0b0c643813b0c3a00bc021878f0ebe1d8c22b8053186a036406b877c88af1ff42468481091e350c69f8d470a6217d422b47c781c2037c3becd010817106c65f4053806a33bc1618c870276187401780430f1e1d7c3b181150d9a1b6436d86d30ba21b1c2058d4320863dac69f805306e634cc2048d0101ba034c65f8c51008e02340c59056881733bc1618c870276187401780430f1e1d7c3b18161081614a43598d450b6215ba205c0f7027604a41b98d330812102c680475f990e17442e98469060a0c6c39f8d4708e234fc233852910851cfe135872712990c6e23486cd0db61b4c2e886c71a8611bc821831a860b173c2e883051a810b0e1618d330e7e1024680473f858634cc39f840b81ba102a39fccef048e0b0c6998043005e1d7c3be873f0ec51df630b87231a8d1d7e1618d3319de010c01785cf0ba21cfc3b184690c2e425c6a3473f8286102e2058cbe860b11e48298d430e4e425a161ccef058633bc3e4841d1a02091c39f8d4101c20c14352c5cf0ba21a8c3528d470e4618c239fccef083a34041238043005e17443a38d470c2e1d7c3b180dd0e7d1d7e0a1873f883e32fa161c2c3083a340230ec2470496340430e8d468d6714a42e885d30a5e14dc6a18aed1a7d1a9e021824b0ec518762e785d10e461aca30bc469172a11c4308caa31a7d17ee36d86c7054a0d7c59145f98b82350a2e6c7070b9e174435943eb8bea351a1dbc1991a4d0ebe32e864d06ff12d402e416798a2020c0b3879f1e4a42820b3c14902cd0d5e4c3828b01450c6e7b58d3e860f01247b242c982e23b12120c5d10baa0afc164824119dd0ba645388a91336295216acd2119ca0ce469842cf81a2037462542c78d0e1a2c54c41b18c1e183436240c79902040463140bb8b9e17442ea80bb059e031c16a82c7044606c415f835707d61fcc3cf83af076e0c6c11e82f500de0ba45798b9714d60c1c1bf820303ba3354654843781ba073a1dbc1b1057e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e407d865d0c9a051c5d39043096903ee36686d9009201342aa40b9813e14a407d85d10a86151469f9045190e02e4023804b18a233bc1208cbf027a03441228d4708e217d4125887311261d6c0b3878d193e03fc09342458172019c03485cf0ba21c8431b4241800a31ac32e86d9041306242c281508173027c07d8545190e051c0028c6b0a5208ec07a8151197e02e409e869e81730014635809f01f61514643814702a232fc0ad823b023608242a18d3f0cba19342e887e517ca2e9c12084b5097a3464246819b0aee349c38380b882a319743268150847700dc762832f174d082604f80fb0a8a321c0a385431a7e0014635815b006e19742e7864d0ba217542e982091a4e2f945d384b5065e12f4246802b01da02cc2bb80f5023601fc1118707047609065c684f907d633ba11dc24319ba346419c838a8413001463581970322066c65f8c9f186a035c8424171825e076a04fc09f000a31ac0ad8208813f0014635809f0262321c01b8d4302e2266c0268d3f0a62286a104c00518d600dc10488451335082632e864d0ade12348574171813e28820a3c00518d600dc4cd409f81f6001463580370cba1b6432f81470092053c0808fe3037a3b1404f80ab0b0a2e9a0a3cc8702ce051c64f416781f6001463580370206029c0b881b91d8a3144699804b06ce33bc12083731195051e104800518d61974326814702a3065425e8ba6828f082407d800518d619743268cbf02ce066c693814702a242ba0e8c0471f950546842813d01f6001463584c31a7e074479187a30a621f846a181510e0e02e468c8351171a1c9c82a8f3d0476351a05cc13d0ba20dc405c8cef071e39cc19c8cdc828f037c06881471a81059e65f816501f630d40d180d704d6421412281671a310916122835682cf0dbc0b381bf1a6509ae6038c34841305d477a4205891a15ba0d6c6b70a8d05460ad848d0ae904be2e785d117fd04a60808ec481f7197432680fb097a1b642bf8ba681f703ec64f865d0db215fc0028c6b0cbe1b6c0cd8d27077a259c5bf83c507460f1c5818d3314fa10341f440fb800a31ac07d818f186903ee0028c6b014e31440c48cbf21463c941c140a7808e0df2051cd3f00a717442e98632800f0a2c14a829319ba261c6804005800a001c68c811504a6093c68085fb19b900160538d41000e34640a28005190e03dc0518c3501f6045c3c480530f5e054207dc0071a32173c2ea8335067a0cec66e8d27055e088a051c005190e03dc02080a71a82001c68c81450b9e175406d8053022e0cd419e8cdd2082088c829828b10b5014e07b80411a82001c68c8145005e17442e987830f121e343b4846920a611b469f84670a5204a41b881ad19dd00160538d41000e34640a2802f009203ec029878902ba0014628803f0ec63c7c0518cdd067a422c08b8c9f01ea04bc0e7c5d50ba600d43b240a3814e35040ae802f01f6001c68c8145000a314401f87631e3e014c3c480490baa174c01c80a3066a045c07a80f90056327c047812fa17e30d2051c007022a17ec680803f1a32051401785cf0baa0d94820822319de351c1458302800b029c6a0815d00a61e2407d8049000e34640a2802f0b9e17540978d01000a337401c838d193e03e408b833506760d9482082231a4e33bc6a3828b055e1a9c61a8f1f014500160298789025e34040538d4102ba03ec02480071a320514017833d2116045c64f800500160e343b180350f5630d41488204825f01240038d19028a04542fd8cdd067a422c08b8c9f01ea0e340d7806d025d057607080df1a02108465f4053814e35043d7805302a3038406a84571a02314467780fd84b60b747684053805e029c6a080fb000e34640a28769008633bc0038d19028a171c2e780fd06ca337419e805311e6075c0f48cbe81fb045436d85d10d8e39cc1b040fb88d211e423686111a85029e0538c9f01f2001c68c814501f60cd408b878b0fca045436d86c706c20d7c2e88e7319de2efc69980fd080a32fa07ec0a7193e03e40038d1901f60cd408a86db0d8e0d840a281170f0a1e842fd815c81f7029c64f80f9000e34640a280fb022e1e143d080fd197e05440aec4371a01054600381150bf6029c64f80f91a32051407d81170f161f943c487af017217441c785cd05ea351c5c886b70c32412a07ec42101fa33740538c9f01f2001c68c814501f6045c3c487751a02054461a82910145054668080fd19ba029c64f80f9000e34640a280fb022e1e2c3f287890f5e02e40ae8151051e0eda0a8c5cf0ba2293c5288fe702a233bc0d68d4682bb03f432f864d03320ad20a8c0071a32051486040fd814e327c07c80071a32051407d81170f161f9408a85cf0bf60d946808cef1d060db42088d328147021406c80a281f7029c64f80071a3202e40a28115005e1b3436c86db0da6173c2ea86c7067a0cec66e8d27007217ec8208f5904460d941578d011a8e0a2c6778c3501b2010c5ed87730ece08ec30b8d3f098e3da2053c0071a32029c65f80fb0676063469340fb800e045436d85d50ba61b1c07d8c3502a233741b080fd1a4e40c414a88a5114640a45254151814e32fc07d8007022a197c2e7864d0baa17ec0a88223031a0ae20a8c0070db60454363835f01fb029c0a840fb814e062c65f40a7800e34640a28115014e037406b80d11a02) (q (ReplayFast.packedGroup 6 0x4060b681010ea2001401d8047133617445fa416d810a07342e2858902020014023803b1336173c77b886b103e05b43a88bee82db19c42ed87510ea606c2080c08501ca0014023803b13360734366865d0b9e174c2248f8702461714080816701761a2c374858913361f2c2e78a7f0b9e19d47ff83c1078e29b45c041678e8a165a080c5cf0ba22fb40e685c506f6059c3a9810082cf162430c828d0e9a02ea080c5d117e503960728100826b090c7688f3c825f037c83641018b9e19740028655084d03960428005207e01ec07281010d9a1b1c39481cd124a17140de8593026904060238005007619340b687b31d8a1b6c36385d50b9e40fc03e865d1f0e087c1b0896b0d9a1ca436c81130592064c8ab906f020208ec6ac852118e9040632a864d0c4903960028047207e01f403b815d0076266c36686c70e5202140e686550cba173c32685d3014e112425d8f870f66066c1808a6d1d4208f40b3810103560b7c35c80e50b8a05c2072c0a71d42059c36686c70e52195432682df0d7208ec32e83df0db215547c385c70b121d1405d80e50d8a112c28085090de2219c53a8b4c81cb3a840b386cd0d8e1ca411d86d90aaa1b9c39e886910ce38f4072812f05d2378459340e58476171c07285091fb506ae32a865d019606fc26941018d9a19343d9865d0d8e1ca432a81010196134c2cc8924820304040b3cca71aaa324415d916a8203195432f82ef0d9a1b1c39485d1020209743ee81ab17ea23145d2816722d509762e785d116c22d7418981b082031b3436c85550ba20974161812f02022d043848abc8587174400b81ab140e1c247f8423d8ba2175411e42bb9ab241dc6a741ab99d211cc68a41679fe22314298836f1a6904be12e81010e12346c2988c82820335448b48c8c81cb08ec2258bdd07022af2042c005010a04040b3841f02ba011c07290ed0356055c0cb81950576193436386cd0caa173c2ea87290602088c210841105860b5481f84870d7207a42e785d1159e04bc3628a9b0c1a2a5215dc03b0cba197c2e7864d0ba60ae415d826112d201fa180c6db0b9e1754363830106b90b0e0d58195032e197c2e7864d0baa108415c82c30603087c03e903e858710840f486cd21da1b1c39481ab032e065432a86db0b9e174c1ae82c3090e132c222872b23b21d52161c6cd0d8e1ca432a864d175e1ae411d8d591a4234c46a78d551a1a30fc0a68253008a0384149885a835700ec32a865f0ba217540b6903f00fa25ac0d5915708421044819425d994a329c3848c988477174458b83010362186458e416782020214161800502ce316411d816d1882197c2e785d50832108420f8787189e312c76f8c4d04460cec623828f149508ee01d85d10baa174c77a818d205205fc627804b009a312462985f5083e1e1c49c4167848a059a080c23b0009021616180050b9e174c62290ad048a33441818ca904a200c4023803b0ba21754663847b06ae43b46658085195e25d418380e1060a1eb486d8c7b02023b140468adb04ba32ac7f383351d410c160708304810b0d5c8768ccb198e3344023803b0d9a17442ea85d30d8e03f4655808501b6309c046802b020231ec20e8cb30e521c241b881db16c217142688bb4810b0c0c65480fd19560d5c8768ccb014e3344663847b04a200c4023803b0baa174c0428c27011a00ac07a810118f605043bb837306e232e42068cb2810b32ac0218c9319a2331c23d8ca904a200c404283670d7e1d8a1b3d0ed1996053420e8cb286af43b418dcc5d0a42332a183ccb319a21b34363855b0e121ca4183430399a20c0c6598257048a331c23d86cd0b9e175436390ed19961ca40a68709060e0a9c4c38c270516407406d8cc3008a216a183c6550c9a25d435c86c4860709142e785d504c6087c32e8f8702d906ae2ea85d3008e023401586d90db606ac0d481128603174458f8b1685bb0f8c05d42c3800a091416142c982de0b22161c005016e1954148c65d02ba135a0b3c19502cd09ae32a865d09ad09062e785d104810916243903e84831ad4758423b8b9e174c856416d8b9e174c22441678cba173c32685d312bd05762e7901c81730f9405d40a5991e0294296852f191102966a585371919027e0248109039d001e4078554800b001c04f85b3000e027c2de80050107197432a84d8800b027c00380050b663512002c0831a8205740528c870d66011c0028c6b06fa327c79180b9197d02960418d41008e00146358007006e04047628081011a30d406d80a50ef21fd484d8d3f0147120c5514083800e16f404f40079a8602e465f814b02ce001c64f8083190e03fc0518127018b1e341c14083800a31ac041803700920404762808d18a202e465f80d1000e327c6a1814b2175020e00380b9197e00146358037186a035c0418c8702020c1c0028c6b0172001c36c8cbf186a035c0418c870cba193425e85850cbe28440808037008e03147624083800e327c0b380b9197e350c0518f22800f350c05c8cbf0296001463580a70322063c6288d27186a0344003808302d9059e6a180b9197e00146358d4108f2037c0b38c9f014e063c6288c35216e42fa0b3c0b9013e1714326865d096a1b640b285850b3228420a3c5311e4502e60f4809e814714a429880a2813f001463581470202027c05c80fb006e266c11d4147813e) (ReplayFast.packedGroup 6 0xe340074081800a173c2e8803901122642007c08501ae031c0688c1d01fa30ac82881d3187e131c61b85f5008e001436686d90cbe1b6c2e785d11846003c01b814f010230bc1de8a07074630cc0dd909d0996153c4a08261146e02262ec8c288103003c01b8129010a035c06380d1183a03f4615905103a630fc2638c370bea00141528c290bb2100c36686550cbe1b6c2e785d118660efc5038a37037a030c39580b915b1003e06b80851846031c0688c1d01fa30ac82881d3187e131c61b85f5019a001436686550cbe1b6c2e785d1238e0a9461485d9001e091461983bf140e28dc0de872b05ba2d6a007c08501ae031c0688c1d01fa30ac61481ed000a41440e98c3f183e03e42638c37084a013c0198081001e20148494085818e037c06680050866173c2ea8035054e022409782ab19c2011c04680fd1a5633cc065808b194602140948c6f067e3a6a045c5d50b9e0a9c670800508661974326902f18de419414584b50169021606f80891916031406f8089000a175406385cf054e338404585d91aaa04bc0238035011a3b1407a80fd19e6015c06685d10ba6049c092852906e612140428d368197037c04480050baa031c2e782a719c204bc07e8cf3008e00d40468ec501ea10cc15580570f521ebc3c480cb1916179c08083711a6e102468e40cb9a5600d408b408b81be175406385cf054e0224670812f01fa33cc0238035011a3b1407a800508660aac6958057011634dc06587a90f5e1e240808c8b022f04a41bf8c6e8203015c1b985e6819707b402c90810792081a045c0c70812022406f80c7025e03f4679800508660aac69585d50b9e0a9c670805700b21b6c2e886c71a3a0d7419c8b1521021eac3ef8389177e08ac69b82df154d022606880890116031c2ea85cf054e311c01a86550cba13740659095006a02242ea80c70b9e0a9c0688c470116032c0248c53000a074c62c80cd18ae040408b8c4904b601fc0a785231881045e00285d921261ff43d59081066a148c7508c40820300d404485d5018e173c15380d1188e022c065809f18a600140e98c590bb2197c36d85d109e213cc0808b8d0826312462783bd212617d43fe8a070f5642041e190d88203034404480c703a6316436686c70e5205c2065c0d118a6001406381d318b217640e686cd0db2173c2e885d51886032c034848d18ae15542988bd90bea312450e82db05920702065c0d11886001406381d318b217642e785d10196315c821853117b217d417a8c488197034462180050bb2031c02c80cd0b9e174417a8c49212617d440189930f723c3c8058c4c812f015c02d81208117001406381d301a2022462c85d50b9e0a9c62385d9019a014c24084c3009a00140458aa30a3e315a045c035039a1b3436c85cf1886154c7878c4d05ea31241b889f5038605bc0e74089898e031c0448193000a011c81786d90996027c07e81d30baa173c15380d100ae1b342e88559011606fc62d8c7318be318463685d90bea14dc5ec408b992233940d58c751a62353c29b833f012d02260808047006a023476280f5018e03f40e985d50b9e0a9c027805700b60164066800500661b3432a85c70996131c11d80cb1a9e324467c8ca719ca1094094824503da31d43958d3d01761cd439b822f022e1e0c3c487fb0f321d5c3d784510116022473a8533103a05ac1d2876c845f31d42ea85cf054e339419f903b082634c2065c5d5018e173c153808d0202132c26380cd019603f400286cd0caa197c36d85d1192e325463b8ca1212607b412285f510061cac1df8c9d140e1ee405d83e5045d032e2ea80c70b9e0a9c0e9808d0202132c26386db0d8e1b3436c855101fa016406680050866195432f85d1047a091439583bf048202ec06582bf04ba2a3c2ec8b832126336c2fa8803140e1ee41f1823284bb173c511424583760b7c065423d800a173c2e88c7d118a08f2120c0c90baa031c2e782a703a6023402380351d8a03d426584c704761b6c36386cd0db2154407e81cd00ae001421986550cbe1cac0e283bf017604a41208c6d19e2337c5c1825d0f5e1e2408b908b067e091212ed081067e0cf4122cd290826346a120c0c701fa17542e782a700ae016c0028433084a09046308a8f048a1e0c3fd84510a5a2f8c2de8cf4848b03f42ea85cf054e334c0238035011a3b1407a811721160cfc674841319d509062e885f5140e090466d83e507c62ac2120c0050b9e174411ec5d917d908ee36d86c70d9a1b642a880c701fa00142e785d119ee338c6a68d5b0bb217d45f641d3891e0902080c0c7011a011c01a8ec501ea03f402b805b000a132c263810119ee33c42128537024342c409341018db21b6c090811301ea031c02b80cd018a411c09280a506e242e41338d1f0a6e346a063c0dd02020b3c06f8d05018e011c01a808d1d8a03d40e984cb1a15074e0e9879f0f1a411c294853700a6340a063c047006a023476280c7037f149400241ab98b2132c6ad416d898e310a042c2df0355001600290ed0109059e2e785d106162b0431a415d8b9e174430c8613132504a60248128810b00142e785d3215a001412280848203037406b8c2c810b195400280850521039620a81a2810b021408080e5000a0574023803b13362ebc2e88b8d17ca2e947f8814b0e31040604281cd0d9a171408081670175))) (q (q (ReplayFast.packedGroup 6 0x5c43ae88fd1c6e254487f88be8117021c07f88db006e00d476c88670eba029c7a583c10116260a0b4c03700720f047ab8f1a81ff021c37981690e9e237409988cd010e23740368035007200ec03782b7114205c41cf88c71c6e0f241c0885d01fe3ec20d5c039007617b20b4c74f02d606ac76c88670eba00d401d816913b623aa0b4c037007200040b4812f1fde0f044928ea31c9e24820d5ced910ce1d74379806d007601bc19a8e370e9e0e7c0d5895521fe23020d5c869102200dc01d83810e1e156c6d0416b810e00d401c816b12de1d3c46988ef12e63b640998867125a1d7415b8e37116105c60008f4682d73d140b4867502d604cc4b9416b8de6021c0b583c1079a23341f391f282d7000401b80391c9e24b20b4c001006e00d401c8169026605ac72788ab107624ea0b5c3d7079a22aa0b4c03500721b1446083d71075055e7dc8a06810f055c04389652276222a0abc0871289029e4ca89510dc2049a043cefb010e223c43a8883014e21fc097c6f30a4d049e01c803b0cfa17c2092c6870d5104861e08117806e00d4045410193b6242207fc7d307020c8c28d83430a46345a07cc17310f503d61ec91f88197184c4c840a7814e1d240658901014e03d407c899f12f6262c07f81e9234d03fe10183c902ca05fc49f832504e6249c3e840f981ea0a2c00a803b202619f44ac40f59186021e1ed808681973d14053c0a70112031e321874d1309029e06180a6818b19c433a88b881871d3449240a7923626dc7e38901070201bc036839f006e00d401d807107a2368478c81a6811707a40d34089923626dc00b893e810f0c248ad40618096011c332865905ed016e2128061100a1e74228405784a6275a005c00f000a002c02b8c7b032a149462d40578016003c00284330cba1b642e7864d0baa016c0ca818f0336161404482a700ae331c25a80d5188a016408d8af7083a2b5202bc00f0016016c0ca85d50b9e02241538ca9031e324c07f86db0cbe066c1de8cb5009e001421985d103a62dbc0458c45010e015c661842505ea32ac5da81ed140e0f143ac405780ae014c2948168811717542e782a7000a10cc0ca81d316de1b6c0c7865f03360ef465a85d101fa01642638bb50236281c1e28b148113002c02d818f001e065432f819b0db219742c280050b9e17442ea8caf01a603846228cc700b2131c08d8cc30a3e332c044835106ca088c82083f91dbe2e8459b40898c9a197c15a8ca9162216f453e405b8016003c002805b031602162928c5c80b7016c00781bf18b9016e36c86db0226020400580350cba161404280d300b616fc04481d305ea001421985d117ca2e9c1978ec5009a06fc5dc4089800a14946314085800a01642928c4081030014044852518e1016e36c865d0b0a0014219864d096a2e9c0ef8a1080b300d42ea85d303a1002e04080d9010a002c0448d088017022c042904300a60204067800f019a001421985cf0ba2074c053800b05ea106c63d8c45199633446558bb519860dcc2988cb917b20b7c51e9091054a0d440ce400b814e0204067800f001603f420d8c448017029c04581d3010a410c029800f00ae016c02c80050186106c6658cab176a330c212853108aa42d4401800b0461030e053800f083631ea053c08b03a602148218053001e0bd405384210d9a1b1c3948cb30ba2332c6688bb50e122d82053c2f508420fe2045c08b0101021604080850117036c0078cc701b2108468240858186020406c80cf1896131c045815f091a021405340c38842022a05cc00508661764547903506e231f2053c6cd0db2132c2ac856e8117020406c80cf001e311465784cb098e003c0e980fd176a3344661804718f61234066800508661b3436c85cf0ba2333c2ac853717b2258451e8f0f04c217ec0ad8940810b020406c80cf01b6003c00284330cba19342e88085014e022c2df80530b6231ec6228caf1986333c0e980fd0a6e2ed425e8ba28117036c007808a814f022c36686d90b7e16c462284c70ab1022e2e08cc6810b1b3436c80850b26154a042c08101b2033c0078005010a022c053851f0ba2332c62b8d090b72074c07e80a51fe22e8a053c0050866025e32e864d0979022e04080db1aa2022628f8004810b020406780db001e0014219865d0c9a014c25c8cc7191631546a884d11aa6077c04b4081801e309c0408c37010a022c61c80d5183a077c044408b8b7e022a044c081186e0214044800f184e170400284330cba193426384b9187a308436686d91876154c04bc52f141d02260078c270b720222045d04300a502160078c27000a10cc32e86d904120212044c4d11872035460e4081810202160df8c1e810330840078c2702ae020429485370a6230f461d85b5010a307406a8205187102160078c27011230e40708421185902060408c3901c230b40078421184d02060078c27000a1094610805700b6020460e80d3185a074c61f8189184603fc09387930ffe11542fa82f51855020600284251842029c61180ff012d003e02d800501ae0344063808520a230740e980fd187e30ac2638c37084a17d40078c210102308c07f808908aa136c8234089898e30dc29b84cb1879020600284c7186e109405384cb183e30f429b90b31085003e06b8085018e41440e98c3f01a2307407e8c2b098e30dc2fa8081008e) (ReplayFast.packedGroup 6 0x6e42d743eb89ee13c403f43e980ee01f418f43cf96a60f8c60543cd93ba0f9c4e643c387862e4c5ac83e115ad0f0e1e18abb07ce2caa1e1c3e507c62ab21dfc8f90bfa240a1dbc3c50f290e961d28a9714b222ec1db8a95026629941e8823d14fd0ede3a88a88875f0cac10f43a58e9a2a221d1c2531ddd0c0e2528302873f168c16e438f8dd620944088fd50bee14ac3854181866206041dc438d87de46ea1c5c68d23d50e261c086ed0e1d01ce03980b4870701ec7d0437f94960f1c577437d87b2391a1b9d19b13510dbe345868715bd0db6245836b885a111a1b3c585020e047a1b2c91107c60f9c55040f781ee2f0a1b1c5cf0dc21b7a1b0c67f21ad0d7e0ad90a886bb033c793900e86af0f9428a4349812202d21a1c2fb22690cfe059915f1f0d0cee018802d067635b44568923078623b219ec37121090c863378320867700b40188d6f1ae214c46b2433981d60c7a19ac63d21a90c8601680310b390b262c4884e8027004c1644129802604a2189c01312810c1e0098a6c860b004c4cd43038026161a0ecc01303b10c060098af485fb004c40442f7802625e217ac0130fd90ba6009850e85bf004c1f842dd80263b3216dc01323b50b6600991dc85ab004c8bf42cf8026118a162c0131c890b0e009912c856f004c73742ab8026440a152c01322090a46009884c851b004c87442678026439a0f8c01303e109760098f0e848b004c42a424180263e0211ec0131f3508ee0099028813b004c04e4233802641c2118c0131cb108be0098f66844b004c784420980263d8a103c0131d5508160098eca8407004c762402b802600aa03fc01300fd07b63db83e707ca2cb20e8c3490f890736339836a8133198c04c4167891e059a0dfc5a312f906f6286845e837700047cf41ad8002364a0d5c00106b905c6000836282d300041af412784fe089204cc6530131048e3428eb2824340fc2ff41178e0a1fc207ac6e522a1032e396907c818f192c32884d6818b1b0c36485548117052c0a4870e811313ac78684d520be1312043c00106c101c60098e6c80df039c7b9849905b101b601687670ee642fa035c48d035900ee51a89f307c6280a01cc2b3057207cc11040378d3644c401ad01922550056011849f0f6640e425e401381120004009832101e9004e06380130782045c0914013802600ec00a874d1235005601c80351e96215c72f806b10ba204401b837b00de021c00a823912a61bb40dd870c80d7031c04388dd12a6245a01dc0c7024500e601a80391e9605c41e08117126500e60b88907018e24f43768087119a004c49f803706f601bc00a8239006a19c42e4885f10ba207c4138811108243e450391630c16176c28c8710806f022401b80391e8500d60b88035011224dc0008127124100d60448013010e01b40358037006a005401c803b00de01c40d580c51f3a268c1eb808b0472244c1ad883b05f20f841bd839521f626548b18689037a2642062c1ab011200e401d80c50196175c45c83c7039a244a065c0cb1172229c09080171181048604488a7064e00e401d80010bde182c0b8808702d2189c43240cb818a02247a283c70356021c00a806f047206fc41a80cb024207363b089528243244c33b891481970224000801300da01ac03780710d461a2417d86a90242182c4d1899922c6032a0dfc75d0e6106ae0448001010e00e401d88d70bae17bc7ce8677114206ac1e3808711920c9c00988e100de01c490688571cbe0e9c43c83df0e92472c31c40c5811200e401d86690bae03120b8c171011104066c282c51b91031e7a280898202022400980c7136606fc49f90cb0026021c06388e1037e24fc08088571cbe3d5471c41bf8026031c4c583d1022d031e0df80c70e9222620dfc5ad018e06fc34e81010cda07441fb808714e6237448b81cd127907462ab83fd05fa1bec4b940c78e0e031a0e7c66d039b0f8487941bf81121d344c141bd8dee1f6a080c01312021d3447840898e9e04041e880130e9602220ddc013010e2384305860f22c62362080c74f002604043a589b68203004c080874b120104063a58035007220ec00988c300260f2404388e100da01ac00a803900de01c411c891b073e0e046f68df9040608ac4d181011359048e091898482d709d431540cb82d6032a0d5c08704ea09cc450416b8c32183c4d24121807200ec8e485ef0cd2443207cc3252009022e1ed915a8027022c009812102d63d4c17d80f9120d05ae0908013010e233409788c8824305ac043803b0242228487f88d28243004c0b5808b0cda00e401d8121120e229c1f280ff21e61a041e088e70bae00048fc8f4512260c8427089168243022c343803500720f9c07c8f0505f20f0415988ab026605a446040f982d6022c3368687006a00ec76c886b102e448c3554013810e0f440098879006e00d40b985a08027022c351816b0356048417d83d100d6021c037831f006e00ec0098d9b0a4a381a009c16b035605c409083d1006a004c1e480f90c890486045866d0d0e021c45088a70de60f9c7c18121116906ae01a803904f60f3c804416b82d606ac1f389088357022c4a3890902420ffa0b5c087119d03fe1f282751e99029e1e388628117022c07f80a6820319dc0d540ff806a00ec08040a7922a022e043803b02d603fc46d808b0d8a04cc76c893b10ce)) (q (ReplayFast.packedGroup 6 0x207c5038cbb14cd00b64fb80e9051e385c0168e2281d3112c1d28a5b14ba1834074428f851e35d414a8de88527385c6ff83711b710a3e149828f1ae108b625082ab047615ec11643cd834e17841594365879a0d9457540b581da02d21a1c4050e7903e61e280f8862b121c2408430862706ac6ed86dd06061612048c66701221a42187c40108450bf617e89df079226fa17ec3c5078e26ea16dc245174d0b665468a79074a295c28085090de217241938f7485ab467c0d542af8a0613f403f429184f200aa146ca41141a005c4fd426b939e005c4e8425996d204cc598425587de0712122c005086602cc04b41f58cea07d2121c145171508be0a28c0483eb09cc19441d1800a11dc2358d4e837b1fbc86741b5808e013426a41af861e0c5403f40218e9200841ed83d10e9e303c5c78a8d025e2d520d4c4bb093645ba010c4170041067e17d8a6a83330c145d341978d0e074200ac0ab002906361ee82fc828b19c424240dd8cde0d0a041c26b0105034e06e80d2825b0f5c26d4109890e4292035c5bd00d5033e317846080db033c03640e387ba0a42070c67f0489025639682da811b1cb416c405980020b52022c665051900867218021144100b674f861b0c2a2d6a010c4150d4600840a281088043025402282550042143c04a804501c6011c2b5856900fe1c8438e86ff011a16a40cc802d080e07142a08549025a12647728f8f09a6195c36f8eb704da0abc22283f103ea0b7a022c09503320632010c095033200b435180210212133407040218e921a8c04a848d0e423f8481b846d09621c742f486ff095206f407685a9033200b42cf8407008a1d040e284cd011a03242a0812d00b200ac14283d907b6008429e8cff079e343a0c6c02d01c10486277807e82131d5438185ab080e1caa04ac095005a065c2d4840707b248aa04ac1dd012903862038044812b00b40cf4045838215140e3402d821206d40168703239d00b63518755021206d438a856b0e4215a40d481b7008e064c0ba8045005a04845d3402d82e605d43518527021206bc0d48095036a06dc02384df062603242638fe10ab21434117802d09ca17bc136844b044e2f9453e86850a7a1aac41983c3158e1efc418402d8486064c0c88259041a44dc01684d901c214f423885151dde0f0c06b8d72821306340ba840702110936273824c821304241d8cf330b521352084c4070b521234351911f0b4e072479985270256152c2a085770e423f840848ba6869b064c2454109821213bc24c807f09ba398432b86550dbe0ec475b826d069a006229eca7d05f62b1a090c00d098a193c090453381662e9a297c4992272134a295ca9105f62b5a175c47b0c4507b60f682eb17360f845b342eb83da2b92173c433000a0bac17384aa8a5304cc5a341259d723afc092417f82e605fc2d7402180420412293c71d0ea9118610b836083f30134049846103f1146e3da86aa889719ac33783a4879f112c30683cf140d009e01384468a3308442f845159ba214946c7417183e205c225cc32b05be0eba214c3db034d08e60fb82388667126486a40d98972037406c42b98d020ae2178c395035507ee812833303f60bc2090c4bf0bc6126424481210852134a05ac08f0169143e87685058c9a197425a43af875e05a222ad015030211521d7c3af06b5044e36d86d9022513e60f8816888e7010423944e5891210b485e424d89ca09346f282511c09100e134840284d7150c13544f7893243f2156c1491d390a8615082ad0ccd13ce326865f0571104e3288fa68277192c56940e181c204ea158c005176a31146638cc30826309a151c2b1054513c61e28a06808b0f6c1038422805f0114021803f1b0d00b60178033005a358a239c04508e512e626584b8827704ec6c5813f1b21139612684e48047008c8a7444b874a2c2c5a88b8b089638da089c113040507e60fc802a89c3037c8d244d980821382010c0210dbd0ed61e883b5034103860a184d881a70384069425587b60172126c255049a094c2738df088e311c4708846b1c2511c623b84711c1d139627384e487e30fc411185d50dbd139e1219023048d139612782571bd5138602280431b69051634e8754827705140a1813b1b59100e02384028023004405a44db842a0e441ad439780020e5c39444b9897235fc0678d6681b7136c27080db01aa3572270cd6b019e360a26dc0d701be03446b044d9829204f46c644d1808e038c03f44b981ae03446af449f8cda14f2074c68710da1014074448b90261412242cf351e9503ce06080f281a7034c6c14187836e061a239c03f1af9036606980d91ab911b6076850488d31b842f444638e42438a22fc3e307ca2aaa22ec001069e1b7a123c45d08be09541238dfa88bf11746fa824b1c091176124825704a637da082c1050169115e0a48a3284b7096c11c44559f6a00aa229c62d0c5e01fa13bc2770b9e19fc33340a784e6029a228ce5f1c5e0c9c1f187b08897215c72f8449105a3012224c7491249111600091fe886f09cc1e38e5a884f3eec76c442583e6087220dc6570cc2135a209c46b084a423c22988050ef1102e34d9130881301e449a44058de61bbc3788b4087fb0c941fe42f7a2160bda201c0e700fd0a2624c869909ad00860fd828900420cca1fec32316550fe63558ebf1d710fc60fa82228373) (ReplayFast.packedGroup 6 0x81c03f8215068100be01680371f5e2dfc581802f064a2b1c5e48beb0de2401201bc02d174d00be1878b7e805b05d40049101087a00bc01b8925072a12842bf86dd1072391c0d5805f094215fc36e81ab04ca0aac0c7811d042607cc0168683097e123c090402d8942032c3fc8699080227140164037887a00bc004892500e244041558a13006e19f43fc8077031e01bc05a4077801210f401782ab02ca284c0388925006e19f43fc84a10afe144c0d391c3023e10241e683df14060eac4e1406f821241848634037855612842bf9101006e02d428986cf0dba128408f818f00f601e40ac84bd097e20e412383b3079a049c2004037a03a111c03b84e9211900be0048925005e0e540bc805901c500be0048925094215fc36482ab04f200dc0178a12806f08440378361105e4552017c0b321fe421c0d3400980120684017872f04823be42d7901b07de27947328fb70302070436886dd017e047c1a58079084610f418f402f8012068c0d0802f203600dc4578ba701662fac53e8b7f1ea62b1a037c67f0a3101b629981a2806f168c017c009034606842c485af210604c42bc851300762494036802f142601bc1ca803680df144428981a3015600ac057892503421d3c36786dd084620e404682690c160c7c3fc86690cfa098418980e903fe39dc314806f1baa36dc70a8e1d1bfa370406f833c805f249484185130e9e00ec28886cf0dba100420686a110720254305802f015e02ac33e802b04c2047418981ff1cee0d4c304809d01520d0c5c983fb16b102a64358867103e1d74883920d1715027654882d914c501be03785dd103238bc1a19225172501be5c583c7074900be01780a880db46045094037873a047a017c48f08d900b618f842280130024017817f034e040c01681b9030e29f45bf83c717d600dc1f18b44806f362422c8d76805b00bc0d3810302fe00240b285890afa05d40be802d023a10f44928395142600dc211809d007601b4037409d858a19f404e84ba806f103c0bf83df0b12059421e803700df01bc5c98197171d01be1d587e9152100de0bf8175034e10f420083df0b1224941ca811d02fa040c01b80f3049e01b201bc58909de13a403f803700db280c1e382d9152100de31782c4805b05d401781a7020605fc0048071023e04e40ac8a1323b200b42118409057e00ec6ea8e1f1aee00dc06b81d709961e9470e880108f2138a01bcdd51aee0d746c4402d881e0f7c0bf858902ea4764038816513c6069c1fe857b0afa1cb408a802d006e470a016c17f07be16248ec807102ca278c1fe8925034e045426580d9005a12f401bc6690cfa00da016c4010d42130c08184cb03f63f5c14984df07be1624038816513c60ff408f815900f201ec219806d095a09bc171842521ae00b428b8a930e620ea442e8157165501b62568852806f00dc1d48b0f032e2e4a004c02f034e002408e806d03722e9c1b884f709323e1c243820680db1cb40ba806d0982284a036c175005e069c004811d02fe01b4103806f09d23e62037c175142501b62008370801305fc0b28589001216bc1798ac717d62dfc58183c51ca1002601781a7020605fc0b285890e5a15f40ba8131023e04e40ac806f061239ac5098f9921fe13242618433053e0384239806d081e03441e18df30012387c6bb8def0062035c23e8eee81a308bc0a282431ca22b42037c17502760dc42008a49142500de1f883fd068e1f54398402f811e05fc0c7802f00de16bc0db816f0a6600dc5d38925072a0df41cb84b8806f14cc0388ba7124a034419980b5203a00dc73e40d194fa01c456380998cea2fac07f8b7e80df00bc0c7808f02f205d4222806f124a0e541be8397075e0cac16f8a1280df111401781750afa063c0bf8925142601c405a806f0d4202465018a3513863d4c4ea406f815e05d439684ab00de024404c407181a20f24798406f815e05d439684b30ff208ec257843b00de0b9c038842281a32bc41e38a4c81233f94259901d0122435a05ac54d0a3e14846d2406d94060f144f1402f831e05fc26580ed005e06e40d984c308e602d481b8ba709d20f344928105058e03440b1806c82e30c941944105879a13a4492844b058e058c11283c2816b1d3c27681db17d62dac0998b44805f03b4265818f011e1cb42be857b02ea1324261843d206e08b42188445016a04140f981f702e200bc22980d1924a147c29082c71af6365c6d58d951b420344237845688a715340bf82fc889736a4712444582ea02cc509443d8e9e24921f8caf10fd22c4a0a0c141029a36b21e7c0331ddd06ce0d985ae872f391c2c586d1072d0f362768423058e1d521b8c423034e040c1e6433b87ca3a5a187c3c516050b1e27784e900e10a8e24384bc852b19e436242778d4209da149c71b0e261b7a147c05d038109861b38127205502a6250872d0d420254054862d0c4e09dc233805d018d02a604a872d0d0602a4151802b062612dc8158366849f114c16a8213043208ec03f843d08b6124a046d00d0346393425886cf0d92460412087550e5238cc264808d21a60c3a123c6cf0dba0db475890ff024e1022074c32b023a06ac036c26100fd002623980091ad2370c6e98d81049e01b2016c4010e0e0f7c0988473023e0cec0fd807902723f5c31a8247005a0a4c57f828f06860b1c1d2886b108e)))) (q (q (ReplayFast.packedGroup 6 0x4c32e864d097a2522016c01301f60134024800f000a10cc2e185bb0a0a02944a140218e9e122a009c013060a027c00785bf03ba2882009c0130c9a003c04f80ef000a10cc32a865f0db600fc1838021005a059c56081d3091e097c132848b0356065483781dd08221d241778365209900fe04f85c3001d008620f800e80271064007c00500661b6c2e785d500a6008400780750e42004c0348049007a012c0268065001604f401f81d100d606ac1538987051601bc2de885b00b630da037c00f00ea1b6c010806b0356261c14585cf0baa0a9c02987210026012c01f804d03a200f4024804703060ac2035c021001e01d402987210026012c01f804d03a20014019803d0092002c09e87630f0a1254026804b00921b6c2e785d10bf6021c83788e911ee23ec05c88c51a4234c407b8c748027193402980130ea2003c0028433060a027c24680f100d61adc245818f065e04a4207806f1441027e18281b2810b00142198505174d00fe01f8257049633a201fcd21049233e2009c075001e17ec36d8087004200fc0d0865f00a601ac4178307010a004c17e4085800a1494633403f801e00843a880050866141418282db0585003e01086db016201d400781690356001421985cf0baa0914197811b043e019c101400f8162173c2ea8085000a10cc0588097001e063c77a80530a0a16f4010864d0cbe0ad453e814300ea003c05880050866141404b80ed00a6008419781290e42063c77a86c7049a16f42e8912717ca42e4136822708461d241ef80bb0cf611dc01f400f8162173c2ea800f010b0914111400f800a021401080b100ea001421986c700a61c8412687490176108c1ef906f0a0a16f404b87070066174400780e50342027c089822700960c145f28ed70cf621ac23b8827077e0ab42928c648227003c00284330d8e09340218112807f060c020803f02da4112089c0050066173c37a8b0a81631d4408980530e9e02c47318e43174d044e010864d00a61c943a88721000a10cc36d85d5022606140d581571f9a019c0cc415789e6063c0ab418582261d4424a81988227014c01087250ea21b6c2e7816902263d640cc41138042014c326811282872c446544113834e197c15a805d0105008602980210ea2050c24681850225060e007813d0305044e0298143091a1d4401087010ade05540898198830b056c2b74113800a10cc04b8193065e044a0a1c75100a60014219850500421c040cc40218aca0082072c1430292319203ac72500a7001421985d50ba61d44029802d01ca061403a818702ce14144a4823b174d061e36d807904ca06ac70c418581ca014c01687510db601d40b4904120de23d400989e280eb03940298751005a0014219864d0372059c560848f00ea0d32072c053005a1d4436d81b702ce019c13280e50356075c0d080e5800a10cc32681b70ea2014c560802d02ce01d4247848b0336014c01681b702ce074c0724183879e0012072c053005a097c3a886550cbe0f443a4840705de0612029c05302b2067c07280530336197c36d83bd0ea2061c0c181ca83af3a843a490430011072e002851f1a5d061e32f819b06a219343b84183872a01c20abcef5174d014e18d841d030e06f40e5800f0e4600140198183073a2e3411990430086014c0ab8eee839710540d04185878606120dec751037300142198505129206620dbcef50367001421985050ea22e9a0cfc3951c31055e0ab8004830f418c8334185800a34ec2918c688087010c0208c7e83072e347b7417f8d420cd209fc06900ce0c2a09ec13d196604fc63d413d827a0524641410d88f204320a6c149027e05346d8417982f21bb43798a4082f327e437389fa82af11ac23a8d4a82a726fc4e589bd02662722017c02f051a0f9c1f289ea828f11540c1802a828b1b9c752870e828303645c4413b950a0bec5664139833e2b0a098c68f05a1048637386f30241049e36186c90aa504863778b6081ff03fc583411582960502086c46f08ea38a2084c56b0ad201fa082cabf002e2aca01cc681007103fe577801715cd03ce1f281bd116d03ae370862d1eed02a630980a881d308ac1f3868b0b960c8c37880e9107e42643eb853706f1032637880c881d31a3c1f383231f720a72071c4331975032637980c881c318641d240df9676005c5e640d997fa005c5a740d78cde0bec138829a81a3406c0e240cb82a60432064c6e7168502fe2948bee816b086c44e40ab87ce0492054d231101a0372050c0a10975027634c912e80c3129c2528061005502660c281cb05b90256309849e811b19b434387c51ffe217c42e88271022184c41e852d0e1501de37e86e11cf501be0e084cb038901b61f78fb680bf0d5c71f833a806f098c10e40238376008c27c402f84d62762016c6c70d9a1ca2006c0eb05420d22004c00d0012001421983071442004c0d082db174e14141978053040604a408d800b00e234bc65a8d29190a051c64d400d860a00260068009048200b40d0901b04aa2882016c00d0482484a006c009001a00bc0d08037005a068c8d780c9158e14cc04c8a7c806f406c0e1402f94424034509402d8012003401691af005d00b6004800d235e01b2006c02d001a29f45bf89250e9e2fac5f38687086e2d12017ca7d078e2dfa006c02f006e02cc0d3811d0d0202cc00684e909de) (q (ReplayFast.packedGroup 6 0xfb40268885110220b443b404d8022137c00f8067007a1bc4336804905f2006c02580470d4210e2024c6870a35006e00d806300ca004200dc06303d2007c0238049009a16640ab81c302ca006a01ec03d1112018c2cc803d009a24a4033806303d2007c02b911f02ca0fcc485805f11a1019e2c4806303d2007c023804900ce223402681c3223e05941f9801a80cf1624031801102ae0196275888680c7259c0098047009207740ba85a3038500f6008803d1c86259a02bc0470092057201ec5bd0b6e044a00fc03d003e13ac008403d81f2256a00fc0f9131d00762c88156802306d401e80110e9216b444d40118022007c3aa894912ce019400e806700d21cb47cc849d11223a9c0ba82c100ae15bc36486dd0d9e101c20687290d5a0d9c178821f017219f425a405783ba05d43a0404d808e01240ee83ef113d00f600881b5003e1c1c3aa8743009a011c26b84991291007e00886931291006e498890d03fa2352008c1b50022006c3a885891dee21a4408886b102e209c37785f30b7616cc026804b007a011c024806700d2007c351866d0c72163c2c98977041646548c586132286053438582f901a605fc02b846f11a221bc1d1810080af204437786130e16462c345808d071e0da419b853100ae36ca00fc01f112e1a4c443401f809a011c04d401b8e9a006c0da40118ea61d440da81670d2e004400dc58f12fd00460da801b0dce004200dc58f12ed00460da85bb0b120194031804d0096006c00f80470092019c034816907b2163c2cc841b018e0a2434c86050ede135c0b6860b0cca21ac434842b102e204422180f504123ef4008870b0e1a04342f081151756011c06d803d0d0e21b40718871057905a62c4804d0096163c2cc86990c0a182c0b68869102205a443e416d9dd6225a0b4d0ef1219059e2c7896c82bf0f6c8bc415d838622220abc0470092077c48741558dee0e2a09ec50b0e5a1bfc1b141378cfa11a208bc1a3026e069a060c6e71f92409a043c0870ea60302043c0870a7605547f090e30e423f82043cfe108c6150435780871f9e2e9a043cf5b1fc21ac436a86c91fc23b5434c863b0706126433e84dd010e0b9409e40c19fc2124476a825f0e0a1a648cd85651e1a159c7ef83eb05ee01fc26984d5112a1944060811700aa1b242f8415190c2432a0a3cab5012a2ac2085c4651efd03e63a6844880bf0c9c379805e81e72c1c57e81db22ca279a071c25304ae1aa2048c5610e61004e0a38a03124a1d2400989c3078e0544079401380263ebc50940138892051c50189d5146a02444f18325078a284c07c86f11436004c1648a208123249451a89d5028e024408580e301e71d3c51840e3828e280c1f28157145a2494000889101c628bc37e83e51442284c39690ff1f320aac2438589088e1404216886701e6021471e83ca81c73b5c5108a1310d643fc40f80e282af22441338a1282a327cc01d83ff1469051e44883d1047a288205cc5e506da02e20a1c79b213d04fe1ea813f1dc2103c80a413f87aa02cc340813f04f6400c022814302f6205401541439dc2103c72b413f866205dc7b0413d8d323b540438ec30471041608286c4826b0dfc1e483c514c104a633a8fef0f7a0a5a089c049094502c637f80b082170f5c195820f05e2249204ac685012903f628583031d3103ee5078b9f236e2e72076c32b01d903de13e829081e728847268a1281e30f1c0ea40efa4220712076c20f035501063a8804080db05cc12a83d107de399403691bc817f02fc57240e7802e2822072c01713b9037e4fe89ed002e285a065ccb11fb502fe5618017156d02ee05f8b80800b0014065400d800a003205cc00508b902c600286e2814f001453740a5800a430a051c0050695027e002810a812f00143bd4087800a199a042c0050dbd020e27d8a288103037c5bb407588be2ca476c8ab880830104362406f892e2d8a035c9ff026627ba02dc79704361c8c1ad4053a02a051a021c9f107ce274a020cbfb169604cc5c2403fa04e00ce410823f140d00b650583e313f100861e2817080271a3c079400f8da207e2005c675014d0016007801300160014219894912ce025c0c58ef4801f00b4005802102be004c0078bbc805b0c140098084804302041828013001600142198150802707a4005c00b001e2492005c0330016004c32a804d0cba011c2d884dc8027004c27f802c8027003c09f804d009600143668655002600840ae851f1fe20dca019cb39001500b6026800f027e03ec4a1804b0ba2255c4a7855d1fe1002e01f85bd007e001401984330caa19342e885d30a0a10d4829805315da120c051805b0ace002c041804319a2331c63d802d09c6010435c831d035e202c07381350ece097409e4043800a10cc28280830016414c01986550c9a01ac01686b9063a06bc07e80e7026a010c12e813d1ddd01ae002843320a635548c78c9080a7413c2d9803f8ea6014c2db8005086619346ee865d0db215fc00785d10b9e18c401f405b8db23902029c0050866141400785d10b9e18c4182803f804200b600785cf16322ea2010c0050a3e3562009c0fb001e04fc02680490b9e17444b18997134e06c415d400f800a10cc326800f002601a4031802d0b8206f40108013005a003c2e08052805b004c007802d007e014e0c58ef512cd00fe0028433005a) (ReplayFast.packedGroup 6 0x28e34c85a48137026c725813a80ff030c351807f01621034053841f03021cbc0b989e503421b4436e80a2818703e41e083d103da02841ec868701e6002c04f815c81631a8c03f80f905161d540f080a707de108c20483ef030205cc1c6811f0341029e07c81ed01421a1c053800b1659029e05080f90d4601fc3aa8687086e01a48b28b86814303e40f6866f15ca2d9c5cd83c7064e024204fc2710d120bec3378e371ebe217c7c181290f761f0c40b86ef0402035c09880dd0d5642fc0b682ea80ff026c362407581ce1b12034c06916e61d445b5406980ea2dc4383806916d501d63a98b6a80d303e45ba8b730066003a022c62f041a435a019c07500661b9c3a881e900d221ac4348867103e1d743e283c123ca01148bb859122c205d42c186ad0d9203ec5b6865105fd0116594808116d22e042ae88bd22521aec1c4860b06f6066c022406980661d4405091b700d101d6019875103d2212c424875d1c5e1f1477580a1078216241ef80690d5a05d40684033a40600cc4248e2f204e01a61a280748067480c2ca866d0dce1a1c0f48033106e21a4141860b0c26027c5034033a40607a459485950dce201c034883510661d7471787c5204e00cc5b483c123ca0f7c03a86bb17020dd47d7807f232604d2034d20303d22ca4497892b0b2a19b437386870ea20a0c30586190c3e184c3108b81140e027c433875d0f8a2da41e086bb00d2030409a8381070e0e248a391090226145c0ac80ca813f409c1ef807500870dd41bb80428133182c0214083826610dc542406b86be0642002c395082a1cb438f8725083e1d243a8839d000a029c0358008800b168c002405d876e2de2002c41d083e103438b871f010605d404c872d038a071c04f800501623a647df801903d601740774083873a1d443a4841f0e5a1c5c38f8725014e3fe4004402d8d461d52010c0c1064a0f14284802d0dd6030c0108082818719043238fac81070ca41d6863f1ccd00864929185018600b4375892501820c941e285090042190431f8e6910821fac434808307590086061802d0dd624940608325078a14243e78fad10ae191c7178e5f00420e9c041c16501b201d42ef8082805b24943a680c1005a2d341db8140805b24940608325078a142406d8b670de21b048db802c81b7249406083b7236e2902060c0f3008a03e4060404581e601140ab80ff236e2bc2064c3df2225011607f8e4b00890306579801715d502860648eb8811f390c52a408d94aa392c4de4089871a0fbc0f0859902e60f4412a81a10302053c08f406f80de306a035c59b23550136377818a808b03940794043855214e411b82ce805f0384542400f801e28ac025828c801f05e404d866d0d0e00bc4f8813314022884508800f07a202343e289c1079227840008fc70086274c39d82fb04e221ac22781250f76205c511860b0d5619f42f584df03fe084c14c8045014100be04d8179009a012c017806b01be004c7d7815301121a1c047870b10a2212c3ae87c5241a0734502404d8096026c02680c1011f1a8c30c808f02662812026c1790d0e1cec43488110cda026c7c1804d0c16030603580c0809b0f04343809b02ee0bf4000806b0026037c0a281e9231a10fc026813f06f6047406d817d034105de3cb8157030a0e24035c55d1c8601aa007c8571c5e409c1ef8eeb0b12217440883d110b2010c4f88fb305023e2411f89e102f605dc3688a2521de1a6c305800f0c01026e0ed89f90e9a29043438a29099e282c21b83b7139203cc04d8a16833b1a0405983db034606940f1842103ce05c40af8413097a121c00d8215042e422207ec6ff01f9018e0f286810166018c0a680e2833706b40324191832200220ccc11b0339039e07389f68327064c548419584b22eb20c9c1db14ae04cc531406180c23a620c7c9f51c962d1a088c3930722006a04bc399023a06ea047c9f70c3227d2044c58d0b1e1284396867d201a3e446ee808909d612ec880808f0222110404b8067218e09fc830415982b238620c6c1c70025062e3068124830709cc01041558a6a05520b3c0b3030504fe33e816680db07740364029805204fa0c3ca5707922ba20c2c9dd078a27aa0c1c681003e0a8c7c3417f83ba004a0b8c0b305660cfc11a8487005505b678f882a80a7060402940ab85f602aa0b4c28702f60eea0aec15d157501361ec80010722086407a9011035605f4026416780c616048e18441015e006a0aecab9236e27420abc9df026627720a6c279229104fe34c8980824f45640d140c5824e130c06240478212011a08ac3c704e604a2046c08d0021021e2c98465010d044e83f84e10d55043613a80208023004409f40fd802203f207bc01101ed014e00880528213004408440238022008a004c0110011040600882ae81eb004418940e38022445206dc01109f1034e008839e818f00440ec40b9802208f204dc01106010236008818c80ff004417a406980220ba2033c01105bd0166008805880cb0044162406380220ada02fc01105490116008804480af0044133404d802207c2025c011048101260088e2c808f0044118403d80220892015c011040d007e0088204803b0044015401b80fe0046031801109ea006c0318897003a25c200dc01b003e00f437880670022137c02580470d0e1ce44338e3d0cda012417c82ed07e6))) (q (q (ReplayFast.packedGroup 6 0x3c1ca803300ee3dfc24183d900be015401e80ab0196077403380130ade108c08e80d306fa102c34d86d705ae029409b80948067017c02a807501560f641ca81ad0196003c0ee8067002615c4019407587b2084c19582f080cf032c343807500ad00ce0ee866d0066137c00386bb00cd015e53e8b45086e2dfa02ac0f9007a02ac1ec839501962a4402a8057181644ac0ff811500be2e4a02bc0f907b2032c1ca805515222d6402b805f17260c9c91e920d022a0f0c42e81ff06220c348d882d502122f5a02bc0cb072a0f640bf80b480ab03e417c80550a5500f607c80ab07b20e54065860b0c4e00f40f18057023a0d6c39081ff015a2a445c980130ae20452056c0f903c604740b183d9015a00ec0958008815b0f6433680ad05f202d201ec6270c5a18bc30580ab07b20e54065866d0036079c01e80b58026108a01ec0f905f200f402c80ad15ae2d643248c0a815b049437986ef16a502ae1ca83d904361e5c067835b0c5a047400d802b01590266065892480e70cb40ae406d8b3202dc0e440698e4a001c0b0857321ba122480f856d0b6614ba02cc00307850036058815c800f03e40068007176d00363a8800f0e9a001c0348b24800f003c02c80070e5e05cc1e881dd071a1e9c1f781690776032c329865b0cca00340d1406982e60fbc061859500d90166003800300b2003c2c4806d000d01660038197078202e405f8ba6800f001c0348073076e016457c409785e6003a003c00700e72ccc02cc7510e66024404b4007800e01a4099875101222eb2003c06907c60c9c379892501961a1c75c800b10d229c40038fb910822ecc2e480b51761001e1ec8069124a0e540d68ba707c6032c343800b14e201643798eb910d6207c33685070a121474170858501f6001c0b2817d176207f465d85db158a02645d9405f871a003a02ac355001d00de37980aa806338bc2288ed902b90076262847e80070f4402083df202a03e404d808700aa395c7db83b9001e017c05883bb0cb6194c36886cb017e000c12d80d301a2438400e8031080609a40e08073242100c630185eb0062302c5898b5913123012018c3e7031e3d7c574400387be405407c809b010e015472b8fb7001e017c05880bf084600b41cd839d0e461c94001801d811a0f9c543400387be0ee41dd9015006e003c05882870662007433286dd07420bec00183c9030e0f9c58940039b9a382c6df8de71c1a000c0a5803104a211f47d58eef1c12033418a801a817f0224007409b8fee003a04bc1951649025620b82c2812346dc007408b969a2ff403f8b87150a2b340fe8165033a2eb2043c1dd001d020e108806680ab05cc007404f8f4e003a019c687080a0fe2009c01307be003c20783f307de024402a840d0106026c0198f5303fa059404d83270266013c0438192806719b404d86f3024a401c43580830f86182c019802d012a298a019d00710d22044435866d0de6049434381dd0ea2022c0198a688117205c355847b0f8646843dd832110620d6403f822901aa022c04b8dca81371a1c046800b16561d44019807e812f0e1415e40558122003c1f783f307be0154041c15d0d0e002c0468133012e1d445214055801e0fbc17d80550106298a02ac091001e0bec04683f3026607f40b2809b0ea20bec7198a7c809f1d441ca808d200e21a40ee83d914fa29c403a80f5058200240d08a7900aa1b3c390804f2362181c545409180260f640488751001e0fbc1ef8b930d2a2d6204ac831232e089c04e8a068123003c0ee83ef07e6103c1ef80bf01921034016800f01222c948b28b8881230254336868901e2127c3e280911c063734310861f10be0c9c0a488171232247408940c9817e026c09c82fb002e0232009c3f7001f004c3a680130192003c3a88012814f1f9c0ce405f8d46017a002c6a300090106053804081b3040402040d78d46122a069c6a30811034635183e881971d3c02040c98ea60102058c0a70161030e1e883bb13ca077472b83b50346406c14740b187de05cc142805f01122b1a02fc0f900be001204bc07f148901ae0c4806a809b19ac026405b87b605c202bc3d3012d011e37f8046800f0f6c37f850b1f3a1e5c02b805b21561c84003407582ea03f2020c0b10082289c0258074808302248db874d008102de81085c480eb1d4403a40b197ce392c009400587de07741e880b1084600143aa40b1881e034a054c0e9140d01ce351833880a303dc15c404f8906056c29f81070ade460c2174003809e01440a18002801b003403940a18256071204acbc7012a2e6c0508faf153e0f1c7f788571cbe09cc0f480a902ca2d9c75480c9148102a61e382731c622d9a050c7530d8a19b40f4809517362b940508a9f07b62f1c8a380b303460594081810d01e60794031821502e102560258bfc811f0f1c0fa4087a36e2a12041d1b714c101be053840907d2166421080f905f2171420785731c86021c1d880b7015201bc0478083017d023e058809502420f940474095852a03c404a8b6680df020c03740b187c205ac37b808f01e102a60ae8a07016229ac14a8b2f01522e6a058ca0702ba048404783e71651023e8f4886b0f8604c416582710456023a041c36f01620f1c041808e816304841b780b1064e11340999005148902c60478f53028e0412045c08b09c1029e3a787531249) (ReplayFast.packedGroup 5 0x8e34080b307ba04b421481e303ce108400d815f08260a8a00fc00b07ba0e540558ba701da06b4059868102ce005400f812d085206940638022803f0f741ca80ed035a059c05586810166007c25e836b0002047402d802b069e085476f801b0cc6079c04281a30dfe00a2019c0f9011500b607c802c805303e4035400981f2002200cc0f91711001607c8b4e8007026400c800300162dfa001c0f9000a000c04d83d1001e02c41f78173077609bc014803305f600d45ac8123181500d604d800f016200cc17d8029071a000c0028f5f009a2c32019c0f90052026c00780b10f4e0014548808d151618342134029801e279436883ef07a2014c04d8028803300640058ba6803303e4005801917d600cc0978a7c806703e4005801917d63ebc0538ac680332d14005ce4b001d00164928033007a002c0278005003200d47218b7f076e2d1201ace4316050066065800500322ba45788327104221a45808ae900162c0c39684a10a1209dc7dc80a316190066002801900ba2cf200cc00b012e142407c80050de2002c06580590146479c1e2807301522caa002c0f917d603e43968b591626002c06584a104ee2b5c0e7800f000a2e4a005c035001600648fd8036803303e40058b131522032c5c980191bc21fbc0a8403781f22faa00cc0f900162e4c5898a91006a032c33683c300760b4c0c1400b81f2002c01a80cb0cda1bcc343803700e2012c1db83ff1ffe0f7c1e1803b0b122dfc0ee83750dc204f4753817500c20064328818d014201142f890d7017a0122025ca4d086e2bc201bc00b006a032c001809b200e21ac43387c30eba00dc5268aa5232e042c58640379c6e012a005c0f9006a032c3838b59011a061c574800b0006026c04f8aac801703e457480cb16b21a1c1fe8b2b0016023c1e182d3007500d607c80cb006a2d640468187167a2ba4378805523ce0e84192808f07be0f0c01d817f02ca48845a24035806a00dc52683b714c6012e0258a7c806f032c34386f30cda10dc02a8af10006026c8038aa510d609c417d80370f860b343059197044e0274586405581f20f248f383df00060f0c01d86bd16fd00d602a86fd0c4e00d4049405581f22f5c37c8b1306462a440658c0b00aa2e4c001809b15ae465c11587c10fb220947e2815506f1015607c80cb18162a44589832317ae1b841d081cf15ae015450c80eb08ce46c43f58de1007606fc5f5405581f22eda01ec033031e032c07c8055180a2c2c1ff83b707922e2c1d28011176100ce019803c80ab03e4602800307c62e2a01ec00f1c962f8a019c0f900be00cc01d83c303ba02ac1ef80cb00aa1a1c91180568067)) (q (ReplayFast.packedGroup 4 0x7741e083f5001603041e284f116523b641c0800d2252010c5bb40138022002442b8e2f1dd6162442e881110be205c3738687005a19b400781dd0505002e007802d01220f04008800910ae38bc775858910ba204442f8817103e1b9c34380150cda07748f2800b0506001c30586bb000200bc1e38b808013001c00487c5078200b400a809109d604d400a800f227601bc0ee85990b8a126400981ef00da0074034810f0726158c2684001800207740cd8f7700ca04440b780af03310046007802d012200441d080332276001a008c003001e0044003801514d244ec03f4015801e02240164011800e0026059800900f201f4005831700b6085c008811f010e10a2008c68101660f6c20980270979002605983db00120054008801b034e040c0d1401b8d0202cc1ed81e70842006c2098441097900460f18010802b002401280b307b6002c01c82210842016c008c119034d002605983db003e10840d181a70632010487a800b00221a0408b8ea1023e0564004807b005a008c06b8e43018a2b2c0148015210e011c0934029887e179407b882e80471a0405981a9067e1ecc041401f8d0202cc005841300a2205401c400b87ba002c00381e50046016c08d821500c5002e005801f174e0f740598681029a008c08e811b00b6038c10a802d01b1) (ReplayFast.packedGroup 3 0x2080030ea200b40008015012200640088017000200b4048800480030034007802d012200440098619002a02ec005860b0012215c7178eeb0b12409c1ef81dd07b2001c0008030800f003c016809107b200440098619002a02ec305800910ae38bc7758589204e0f7c0ee8b2908be00061bb8001000d003600580110026184c305800910ae38bc7758589204e0f7c42e8811005a0054007809103ba030400d803f070200c4894800c80370f7c5948b4908be0084006c0430101002e00880130c16002442b8e2f1dd6162481383df10ba204442f8817005a005400780910cda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26023 : (runProg 6 (evenMask 217) (s26023,get4 s26023 0) p26023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s26023 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R (R Z4971 u15 15) u45 45),Z875,Z875⟩,⟨(R Z1605 u91 91),(R Z5839 u48 48),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2660,Z7600,Z2660,Z2660⟩⟩,⟨⟨Z175,(R (R Z4064 u15 15) u91 91),Z175,Z175⟩,⟨(R u117 Z1064 117),(R Z5167 u45 45),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),Z6186,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z415 65),Z4310,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R Z5383 u48 48),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2071,Z6462,Z2071,Z2071⟩,(R u121 Z3036 121)⟩,⟨⟨Z637,(R Z4656 u48 48),Z637,Z637⟩,⟨Z1398,(R Z5560 u45 45),Z1398,Z1398⟩,⟨(R Z2344 u110 110),Z6937,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,(R (R (R Z5029 u15 15) u45 45) u48 48),Z914,Z914⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5962,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2684,Z7743,Z2684,Z2684⟩⟩,⟨⟨Z228,Z4122,Z228,Z228⟩,⟨Z1105,Z5194,Z1105,Z1105⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6266,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z493,(R Z4374 u38 38),Z493,Z493⟩,⟨Z1235,Z5411,Z1235,Z1235⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6526,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u128 Z3095 128)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4691,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1447,(R Z5674 u38 38),Z1447,Z1447⟩,⟨(R u103 Z2441 103),Z7120,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),(R Z5055 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1750,Z6030,Z1750,Z1750⟩,(R u53 Z2725 53)⟩,⟨⟨(R u103 Z317 103),Z4178,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1130,Z5232,Z1130,Z1130⟩,⟨(R u103 Z2004 103),Z6321,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u4 Z555 4),Z4420,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1310 u58 58),(R Z5476 u91 91),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2219,Z6606,Z2219,Z2219⟩,(R Z3237 u61 61)⟩,⟨⟨Z752,(R (R Z4913 u15 15) u45 45),Z752,Z752⟩,⟨Z1500,(R Z5701 u38 38),Z1500,Z1500⟩,⟨(R u128 Z2499 128),Z7353,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z5107 u45 45),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1803 103),Z6118,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u4 Z353 4),Z4250,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1165,Z5306,Z1165,Z1165⟩,⟨(R (R (R Z2051 u38 38) u39 39) u48 48),Z6378,(R (R (R Z2051 u38 38) u39 39) u48 48),(R (R (R Z2051 u38 38) u39 39) u48 48)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z592 68),Z4602,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1338,(R Z5500 u91 91),Z1338,Z1338⟩,⟨(R u42 Z2258 42),Z6725,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3341⟩,⟨⟨(R u96 Z794 96),(R (R Z4944 u15 15) u45 45),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1564,Z5811,Z1564,Z1564⟩,⟨Z2600,Z7459,Z2600,Z2600⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z888,(R Z4975 u15 15),Z888,Z888⟩,⟨(R u96 Z1637 96),(R Z5844 u48 48),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2665,Z7646,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z192 1),(R Z4088 u15 15),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1070,(R Z5172 u48 48),Z1070,Z1070⟩,⟨(R u68 Z1859 68),Z6206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z4322 u38 38) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),(R Z5396 u45 45),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6474,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3072⟩,⟨⟨(R u78 Z679 78),(R Z4669 u48 48),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1415 u32 32),(R Z5565 u45 45),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,Z6992,Z2401,Z2401⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R (R Z5033 u15 15) u45 45),Z922,Z922⟩,⟨(R u65 Z1689 65),Z5974,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2700,Z7797,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z262 78),(R Z4132 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1115,Z5207,Z1115,Z1115⟩,⟨Z1954,Z6294,Z1954,Z1954⟩,(R Z2881 u64 64)⟩,⟨⟨Z517,Z4388,Z517,Z517⟩,⟨(R u121 Z1268 121),(R (R Z5423 u45 45) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6542,Z2189,Z2189⟩,Z3102⟩,⟨⟨Z733,Z4700,Z733,Z733⟩,⟨(R Z1470 u61 61),(R (R Z5681 u38 38) u45 45),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u103 Z2445 103),Z7140,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z5079,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1763 u106 106),Z6050,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R u53 Z2736 53) u61 61)⟩,⟨⟨(R u103 Z327 103),(R Z4194 u91 91),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1146,(R Z5286 u45 45),Z1146,Z1146⟩,⟨(R u103 Z2011 103),Z6329,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z4488 u38 38) u48 48),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1316,(R (R Z5483 u45 45) u91 91),Z1316,Z1316⟩,⟨Z2224,Z6630,Z2224,Z2224⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z756,(R Z4918 u15 15),Z756,Z756⟩,⟨(R u62 Z1518 62),(R (R Z5789 u45 45) u48 48),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7421,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),Z5112,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,Z2753⟩,⟨⟨(R u68 Z367 68),(R Z4256 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1172,(R (R Z5320 u48 48) u91 91),Z1172,Z1172⟩,⟨(R u103 Z2057 103),Z6406,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z4626 u45 45),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1343,(R (R Z5524 u38 38) u45 45),Z1343,Z1343⟩,⟨Z2276,Z6784,Z2276,Z2276⟩,Z3355⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4951 u15 15),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5820 u45 45) u48 48),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2607,Z7507,Z2607,Z2607⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R (R Z4994 u15 15) u38 38) u45 45),Z897,Z897⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5851 u48 48),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2669,Z7665,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4096 u15 15) u48 48),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R Z5177 u48 48),Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z6226,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z4344 u48 48) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1216 96),(R Z5400 u48 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2126 121),Z6493,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3076 u58 58)⟩,⟨⟨(R u78 Z684 78),Z4674,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1431 96),(R Z5569 u48 48),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2431,Z7071,Z2431,Z2431⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R (R Z5038 u15 15) u48 48),Z941,Z941⟩,⟨Z1706,Z5993,Z1706,Z1706⟩,Z2713⟩,⟨⟨Z270,(R Z4158 u45 45),Z270,Z270⟩,⟨Z1121,(R Z5217 u91 91),Z1121,Z1121⟩,⟨Z1966,Z6305,Z1966,Z1966⟩,(R u128 Z2902 128)⟩,⟨⟨Z541,(R Z4392 u45 45),Z541,Z541⟩,⟨(R u121 Z1280 121),(R (R (R Z5446 u38 38) u45 45) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6562,Z2198,Z2198⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z743,Z4708,Z743,Z743⟩,⟨Z1479,(R (R Z5687 u38 38) u48 48),Z1479,Z1479⟩,⟨Z2485,Z7197,Z2485,Z2485⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3862,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),Z5083,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1787 u39 39),Z6070,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z339 4),Z4220,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1153,(R Z5292 u48 48),Z1153,Z1153⟩,⟨(R u103 Z2021 103),Z6342,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z577 68),(R Z4498 u38 38),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,(R (R Z5488 u48 48) u91 91),Z1328,Z1328⟩,⟨Z2237,Z6654,Z2237,Z2237⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4923 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5797 u48 48),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7426,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3942 u45 45),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R (R Z5131 u38 38) u48 48),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),Z6150,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u62 (R u53 Z2758 53) 62)⟩,⟨⟨(R u68 Z379 68),(R Z4286 u48 48),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1178,(R Z5333 u48 48),Z1178,Z1178⟩,⟨(R u103 Z2061 103),Z6422,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z627 78),(R Z4636 u45 45),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1349,(R Z5528 u38 38),Z1349,Z1349⟩,⟨(R Z2291 u106 106),Z6801,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3373⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4958 u15 15) u45 45) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1583 96),(R Z5827 u45 45),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2611,Z7520,Z2611,Z2611⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,(R (R Z5001 u15 15) u38 38),Z905,Z905⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5865,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2677,Z7707,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z214 65),(R Z4110 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1099,Z5183,Z1099,Z1099⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6250,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u78 Z467 78),(R Z4365 u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 Z1222 96),Z5405,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2138 42),Z6502,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3086⟩,⟨⟨(R u78 Z692 78),Z4682,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1436,Z5583,Z1436,Z1436⟩,⟨(R u103 Z2436 103),Z7093,(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u91 91),(R Z5046 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1735 u38 38),Z6006,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2717⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4166,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1126,(R Z5227 u45 45),Z1126,Z1126⟩,⟨Z1973,Z6314,Z1973,Z1973⟩,Z2908⟩,⟨⟨Z546,Z4404,Z546,Z546⟩,⟨Z1299,(R (R Z5453 u38 38) u91 91),Z1299,Z1299⟩,⟨Z2210,Z6581,Z2210,Z2210⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z747,Z4727,Z747,Z747⟩,⟨Z1496,(R Z5695 u38 38),Z1496,Z1496⟩,⟨Z2489,Z7252,Z2489,Z2489⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R Z5096 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1791 u39 39),Z6094,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z346 4),Z4234,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1158,Z5298,Z1158,Z1158⟩,⟨(R u103 Z2027 103),Z6362,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z586 68),(R Z4510 u38 38),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1334,(R (R Z5493 u48 48) u91 91),Z1334,Z1334⟩,⟨Z2241,Z6682,Z2241,Z2241⟩,Z3325⟩,⟨⟨(R u78 Z785 78),(R Z4934 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5802,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2576,Z7454,Z2576,Z2576⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4054 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R Z5158 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z6173,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u1 Z392 1),Z4295,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5356 u38 38) u48 48),Z1182,Z1182⟩,⟨(R u103 Z2066 103),Z6442,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z632 78),(R Z4645 u45 45),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1367,(R Z5552 u48 48),Z1367,Z1367⟩,⟨Z2332,Z6876,Z2332,Z2332⟩,Z3380⟩,⟨⟨(R u65 Z851 65),(R (R Z4963 u15 15) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1593,(R Z5832 u45 45),Z1593,Z1593⟩,⟨Z2635,Z7578,Z2635,Z2635⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z882,(R (R Z4972 u15 15) u48 48),Z882,Z882⟩,⟨(R u96 Z1634 96),(R Z5840 u48 48),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2661,Z7633,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),(R Z4066 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R Z5168 u45 45),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z6190,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2805 u126 126)⟩,⟨⟨(R u65 Z418 65),Z4311,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,(R (R Z5390 u45 45) u48 48),Z1205,Z1205⟩,⟨Z2072,Z6466,Z2072,Z2072⟩,(R u121 Z3037 121)⟩,⟨⟨Z639,(R Z4658 u48 48),Z639,Z639⟩,⟨Z1403,(R Z5561 u45 45),Z1403,Z1403⟩,⟨(R Z2345 u110 110),Z6940,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R (R Z5030 u15 15) u45 45),Z915,Z915⟩,⟨(R u96 Z1653 96),Z5966,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2690,Z7761,Z2690,Z2690⟩⟩,⟨⟨(R Z249 u14 14),Z4126,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1108,(R Z5200 u45 45),Z1108,Z1108⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6270,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2859⟩,⟨⟨Z509,Z4385,Z509,Z509⟩,⟨(R u57 Z1239 57),Z5412,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),Z6533,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u128 Z3096 128)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4692,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1450,(R Z5675 u38 38),Z1450,Z1450⟩,⟨(R u103 Z2442 103),Z7123,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z5066 u48 48),Z970,Z970⟩,⟨(R Z1760 u106 106),Z6034,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2726 53)⟩,⟨⟨Z321,Z4186,Z321,Z321⟩,⟨Z1134,Z5234,Z1134,Z1134⟩,⟨(R u103 Z2008 103),Z6322,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z557 4),(R Z4480 u38 38),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1311 u58 58),(R Z5478 u91 91),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2220,Z6610,Z2220,Z2220⟩,(R u128 Z3245 128)⟩,⟨⟨Z753,(R (R Z4914 u15 15) u48 48),Z753,Z753⟩,⟨Z1505,(R Z5702 u38 38),Z1505,Z1505⟩,⟨(R u128 Z2500 128),Z7402,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z5108 u48 48),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,Z6122,Z1805,Z1805⟩,(R u117 Z2750 117)⟩,⟨⟨(R u68 Z361 68),Z4251,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1166,Z5309,Z1166,Z1166⟩,⟨(R (R (R Z2052 u38 38) u39 39) u48 48),Z6390,(R (R (R Z2052 u38 38) u39 39) u48 48),(R (R (R Z2052 u38 38) u39 39) u48 48)⟩,(R u121 Z2976 121)⟩,⟨⟨Z595,Z4608,Z595,Z595⟩,⟨Z1339,(R Z5502 u91 91),Z1339,Z1339⟩,⟨Z2273,Z6740,Z2273,Z2273⟩,Z3351⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4945 u15 15) u48 48),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1566,(R (R Z5817 u45 45) u48 48),Z1566,Z1566⟩,⟨Z2601,Z7481,Z2601,Z2601⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R Z4976 u15 15),Z892,Z892⟩,⟨(R u96 Z1638 96),(R Z5846 u48 48),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2666,Z7647,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4090 u15 15) u45 45),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1076,(R Z5173 u48 48),Z1076,Z1076⟩,⟨(R u68 Z1860 68),Z6210,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z427 65),(R Z4336 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R Z5397 u48 48),Z1212,Z1212⟩,⟨(R u121 Z2121 121),Z6482,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u78 Z680 78),(R Z4670 u48 48),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1418,(R Z5566 u48 48),Z1418,Z1418⟩,⟨(R (R (R Z2424 u15 15) u45 45) u48 48),Z7038,(R (R (R Z2424 u15 15) u45 45) u48 48),(R (R (R Z2424 u15 15) u45 45) u48 48)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R Z5035 u15 15) u45 45),Z935,Z935⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2701⟩,⟨⟨(R u78 Z263 78),Z4134,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1116,(R (R Z5214 u45 45) u91 91),Z1116,Z1116⟩,⟨Z1957,Z6298,Z1957,Z1957⟩,(R Z2883 u64 64)⟩,⟨⟨Z526,(R Z4389 u45 45),Z526,Z526⟩,⟨(R u121 Z1270 121),(R (R Z5424 u48 48) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,Z6546,Z2191,Z2191⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z736,Z4705,Z736,Z736⟩,⟨(R Z1471 u61 61),(R (R Z5683 u38 38) u45 45),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2446,Z7145,Z2446,Z2446⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z5080 u45 45),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1764 u106 106),Z6054,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2737 117)⟩,⟨⟨Z328,(R Z4196 u91 91),Z328,Z328⟩,⟨Z1150,(R Z5288 u45 45),Z1150,Z1150⟩,⟨(R u103 Z2012 103),Z6330,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z564 4),(R Z4490 u38 38),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1317,(R (R Z5484 u45 45) u91 91),Z1317,Z1317⟩,⟨Z2225,Z6634,Z2225,Z2225⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z757,(R Z4920 u15 15),Z757,Z757⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5790 u45 45),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7423,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),Z5114,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z6138,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u68 Z372 68),(R Z4266 u38 38),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1175,(R Z5326 u91 91),Z1175,Z1175⟩,⟨(R u103 Z2058 103),Z6410,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R (R Z622 u14 14) u15 15) u45 45),(R Z4628 u45 45),(R (R (R Z622 u14 14) u15 15) u45 45),(R (R (R Z622 u14 14) u15 15) u45 45)⟩,⟨Z1344,(R (R Z5525 u38 38) u48 48),Z1344,Z1344⟩,⟨Z2278,Z6787,Z2278,Z2278⟩,Z3357⟩,⟨⟨Z811,(R (R Z4952 u15 15) u91 91),Z811,Z811⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5822 u45 45) u48 48),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2608,Z7510,Z2608,Z2608⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R (R (R Z4995 u15 15) u38 38) u48 48),Z899,Z899⟩,⟨(R u96 Z1643 96),Z5856,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2671,Z7671,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),(R Z4104 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,Z5179,Z1090,Z1090⟩,⟨Z1865,Z6234,Z1865,Z1865⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨Z436,(R Z4346 u91 91),Z436,Z436⟩,⟨(R u96 Z1217 96),(R Z5402 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2128 121),Z6494,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u78 Z686 78),Z4676,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1432 96),(R Z5571 u48 48),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2432 103),Z7073,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R (R Z5039 u15 15) u48 48),Z942,Z942⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,Z2714⟩,⟨⟨(R u78 Z274 78),(R Z4160 u45 45),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1123,(R Z5218 u91 91),Z1123,Z1123⟩,⟨Z1969,Z6306,Z1969,Z1969⟩,(R u128 Z2903 128)⟩,⟨⟨(R Z543 u91 91),(R Z4394 u48 48),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1282 u91 91),(R (R (R Z5447 u38 38) u48 48) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2200,Z6570,Z2200,Z2200⟩,Z3211⟩,⟨⟨Z744,Z4718,Z744,Z744⟩,⟨Z1487,(R (R Z5688 u38 38) u48 48),Z1487,Z1487⟩,⟨(R u128 Z2486 128),Z7200,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z987 4),Z5087,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1788 u39 39),Z6074,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z340 4),(R Z4222 u45 45),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1154,(R Z5294 u48 48),Z1154,Z1154⟩,⟨(R u103 Z2024 103),Z6350,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z580 68),(R Z4500 u38 38),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1329,(R (R Z5489 u48 48) u91 91),Z1329,Z1329⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4929 u15 15) u45 45),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u78 Z1532 78),(R Z5798 u48 48),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7435,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3954,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z5134 u38 38),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z6158,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2760 53)⟩,⟨⟨Z384,(R Z4287 u48 48),Z384,Z384⟩,⟨Z1179,Z5339,Z1179,Z1179⟩,⟨(R u103 Z2062 103),Z6426,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z628 78),(R Z4638 u45 45),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1358,(R Z5529 u38 38),Z1358,Z1358⟩,⟨(R Z2292 u106 106),Z6820,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3375⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4959 u15 15) u48 48) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1587 96),(R Z5828 u45 45),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2613,Z7522,Z2613,Z2613⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z5022 u15 15) u48 48),Z908,Z908⟩,⟨(R u96 Z1649 96),Z5867,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2678,Z7725,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z218 65),(R Z4112 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1100,Z5184,Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z6254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u78 Z472 78),(R Z4366 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1223 96),Z5407,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u42 Z2140 42),Z6506,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u78 Z695 78),Z4684,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1438 96),Z5585,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u103 Z2438 103),Z7108,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z5050 u15 15),Z966,Z966⟩,⟨Z1739,Z6010,Z1739,Z1739⟩,Z2718⟩,⟨⟨(R Z304 u39 39),Z4168,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1127,(R Z5228 u48 48),Z1127,Z1127⟩,⟨(R Z1974 u110 110),Z6316,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z548 4),Z4406,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,(R (R Z5473 u45 45) u91 91),Z1300,Z1300⟩,⟨Z2212,Z6582,Z2212,Z2212⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z748,(R Z4905 u15 15),Z748,Z748⟩,⟨Z1497,(R Z5697 u38 38),Z1497,Z1497⟩,⟨(R u128 Z2490 128),Z7260,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R Z5097 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1792 103),Z6102,(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u4 Z347 4),Z4238,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1160,Z5300,Z1160,Z1160⟩,⟨(R u103 Z2028 103),Z6366,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z587 68),(R Z4512 u38 38),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1335,(R Z5494 u91 91),Z1335,Z1335⟩,⟨Z2242,Z6702,Z2242,Z2242⟩,Z3327⟩,⟨⟨(R u78 Z786 78),(R Z4936 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5804,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2581 u58 58),Z7455,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4058 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),Z5159,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z6174,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z395 1),Z4296,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1186,(R Z5359 u38 38),Z1186,Z1186⟩,⟨Z2067,Z6454,Z2067,Z2067⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z633 78),(R Z4646 u45 45),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1394,Z5553,Z1394,Z1394⟩,⟨Z2334,Z6893,Z2334,Z2334⟩,Z3382⟩,⟨⟨(R u65 Z854 65),(R (R Z4965 u15 15) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,(R Z5834 u45 45),Z1594,Z1594⟩,⟨Z2637,Z7586,Z2637,Z2637⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z885,(R Z4973 u15 15),Z885,Z885⟩,⟨(R u96 Z1635 96),(R Z5842 u48 48),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2662,Z7641,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z180 1),(R Z4068 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z5169 u45 45),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z6194,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z421 65),Z4312,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R Z5393 u45 45),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2082,Z6470,Z2082,Z2082⟩,(R u121 Z3039 121)⟩,⟨⟨Z641,(R Z4662 u48 48),Z641,Z641⟩,⟨Z1404,(R Z5562 u45 45),Z1404,Z1404⟩,⟨(R Z2346 u110 110),Z6944,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,(R (R Z5031 u15 15) u45 45),Z916,Z916⟩,⟨(R u1 Z1663 1),Z5969,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2693,Z7771,Z2693,Z2693⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4128,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1113,(R Z5201 u48 48),Z1113,Z1113⟩,⟨(R u117 Z1914 117),Z6274,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2878⟩,⟨⟨(R Z514 u15 15),Z4386,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1242 57),Z5416,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6534,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u128 Z3097 128)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4694,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1459,(R Z5679 u38 38),Z1459,Z1459⟩,⟨Z2443,Z7129,Z2443,Z2443⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),Z5070,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1761,Z6042,Z1761,Z1761⟩,(R u53 Z2729 53)⟩,⟨⟨(R u103 Z322 103),Z4188,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1135,(R (R Z5251 u38 38) u48 48),Z1135,Z1135⟩,⟨(R u103 Z2009 103),Z6325,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z4482 u38 38) u45 45),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1312 u58 58),(R (R (R Z5481 u45 45) u48 48) u91 91),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2222,Z6618,Z2222,Z2222⟩,(R u128 Z3247 128)⟩,⟨⟨Z754,(R Z4915 u15 15),Z754,Z754⟩,⟨(R u62 Z1507 62),(R Z5704 u38 38),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2502 u110 110),Z7409,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),Z5109,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z1808 103),Z6126,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z365 68),Z4252,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1167,Z5311,Z1167,Z1167⟩,⟨(R (R (R Z2054 u38 38) u39 39) u48 48),Z6394,(R (R (R Z2054 u38 38) u39 39) u48 48),(R (R (R Z2054 u38 38) u39 39) u48 48)⟩,(R u121 Z2981 121)⟩,⟨⟨Z599,(R (R Z4622 u45 45) u48 48),Z599,Z599⟩,⟨Z1340,(R Z5505 u91 91),Z1340,Z1340⟩,⟨Z2274,Z6750,Z2274,Z2274⟩,Z3352⟩,⟨⟨(R u78 Z797 78),(R Z4948 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1568,(R (R Z5818 u45 45) u48 48),Z1568,Z1568⟩,⟨Z2602,Z7501,Z2602,Z2602⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,(R Z4978 u15 15),Z894,Z894⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5847 u48 48),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2667,Z7650,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4092 u15 15) u45 45),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1078,(R Z5174 u48 48),Z1078,Z1078⟩,⟨(R u68 Z1862 68),Z6214,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z428 65),(R (R Z4340 u45 45) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1213 96),(R Z5398 u48 48),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u78 Z681 78),(R Z4671 u48 48),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1419 u32 32),(R Z5567 u48 48),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2428,Z7042,Z2428,Z2428⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R Z5036 u15 15) u48 48),Z938,Z938⟩,⟨(R u65 Z1694 65),Z5982,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2706⟩,⟨⟨(R u78 Z268 78),Z4153,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1118,(R (R Z5215 u48 48) u91 91),Z1118,Z1118⟩,⟨Z1962,Z6301,Z1962,Z1962⟩,(R Z2885 u64 64)⟩,⟨⟨Z532,(R Z4390 u45 45),Z532,Z532⟩,⟨(R u121 Z1271 121),(R Z5428 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6549,Z2194,Z2194⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z737,Z4706,Z737,Z737⟩,⟨(R Z1472 u61 61),(R (R Z5684 u38 38) u45 45),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u103 Z2447 103),Z7191,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R Z5081 u48 48),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,(R u117 Z2738 117)⟩,⟨⟨Z334,Z4198,Z334,Z334⟩,⟨Z1151,(R Z5289 u45 45),Z1151,Z1151⟩,⟨(R u103 Z2013 103),Z6337,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z566 4),(R Z4492 u38 38),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1319,(R (R Z5485 u45 45) u91 91),Z1319,Z1319⟩,⟨Z2230,Z6642,Z2230,Z2230⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z758,(R Z4921 u15 15),Z758,Z758⟩,⟨(R u96 Z1527 96),(R Z5793 u45 45),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7424,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1018,(R Z5129 u38 38),Z1018,Z1018⟩,⟨(R u4 Z1825 4),Z6142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨(R u68 Z373 68),Z4277,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1176,Z5331,Z1176,Z1176⟩,⟨(R u103 Z2059 103),Z6414,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),(R Z4632 u45 45),(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨Z1346,(R Z5526 u38 38),Z1346,Z1346⟩,⟨(R Z2289 u106 106),Z6796,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3359⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4954 u15 15) u38 38) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1581 96),(R Z5823 u45 45),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2609,Z7512,Z2609,Z2609⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,(R (R Z4998 u15 15) u38 38),Z901,Z901⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5859,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2672,Z7688,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),(R Z4106 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,Z5180,Z1093,Z1093⟩,⟨Z1871,Z6238,Z1871,Z1871⟩,(R u117 Z2836 117)⟩,⟨⟨Z440,(R Z4354 u91 91),Z440,Z440⟩,⟨Z1218,Z5403,Z1218,Z1218⟩,⟨(R Z2131 u106 106),Z6498,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u78 Z689 78),Z4678,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1433 96),Z5574,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2434,Z7074,Z2434,Z2434⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R (R Z5041 u15 15) u48 48),Z947,Z947⟩,⟨Z1715,Z5998,Z1715,Z1715⟩,Z2715⟩,⟨⟨Z277,(R Z4162 u48 48),Z277,Z277⟩,⟨Z1124,(R Z5219 u91 91),Z1124,Z1124⟩,⟨(R Z1971 u110 110),Z6310,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2904⟩,⟨⟨(R Z544 u91 91),(R Z4396 u48 48),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1288,(R (R Z5448 u38 38) u91 91),Z1288,Z1288⟩,⟨Z2204,Z6574,Z2204,Z2204⟩,Z3230⟩,⟨⟨Z745,Z4725,Z745,Z745⟩,⟨Z1490,(R (R Z5690 u38 38) u48 48),Z1490,Z1490⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z989 4),(R (R Z5094 u45 45) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,(R u117 Z2742 117)⟩,⟨⟨(R u4 Z341 4),(R Z4224 u45 45),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1155,(R Z5295 u48 48),Z1155,Z1155⟩,⟨(R u103 Z2025 103),Z6354,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z581 68),(R Z4502 u38 38),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1330,(R (R Z5490 u48 48) u91 91),Z1330,Z1330⟩,⟨Z2239,Z6666,Z2239,Z2239⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4930 u15 15) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u78 Z1534 78),(R Z5799 u48 48),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7444,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4050 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R Z5137 u38 38),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),Z6162,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨Z387,(R Z4288 u48 48),Z387,Z387⟩,⟨Z1180,(R Z5354 u38 38),Z1180,Z1180⟩,⟨(R u103 Z2064 103),Z6430,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z629 78),(R Z4639 u45 45),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1363,(R Z5531 u38 38),Z1363,Z1363⟩,⟨Z2293,Z6824,Z2293,Z2293⟩,Z3376⟩,⟨⟨(R u65 Z845 65),(R (R Z4960 u15 15) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1588 96),(R Z5829 u45 45),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2623,Z7567,Z2623,Z2623⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,(R Z5023 u15 15),Z911,Z911⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5954,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2680,Z7735,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z219 65),(R Z4118 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1101,Z5186,Z1101,Z1101⟩,⟨(R u117 Z1905 117),Z6258,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u78 Z478 78),(R Z4367 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1224,Z5408,Z1224,Z1224⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6510,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u78 Z699 78),Z4689,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1439 96),(R (R Z5672 u38 38) u45 45),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2439,Z7113,Z2439,Z2439⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R Z967 u91 91),(R Z5051 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1741,Z6018,Z1741,Z1741⟩,(R u53 Z2721 53)⟩,⟨⟨Z315,Z4170,Z315,Z315⟩,⟨Z1128,Z5229,Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6317,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z551 4),Z4410,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R (R Z5474 u48 48) u91 91),Z1302,Z1302⟩,⟨Z2213,Z6594,Z2213,Z2213⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z749,(R (R Z4906 u15 15) u91 91),Z749,Z749⟩,⟨Z1498,(R Z5698 u38 38),Z1498,Z1498⟩,⟨(R u128 Z2497 128),Z7298,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R Z5101 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1797 103),Z6110,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u4 Z351 4),Z4242,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1161,Z5302,Z1161,Z1161⟩,⟨(R u103 Z2029 103),Z6370,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z589 68),(R Z4590 u45 45),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1336,(R Z5496 u91 91),Z1336,Z1336⟩,⟨(R u42 Z2245 42),Z6716,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3331⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z4937 u15 15) u91 91),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u78 Z1543 78),Z5807,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2582 u58 58),Z7456,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4060 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R (R Z5165 u45 45) u48 48),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z6178,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z396 1),Z4298,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1189,(R Z5360 u38 38),Z1189,Z1189⟩,⟨Z2068,Z6458,Z2068,Z2068⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z634 78),(R Z4647 u45 45),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1396,Z5558,Z1396,Z1396⟩,⟨Z2336,Z6910,Z2336,Z2336⟩,Z3384⟩,⟨⟨Z859,(R (R Z4967 u15 15) u38 38),Z859,Z859⟩,⟨Z1595,(R Z5836 u45 45),Z1595,Z1595⟩,⟨Z2639,Z7588,Z2639,Z2639⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R Z4974 u15 15),Z887,Z887⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5843 u48 48),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2663,Z7644,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4076 u15 15) u38 38),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z5171 u45 45),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),Z6202,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z422 65),(R Z4314 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),(R Z5394 u45 45),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2083,Z6473,Z2083,Z2083⟩,Z3052⟩,⟨⟨Z651,(R Z4664 u48 48),Z651,Z651⟩,⟨Z1410,(R Z5563 u45 45),Z1410,Z1410⟩,⟨Z2347,Z6964,Z2347,Z2347⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5032 u15 15) u45 45),Z917,Z917⟩,⟨(R u1 Z1672 1),Z5970,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z7782,Z2694,Z2694⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4130 u91 91),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1114,Z5202,Z1114,Z1114⟩,⟨(R u117 Z1917 117),Z6286,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z515 u15 15),Z4387,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5422 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6538,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3098⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4696,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1469 u61 61),(R (R (R Z5680 u38 38) u45 45) u48 48),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u103 Z2444 103),Z7132,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z5072,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),Z6046,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u103 Z323 103),Z4190,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1137,(R (R Z5285 u45 45) u48 48),Z1137,Z1137⟩,⟨(R u103 Z2010 103),Z6326,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z4486 u38 38) u48 48),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1313 u58 58),(R (R Z5482 u45 45) u91 91),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2223,Z6622,Z2223,Z2223⟩,Z3263⟩,⟨⟨Z755,(R Z4917 u15 15),Z755,Z755⟩,⟨(R u62 Z1509 62),(R Z5706 u38 38),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2507,Z7414,Z2507,Z2507⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),Z5111,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,(R u117 Z2752 117)⟩,⟨⟨(R u68 Z366 68),(R Z4254 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1169,(R (R Z5319 u45 45) u91 91),Z1169,Z1169⟩,⟨(R (R Z2055 u39 39) u48 48),Z6402,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4624 u45 45) u48 48),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1342,(R Z5507 u91 91),Z1342,Z1342⟩,⟨Z2275,Z6781,Z2275,Z2275⟩,Z3353⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4949 u15 15),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1571,(R (R Z5819 u45 45) u48 48),Z1571,Z1571⟩,⟨Z2606,Z7502,Z2606,Z2606⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R (R Z4993 u15 15) u38 38),Z895,Z895⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5849 u48 48),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2668,Z7660,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4094 u15 15) u48 48),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R Z5175 u48 48),Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z6222,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z430 65),(R (R Z4342 u48 48) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,(R Z5399 u48 48),Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z6488,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u78 Z683 78),(R Z4672 u48 48),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1420 u32 32),(R Z5568 u48 48),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u103 Z2429 103),Z7070,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z5037 u15 15) u48 48),Z940,Z940⟩,⟨(R u65 Z1700 65),Z5990,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2707⟩,⟨⟨(R u78 Z269 78),Z4156,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1119,(R Z5216 u91 91),Z1119,Z1119⟩,⟨Z1963,Z6302,Z1963,Z1963⟩,(R u128 Z2893 128)⟩,⟨⟨(R Z540 u91 91),(R Z4391 u45 45),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),(R Z5430 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6550,Z2196,Z2196⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z742,Z4707,Z742,Z742⟩,⟨(R Z1473 u61 61),(R (R Z5686 u38 38) u45 45),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2450,Z7193,Z2450,Z2450⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),Z5082,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1773,Z6062,Z1773,Z1773⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z335 4),(R Z4206 u38 38),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1152,(R Z5291 u45 45),Z1152,Z1152⟩,⟨(R u103 Z2014 103),Z6338,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z574 68),(R Z4496 u38 38),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,(R (R Z5487 u45 45) u91 91),Z1322,Z1322⟩,⟨Z2236,Z6646,Z2236,Z2236⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4922 u15 15) u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1528 96),(R Z5795 u45 45),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7425,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3938,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,(R (R Z5130 u38 38) u45 45),Z1023,Z1023⟩,⟨(R u4 Z1827 4),Z6146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z378 68),(R Z4282 u45 45),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1177,(R Z5332 u45 45),Z1177,Z1177⟩,⟨(R u103 Z2060 103),Z6418,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z626 78),(R Z4634 u45 45),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1347,(R Z5527 u38 38),Z1347,Z1347⟩,⟨(R Z2290 u106 106),Z6799,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3372⟩,⟨⟨(R u1 Z823 1),(R (R Z4957 u15 15) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1582 96),(R Z5825 u45 45),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2610,Z7513,Z2610,Z2610⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,(R (R Z4999 u15 15) u38 38),Z903,Z903⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5861,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2674,Z7692,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z213 65),(R Z4108 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,Z5182,Z1098,Z1098⟩,⟨(R (R (R Z1893 u38 38) u39 39) u45 45),Z6242,(R (R (R Z1893 u38 38) u39 39) u45 45),(R (R (R Z1893 u38 38) u39 39) u45 45)⟩,(R u117 Z2843 117)⟩,⟨⟨(R Z461 u14 14),(R Z4358 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1219 96),Z5404,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6501,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u78 Z690 78),Z4680,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1435,Z5576,Z1435,Z1435⟩,⟨(R u103 Z2435 103),Z7087,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R Z5042 u15 15),Z956,Z956⟩,⟨(R u42 Z1726 42),Z6002,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2716⟩,⟨⟨Z281,(R Z4164 u48 48),Z281,Z281⟩,⟨Z1125,(R Z5221 u91 91),Z1125,Z1125⟩,⟨(R Z1972 u110 110),Z6313,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u128 Z2905 128)⟩,⟨⟨(R Z545 u91 91),Z4398,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1289,(R (R Z5449 u38 38) u91 91),Z1289,Z1289⟩,⟨Z2207,Z6578,Z2207,Z2207⟩,Z3231⟩,⟨⟨Z746,Z4726,Z746,Z746⟩,⟨Z1495,(R (R Z5692 u38 38) u48 48),Z1495,Z1495⟩,⟨(R u128 Z2488 128),Z7248,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R (R Z5095 u48 48) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1790 u39 39),Z6082,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u4 Z345 4),Z4230,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1156,(R Z5297 u48 48),Z1156,Z1156⟩,⟨(R u103 Z2026 103),Z6358,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z583 68),(R Z4504 u38 38),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1331,(R (R Z5491 u48 48) u91 91),Z1331,Z1331⟩,⟨Z2240,Z6678,Z2240,Z2240⟩,Z3317⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4931 u15 15),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1537 96),(R Z5801 u48 48),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2560,Z7453,Z2560,Z2560⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4052 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R Z5157 u45 45),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z6170,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u1 Z389 1),Z4292,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1181,(R (R Z5355 u38 38) u45 45),Z1181,Z1181⟩,⟨(R u103 Z2065 103),Z6438,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z631 78),(R Z4640 u45 45),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1364,(R Z5551 u45 45),Z1364,Z1364⟩,⟨(R Z2294 u106 106),Z6839,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3378⟩,⟨⟨(R u65 Z849 65),(R (R Z4962 u15 15) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1589 96),(R Z5831 u45 45),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2634,Z7576,Z2634,Z2634⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,(R Z5028 u15 15),Z913,Z913⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5958,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2683,Z7736,Z2683,Z2683⟩⟩,⟨⟨Z225,(R Z4120 u15 15),Z225,Z225⟩,⟨Z1103,Z5191,Z1103,Z1103⟩,⟨(R u117 Z1907 117),Z6262,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z490 u106 106),(R Z4368 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1231,Z5409,Z1231,Z1231⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6522,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u128 Z3091 128)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4690,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1444 u91 91),(R (R Z5673 u38 38) u48 48),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2440,Z7116,Z2440,Z2440⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),(R Z5053 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1744,Z6022,Z1744,Z1744⟩,(R u53 Z2722 53)⟩,⟨⟨(R u103 Z316 103),Z4174,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1129,Z5231,Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z6318,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z554 4),Z4418,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,(R Z5475 u91 91),Z1305,Z1305⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z751,(R Z4907 u15 15),Z751,Z751⟩,⟨Z1499,(R Z5699 u38 38),Z1499,Z1499⟩,⟨Z2498,Z7333,Z2498,Z2498⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),Z5106,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z1802 103),Z6114,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u4 Z352 4),Z4249,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1163,Z5303,Z1163,Z1163⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z590 68),(R Z4592 u45 45),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1337,(R Z5498 u91 91),Z1337,Z1337⟩,⟨(R u42 Z2256 42),Z6719,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3339⟩,⟨⟨(R u78 Z788 78),(R Z4938 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1553,Z5808,Z1553,Z1553⟩,⟨(R Z2585 u58 58),Z7458,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4062 u15 15) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R Z5166 u45 45),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z6182,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z398 1),Z4309,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1192,(R Z5362 u38 38),Z1192,Z1192⟩,⟨Z2070,Z6460,Z2070,Z2070⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z635 78),(R Z4648 u45 45),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1397,(R (R Z5559 u45 45) u48 48),Z1397,Z1397⟩,⟨(R Z2342 u110 110),Z6934,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3385⟩,⟨⟨Z864,(R Z4970 u15 15),Z864,Z864⟩,⟨Z1599,(R Z5838 u48 48),Z1599,Z1599⟩,⟨Z2649,Z7592,Z2649,Z2649⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26023 ok26023)
