import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s16946 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412697176895033917484) (lf 155653) (lf 155653)) (node (lf 131953275027628) (lf 882783598598979598) (lf 131953275027628) (lf 131953275027628)) (lf 104576584825608357357895706) (lf 3440973)) (node (node (lf 14161191059) (lf 9371873831031705026614) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 8117450182627737239578) (lf 33539064504349) (lf 33539064504349)) (lf 16108011748) (lf 3441023)) (node (node (lf 1302559) (lf 9298185947122674466894) (lf 1302559) (lf 1302559)) (lf 4765294659) (lf 16040714415) (lf 783720896249823260)) (node (node (lf 127005875364007) (lf 990895278759051324) (lf 127005875364007) (lf 127005875364007)) (lf 100949364644900102929465358) (lf 3227913) (lf 9371729702649489375262))) (node (node (node (lf 581639) (lf 8855274920576303972398) (lf 581639) (lf 581639)) (node (lf 11363716799950764785700) (lf 7010609506107596963860) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 16980353243) (lf 3211609)) (node (node (lf 84023517546404981246148614) (lf 9372026953419035902006) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139100906021037) (lf 7674692302657953431590) (lf 139100906021037) (lf 139100906021037)) (lf 1958115) (lf 1026915279751708677)) (node (node (lf 52231030431771) (lf 9298239994716249522262) (lf 52231030431771) (lf 52231030431771)) (lf 56630687948871) (lf 2056403) (lf 918833285130780700)) (node (node (lf 12550791339) (lf 6493974566855176880140) (lf 12550791339) (lf 12550791339)) (lf 1712335) (lf 3522845) (lf 8855364983772758523934))) (node (node (node (lf 1155085) (lf 9371927869829187059758) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 7010483406417541988374) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 69825364353055) (lf 3539301)) (node (node (lf 50029725442059) (lf 8855473085556978401338) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341855) (lf 8117450201319434911804) (lf 8523341855) (lf 8523341855)) (lf 7315693645) (lf 1035940071326973957)) (node (node (lf 2214830105) (lf 9372026979807314968678) (lf 2214830105) (lf 2214830105)) (lf 5302231115) (lf 1007675) (lf 963883575726948380)) (node (node (lf 8707709976289488486564) (lf 76972122898444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698569923) (lf 3457325) (lf 9371981904228622581790))) (node (node (node (lf 1171597) (lf 8855419039062914973748) (lf 1171597) (lf 1171597)) (node (lf 94905178115550791936065562) (lf 855766398478565398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 13134604257418382426148) (lf 3424627)) (node (node (lf 33537319477275) (lf 9371927886321861476428) (lf 33537319477275) (lf 33537319477275)) (lf 140200551866527) (lf 7584211023) (lf 1144034160575987717)) (node (node (lf 98967590576290) (lf 1130506870898262042) (lf 98967590576290) (lf 98967590576290)) (lf 100344827939109294114947140) (lf 115457101795695841518534718) (lf 1144046255204073500)) (node (node (lf 131404458762415) (lf 6493974567954688507918) (lf 131404458762415) (lf 131404458762415)) (lf 48934106488855) (lf 3473723) (lf 8043618180232095678508)))) (node (node (node (node (lf 1597579) (lf 8855464070661142249516) (lf 1597579) (lf 1597579)) (node (lf 3959873587) (lf 7010438369321756573716) (lf 3959873587) (lf 3959873587)) (lf 1126020867820241098) (lf 3440975)) (node (node (lf 12013756563) (lf 9298122883533751631926) (lf 12013756563) (lf 12013756563)) (node (lf 4094074925) (lf 990876586725834778) (lf 4094074925) (lf 4094074925)) (lf 892971) (lf 94560953008133)) (node (node (lf 52229017165851) (lf 9371981930616901648462) (lf 52229017165851) (lf 52229017165851)) (lf 14161600707) (lf 16174948529) (lf 963864884028997660)) (node (node (lf 126456052433063) (lf 7010402336126691033100) (lf 126456052433063) (lf 126456052433063)) (lf 8781587041621250719886) (lf 3195149) (lf 8855256897381701435422))) (node (node (node (lf 598041) (lf 9371864819434403758126) (lf 598041) (lf 598041)) (node (lf 12685058227) (lf 8117459186528457113620) (lf 12685058227) (lf 12685058227)) (lf 2072797) (lf 3391835)) (node (node (lf 117658348609682) (lf 9371864826031473524794) (lf 117658348609682) (lf 117658348609682)) (node (lf 138551150198956) (lf 936839987864404006) (lf 138551150198956) (lf 138551150198956)) (lf 1859787) (lf 1144008871808172037)) (node (node (lf 52231030431759) (lf 9371972930014716657754) (lf 52231030431759) (lf 52231030431759)) (lf 127008023109831) (lf 8389566565) (lf 1026920777309929500)) (node (node (lf 33538393350181) (lf 738667311011233804) (lf 33538393350181) (lf 33538393350181)) (lf 1974481) (lf 3522847) (lf 8486466131094915432478))) (node (node (node (lf 13758734477) (lf 9298239972726016966702) (lf 13758734477) (lf 13758734477)) (node (lf 12819292327) (lf 7010555464011580047382) (lf 12819292327) (lf 12819292327)) (lf 14765654176) (lf 3457383)) (node (node (lf 120407194820755) (lf 9372026955618059157562) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576082975) (lf 103360401965116) (lf 34638576082975) (lf 34638576082975)) (lf 7315497005) (lf 1035941170838618117)) (node (node (lf 11208532131) (lf 846753702403866636) (lf 11208532131) (lf 11208532131)) (lf 6107521035) (lf 2056379) (lf 1144027563506122780)) (node (node (lf 8707709976289488437388) (lf 5682272792713718054926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14161584277) (lf 3440943) (lf 7895990184446622285868))) (node (node (node (lf 1319053) (lf 9298239976024551850036) (lf 1319053) (lf 1319053)) (node (lf 103916399583387) (lf 936831192174034966) (lf 103916399583387) (lf 103916399583387)) (lf 15906676901) (lf 3449251)) (node (node (lf 51129237069845) (lf 9298239989218691383372) (lf 51129237069845) (lf 51129237069845)) (lf 140200551768223) (lf 7449927727) (lf 1144039658134208517)) (node (node (lf 125356406571173) (lf 1130506871300915232) (lf 125356406571173) (lf 125356406571173)) (lf 8707854109071898132676) (lf 140204511707326) (lf 7895981169550786134046)) (node (node (lf 8781505959783715651726) (lf 747675609777618958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 118211661586583) (lf 3522881) (lf 9298077842039919706156)))) (node (node (node (node (lf 106663500726410) (lf 9371981911925203976236) (lf 106663500726410) (lf 106663500726410)) (node (lf 12148170915) (lf 693635712783958036) (lf 12148170915) (lf 12148170915)) (lf 1126020317460381850) (lf 3244369)) (node (node (lf 10182836929063844724740) (lf 9298140897932261146678) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389107757) (lf 846764697184600096) (lf 8389107757) (lf 8389107757)) (lf 811051) (lf 125351036682245)) (node (node (lf 34636831121423) (lf 8855419057754612645974) (lf 34636831121423) (lf 34636831121423)) (lf 11953940559313576148996) (lf 958547) (lf 1135001672419213340)) (node (node (lf 1400875) (lf 6493920523659648335884) (lf 1400875) (lf 1400875)) (lf 62127843434573) (lf 3326223) (lf 9371783745845017919518))) (node (node (node (lf 1006739467) (lf 8855364992568851546158) (lf 1006739467) (lf 1006739467)) (node (lf 12685058213) (lf 990873288190951444) (lf 12685058213) (lf 12685058213)) (lf 69825364451415) (lf 3539291)) (node (node (lf 1677910037) (lf 8855401027962940342330) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 855780692532379696) (lf 4228341807) (lf 4228341807)) (lf 1663147) (lf 1035926877187244037)) (node (node (lf 105014166282395) (lf 9298239996915272777818) (lf 105014166282395) (lf 105014166282395)) (lf 126458200178887) (lf 8523800663) (lf 1080966172666970140)) (node (node (lf 90671650296583557193433100) (lf 792710506539778060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 6107586579) (lf 3178789) (lf 8855419026968287068190))) (node (node (node (lf 43433863667727) (lf 9297996781644673400884) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642742935) (lf 792716004097916950) (lf 105015642742935) (lf 105015642742935)) (lf 843875) (lf 3441003)) (node (node (lf 120409073868947) (lf 8486430127586663841868) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216672815) (lf 891820484667686980) (lf 69823216672815) (lf 69823216672815)) (lf 16175177901) (lf 1035945568885194757)) (node (node (lf 8338730055520019054755) (lf 137998239514638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13758980235) (lf 8389369917) (lf 1144031961552699420)) (node (node (lf 25841409253391) (lf 7305586271203111387150) (lf 25841409253391) (lf 25841409253391)) (lf 14094467220) (lf 3522869) (lf 9371729710346070769708))) (node (node (node (lf 1712289) (lf 9297996782744185028662) (lf 1712289) (lf 1712289)) (node (lf 9224218816401005428890) (lf 720660609083113498) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13208400242012121219110) (lf 3416479)) (node (node (lf 18143888187405) (lf 8412679181188222074958) (lf 18143888187405) (lf 18143888187405)) (lf 1144019320927797406) (lf 17114734831) (lf 1135039055815114757)) (node (node (lf 56628003282983) (lf 846767996055027750) (lf 56628003282983) (lf 56628003282983)) (lf 8707854107422429315212) (lf 1024113) (lf 8855211861385427648542)) (node (node (lf 3288719405) (lf 792711605648752654) (lf 3288719405) (lf 3288719405)) (lf 189121973370952) (lf 3227973) (lf 8855364991469339918380)))) (node (node (node (node (lf 565253) (lf 8043600166933097791534) (lf 565253) (lf 565253)) (node (lf 12282388627) (lf 6936723450620822208532) (lf 12282388627) (lf 12282388627)) (lf 68725718605853) (lf 3424599)) (node (node (lf 47830836387863) (lf 9298185933928534933558) (lf 47830836387863) (lf 47830836387863)) (node (lf 68723570810909) (lf 792723700679311396) (lf 68723570810909) (lf 68723570810909)) (lf 1941731) (lf 1035914782559158277)) (node (node (lf 34636696870935) (lf 9371972927815693402198) (lf 34636696870935) (lf 34636696870935)) (lf 1630279) (lf 811091) (lf 1080959575597105180)) (node (node (lf 11745468587) (lf 675616916227932172) (lf 11745468587) (lf 11745468587)) (lf 1513271052884099144) (lf 3277079) (lf 9371864810638310735902))) (node (node (node (lf 11476770955) (lf 9298122879135705120814) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 8117261029244364079126) (lf 846776247694688404) (lf 846776247694688404)) (lf 69825364451359) (lf 3391845)) (node (node (lf 5972959257) (lf 9298140900131284402234) (lf 5972959257) (lf 5972959257)) (node (lf 4228309023) (lf 7305766440476973973564) (lf 4228309023) (lf 4228309023)) (lf 8389533805) (lf 1135007169977434117)) (node (node (lf 105014032031895) (lf 9298240002412830916708) (lf 105014032031895) (lf 105014032031895)) (lf 5436416069) (lf 7986667575) (lf 981896874993221660)) (node (node (lf 90673421238059478307602444) (lf 855760901323079692) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1728659) (lf 3227943) (lf 8855464062964560855070))) (node (node (node (lf 9961593105864873598982) (lf 9298086853637220974644) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1531963) (lf 846759199223808022) (lf 1531963) (lf 1531963)) (lf 1892579) (lf 3482023)) (node (node (lf 981886983952621714) (lf 8855401037858544992332) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911309471) (lf 114355518242896) (lf 105015911309471) (lf 105015911309471)) (lf 16980484301) (lf 1144031961552699397)) (node (node (lf 99517413499043) (lf 855766399216762902) (lf 99517413499043) (lf 99517413499043)) (lf 14698504331) (lf 139105000063164) (lf 1144039658134208540)) (node (node (lf 91277957943850287122169870) (lf 5903651735997144842254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 48934106587207) (lf 3522871) (lf 8412535047308448284716))) (node (node (node (lf 1812127763) (lf 9298077847537477845046) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 7010609509406131847194) (lf 4094124077) (lf 4094124077)) (lf 16175128805) (lf 3539325)) (node (node (lf 33537050976269) (lf 9371909873022863589454) (lf 33537050976269) (lf 33537050976269)) (lf 499761) (lf 16040911055) (lf 1144052852273938437)) (node (node (lf 88859811120682653817520134) (lf 882808887701962812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 44535523106831) (lf 3514795) (lf 8043564129339985739806)) (node (node (lf 7583703085) (lf 846754801579950094) (lf 7583703085) (lf 7583703085)) (lf 189121973256216) (lf 3211591) (lf 8412679162496524402732))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855419034664868462636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 891790797853736974) (lf 1466419) (lf 1466419)) (lf 104576584816600607743361050) (lf 3457357)) (node (node (lf 10403111059) (lf 8412679167994082541622) (lf 10403111059) (lf 10403111059)) (node (lf 33539064438813) (lf 891797394923503642) (lf 33539064438813) (lf 33539064438813)) (lf 909421) (lf 3473791)) (node (node (lf 18144022454295) (lf 9371972923417646891086) (lf 18144022454295) (lf 18144022454295)) (lf 13356277955) (lf 1974385) (lf 810742494416699420)) (node (node (lf 100067236438178) (lf 103360737558588) (lf 100067236438178) (lf 100067236438178)) (lf 100949364644899552838074382) (lf 3260681) (lf 8855247890182446678046))) (node (node (node (lf 204807) (lf 9297996778346138517550) (lf 204807) (lf 204807)) (node (lf 11363716799950764785684) (lf 846758100114833428) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 14832853197) (lf 3227993)) (node (node (lf 100615985488019) (lf 9372080996614564446262) (lf 100615985488019) (lf 100615985488019)) (node (lf 139100905971885) (lf 846767995719483430) (lf 139100905971885) (lf 139100905971885)) (lf 2056431) (lf 1035922479140667397)) (node (node (lf 34636696838159) (lf 9372026971011221946454) (lf 34636696838159) (lf 34636696838159)) (lf 98530627489893313900199942) (lf 1859763) (lf 1080962874132037660)) (node (node (lf 11745452171) (lf 6936696424625011425292) (lf 11745452171) (lf 11745452171)) (lf 16174948559) (lf 3408159) (lf 9298086841542593069086))) (node (node (node (lf 42334217805837) (lf 9371972905825460846638) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819292339) (lf 8117288050842128351254) (lf 12819292339) (lf 12819292339)) (lf 14832771233) (lf 3359079)) (node (node (lf 50031738724379) (lf 9298194943326812946490) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 891816086218522684) (lf 34638576148527) (lf 34638576148527)) (lf 7315693613) (lf 1080976068271767557)) (node (node (lf 1297054836638056472) (lf 9372081023002843512934) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 6107537483) (lf 2072827) (lf 1035941170838618140)) (node (node (lf 8707655931444491223180) (lf 990868890144440332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698569875) (lf 3506477) (lf 9298239963929923944478))) (node (node (node (lf 1319055) (lf 9371927873127721943092) (lf 1319055) (lf 1319055)) (node (lf 94905178124557991190806554) (lf 8117423158830949711894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 13134568224772871192612) (lf 3506547)) (node (node (lf 51129505521691) (lf 9298185946023162839116) (lf 51129505521691) (lf 51129505521691)) (lf 105015642808479) (lf 7584210991) (lf 1035953265466703877)) (node (node (lf 125355869642914) (lf 1130507970409906202) (lf 125355869642914) (lf 125355869642914)) (lf 100344827885064449117683724) (lf 17114808558) (lf 1144052852273938460)) (node (node (lf 7010555477762724118670) (lf 6936696425724523053070) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 52232641372183) (lf 3506491) (lf 8412553061706957799468)))) (node (node (node (node (lf 1335443) (lf 9298185928430976794668) (lf 1335443) (lf 1335443)) (node (lf 3691405331) (lf 675621314274443284) (lf 3691405331) (lf 3691405331)) (lf 1126020867820241050) (lf 3457359)) (node (node (lf 14161240211) (lf 9371909859828724056118) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 6936723457217891975200) (lf 4094074909) (lf 4094074909)) (lf 909387) (lf 98959536390149)) (node (node (lf 18144022421519) (lf 9298239990318203011150) (lf 18144022421519) (lf 18144022421519)) (lf 14161633475) (lf 1085498367919390896) (lf 981879282806915100)) (node (node (lf 2751782949) (lf 639588119208902668) (lf 2751782949) (lf 2751782949)) (lf 1071971074416656526) (lf 3162383) (lf 9371765731446508404766))) (node (node (node (lf 598057) (lf 7896134300734210031662) (lf 598057) (lf 598057)) (node (lf 12148170917) (lf 891794096388620308) (lf 12148170917) (lf 12148170917)) (lf 16980353229) (lf 3440987)) (node (node (lf 117659959222418) (lf 8855364999165921312826) (lf 117659959222418) (lf 117659959222418)) (node (lf 138551150149804) (lf 936839988267057190) (lf 138551150149804) (lf 138551150149804)) (lf 1859755) (lf 1035923578652311557)) (node (node (lf 86441664369572614550798358) (lf 8855473103149164445786) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 117661570228418) (lf 8389566517) (lf 1080963973643681820)) (node (node (lf 26941055082509) (lf 6936723446222775697420) (lf 26941055082509) (lf 26941055082509)) (lf 1728595) (lf 3178785) (lf 8855401012569777553438))) (node (node (node (lf 112161729912970) (lf 9372026949020989390894) (lf 112161729912970) (lf 112161729912970)) (node (lf 12819292311) (lf 7305703369191469744150) (lf 12819292311) (lf 12819292311)) (lf 1704096) (lf 3506535)) (node (node (lf 102815008776331) (lf 9372080998813587701818) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705583) (lf 891817186132803646) (lf 69823216705583) (lf 69823216705583)) (lf 16175177957) (lf 1080977167783411717)) (node (node (lf 11476967587) (lf 1130488178395004942) (lf 11476967587) (lf 11476967587)) (lf 13893214411) (lf 2072701) (lf 981902372551442460)) (node (node (lf 1433647) (lf 5903633721598635327502) (lf 1433647) (lf 1433647)) (lf 14832672917) (lf 3457327) (lf 8412499018511429255212))) (node (node (node (lf 1450125) (lf 9372026952319524274228) (lf 1450125) (lf 1450125)) (node (lf 9224227824150620029098) (lf 990874387702579222) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1062975421309026468) (lf 3187075)) (node (node (lf 33537051025421) (lf 9372026965513663807564) (lf 33537051025421) (lf 33537051025421)) (lf 860289795624386718) (lf 8523735119) (lf 1080990361923141637)) (node (node (lf 1368103) (lf 1130507970812559392) (lf 1368103) (lf 1368103)) (lf 8117504253868195217548) (lf 8523849841) (lf 8043555122140730982430)) (node (node (lf 8781505959783715618958) (lf 6936768483318561112078) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14430126278) (lf 3547567) (lf 7896134299634698403884)))) (node (node (node (node (lf 106501) (lf 9298239971626505338924) (lf 106501) (lf 106501)) (node (lf 12148170899) (lf 6493974571253223391252) (lf 12148170899) (lf 12148170899)) (lf 1810525) (lf 3260753)) (node (node (lf 12147925139) (lf 9371927874227233570870) (lf 12147925139) (lf 12147925139)) (node (lf 8389107741) (lf 855771896439357472) (lf 8389107741) (lf 8389107741)) (lf 614443) (lf 126450682527749)) (node (node (lf 52229017165839) (lf 9298140915524447191126) (lf 52229017165839) (lf 52229017165839)) (lf 13758931139) (lf 958515) (lf 1144008871808172060)) (node (node (lf 3154485291) (lf 6936642381429482881036) (lf 3154485291) (lf 3154485291)) (lf 62127843434569) (lf 3195157) (lf 8043699237328807100446))) (node (node (node (lf 1812045835) (lf 9298086850338686091310) (lf 1812045835) (lf 1812045835)) (node (lf 12685058197) (lf 5903651740395191353366) (lf 12685058197) (lf 12685058197)) (lf 52232909938719) (lf 3318163)) (node (node (lf 5972893719) (lf 9298122885732774887482) (lf 5972893719) (lf 5972893719)) (node (lf 4228341791) (lf 891809489551409200) (lf 4228341791) (lf 4228341791)) (lf 9224444023323630321834) (lf 1080962874132037637)) (node (node (lf 88521357582479) (lf 9372026973210245202010) (lf 88521357582479) (lf 88521357582479)) (lf 1035945575865442498) (lf 8523800631) (lf 1135009369000722460)) (node (node (lf 90673421238059478307651620) (lf 7010609501709550452748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1761491) (lf 3195173) (lf 9298140884738121613342))) (node (node (node (lf 9961448981879698046982) (lf 9371783757939645825076) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 855784546461073558) (lf 7010609507207108591638) (lf 855784546461073558) (lf 855784546461073558)) (lf 811075) (lf 3457387)) (node (node (lf 120409073868939) (lf 8855365009061525962828) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216672799) (lf 936856480941473860) (lf 69823216672799) (lf 69823216672799)) (lf 16980484325) (lf 1080981565829988357)) (node (node (lf 1351717) (lf 846758100450377748) (lf 1351717) (lf 1351717)) (lf 13893198019) (lf 114852565098911132447113276) (lf 1080983764853276700)) (node (node (lf 34637770711055) (lf 7674521152677973508110) (lf 34637770711055) (lf 34637770711055)) (lf 120960373522580) (lf 3408183) (lf 6862999537914772619308))) (node (node (node (lf 1712305) (lf 9371783759039157452854) (lf 1712305) (lf 1712305)) (node (lf 9224227823600260169882) (lf 738675007592628250) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108203214782563297027211302) (lf 3441021)) (node (node (lf 33537319477269) (lf 8486466157483194499150) (lf 33537319477269) (lf 33537319477269)) (lf 4228259873) (lf 16175194319) (lf 1135039055815114759)) (node (node (lf 30239724199971) (lf 846773493613166640) (lf 30239724199971) (lf 30239724199971)) (lf 8707854109071898083468) (lf 3162371) (lf 9297933719155262193694)) (node (node (lf 62125695688749) (lf 792711606051405838) (lf 62125695688749) (lf 62125695688749)) (lf 1549287205854838808) (lf 3260741) (lf 9298086849239174463532)))) (node (node (node (node (lf 122887) (lf 8855256906177794457646) (lf 122887) (lf 122887)) (node (lf 12550824099) (lf 7674593213570546450452) (lf 12550824099) (lf 12550824099)) (lf 68725718491165) (lf 3473751)) (node (node (lf 47830836371475) (lf 9371972910223507357750) (lf 47830836371475) (lf 47830836371475)) (node (lf 68723570745373) (lf 846766896207855652) (lf 68723570745373) (lf 68723570745373)) (lf 2056429) (lf 1134993975837704197)) (node (node (lf 52228882915351) (lf 8855473100950141190230) (lf 52228882915351) (lf 52228882915351)) (lf 56630687899719) (lf 811059) (lf 1135002771930857500)) (node (node (lf 11611234467) (lf 5903651734897633214476) (lf 11611234467) (lf 11611234467)) (lf 1513271052884082760) (lf 3375389) (lf 7896134291938117009438))) (node (node (node (lf 10403045515) (lf 9371909855430677545006) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 693636812295585814) (lf 1499191) (lf 1499191)) (lf 69825364418639) (lf 3424613)) (node (node (lf 1269787) (lf 9371927876426256826426) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 7674701321951836094524) (lf 8523341879) (lf 8523341879)) (lf 7584194637) (lf 1080966172666970117)) (node (node (lf 105014031999119) (lf 9372026978707803340900) (lf 105014031999119) (lf 105014031999119)) (lf 5973286981) (lf 1024123) (lf 1080976068271767580)) (node (node (lf 103915728511141) (lf 8117450174931155845132) (lf 103915728511141) (lf 103915728511141)) (lf 14698602707) (lf 3309863) (lf 9371972897029367824414))) (node (node (node (lf 11745353871) (lf 9371873829932193398836) (lf 11745353871) (lf 11745353871)) (node (lf 94905178124558541550665770) (lf 8117414151631694954518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1859779) (lf 3506545)) (node (node (lf 981886983952621706) (lf 9298122895628379537484) (lf 981886983952621706) (lf 981886983952621706)) (lf 140200551866551) (lf 16980484269) (lf 1035947767908483077)) (node (node (lf 125905692565667) (lf 1130491477735243802) (lf 125905692565667) (lf 125905692565667)) (lf 8043708269824413548682) (lf 139104999932092) (lf 1080990361923141660)) (node (node (lf 91277957943850287122137102) (lf 7010456380421731205134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 52232775721031) (lf 3359035) (lf 8855256905078282829868))) (node (node (node (lf 10134659219) (lf 9371864823832450269238) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 7674692296060883664922) (lf 4094124061) (lf 4094124061)) (lf 1892581) (lf 3359103)) (node (node (lf 51129237020685) (lf 8855419053356566134862) (lf 51129237020685) (lf 51129237020685)) (lf 499745) (lf 16040911023) (lf 1080950779503951900)) (node (node (lf 88859811120685952352403462) (lf 891816086956720188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232238784527) (lf 3547567) (lf 8486285987109820284958)) (node (node (lf 132503030849709) (lf 855762000834707470) (lf 132503030849709) (lf 132503030849709)) (lf 1794139) (lf 3260743) (lf 8855401020266358947884))))) (node (node (node (node (node (lf 1204363) (lf 9371927868729675431980) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 78071634526222) (lf 3691421747) (lf 3691421747)) (lf 104576584825607806998102042) (lf 3490125)) (node (node (lf 12013723795) (lf 8486466144289054965814) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860077) (lf 936833391197290522) (lf 68723570860077) (lf 68723570860077)) (lf 893027) (lf 3506559)) (node (node (lf 18144022454287) (lf 8855473096552094679118) (lf 18144022454287) (lf 18144022454287)) (lf 13624713411) (lf 7583965233) (lf 837764092583575580)) (node (node (lf 126455515504802) (lf 138001326522428) (lf 126455515504802) (lf 126455515504802)) (lf 114912858267791) (lf 3293449) (lf 6863008537417445982238))) (node (node (node (lf 204805) (lf 9371783754641110941742) (lf 204805) (lf 204805)) (node (lf 93091568025196665124454420) (lf 855765299369590804) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16980353243) (lf 3277145)) (node (node (lf 118209782210711) (lf 8855355991966666555450) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916332548268) (lf 882796792738512934) (lf 103916332548268) (lf 103916332548268)) (lf 1958091) (lf 1080958476085460997)) (node (node (lf 52228882882575) (lf 9372081014206750490710) (lf 52228882882575) (lf 52228882882575)) (lf 98531217821732469624815622) (lf 1728691) (lf 1135006070465789980)) (node (node (lf 12550758563) (lf 720652912501719052) (lf 12550758563) (lf 12550758563)) (lf 16174948557) (lf 3473695) (lf 9371873817837565493278))) (node (node (node (lf 9887797121270128132100) (lf 9298194936729743179822) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388647) (lf 720658410059857942) (lf 12282388647) (lf 12282388647)) (lf 1802448) (lf 3408231)) (node (node (lf 50031738740763) (lf 9371981919621785370682) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 8117459208518689669180) (lf 34638576148511) (lf 34638576148511)) (lf 8389501005) (lf 1135019264605519877)) (node (node (lf 1319071) (lf 9372081028500401651824) (lf 1319071) (lf 1319071)) (lf 6107553867) (lf 2089211) (lf 1080977167783411740)) (node (node (lf 8707709976289488486540) (lf 7010429358823966933006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832787653) (lf 3522861) (lf 9372026940224896368670))) (node (node (node (lf 1450127) (lf 9371972909123995729972) (lf 1450127) (lf 1450127)) (node (lf 105016045559963) (lf 855766398881218582) (lf 105016045559963) (lf 105016045559963)) (lf 13134604253569890156580) (lf 3539315)) (node (node (lf 15944730714125) (lf 9371972922318135263308) (lf 15944730714125) (lf 15944730714125)) (lf 140200551833775) (lf 8523735143) (lf 1080989262411497477)) (node (node (lf 125356406513826) (lf 137999044821018) (lf 125356406513826) (lf 125356406513826)) (lf 100344827939109294114947084) (lf 140204511707326) (lf 6420241643651337650206)) (node (node (lf 8781505959783715651750) (lf 7010483402019495477262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 103367511432038939215151174) (lf 3522875) (lf 9297996777246626889772)))) (node (node (node (node (lf 1597587) (lf 9371972904725949218860) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 5903651739295679725588) (lf 12282405043) (lf 12282405043)) (lf 1126020867820175514) (lf 3490127)) (node (node (lf 1220629) (lf 8412697182392592056374) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 6936768493214165762080) (lf 8389107765) (lf 8389107765)) (lf 909355) (lf 102258473926661)) (node (node (lf 34636831121431) (lf 9372026966613175435342) (lf 34636831121431) (lf 34636831121431)) (lf 8338874188302428700867) (lf 974965) (lf 1026915279751708700)) (node (node (lf 3288670247) (lf 5682263784414951669772) (lf 3288670247) (lf 3288670247)) (lf 1071971074416623758) (lf 3211535) (lf 8855274911780210950174))) (node (node (node (lf 9740205152083657146372) (lf 8043708253324154880046) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 12148170901) (lf 936830092662407188) (lf 12148170901) (lf 12148170901)) (lf 16980353229) (lf 3473755)) (node (node (lf 117659959279767) (lf 9298086856935755857978) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564735) (lf 7674692308155511570480) (lf 1564735) (lf 1564735)) (lf 2056395) (lf 1080959575597105157)) (node (node (lf 86441664369572614550798350) (lf 9298194960918998990938) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 126457663250626) (lf 7852564533) (lf 1135007169977434140)) (node (node (lf 33538393350157) (lf 747674510265991180) (lf 33538393350157) (lf 33538393350157)) (lf 6107619411) (lf 3244321) (lf 9298122870339612098590))) (node (node (node (lf 1171471) (lf 9372080992216517935150) (lf 1171471) (lf 1171471)) (node (lf 12282290327) (lf 792716003695263766) (lf 12282290327) (lf 12282290327)) (lf 14765654176) (lf 3359083)) (node (node (lf 120407194820747) (lf 7896134317226884448332) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216705567) (lf 936853182406590526) (lf 69823216705567) (lf 69823216705567)) (lf 16980517101) (lf 1135020364117164037)) (node (node (lf 12013838499) (lf 846754801915494414) (lf 12013838499) (lf 12013838499)) (lf 13758980291) (lf 8389566557) (lf 1080981565829988380)) (node (node (lf 26941189316623) (lf 6493929531958414721038) (lf 26941189316623) (lf 26941189316623)) (lf 14765670596) (lf 3424565) (lf 8855220876281263800364))) (node (node (node (lf 1712269) (lf 9372080995515052818484) (lf 1712269) (lf 1712269)) (node (lf 9224227824150620029082) (lf 6936696432321592819738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892455) (lf 3219847)) (node (node (lf 51129237069837) (lf 9372081008709192351820) (lf 51129237069837) (lf 51129237069837)) (lf 1144019321196298398) (lf 8523735087) (lf 1135033558256893957)) (node (node (lf 25841275035683) (lf 137999447474208) (lf 25841275035683) (lf 25841275035683)) (lf 8707800064226900869260) (lf 1040509) (lf 8412490003615593103390)) (node (node (lf 8781505959233624260750) (lf 7010555459613533536270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14430126230) (lf 3178821) (lf 8412643133699505373228)))) (node (node (node (node (lf 172037) (lf 9372026947921477763116) (lf 172037) (lf 172037)) (node (lf 12550856883) (lf 6936696429023057936404) (lf 12550856883) (lf 12550856883)) (lf 68725718605901) (lf 3342673)) (node (node (lf 12080816274) (lf 8486529194683838267446) (lf 12080816274) (lf 12080816274)) (node (lf 33538661785629) (lf 891800693458386976) (lf 33538661785629) (lf 33538661785629)) (lf 109412288176133264657432618) (lf 131948911755269)) (node (node (lf 52231030448159) (lf 9371927891819419615318) (lf 52231030448159) (lf 52231030448159)) (lf 15369609413) (lf 974947) (lf 810743593928343580)) (node (node (lf 3959791659) (lf 666609716973174796) (lf 3959791659) (lf 3959791659)) (lf 1513254010252525640) (lf 3162391) (lf 8486421095098641645598))) (node (node (node (lf 1812062219) (lf 9371873826633658515502) (lf 1812062219) (lf 1812062219)) (node (lf 12148056213) (lf 6936669408524805292054) (lf 12148056213) (lf 12148056213)) (lf 69825364451407) (lf 3514795)) (node (node (lf 2214797333) (lf 9371909862027747311674) (lf 2214797333) (lf 2214797333)) (node (lf 8523341883) (lf 936845485825196080) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 1135006070465789957)) (node (node (lf 105014166282391) (lf 9372081016405773746266) (lf 105014166282391) (lf 105014166282391)) (lf 4899528773) (lf 7986798679) (lf 1144016568389681180)) (node (node (lf 90673421238059478307651596) (lf 846753702068322316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1794259) (lf 3162407) (lf 9371927861033094037534))) (node (node (node (lf 9961593097067773902854) (lf 9298077846437966217268) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1499317) (lf 7305757412386998288406) (lf 1499317) (lf 1499317)) (lf 811043) (lf 3285391)) (node (node (lf 837756402512576650) (lf 9298086866831360507980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216607263) (lf 936857580453101638) (lf 69823216607263) (lf 69823216607263)) (lf 15906676941) (lf 1135024762163740677)) (node (node (lf 55528894341157) (lf 1130488178931875862) (lf 55528894341157) (lf 55528894341157)) (lf 14698537163) (lf 139104127525053) (lf 1135026961187029020)) (node (node (lf 91276186993368266130636814) (lf 8117243010447808053262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 14765555860) (lf 3424567) (lf 8855247897879028072492))) (node (node (node (lf 1204243) (lf 8412634131997808754742) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 6936768489915630878746) (lf 1548349) (lf 1548349)) (lf 15503777959) (lf 3473789)) (node (node (lf 33537319477261) (lf 8855401038958056620110) (lf 33537319477261) (lf 33537319477261)) (lf 516145) (lf 16175194287) (lf 1144046255204073477)) (node (node (lf 56628003266595) (lf 1130506872374657072) (lf 56628003266595) (lf 56628003266595)) (lf 1695823) (lf 3195139) (lf 9371720695450234617886)) (node (node (lf 7583703087) (lf 7010609502809062080526) (lf 7583703087) (lf 7583703087)) (lf 189121973370904) (lf 3293509) (lf 9371873825534146887724)))) (node (node (node (node (lf 188423) (lf 9297978763947629002798) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 6936768486617095995412) (lf 12550824083) (lf 12550824083)) (lf 1810651) (lf 3490135)) (node (node (lf 47832447049751) (lf 8855473083357955145782) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399665325) (lf 8117459195324550135844) (lf 103916399665325) (lf 103916399665325)) (lf 1941707) (lf 918828887084204037)) (node (node (lf 34636696870927) (lf 9298194958719975735382) (lf 34636696870927) (lf 34636696870927)) (lf 47834057990211) (lf 679987) (lf 1144009971319816220)) (node (node (lf 12550774955) (lf 6936669403027247153164) (lf 12550774955) (lf 12550774955)) (lf 14027448525) (lf 3473693) (lf 8043708244528061857822))) (node (node (node (lf 11476885643) (lf 8855419035764380090414) (lf 11476885643) (lf 11476885643)) (node (lf 11437512784544503578662) (lf 6493974572352735019030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 52232641437727) (lf 3457381)) (node (node (lf 32437673631771) (lf 9298185936127558189114) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 855787289199493180) (lf 4228243487) (lf 4228243487)) (lf 7584194605) (lf 1135009369000722437)) (node (node (lf 1318945) (lf 9372081021903331885156) (lf 1318945) (lf 1318945)) (lf 5973352521) (lf 1040507) (lf 1135019264605519900)) (node (node (lf 103915460010125) (lf 8117459182130410602508) (lf 103915460010125) (lf 103915460010125)) (lf 14430134467) (lf 3375405) (lf 8855473070163815612446))) (node (node (node (lf 113811198828687) (lf 9298122882434240004148) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124558541550665754) (lf 846759199626461206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1859747) (lf 3359091)) (node (node (lf 18143888236565) (lf 9371909871923351961676) (lf 18143888236565) (lf 18143888236565)) (lf 105015911243935) (lf 15906480301) (lf 1080983764853276677)) (node (node (lf 125906229436579) (lf 1130494776270176282) (lf 125906229436579) (lf 125906229436579)) (lf 44535388872717) (lf 1139548160517701820) (lf 1135033558256893980)) (node (node (lf 91277957943849737030778894) (lf 8117261024846317568014) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 52232775720983) (lf 3391803) (lf 9297978762848117375020))) (node (node (node (lf 10403094675) (lf 8855364996966898057270) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 846761398649716762) (lf 8389107771) (lf 8389107771)) (lf 1974503) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 9298140911126400680014) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 401441) (lf 17114718415) (lf 1134993975837704220)) (node (node (lf 100617059360931) (lf 936852083230507068) (lf 100617059360931) (lf 100617059360931)) (lf 52232104501263) (lf 3383707) (lf 8855220868584682405918)) (node (node (lf 16174686383) (lf 7305793436785970806798) (lf 16174686383) (lf 16174686383)) (lf 104576584825608357357961290) (lf 3342663) (lf 9298122878036193493036))))) (node (node (node (node (node (lf 1335435) (lf 8486529189186280128556) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 990869989656068110) (lf 3959857203) (lf 3959857203)) (lf 121510733439131) (lf 3539277)) (node (node (lf 14161207443) (lf 8855401025763917086774) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 84668704292890) (lf 68723570860061) (lf 68723570860061)) (lf 893003) (lf 3539327)) (node (node (lf 34636831121435) (lf 9298194954321929224270) (lf 34636831121435) (lf 34636831121435)) (lf 13624729795) (lf 13577312605488510795824) (lf 918828887084204060)) (node (node (lf 126456052375714) (lf 138001460740158) (lf 126456052375714) (lf 126456052375714)) (lf 936862535504150670) (lf 3326217) (lf 8412535039611866890270))) (node (node (node (lf 335897) (lf 9298077843139431333934) (lf 335897) (lf 335897)) (node (lf 11363716799950764670996) (lf 8117450179329202356244) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1810637) (lf 3359067)) (node (node (lf 100066162565266) (lf 9298077849736501100602) (lf 100066162565266) (lf 100066162565266)) (node (lf 138551150198964) (lf 891803991993270310) (lf 138551150198964) (lf 138551150198964)) (lf 1958059) (lf 1135001672419213317)) (node (node (lf 52231030431767) (lf 8855464095949909688410) (lf 52231030431767) (lf 52231030431767)) (lf 127007486173379) (lf 137454121795762) (lf 1144013269854748700)) (node (node (lf 12550758539) (lf 6936714439023520940044) (lf 12550758539) (lf 12550758539)) (lf 1712333) (lf 3490079) (lf 8043744273325080887326))) (node (node (node (lf 112711552835723) (lf 9371981913024715604014) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388631) (lf 6936768487716607623190) (lf 12282388631) (lf 12282388631)) (lf 1802400) (lf 3424615)) (node (node (lf 102815008776339) (lf 9298239979323086733370) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705591) (lf 891816086621175868) (lf 69823216705591) (lf 69823216705591)) (lf 8389500973) (lf 1026933971449659397)) (node (node (lf 3422871587) (lf 138001326563388) (lf 3422871587) (lf 3422871587)) (lf 6107521091) (lf 2056411) (lf 1135020364117164060)) (node (node (lf 8707709974640019669132) (lf 666610816484802574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832787605) (lf 3408175) (lf 9372080983420424912926))) (node (node (node (lf 1712271) (lf 9371981916323250487348) (lf 1712271) (lf 1712271)) (node (lf 103916399648923) (lf 891795195900248086) (lf 103916399648923) (lf 103916399648923)) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 33537051025429) (lf 9298194953222417596492) (lf 33537051025429) (lf 33537051025429)) (lf 140200551833759) (lf 7449927759) (lf 1135032458745249797)) (node (node (lf 1026919682631049378) (lf 846764697520144416) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 100344827939107644646129676) (lf 17114808510) (lf 6862963501421172195358)) (node (node (lf 8781442908838841073806) (lf 720654012013346830) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 103367511432038389123694614) (lf 3350935) (lf 9371783753541599313964)))) (node (node (node (node (lf 1597603) (lf 8855473077860397006892) (lf 1597603) (lf 1597603)) (node (lf 12550840499) (lf 6936669407425293664276) (lf 12550840499) (lf 12550840499)) (lf 9224362949183415074970) (lf 3178833)) (node (node (lf 10182728842672787832836) (lf 8855419040162426601526) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 792721501656055840) (lf 4094009373) (lf 4094009373)) (lf 811083) (lf 112155286536197)) (node (node (lf 52229017165847) (lf 9372081009808703979598) (lf 52229017165847) (lf 52229017165847)) (lf 1613893) (lf 958563) (lf 1080958476085461020)) (node (node (lf 3288670245) (lf 5903624713299868942348) (lf 3288670245) (lf 3288670245)) (lf 1712209) (lf 3244303) (lf 9297996769550045495326))) (node (node (node (lf 1138699) (lf 8486430111093989425198) (lf 1138699) (lf 1138699)) (node (lf 103915996995733) (lf 81370169409556) (lf 103915996995733) (lf 103915996995733)) (lf 52232909938767) (lf 3490139)) (node (node (lf 963870386419851410) (lf 9371873833230728282170) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341815) (lf 846773493277622320) (lf 4228341815) (lf 4228341815)) (lf 2056363) (lf 1135002771930857477)) (node (node (lf 88521357615255) (lf 9371981937213971415130) (lf 88521357615255) (lf 88521357615255)) (lf 126458200121538) (lf 8523800679) (lf 1144014369366392860)) (node (node (lf 33538124849165) (lf 6936768482219049484300) (lf 33538124849165) (lf 33538124849165)) (lf 6107586627) (lf 3277089) (lf 9371909846634584522782))) (node (node (node (lf 25840603750411) (lf 9297978767246163886132) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642841239) (lf 8117360108436166410262) (lf 105015642841239) (lf 105015642841239)) (lf 827491) (lf 3391851)) (node (node (lf 120409073901723) (lf 8043708269816829296716) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307647519) (lf 7674737355146901635140) (lf 34638307647519) (lf 34638307647519)) (lf 16175177933) (lf 1144027563506122757)) (node (node (lf 12013854883) (lf 1130507969604599822) (lf 12013854883) (lf 12013854883)) (lf 14698520779) (lf 8389566525) (lf 1135024762163740700)) (node (node (lf 34637904994319) (lf 6936651389728249266190) (lf 34637904994319) (lf 34637904994319)) (lf 14765670548) (lf 3473717) (lf 9297942734051098345516))) (node (node (node (lf 1450145) (lf 8855274924974350483510) (lf 1450145) (lf 1450145)) (node (lf 9224227824150619963546) (lf 7010483408616565243930) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13208400242012121219142) (lf 3375485)) (node (node (lf 51131384569883) (lf 8043744299713359953998) (lf 51131384569883) (lf 51131384569883)) (lf 1144019321196232862) (lf 7449731119) (lf 1144040757645852677)) (node (node (lf 30239724216359) (lf 846766896543399972) (lf 30239724216359) (lf 30239724216359)) (lf 8707854109071898132620) (lf 1040497) (lf 8486276979910565527582)) (node (node (lf 1450033) (lf 7674638246268285353998) (lf 1450033) (lf 1450033)) (lf 14430027926) (lf 3195205) (lf 8486430109994477797420)))) (node (node (node (node (lf 303109) (lf 9372080991117006307372) (lf 303109) (lf 303109)) (node (lf 12282388643) (lf 720657310548230164) (lf 12282388643) (lf 12282388643)) (lf 51133398229021) (lf 3408215)) (node (node (lf 1237015) (lf 8855464076158700388406) (lf 1237015) (lf 1237015)) (node (lf 68723570810925) (lf 87967239176224) (lf 68723570810925) (lf 68723570810925)) (lf 1958125) (lf 139646432673797)) (node (node (lf 17044242358287) (lf 9298185951520720978006) (lf 17044242358287) (lf 17044242358287)) (lf 125358017388738) (lf 974931) (lf 1026916379263352860)) (node (node (lf 3959808043) (lf 7010438364923710062604) (lf 3959808043) (lf 3959808043)) (lf 1513271052884099148) (lf 3211543) (lf 9298077834343338311710))) (node (node (node (lf 10403029131) (lf 8855401021365870575662) (lf 10403029131) (lf 10403029131)) (node (lf 103915996881045) (lf 7010456384819777716246) (lf 103915996881045) (lf 103915996881045)) (lf 52232909873183) (lf 3375461)) (node (node (lf 5972893717) (lf 8855419042361449857082) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 7231979464182001549372) (lf 4228309039) (lf 4228309039)) (lf 7584194661) (lf 1035927976698888197)) (node (node (lf 87421577519247) (lf 9371981942711529554020) (lf 87421577519247) (lf 87421577519247)) (lf 5973286983) (lf 7986798647) (lf 927853678659469340)) (node (node (lf 90673421238057828838834188) (lf 855760900920426508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1728707) (lf 3211559) (lf 8486529181489698734110))) (node (node (node (lf 9961593105863866925062) (lf 7896134304032744914996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1491124) (lf 7674692293861860409366) (lf 1491124) (lf 1491124)) (lf 1876195) (lf 3457393)) (node (node (lf 981871590588432522) (lf 9371873843126332932172) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911309487) (lf 108857960104006) (lf 105015911309487) (lf 105015911309487)) (lf 15906676909) (lf 1135024762163740679)) (node (node (lf 88255274414891845003001860) (lf 846759199962005526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14698504387) (lf 139105000063196) (lf 1144034160575987740)) (node (node (lf 91277957943850287122169894) (lf 675618015739559950) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1761367) (lf 3473719) (lf 9297969755648862617644))) (node (node (node (lf 1543675923) (lf 8855355989767643299894) (lf 1543675923) (lf 1543675923)) (node (lf 4094124085) (lf 792718203121172506) (lf 4094124085) (lf 4094124085)) (lf 1071983720075411622) (lf 3506557)) (node (node (lf 51129505521677) (lf 9298122896727891165262) (lf 51129505521677) (lf 51129505521677)) (lf 516129) (lf 17114718439) (lf 1144046255204073479)) (node (node (lf 56628540203047) (lf 855787289937690684) (lf 56628540203047) (lf 56628540203047)) (lf 52232238784583) (lf 3416479) (lf 6862972508620426952734)) (node (node (lf 62125695672361) (lf 7674692289463813898254) (lf 62125695672361) (lf 62125695672361)) (lf 1549287205854838808) (lf 3342661) (lf 8043744281021662281772)))) (node (node (node (node (lf 319495) (lf 9371765740242601426990) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 792714904586289172) (lf 1482805) (lf 1482805)) (lf 14832853197) (lf 3178841)) (node (node (lf 84023517438318590189256710) (lf 9298239977124063477814) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 139100906021045) (lf 792724800190939174) (lf 139100906021045) (lf 139100906021045)) (lf 1941675) (lf 927836086473162757)) (node (node (lf 52228882915343) (lf 9371981935014948159574) (lf 52228882915343) (lf 52228882915343)) (lf 56630687883331) (lf 111830139851395718072385586) (lf 837768490630152220)) (node (node (lf 11745452195) (lf 693631314737446924) (lf 11745452195) (lf 11745452195)) (lf 16174948559) (lf 3490077) (lf 8486430102297896402974))) (node (node (node (lf 13624369291) (lf 9298140893534214635566) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544503578646) (lf 6936696430122569564182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825364418591) (lf 3506533)) (node (node (lf 50029859676187) (lf 9371972912422530613306) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 855787289602146364) (lf 8523341871) (lf 8523341871)) (lf 8389501029) (lf 1026932871938015237)) (node (node (lf 2214846493) (lf 9298240003512342544486) (lf 2214846493) (lf 2214846493)) (lf 1663051) (lf 1007707) (lf 1144026463994478620)) (node (node (lf 6936768500368374268044) (lf 936825694615896076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14430134419) (lf 3440941) (lf 9298194927933650157598))) (node (node (node (lf 927837191354310794) (lf 9371909858729212428340) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 94905178124558541550600218) (lf 7305766419586253045782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1876069) (lf 3391859)) (node (node (lf 18143888236557) (lf 8855419052257054507084) (lf 18143888236557) (lf 18143888236557)) (lf 140200551866543) (lf 8523751535) (lf 1135026961187028997)) (node (node (lf 125906229502117) (lf 846761398985261082) (lf 125906229502117) (lf 125906229502117)) (lf 51132727140365) (lf 2089087) (lf 1135039055815114780)) (node (node (lf 105015240155307) (lf 693632414249074702) (lf 105015240155307) (lf 105015240155307)) (lf 65426915254343) (lf 3440955) (lf 9371765739143089799212))) (node (node (node (lf 12013707411) (lf 9298086854736732602422) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504365) (lf 855768597904474138) (lf 33539064504365) (lf 33539064504365)) (lf 1974501) (lf 3408255)) (node (node (lf 85837127663780156267462668) (lf 9371927887421373104206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1441185969645944864) (lf 17114718383) (lf 1144001175226662940)) (node (node (lf 127005338427555) (lf 103360737509436) (lf 127005338427555) (lf 127005338427555)) (lf 100949364644900102929465414) (lf 3178761) (lf 9297942726354516951070)) (node (node (lf 16174686381) (lf 7674728318260832927758) (lf 16174686381) (lf 16174686381)) (lf 104576584825608357357961242) (lf 3375437) (lf 9371909854331165917228))))))
set_option maxRecDepth 524288 in
private def p16946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173633485cc8bef19a431d45e78bce17da30ac5e70c2917f62f385fc8b7718cc2dd40038cda000a2f7c66d0bdd15ce33585728b6b19ac2da451f8cca147a2c3c6630a3d161632e851e892b194424a402d8b0e00b22bfc585005915d62bf802c800715d40014af9859613b429e80c3032e2be22f2c5e50bd62dde34385608c5319fc33886290809096e2a0825a84c71504131425d8a820972130c54104c1154e29d85528ac314f42b044018a7e1002202c53f08090ff629f83fc87ff14fc1ff44038a7e100a230c44f08c11196227846488c7113c2314467889e119a0ffc4d103fd2dbe0cc8b8a964b150c5bb4b238a8a2dba2aec5430ab92b962a38ae48ad3151c59245678a922c8a2adc5450acd11762a28568881b151c206440b8a8e102a139c54904e510462a384108813151c204445b8a86156a0a8c45d02a10c3622d830c88ef116423b426b8a9209aa136c54904d909be2a4826e84e31524138446b88ae11aa2acc5430ab1155e2a18556874714ec1d1440f8a8e103a2b1c49b092e158a5e5c56d11412dae028843d16d515ce2b98002979315142b147cf979207d40fc87ce979321240f8881286130cbc22d83090a4d0ef61de83bf0021023e05b8019011d2f1e2728470978b130c0aa81b2874714fc29e893483ff07fc1d14bc38a5e14c448e4bc187de0fb4184832c977f0ecc1e84bbd878a149a5ddc3b50a4d2ee60058083030a094a515ca2d138e0de45154bb793f62b341bc8aca976b277c4e380e513150e8e27983a30a152ece22884e90a6e05dc23845c18cb2170259cc19716712ec60bb8ba895d3065c5744baf875a10c41ff460b8cb2182a4d1c99d13460394536499d81ba03c44ce4bab82aa2eaa31ec2210b9f18f432c85ce975b065413c8b38975714b422784c303e2064c1448461036618ec33485be9753081411e4ba7894e142a5d2c5cb0bc12bfe57f851e8b9313a429b81770b92076a323c6470cd218225d1c6590c792e86272846e8b030c0c18b4399873216040164b9f8c7619a433945958c3e19ac2ca4b9d8c9218b232fc6710cbe147a047cb9d011e18842c9c66d0b252e7619d83f88bab19a42ea47d785160a3c3eb4b9b8a5a198633486610a3d188e33386228b5716ac2c5c66b0b152e6631186670b592e3e5cc8b8f12252e66218843b11f92e5e15a82bb10e116263368588972b128c5c88b8c972701bc2254b9180de25d6039844a92d325d417e89688b2f00742cb809e8c5f0fe42c1c02d0b0618922c0c5810cce184206dc53108620eb41ff862f0c6a178c342825f091a158206cc0db000a03625c7c43511ed2e361d4850a971707ec5c4c4f503d12e1e12f8b8308092e1604180a8970717942f58630848314e41204b358a8e2cd2599c5431665186633486188c1b18d43064b818bd617925bfc5d70c9319643244b3d892a2cf42f04b7d95f619ba59cc541055e2ce25bdc2b315c12d0e2288b42848302741204b79864211ba5bbc4cd0ab12dd61a58368881f0d3c1da8423081d2dce2c1802c96e313d428546538ca612525b7c4f10ac52db6210855a96d70c8450143518a92149410d821d06a210425b4c1a109652d9e18a836896cb0ecc1f64b638a4a0f3a5b0c54905be13fc2b446278cfa189a5afc549034e034c1384b5d810602ba59dc549042a2cea5adc549042a0b641364b59876e0ee40084b578a920b842b4464d8a920b842b3447388a211ca2b2c2e50ac915f62be864d09292d562a984950cde19f432645798af218ba5a9c6710c512d461ac835186ae00421a6c351069a00422bbc5770c512d3e00680d6861700fc185808b00212d365a286809697116c22e80108c071964301455d885615725a4c4bd07220d040218364963b137458e4b47834207a25a0c53d1681172623885c9168b19a4323464f8c9e12525a1c32108e52d060c982bf03e22cb62b08b2d03ad2cfe24a862d167b19643294b3b85b209aa57ccaf90ac12ce6104825a966f065c1048262966b10942ab4b338852155a598c3fd06ca189c33e85fe965f189c33e866e8b9719642e54b2d8b9619643414b2b80be00140544b29830613ec0c345838caa160a593c303065905260a48164964b0eec2054081810201fc2934b23841e09aa590c21901292c7e0a48162963b15240ce84b2963713e41a584b296330bac27f82ec962f01f404a4b15833213741a784b29627003c1974b1181160ed406b4b0f8a8a149a586c07d046a02522d9c66d0b652c2e0a481868bbb177433885a2961314ec2ed840104ba189c289857d0cde154a2edc53b0bb6178c2be85790cde18bc1ff84010a22121c2a94b07859201440964b058a86134c2ac4b038a7a14cc169856096032c042a9866f0afa176c32e825b0922147a580c4850912147c12d8aff8cc219a42ef4afd883a111a1aac3b5083a151c1aa40c9819203340084afb8cfa176a09bc13704a515de2bb867e95b72b6c2084aeb89922baa57ccaef04bd17a605283ec8abb13642ae457b8af617a257bc0c504c52bd604e812a95e7151c1dd835586aa1022573c54715cd2bc622b831508d52bbe33f8aed8ce21772575c043036d2ba6103825a95cf0d54572c3bb08212b8e24a867f0c9f19c43274ae18a7e031412f467b8cfa19ea56fc03700952b76147804301f92b6e1e083c300210cce22c84fb030211da183c3070665) (ReplayFast.packedGroup 6 0x142628484808b2b18ec2f08260813f165404f4c0d80f602522f9c4db166516662f985989537124c201425d8c622e0412e40a184ae08ec2ca80a08b07160c1f945f1892e127c0f444238be218921f4c22d07a70fa429341a5843606941354313881e108c107852506262c5c1e9471d936a2a6c0d58aae86a314941a84719896206940d3866a8e2b0eb4202408d8e2a1c640468b230e392eee14f855896af0ecc293471b97761054606408d811a15b438d466988a219a227ec4fd16ad1c562b8871486a310441ac835098cf0eec1f54c6589ae071258dc03704dd1c5e22c8b1a8e2b023438d4701842a09aa2e8c4cd1665134e2be85bc861f05145f2408d978e150c2148b3308b6126425a84db09a609d4380871718ce1c540aa808d044b0f341ea83b90129023638b8c65061e31a423383cf0c8202342e882250406149a633c45b18ce31a411983ce98cb319438b85290a5a1c6c38a854308522f1c599822f88b612646338c69045e0f3a634c3b7062d319e11983d498cb31945e7871a98cb15c423f871898c71514630c20d0a4d196e302865a98bf065412d4b75873a2dd262ec2d315e9316e11b83d486d313541b48c5980da0dc262bc0cf081d315618a83d2849f093c2934c53815617f604380850a4d17661a585010bb116462fe859098a313ec0f2409180ee02421b9c47709010dae1b9849d06d5313e10d81a504e10e3624f84b106dd0e1e1c3838c97af0d3c5eb42e989fe0ba422e4c4d892e12941b745d989ba1762625c0b700ee0f840504c498112149a117c22f0a4d311e1238526807b00f406b4c45840a08821ccc33d0731310e1dd83ec9883065c0ec4c3f84ee0a2414587048ff312fc26387f8987b0b240cb8b070bba097a60dc549183530ce10a8c32987700dc06b4c3985aa30de2768560985b0ae46164c3589fa308260fc21505b6307c6104c3385ae06841394c3186860d9a2cac59507ed30be313859a985b027429c8c249857136c150c2a10ab130a60c08252984f15b43b0466d8cda061400380d6984b081411f4c23857a064c6004c2185b6117260fc4a704e530760cb8ada98370854293499d89da267260cc1550a5a118260bc49304c5159627f8564982b0b240cb8662982706640f445d9833212ca27bc4f708ed147e2ec851e97f30a1c0618bf8980f14ac2638c068b9301442e440db8186036a565c52b159530462758b02981f13142a941b3898e0a6c0d94c0d898a2cba605c17703ad302629b817717662dfe5bf823c980f0a5c2a94c05841e09b2601c2c511912cc62778b3091a70d141a188d29803014427781d88b0b16143374bff896207125fec34500a213bc1c04bfb841209725fcc5db04b92fde0968bf58b5218c23eac7d505320a5440947d590d20a6c3ea4bf387660f3a5f8c0bd04b92fbe13280d897db09e40ca825e97d714042594be9833a09aa5f3c20f0a4d2f6613881a105e12f2e0ce8566975f06940d38b5897170d3c5d7403b80762d5644f8b2d88522f6a01dc03b17962cae27b8bc896230ed41e64ae786060caa040c081045a0252565c2990aa52a56269855690ef06840f6478980a2280a02fc34116a900ee01d878900be2cb4443405f8f122f8c57b88a10872223c1dd8b8b15cd00ee44e878900be221c01d88a110ee2c442b6889f09ca14d45ec4877913a017c01d88a109ca221c29a878910fa0cc4190856d113e0b042b08acb0d061a0433f82ed0c1618645a98b3310ee12744478667084209942064877875a0d141c183e7022e21da01dc887113a1e2457b8bd310fa0cc440d832100a2280c59580630076299c54a81031505017e5f18af700be22825f2c3a108952f8e5e080a716f20034196461d868a0eb4322864b16a6183430e84050706045c1f34be1834209aa02fc56d113e2f3c240403b8076017a5efc08101292cbe59785528b1b000c2c64b6789aa2d9a43bc3ad080a19441a1841310ee2f7626c855697b71114038844697b30b041d685610cfe2d4c59984d910ee0d0c1fe84170e552f5e2118bd5876a10225e9c4ff17912f461038262979f134c5994bcd8c1618b25e3c4d9085a155a5ddc3ad082a2ee61a183fc975f107c2044b558a76065c1438b5497430d141fe4b8b87da2e1e04180a696f30fbc1f583bf014d2db61dd8408968312fc2a94b37832e098a598c1930c750e1e2528386965b10f4219887d16230d544474b0186060cba57bc4fd17912ba604c809b0ae615d256dc541170d267629e8b2c8cfb14fc59846718a762c02336c2191771036e2a080da8cd7151c56d45c988a21722334c53516f1199e2a38b6c8ccb13b45a046638a822bda32ec451178d19662a38bba8acb15142b2465781e6267232ac54115d1194e2288ba08ca314f45d7464385862cda31cc0371621097e2a0825e88df11442374157802e055a188c01906210116009804481430074050409f803a027a048c0150121014e00d805280af006c02b40558036015202cc01b00b105e600f817882f7007c0bd432580420c92191c021064511c622884708c6b19c431c45858cfa1612309c67d0c8517ce32a85f28bf7195430945f18caa17ea2f5c6670be116e633385b88bb317ac2ec45d18bd617422e2c5eb0b8916a62f585a88b4317ac2d0461d8c6a1872302c6350c09169e31a85a68b3f18d42cf463b8cb2194a319c6590cad)) (q (ReplayFast.packedGroup 6 0xb0439a40538062014a688cbaf04e5309e613875e92eb0bdc17e8ab1027a25d2687c13d089534362fe80a69a170d0c264804306ca0ce46184d09843a09ca191c29f08b50a5e19b83228443301c14b8155044219ca5f5c1a117d5341e1d6842f17412e6620e8b989863105c6184c5b95e20c5462d4d05885e1c6a678c4cf1a092da62a48b68836b0a3c0da4ca784fa329a668c53119e1306622b8be6895712ac668422b898630620a6c14d0455028605980a08b0b14ac2c2463d898630640aa863c8bbf08242ef8b388ac710842b185569a0b0e942854bf184120b145f84a9b858a2a6a681c4d103f62e3212dc19704b5340613d827d0ec52fee13d8bfa982f2bb45a98c1699ff241c23c890a813f02cc04f4c17982e101267ec0bd0f613376679843519b9304e2808c1299f710fc48941e5833213d40fd81e499f32e0434385e30af20eb421885610916101267bcb2707a12fee0618bfa884b10945cc4cf58186173e20b85ce8cc3030c3304cf389d610d42b04cf189d610ec2b04ced89da33b2677c19903cd33b6275883299570e942244c65833a3192572cae517912a6e104853f018a0a0c6558a9a96fb2df42a942218b9a08822efc1770bbe175411e461b80160352239c4730c352bfe0cb8cec95372a6c13144918926123c57f866285070b1410480c50921084e1418195097a084a676c4ef068215f2662c345198933ae25381c499d30e3c1c041c389a2070a10cc4d10389085e10b82188547136c1518558996f02f465b4ae5894a2b92673c55b16322f22672c4cd0aad302e0c981f11815338e33d85bc842308445724ce1808626ca611c1f11845337e17181c0962b151c27a8b1499bb15dc5d04b6989ea2da2022c0310089321e27a8c8699b70b9c2ad4cd985b6156a5ddc4d917752b6e0618ada987b02f461e4c49989209ca64cc2e1019e32624cdc0f9133531be16f8be08b2f31bc5234003800602c42cb4cd785621e0266ac45109ce0d1431d4cd389ea0bc2668cc93199f032c0638b4a836b064c0f881b4999b11ec49d4211842212a42934c49833a0aaa109cc4904c108461088212999731e42934cc9818a02f43ab426f84e609bc10782aa86db13541b64cc7827e2bd2503c117140d017e26284ef00bd3316277863a998712c40e14cc186860d9265fc21504e532f602a8cbb8b56050a644c4511911103610b840c86c30e441b04cb9818632da614c2e3185132de158819704bd32d6324866899670abc5fd4cb18776149a10cc219002132be249825e995b189c2014cab8bbe1986201848f0cc132a606187b4991314d4330419b8422066a248c5410c5618c43308b810922098a30ec3210c3a19a20cdc19b1911326e1a58c9a82ff03141a28ada82a3067c0bf8150994f09ec13c8710801b002400680d4994b0d2c1b7477f994a1e3c158877e994b0acc15e88229893146c31d41b5808613240da4a3f827e014421b812c93c7278c51f81251521020e0418c4899471f0c0fa877e939f328c52e8113139d328e087810b13f132860ce820f053a09c25e5c29d1795327e1a28404993b044c4e64c9b873a0e2a3b9c28f0ee51c660d0826e86a31c641a88270993309cc253845c87eb14dc0bb83f48b9f0d0c20142278b9e089a5bac4d916e9312e16b8c4a969f00245a74bd997b209b230ac2dd19150e56016861507291f4664c87d1102910462528410963f2c7c64b4c518302314264cc1f903e2212a3e8c1f50fa1325e0f2806503d932560b0846a88e719242394c93842a0b641394c9183420b741394c8f89a2142a646c5cb0bad322e0d0856696a301ec054440d833e05f40a8440b897e14a423042138a4a084c5a884108787102c20683c306b200421e0c3c106ae1022644c15902a1313e58d8c4e8b2b15042ca4c83851207c40c98bc4984330842538c82838313d40cc81fb09a207940a481c0990f066426884b2990b0cac1994ad989da11040288ad90ac1317e1dd8b8a9637001c00580d6934f07cc0c984d30369012e0218295134d00e6025803916350a06103828117e13176103827f18bd19b6336818895d30074574439981720e6230ec4370c3919f61a1867c87ef0cdc1fb4599866e1662608c43f18b92fe620c8bf88cd3139c3344b958882304232ec52f0cb9194e29786528c871504321449b89362e52641c2db0e0131e61098c7897fb10dc5fe4c81886a100263fc5770ac10fde059830107c20fda1fac65f0ba608f21f8c3f100520fd2211c33d0ae90f261e4852686470f6c191842307e50c8e1ed8377064531f623a832c98f712741c54c79842200425f3c54917cd31de246864908dd0d861a083608b0b2b2c102858483d707ac3d787a5085e1ed20f5c1eb11f210dc48a41eb887a10cc47f41e383d6129c0f141d989c6076263ac43d00a231ce4eb8a0507c2280a62ecc5d0b521a1c5814c4b842a2f8256cc12d0b4e1a1256bca0515b20de456b4c498496029a578c4d515e116be0928aae87ef0c442f7862107ed07265b985af028506fe0df849f0391022e0458c488b330c04625859906212e160978b8498e300c402a4c6f824a27aa636c5fd015131ae121852697330ed4205422b845605924c6c37b0226015232ac37900a909de214845a837309dc1588654836306c424481b88caf050c5cc83f281c3195c4c680e11325071e0e0806b038d) (ReplayFast.packedGroup 6 0x166c3578bd30b3b15bc37c459b857207d42e442d185a232d22aec43f16050d9e0098019068610541b3442d874e1132150c0170032118a07fcd490dda03fc36d82a10dde1084672856f0dd50a8607f86db1a92158c37640ff9a921bb407f8693082e2f1c36040ff81fe1a4a130c017003214b423340ff81fe098414786a284c3352437680ff05460a2c35840ff802600542168489090e0a8446080c301fe166c3138afb0806147413042a1885a0a8435184c90aba1b02150c42d096a352415086ec885b10b42888d490dda004c00c855d0d820d0c1b385ff0c0e189c2e2840319ea02ec460859d0d6214b45e786e28b3b35243768017053e328410786a304e20644575455d9a922f1c37644fd8026006400a831515e226ec51381bd046e32540058094885b35243768013002e006400a84fd01fe16745d1860308ce30c437186c10aba10b418a8af1144e2a0411b8b1689fb02fc061869911821aac36486b709fa1bba35bcd490dda15bc2e886ea8d5702ec05f8699018623046a586ef17761adc6198c490d561b44622c2bf075a14c466e4bbb8a6635243768013002e006415d8cf30d061a0430185cd186231143608bbb0d61352e06188c1017e193434c4d499a9215c43754d498ada2c8c3774d0b802e0064678c52908cd2cd609a8b3499a715242a380d8998f13b43284cb7826201bc031807104aa11fc657847d19e2142c24f8cb7030e079c59182f0996f003c58d8317083a2c4265ac177169932be2788cd2807f00fc1ad4b418a522d025a6cb43169a33424d3c44f0a5a081432f44e389c6269a5e6c42f1799098e298826295c30b2457046518a6219425fdc53f1969088629582208c7b0e4431e4beb8a922faa291c2bb0a45179627685e48c3b139c30e4bc584f632da5cdc4171a152e0e1d78cae88230b842084b7588562dd2109c5410425269e25e89a68b0b14ec2c24a3f817e28fa4c6c2af17f50d8625d83608b5726342d58b8294d30a4c5cd4371850e2fc2023c31507722d641a6804706e1021e12980870151299e533837914d108361068b5697370a3414887029707044c0a146a58de2136c3524b3787660faa323c46f0c8e0dfa43bc05d0a020b7443b47a7887611043d3463d868213841bf427f8a5a09fc31e4b3584963432041c1390105052e26d81bf038a052c0b24ad197f62e0c2e74a01885e2fe24ffc3ad0805177e15785de8aaf155c26d82a483af065c0eb49fd82ee2d0a1bbcad113fe28041bb89fc9653130c59a4adb8596065c56d4a99840a055238dc5290e3507a60f48b2903c505562278b9a809705540254a158572331a0d6c1ad1531283e08f81171489272e4f3811b1395097612e83fe9327264c50a80df141d2cd6227857d0b7a2f12266c20d166d08762668b34818f031c10e8c90904b0b0415988249a8f150c2a482a69a8b15b439a4d43871e1112569cb230e612b466a18ad306f22b426a1c37d06f62b3a6a0c56d0e9d233e6a088d50832233a6a0c417083623f269dc62307e5333e1c78d0e87e3188c1f8452385720abc3c844a18a461282664c4b9097e24ea654ccc919521bfa5c9c3e10b0512866678c9088b3115c22c84a10901142669d88ea894312845c9845708b2142269fc81f05721e025c6c41d126912862508499171934f60f382ee98030d146004d3b8ae223b269cc5710ec133a627a8ce89a6f069c0658c92989312ac69a426d989209b263dc49718f534d61d98c1a9a67192432e43c3873a0e1a064c3c101920f0a674c4d103f62dbc285804d19d12ea629982bb175134c61da8b99083a2c5c1e74d2f808623aa696c0cf173116362c68054997b23242b688c6993332645e44b4b9696196264cc4a5081110460678c990a4a1042657c34708092b6616a8ad8991b03c40188cbc98bb01ec0534b7f84120abc29c817716fe2d0a0eec241191a07725cecb9d16852c2633f8aed056a3172191ccaf1611076e214832283ab076c24681d483af13a40eb4cf98a6233e214dc4c70536154a5e6c3451a0e2f341c14c17820a27ea131c431075a33e460b82630cfe12342b04c9f875a327a695c531087e15825a1c5351685332e026838286b3151c2548359199508462a383bb042134a629785608bbf14dc2ef4d27856a10c429883ad04f6030c2028cf9195d300621b840095c3065c6008ba515c119c628c850f0a2a146c3384cc1898a1054660422b8cea2e8c1154285850a131c0ca85e30cee106406185530a2609820ebc2c3167205dc5d281d6985f0d0c6174305899606945b48305192930be20b8401185e2b725a1c4e7168532061a28c809a4b106c2628aca996313b415f8560966f151c65845e58a3a145c16585e5166d12562738451092a2d143344d019a021cd414988ca8ecb07e43b2441188221172691c3ad018a101260acc150a3a1012690c4e908dd347e2278d1e95ff150457f4d1f89862cc268ec38f0899346e27a8cc583f633c265ac19719892676298899c88e711cc1f3461d8a6a187202fc41b00bd31fe65a862c899f133c5b44651886231fc3284a3f857a28fa68cc13f017e29c2462c4191a0d10261da841d0811230e21384469183230c2e888c09187230c68d8b230ada2312460cd19118a15bc4604d1b9a322314460856b118517a61d985e89a33230468b85711185345e5e484971665345630583829a27))) (q (q (ReplayFast.packedGroup 6 0x306c6864613857a2092302c2b31a250dae2b7873e83f307d40fc87c882bf0d2c626815f06d5180605e80bf117117fe03e8c3a8aaf155c15344fd920e0d1449644db89fa136a2fbc1f5011913f627e8c9d14a10b3e5d28c408437086c00841dd859e07722ebcca70e0a0a44399428f987e0a3c3e945c993d629d408b8a468b8b295c4fb811714f5039e073841b01ce105c3d945c384de0aa2237cbe717bd03d62e1846f132203d450e45c3951a268407c8a1288df03c407989ae81cf1e5c20c879281570a4c14787e480f701ec0554021803a0082070c0e108de039c4cd8a0c8b7f15c437e459d893a2ffa2cdc49719d50dbe26e836e8b2b06542ca45818a461e1415a878a89331274661415b82b600420a7c245029d008601084988ac7044c4e4455d83ea1d922a5c38b06a70e1c1a9832e821b040c086810f14fd14de1d68a9a89fb042c08789f289b7278451e8125151d0cb6181858108f60cb226bc14f161608e224cc01b13a1125609a8b350a92151417640e188de03d40704487987e1c7c13c870281cf039c075898e88df268c4c9410588ce0414081810913ad119e23381051395119e4ec8a33024a29c2114c20f08ce1ccc114827688cf083c6a2820f0ae22b4a0eec177087a0c840ee4241875a10cc1ff41dd80a213bc12081dd0bae124c68a419f96a2067c62e44658172195a082c105141d0a061408aef1a550f3663b8494829f053c0c3438981861e321b3cca90f210896299852f0a62221207dc429044903a607d89c3132a03a44cf40fb86ce2a2407d8a1086cf03940768a3086c7150c24c855517be0f3a0d7c0f901ea285a0d6c581166d06a638e81ad035206bc4d841ad835a26a21acc57719e50c9e4da8a2301e22a42186c7670fc202fc38242a19476042c4ef4289851220342b6856f05410b2e1dd8b0e854320242e8880a85132cac4038b2317a6156c57b88090f961fb415082890fc6193416d876d0b361f62144c1f503ae1f6466d876d15c20a2440042c386ae0d62150c2a10fc609ec38642a196c215c4405856310022cac4038af70fda1f2c59188090c9a33643b687d9040210dc0bb81f503122a7a144c5630ae2202a13fc20704fd098627d81a105ae060464b41a3840e055202ec18100b9067e1068c0c80b30dec02c40a39976014a02ec4f908ee0c9c02e82e303da068c0cf82170022028c61441ff859630da0dec343082e0ff20dccc2b118106de2728d2882c315c449140ff853a03fa0afcb010711002e04a800b02c1056e5ac830c802f06dc00b81bc81ff057c0ce84d7038d005e07f857102b607fc3728695002e0a4c20c81b883ff056c0ff4017802e006425f8cf083ff2c8c2b6801700321a5c3748293083212fc294846703732e7c5a0415b83720a4c0ad41b983fe056c20c847f0d86109c0dc415b88fe1a52023c15b008e0f320ffc4510ae213141b386010bee342c0ff82930d2a11fc34841ff898a0d9c30085f71a16180c33a85ff0c4e10542a9852b0ada0a2468381ff04c22c8c5e98aff0d590a260ff8af716461b2a130c45903fe2c8c36986b30d7608de1d98be683ff1ba423f86f4837b06dc0ff81b7083a2c441aa8b2718ce0ed407f8571046e09842b682890d2a2e2c0de4289964611fc36786e9097e342c31b86130cd109861da8459052209f414682930d121a3434586951a5a306c5e58b23195e340c17841bd964e152c07f80130d961b0c190841b037a26f211bc6d3164615b436c41ff8ae215b436e8b230dc106f607f8017002a0f5c1908b01153a28a456281bd046e0aaa0dcc01909aa0c5427e8ac0836f06e40db8bc7085217445998a9509b61a94350869d0a6e18fc30282c30d3e2bdc2b786a8836f06dc13a8276836f174413084c90026005c5e781ff0dca10a4150863f0c8217140db84930c0a132400c80131a860d8a0ffc013002e07e40d885bf0b8617dc302853705861b1c57b81fe84c32f1c00980170d86098421481f903622a542df86bf0bee14da130cbc7051e1a3a113c2bb19b907fe2b786e8837303fc0dc8af70df207fc35384870aba1b5400b801508fe1b9c26184650d72095435a852d04c20a24113446588fe1b9c23784650d05157622c83b316ca1574378849b073e112c62381451a19157657b859c83ff06e457b86f903fe121a29bc4b70541121e2b786f088df2bdc37c84e50aba0c3c34d44638826350a1c1c2bb19a10b0e0098019068212ec1c88362837303fc36684e70032116400b82c30dce11bc34d81b90daa0c8421e86690c3a191432586df0c6a18342318487096e130426183830de21b143538051162a1aba0dcc1b90d7211943418b950df22c8c5e986f10b361aba232c01700322e8c3248463176612dc26084c30d5e1bc43628d1b0d4d06e6273801908b2005c0dc86f90a5e0b0422085610d062e8c2318465096e14b437886b5093608320dcc1b916461bc2237c2c30dce1b3407f86930c6e19ec30986690daa11bc2e486b888df19a436a84e70a6e2ecc23786af06320ba463386f90dbe0aec6794693802e006423184b709821bc43628607874a109c0a2844c85871b3407f847f0de20b0c35c81b90b3917260528bc08373139c2b282550d5e1ad40fa8cdb0d3601442ad82db0d7a06e42f085cb0efe3102161c6cd01fe172434d856f0df2193417486bd0d5e08241618c088b93) (ReplayFast.packedGroup 6 0x14cc4c68aef19e5036e5cb835901b507860e081e111ee0ad423e8255178611fc42e82a719e6337c58487fc83c32e3c06d83c10d59036e06184f504f60ad406d8cf917da233c66287f28383244c47e88b9056a0dfc668419b819a078406682870ada066c20c80c3038209fc47c888b068a32cc2f18b810af219e4303840311ba1444607427f81861064143827f085e176c4c6847f0c7d09fe4408307131907060cd80c30ada0a1c0e088f9068a11f412a891f08fe217c153845109ce337c3fc82070b2a1ffa0e0c419050e070446285790cee0a145a08255054e11fc66f828883831064143847d04aa242423f885b0a6a240c29582070cc22d020cdc56d019a0e8c47f81c1112611f4497845109ce181c47084c5068207fc0cd880483ff13d468141c185c6095423f8863054e24a40e0827f1009017e06480cd00be07fc46588ad104622e445983ad0a620afc66e83a5882e075c45341ff80be032406681ff109a249448789350d4e18c45c08d01197107fe06481ff01862e3c1d288f710720d142f2827b15b50e9629883a50d4e0f062bc8685056a33421d2c83304f62be20ffcb8f122620fc47e853103fe0dfe341864908fa19a4496405f8192033402f81e18ada22ec45a88af083223142bc86771a022d0423f88be80bf0334143856d00be20ec47c891508320ac433881e1062f11fc48c405f850e0c5c02f837f0832030c21785db1972158a02fc28700be1064061842f0d4e176c2bc8677168232e423f884280bf210415881d704aa238402f886286ff0a1c44988411672178423e864913fa24ba18bc28711fe20d465c830788320a1c5c08679042f2d04109c47f1205017e295805e83af109c1d2844480b70ea40fe805b0be1066e0ca8b3d1759033620e8bd707822c4423f831680bf0a1c20d805e819303240cd84b3019a22cc45688b903ae0ba441141d7868a10bc46384e11656336c4608871064205dc5a186450c962d4c3068d0708c60dfa066c4b3019a242c49089310d4e18c45c081d705d221220ebc0c30c86336c44f40cd85d22cac2ad8cdb055a084c13d8217060e075c41f80cd10650c1e44880cd10fd085e48384fd125a21141d680c3085e3072109c91d1072222413d81d6833703240cd8217050e0ba410942178ae222c2109cb2b19b615c448d88370bbe221a0cdc0c9033612cc1748b2b19b623042b888b71156208443784191a0e05dc5ce419b81920ba4595855b19b60ab425985710336084c10b820914022dfc41e4217850e223c40d8419018610bc2ed8cb8842724ac44e82091401066e143887d120a177c41840c981921afc35e80c98426085c3608943121e232c06680c91269033663f86a68193085c3608213121e250c19088cb1732107420483b5019a02ec0648307079e228c680807b196612a42f082a705521924355819a8d83084c10b8571121a2504259893318fe2312259c14515f912a65638ac307ba295210bc2130ada15bc485893f0876231c10b89310d4e15e434284b2842f242c463827b056a334433f8aed019a227c65980bb173103365cc841d019a0f0410b84a88427084c35e86bf82c2249235ec56d0d6f15bc49042138d6e340435e890f1196251427086b5126a030c21783450d4e18b4318860b170232e44c68213109a228c40b84fb05c60ccc0c081990632332c0f646bd9a021ad435d85711266106446285790cee2d0466646bb8ae2243235bc56d0d6d1ae62b789308d6f1adc2b788c68d6f1ad42b782b512160d6449846b59a6210241da82c28d4f10bc35646618cde189c339853b075a1064330463f9126220444d84190d4e23122c2c1fb16de07946438061161612622a9c4d50c7d123e29582990aa61614337848f19591ace1a28b3f1a0d1ac625080c705ba133c0d2834c8c7f0c5464a43fd864218fa071c3fd01c61012357c15315e1098e10382628d5b030c64f45578aae116a355c16b16851aa615380e080bf19c402f46a78af219dc5a0446f8a9211ba352c4f503f6323a1b4ccb119c606d2193c31506d106be15f8cc681e70c9c0d789a501e62652254cbd5095219621acc53106b2349a351c20917f11a8653b89b101ca287a34bcacd0a0a2ac22f8c5f116e1040e34b810315251a6e34d8a6f024e28ca34fcc1b042a34421a9c4f3071611f41a9469782061a5a34ecaaf13f2073455141078d3a041c60b469d94fe04444ef41038206043451d8115146d195e08986568d37046c0908a408207041c0818a648d3327ec532810b15251a5e538811914890b1e163803b18061f12163c03b058e0b4c3c641a38a82068a2ebc2b310e502ae2eb8ca701551a561a286938c5233ca348ca7f144a03944dc468d8d1a285c4d280e514e11a3e4df8a2d01ca2a12346c68d1422037c4ca468d81e203744cf468b94d6281c5444689820a0b045f78975152519ee15a82bf0eed186e15e8d3e8b571274252850a844f14cc1134563931a207a259c2b5036d096e158825a83c32d0425f8bfb0ce9001e003861a83bf077c0f084b288cf047c4f242a1806a16aa082c10508ce0a8408785628c6f18dc4b6895b024225aa0ebc1f503ad021e29280868caf02d46464647939e278a082c0bb0209190629f8cd4892b092c24a4457886a1e9a048c0b101210c1622b83048c7f139c32346378c6e042408a89628c6f261c08389648c6b)) (q (ReplayFast.packedGroup 6 0x62e0c983450a7e062c28b851915c633ca0c5c3450a7e2e8466e862d0a2a2cc20b0c0110192017c0b0818b082e06cc0dac1d7104d06ce1fd8b8f082e0fec0d981d70369071e2bc8685196106d61a28531075a21541458cb1057e19fc3438b530af6038c0da87e903e20bfa0dac3ad068a14c4658867f16a6101405d819d192621e4168847d11cd06ce0eb88ce8317058429880c9075a00441fd8b8f00be062c15581b319ba0ab40d282bf044e20742558d37037506ce29888330fe632c40d786830176172c5ad847d10fe0b8c483418b87f62e3c0c58d070c5a1924622847d0cd221120c5c19d0a620eb429f8859106632c40d786810cfe02ec2ea8c9310fe2ea40bb89a7120e11e44804161819200441fd8b8f00be05840c587cf055608042b787d5155d06c631684e301da10120c5c3fb171e031c1a2819d082e14c41d6853f0ade21a442488e91962137433f804716a624e420289a70176324c44f41618a6203241d680110283031c66e82bf01b5031e2b7890a8023032402f841902c2004430a82750ada031c2b88923060e083c64882dd17961ffc2b88923017619d433b86030b3e106430388dd0086071c66040c7841e324405d861504ea12840d988c50c5a18ac31885790c0617042ea85a10cee031c16e805a818f185413a84191682083c64882dd179615c440a893b0536143428982551142031c37b86f5102a02ec20c88eb15be010c5cd8add02820bf417b81b1047a26dc0c5862e836710642b8890d036615e433b821683670eb44ff85cf067e133c46b40c7884e316a008c05f02c20b7406381a1019210642b681b304de0aac53480bb01962f840d28203036a217c47c87ff0022301c33a82210c0624642a9830511ba2d2449141b597c2080c0d28c4b083214fc1d681b5118a15e433b8b4103da21940088571060a21aa0f6c67703da301c29c87de836b0eb420c885b0fea22042638539091d06ce02f80c902c215b40d982dd094215242b8892303ca07ec5b78c8708fe01840a4849883670b740d988c50af219dc316860b085e0d1420c81b519d2120c273847d1596219a0dac8c50af219dc20c82af1a4a2b2c25a84b9050a33220d9c85b050e1aea0b0c0c900be05842b68213062e06d43ff8293083206cc33a8b410ae2246423f8922836720ec1a2853f036506d610988c50af219dc20c81b506b215c423f884a836b084c46285790cee18b4324842f083206d41498b41051209543ef89fd08f6204218bc05f04260d1422c8419179603fc65082d901760c5c48c8293168219bc313840307562f9a18bc419118a15e433b831706b3210c1498b40862f23142bc86770c5a192420c83fb052618fc5a089fd0ae224ec23e89368427106414982131682240c2b8847f1219084e47c82130cea20d43fa85cb04aa2204171890908fa1aea171c2b709d2302a109c3ad052610645e580ff1942240c05d8131168219bc31385cf1186235a0dac345083214fc263829b036a14443168ba082c3032420c853f00be15b40b0821310be23e441d8293068a13bc17187ff098e301c0f881930cea1904594891f08f22462171c19d0a560a4c20c82e3060f2d0418b42e3868a14fc339866f0baa189c23e891f08a20b8c20180bb1926222c15b820507e90b8e22c83ab0a2e306c44582b71761084e20c805f0426216c46282930af219dc5a0847f10c9084e1098419118a15e433b852b053234145a081d708fe2392109c419106a0a1c3fa8c070cea17046418212850f1064171828715950b8e0ce81d70cde189c339852b075a14fc46b85cf0176324c440820508fa32244844287897e084a0b0c0c90ada058414382af8ae221aa143c419053214ac35d88c51a0a15e433b8c07159612d425c8cc9102a0a1602388ea83db19dc2958acb090a161a0dac29b0a1e2cc2064c05f036a34b40f682dd00b603220f6cd2d126a244c5c7883f03da23f2117c427074e11120f6c9350a6232c43418649019211f40f6892c836b017c117856d1a5a06d42b881d7126509fe2b88932836b0a4c47f820f11c2106c0da82dd19222f2c05d880504fe2d042b8892908fe24ca13fc0430682131420d86750cee180c2cf8365038f333c56e41b591fe23841a084c5083614ec42084ef038e20140da81930b7a17042be86750a1e0a6a0e3c8e108360a4c0ce829d01fe24a45a085710cea24cc5d184d1038e054c205422f80be15b469688ff122a15c449981d710c6238469286750c9211f4334892e83db0c8469041e19a360aac35841b38b82064c0f881b51a3e06cc46e86af1231011e2138af1062a011a09bc2dd0942067410a8d371896324c09b81bb96b2306a09bc40d02fa06ec09b81e28383217414a87fc8347134c0da419b828a111a02fc05f178e10a42a18b33152a08bc2ab40cd818603320c8c84d01b715bc42440cd855e2b42064c6b91269017e18780c91646032406683a300be066c06d8925121e232c49a842f0d5a18c45c08191131a228a0c8c8cb085e1ab431583ad032106660cc81fb03ca31440b58b431285064623e8255128611fc4368535034624f206dcb8f0382036c45988ad075a06444388227082e181c4534191916613ac17184f508fa0954460847f054e22f466f87e509860e941908451075a2e845e686b30c5a01340c886490d5607b206dc1c103c22e5c06d88f71112) (ReplayFast.packedGroup 6 0x4345a8835780ce0412079c3c700da03ca16cc0bf05b10cb62b7822712150c7649287c7114602fc09f824117ea06d218bc4df09ca24fa183c4591835080e2b8875a8207080c2b781028013002400783570cd5044e08982ae860b24cc219892283f714740fd42e398fe341a16ec71b0ea10b666008bf5147d0b461498772855f249421989348537346449a428f8f5a10c43d9428b91de10fc3ce4287858206da142c935102e04fc05f8c2e850302fc1208c0108020d0c466426f817e0d9a11ec9330f8a248c219823c849f1514040423d813a04fc522408188b20204293422f88b211ba111c2230ea210cc3ab4223887210fc3a5422196c202320dac2b915e904561498646822710e467d410d84421a32081c7c30ada1f1206fc1030d36043408a80de82131a6403081b4820f04240838121022a04a44ec41078212041c538811d13cd0426111810908ce29ba084c1090226276a111c1071525088603080ad0209085e22c824f05d9084e220843f0e8106d60da89b883b7076c69c876284071f1c2b887c483cb0794284404789ba011a0a8c151090d07fe1078b4a83f714d423941ed859a0a020f2c56d047907862df86fa83b715bc2b6875e838f036401e856683170cf40c541c1878e306a06fca41132e037c51b40a5818e02945b241bd977e0cb459b41b5944a03c4549414b960a052a0d9c1a1171106c624f8ba6834713cc63d850a830b11d40c2419b981a2d920ccc9ab143203c45454193903a106440c40a5814a095a0c5c33706762b3a0b9ca690fad03be14580ee82c30ecc67b83ea82ab0cf42c1415184f60a3a0a0cac907c2297209bca1d135e039453a40ef84f60a4c42840db81f22b22065c3db07c62962063c0c7033503262b788d8818f10a400840c1875a18a201cc01100be076c008803904ed010e0f887fa8073017c0088549018200e402140c196662f3c07d8c6906c5016e26481930345010e26c842b073a2dd46528b0100c20f0a01cc4f909b210ac1ce8c9b0e2e01841c64011861e017c326805f0192004406084a105ba016c01c820f192202ec0658925075a243c2178345080a18b432482131796083c0d084fb08f62c7c5f3815116b100e6487892505ba1284063894503c221b4145842f075a06842a488ed082e06f431686310c92168406d8817055609bc0218039017626cc17b80fc81b707940fd8b6f190e06640308585093211e40a440c7924a243c080886d042e13842178345075a072c29f8417037a0e4425d862d0c5619f4301860b06c218f41c0833506320c7419080531286163c19985eb114614e454c831080b7017c06082dd0022032406d805b0d6e083c64880bb07f62e3c1d680c7068a10142bc868504aa15bc1c1889e81b7004406483fb171e017c06082dd0942152406d80ef11ee0d140a081c10ffa0aac62586b10072222409b88da828313ac0f281fb16de321c674816b00c212643048149168a11e432e891c81df0b740d083ad0282105c077834503fe0aac1378c4b0d6202ec43c84050aee0e0a077c3ad01dd050629883ad05ba0684250853f07f603bc1a284eb1a0e18b4315860b19d20aac1378c4b17c21ac4065820302c205040aa8227109d0586265830506b62da20a0c227113103be16e84a10a92216414580ef05561fcc62586b1007221fc46a813785763382077c5031a3607940fd8b6f190e23540b58061093206f40a4862d1a6633fa06dc0110d6e004406480db082e08bc11e40db81920eb4008805f0182036c06382ab189615bc113889e81c70c841e640db875a031c2b78227026e227a060c0110192017c06080db124a243c1d6842f01c603bc0de822281df243c42683450a7e18b432480ef102e347c49e8479042503be3168649109a243c5e582d9114627f423e894281c7036c48780e30826105c47681450859038e4a2884d124a0d1429f8d070c5a18cc0b088ed01c6205c25e81931a3e190449e847b1285038e5e58ca10262230a06dc0db01de105c0f68417036a0fec5c784170282038c1a285310a7e32c434181d70fd2347c23f88e2828314c41d6841307f62f2c6508221026232ac46740ef81b633b41fd8b8f01de23dc41c82bf02821ff40c584c302e5050615f8345194202ec0d984010a2e071a077cced07f62e3c1d685310362038c6838cdd0af20afc342838304aa2072071c53110661fcc658868308fa172c48382e304aa21fa06dc3fb171e050435b80db075a14c406382210f9e0d1415f8cb10cfe1a1c5a9857b080a038c07782fe847b15bc4744221868a2f2c65082ad01761a4a0a0c6b7075a14c40a041b19796328415680bb0ca1030600880c9018224940d88221082e088e0eb88ec8443243c683862d0c9211f4109c669128506c6487884d09de24942178345075a21b429f8945051607d410988170556080425e819312e618ec0d886b28427084c20b8217845e23b2109c84d124a341c316863302c223b426e884d128a07d42778427008e24f425b81451a3a141a0b0c94503ea13bc1c884bb0a0d030600880c900be33b40b088f710721adc060841703db075c46d40c1868a217429f828b01821ff40c981f1165205ce23f891681830afc14586d50dae04040ce81b30a22145c28e83af076233cc340867f0b9a17545a98c81017603046498889175230941118173000506ce66e847d1785)))) (q (q (q (ReplayFast.packedGroup 6 0x15c40478d310eaa15141968b2b02c21d743a78535085e0ff2047c571165a0fdc27084010976095439681fb16561d745ed8413007e156c5e98443055a02340c481f5181205dc50d8aa901ea082c04741fb849e0f1c5ed41dd83ba027421e832103f50fde2b883f6880315c41c883f78e8e345c2b7874887eb10041fa83f71a2e1d42200c3f70ea22c8c3a643f78ade1d342e88d4087eb15c43a743ed888600fa0b2cc4f02c90fae2b888ca868f0d1c1a4857287d310cc691422b8456301a06dc9c101b628ba025c92711be200c0258860820f10cc08343e38c6216a450a43df817e106412043d387660c721e6c2590c26335a1e1c34100a213bc0cb854103e21324611825b0b8e146c32743c180e206c20b3c16700950c4e2e585a481a70c4c06986fc86270f0437f856f0785034e1e0856d0dfd022620780d3062602221e4c3b301022fca1e0c3c116461bea1e1c5d10df50f0668b85be877b266408b898a87432a142828a7687132d4c38a41e789ea079a1bcc3f715a9086e1f08a0481ab27a41bc8aaa8113022410d80d486c327cc1bc8ab486af07c43874043808620da182cc7901510a2e2768d2a84bb03141d68209058a0a2c2a7825c85a3048408d8a52859f027415742c9848e0fb2158c27b027e02f45f885dd03690a8610a810882c32cac57b816081bb061423a8b12816b02d406e82a0855f299c4eb41fd89ea0ea40fe850a822b14e408a429b85822eda0d6c47f03ae126c0d683b301022efa0e4c01b00260722145c5390a6d09fe0628437068a3052137c03f088d08de1bd8656815f08dc057425b85620b3c12d422f832e0b2458385dd17a1070614f80a4819308bc46e80c90382174446d422f8382345c46d420d807e11320e0c56d0ae2237459188d8837b07040de87c4832306442b685711095080e2b687a483d732a439a826f1175079e0d881e6837b06f418241c1837a07043d541e18ada248a0ecc433087a23ea0e0c43f08621ec20dec439087e24420ccc4f30a9505062b6872681bf07ac06f81eb08ae10c421c879a822b147c61641058d4a019c5b740f587220d8432d850681c301442e5860b17fa14140ec40cd877a0d6201fc429007d02ae05f8388807f00fc59180cd007e02ac070864d16560ba466d8af7011a03d4082874e81eb03d43ae872d0e8e2dfc39941058ae21d3207ac2030ae21d143988b7f0e55038601f80ab0c9a017c0528b2b15ee15140b0822d050902ae01f8b2301ea0384055844b007e04142ad824b19cd0416033810503c1041e5418a3b07c22a1a07ac03f1646112c01f80ab01c207841ab8cd9019a02b2070c0e1083a0362070c03f164602ac0f0844b007e156c132807300ce33645c3864705f2136a055c41d0155032e25480cb028102ae055803f0a8a112c07080d919ce0954196806d0d51038666c8bc9092e2f4c5918b2b0a8a01cc036848104ae083c07f8c1901e61f3c1e3846b046203d2055c44b007e156c5e480ab01b22c6412a82a70a8a0cb403680e08157109c225803f17a62cac66c818900ce2f2424b8b230a8a02ac056825700e601b4240820f06b203fc07983c708d608c407a811505a215740cc803b0efa05dc3de40cd8896109c055403f820e033401f844b083a15bc1d48930820f033401f8b8c81bf115c14540cd88960ea406640ab874202aa066c56d007e107413f403f88960ea401f81da81570ecc5b281bd181a08bc055403f884e112c01f80cd014a00441d080ab838201cc0de8233046a02ac03681be819b00fc1fd80cd089603641d8829b041a037c1d882ed055e041c21a8103073e1e8a106cd0111961f1c159813f12b629bc53682ed041a0a9a14dc0cd007e0ec41fd80d908960a6c1d08b8f01be0abe5cb82ed14fd0a6e3e382af05350ec605f80c30f1d06ee22c81ba875f116434f43a788b231820efc45903bd0e9622c863487471164629438f88b212521c6c45918d90b2e22c82ca833f11640cf420d88b208321c1c45917d50e0622c8c4686ff1164266436788b234321b2c4590bb10d8e22c83c886b311645f3432d88b22f7a045c45901150c7622c8c6a85eb11641e9428588b22d5a11ec45918c508de22c85fc8213116432c40f388b22ef2071c459163902a622c8526807f11642a480e308960ea422c8be5019a00fc1fd844b06b62e3c20981030212306c1dc80f30152019c344410988b2095c5f3856f07560cb444f403f88b2152401f80e3814a0424008403f88b2033447683430a920fec29f844b071e104c3e380bf027e0e84487843718020a1414d8a970c5a2d3c01f860b17fa21346438945097618f41ad8319124a0c7419983df01c6250a066c4270199043605f8c00819b15b40668011014a112c0868d010383116459b8b6500e60e840de83e9046625a2086c0cd08b2029411b80108213083c5ab40cd889604242b680cc81bf095407780de820f02fc21c82c114fd03361fd80d9082609bc68080cd01bf116412a82a712c201b45ef80e0819b0fec06c82ed01be1e643c58791098a03344c6851116f9037e22c8637020e018468680de821315b422c810d17ca0fec2258d35183607040f583b901e601cc03680a90752019c346810317de136c17a8108821b2f9422583a906b20fec081810d16ba15c411e803a86b711641d985490c6a2d921accb6518ba06f2086c3fb03d6) (ReplayFast.packedGroup 6 0x2acc0c68aa6816f110414d405b81a61dec3d4879f0f6e1e543e0843b09d6113c1a0853d057e2edc2b6805b05de1efc615876e805309bc05a844300de05140d6849b071a11f4198847f0362018c0348b230102028c0eb816b029e02a407983ab0052095c585818909ae070c2f881fd04ea0ab465b8555076a037c05b80b9017a15b44968913169a23f205ec22519ba15b43a388f7017e041a05cc0c3017202f43b140c39126245416788fe817b02e43ac82dd0e7d02e635080bf020e267c53981ab0ffd02de06f80b70f321ed43e387bb0e361eba05bc2250ada1ecc66e87a2805715b43d64029893611f40a780a9071a11fc0d88b2304aa09240a485f1038600a4203866c805309cc1528151019600ac01480330f5d02d61d4844481030204055c3a90419020624d808100e20f1c22240a388262f6a04fc1c100bd022652b8505148d021e0438089087210fc3fb4089900a10cc3ff40878eea1dac2188768810b2f1c38881d70ae21c3a03ecc5916cd01ee144857108fe1c3a03ac07b0e4601d42b7872680f701ec2e8872480f701d40a0407998ae0224084407580f22c8c3918af7011e1c845ee807480f32c8c3918af7011e1c8421580758ae21c92039cc43025e112a036c73d011e1d7a035cbf70e29019e0ef820080b302342fb835680ab2a8455681cd13ed014e13c83c2808707e402140458546052a01ac54506cd00ce160867a806315241d2402b80562afa016c3d1177e021a011c20b049e03e44dc8989024a265a00ac1eb00460052015cabd1576288455c8ab7016e0c0414b40298052297453e8119157d00a61688a79024e28d2013c5430a9215142a381eb0ada0052011c56b003900563008014803f018c0338448803b02ac67e88b680330c3406180bd0ed500561d887b280270bec52d400f831a18ba001c34d06d90006000802d002a255c009801912a601dc00f8949000625ec4c1837d0045000e00f8949002a255c00c895300ee004c0078979003a115422983031306009c19583d7005225340188125000500a60338000804700740114027802a255c00c895300ee004c000801d06ea0e144a6802380620494014401992fe00ac007897900460f2c4c0801f1292009c4b3801901ee050c1f885ac804f01c4000401f80da0002009c013000325fc000801512ae007c4a681251305007e687806312cd00064be800f12f2009c4a983cb1a1e259c4be833d002a255c01189810066000400f833d002a255c00e80230c4218942c485fb00d22524037806306be2dcc4b9894d073607dc022403392fa0cf400a8957013e00ae00a802b12ad009e013898280531154229858c804f00544ab8077067a0f7404f400f88a6113c007807912fd006600a8957021e260a007c01512ae17b42c5801912ce009c19c833512fa25ec014897300ce01b44a689490216014c63881cb039a0dd44b88c7d001e0612016c067129900a6013833900e625f2013c97f0bde188400a89570046007e01583f28033006419c8026803317b400c801512ae007422a8453003e254c03b857300d22524018802c803f17b400c801512ae007422a8453005201d403e8573003e257a016c063129900a600c85e700520252015c3dd130500a600a8957003a008c0378973005a063c11a896e803f00cc0144015803e00540538085015a251c1df80a8803f007c4b980150056009409c8034805700ac4c1403580d6259a015c02b12fa25fc19e8101003e25cc00a8023128e00d409a813312ee25340e780590b1e188c1f983d7074500d64af802b12fa25fc19e8101003e00540118967014604ec4a680b506f600d44a9805500f6163c1eb8d3a814701ac4b9402b805601c44b3402b803e0bf44b94013802600aa035c2f312ed007e039801e805701b44a4401f92fa0054011845508a601bc032806b12ce25344a4801b0062004c4bf833d003e00ac2ba89530ae603c403a81c90202029a015c02b00d62524032894d006201bc4b3897d003e254c11b8982803f00544a3845308a2317403d810107ae007c11682f512f60c942c88654803f04040528464802b008c1268971049625dc05c8953002a06344b9806f00ca01ac4b3894d129203c408881d30145005605c8953002a09344b8801f12fe08ec011845508a205e42dd815712e601cc4be833d0afd055e11d845508a209344b881790b6a02e44a98015049625dc00f897f0046108c4be807105e6259a05cc0b912f2091c4a383628173092c4bb824d12e225fc11d845508a61144227833b017206344b983110bea16ec0bd81d300ca253205cc23b08aa1144126897102f216dc2f7897f08a6113c03cc33b062100a60348948804f01c44be40238046259c05c897e80470cdc01183c9004b04bc5c3402392be008c4a980b712fd008e19b8029128e114c22883f70bf2008c4ab807b181a0f5c116832505ea25ea011c0250046009c22a845300f20ff40ab85b10ae600d4019894d00c225221fec94706590fde01385b302ae30341e4c957016625fa0abc455089e055a19bc02708aa1144227823b12fe02dc059895312ae09344b881790b6e16cc6068157843e08d40ab896e849f289450481251389082e55f8a53024a27d20fdc9ed024a2ac2058c0b1002a007419b8b9282c3104c1e440f5888210f43a8408f965a023c28181da811f2cb41fb83410802)) (q (ReplayFast.packedGroup 6 0x1fc1dd8547188606b42258077004a029c210800915ca00141828015184d01fe621807f083a01da03fcc5f083a2db45798569094a04e422e807f011e0daa03fc41d16da0eec16180a480ef2e1c2b4403d8a8e107401e8b6480af082416283ad09220fa41d6828280ab07ec52440438236047c4ea403d833e00f200bc8cf002e1d1c20a8736807b2fcc05640178e72023c3a940118022220c00b81ad112d004601e878707ae005c44b80110e5100f600b8897007a2c8c44d4017802e15c444c4017802e345c44d40178086005c3c34043807a010a00bc729002e010e2b78896807b06b405181d7110621d421f803d111a0eb45dc85790d0a11f41438894807b08742b68898805b0ca41c38063041900a601e806f055a00a40d080631712010c156802919160a7c0ed40298052015439782b90059015612a8043855a00f4021805500ee018c02b806f0365015e3b0808f00ad01de280806f00c62d1a02bc0570e7d015601e804304ae0ab402a82c101a5015e5e381da80ab30cc10a8d37025e094c0be81ba8087023415e802c807b1814016c14501a500a615f808c804727740928a38802b01bc12b8069001e008c0168029007a2e6400a403d8aca156c60f8bc915ee345c595838f092e129c15380ef17820cc40e281370196010a00ec613079a1e4200ac0a500c601c400e8055007a003c02b82a701de0054142405780c601c400e80550a8603cc5df40558a4a0b2201ec01d014a0d6a00ec0a5001e01543508bb50d1e141401e801d1422267c07c8a7d08520a9a01ec00f014a30cc01e842902060644028804a807b08542a48387007a13e4184403d842a30cc2a4800f19360e2c2588273007a092421481e5032207344d6835d15490156052800f037a10a40528571004100a601680a500e2018c196809500fe066c0848429005100b603884448053152425184ad0a8a351c077838b01be261200ac01512c1008e0118071005a0294014826719a600f60798444805b029412b8071162e008c01e806f00c600a4132855b169e099c669800f01f60a1401682ab170a015406e838701be012c1bb82af14562edc56b8103067601dc0918c730141015611d8c1303020cac06f848108be012c1bb82af14562edc56b81030b32048c501404b8096242c2b7890e809715c42b6890c808b23dc2b888f4807b008c0148267021100a605280d9007a0a9a011c0a504ae01bc034806300e2008c12180290212036201ec4210aad00a6052825700de01a40318071004609241c782ad19a602ec007813d18960b6c18e83ab005200f4022804b00ae2c140c8805b00aa1a7202dc8150ada204a02bc16900ae20542b682771025015e02b82770321015e0d4805583e2165a025c0a502061df43c18771160a2eac3dc4045814a05cc0228559160a2f1c22d853d092e12740b4841308420e2c02588d3080618b431885a900aa1df43b887a11a3e1ee202ac439035204b43e680510fe100f613b80a5020605cc044819100aa14142d789ea80472c5c0078445014a334c2ad803d01b2199c203810301520e04011824503c6184a01eccd301161c041838407007901164358295053220540228944809f01a4014402f8e9a244420c8920805300ac137819d18ca06fc0a6826b04e2018c098813d005208642f98549005e04240b2402f888a104c2ce859b071606fc58680bb01060ab40a68153043e056412a82f1039633bc0c3847507de02a4079808b0756101c0ad802f01be076c08180db0316013c2d285a317462d4c1ff80570d72030a02bc40b0ada24a2027c12d025602cc1fc861f0c42162c2c98057012228aa015c07104dd00a62cd8bc88043044c14787c680270084009806f1485008652782f914b5003e13781ad001e0e7c0318352802f06b4008c011013e2c92007c26f016a2c8c22181ad00de051403185ab08fa0cc401481e700b6013c05b800f0f4a1ebc3c083211566280c0e68aa6801f06b41378443164616ac23e8331016e126c1c68021002e020456b82af01661744015832115662b54553833d001d02062b685d10f45013e02d826f00de018c05a84430052079c0a281ad09360e3423e8017066216ac59180810146013c05b802115ae0abc51580b3017202f407883610162063406a40f195662b54553818d02a902f627383210cd2280c5a281230d0234aa05cc41d01721d4405c883b05b2245205cc61d06421e24420404f80b61144137806f00c602d4221802903ce11fc2d58145164604f405181d7035a013c41a874911f2235c48184e90a6a130415e840901be23fc29f8281017e0d0c316806b0c7619240e88470809f09bc05a844300de16ac0a28b23035a013c05bc40901bd013e02d852f04de01bc03180b5088600a40f38145035a126c1c6847d002e11fc0d8806903ae013c0648741105623c41b48c3909821fac34184d1038a070c5d18153046211842968856809f013c2b685d11065013e29782d505161a0c324865d1a4205c40ba831b063e02dc0e6804f15d2294205bc21b13ad016e137806f00c602d4221802903ce05140d6849b071a11f400b833108fe2c8c04081d700b602dc417890911a21d0c47982d5051610fc298867f06d22bb42b687ef178a06e448340b7816e211c63a891e816f00842208ad7055e28ac03b80b3016e0bc412a831d18d2062c31780a107c2) (ReplayFast.packedGroup 6 0x1e00a826e80030af416082b30ab606b405181d7010a02ec000847f000e0074087808d107620a44218215098a14a403b81090351001e0828adf04aa036c625800700a6032c3f3885302ce22fa000c2b90582186c397812310f604140008add0b4219e45a0847f00210216160855b010a027c30d8719034204140c340858ab602141d7801c810b11fc2ad82b305820af415c808501460414619800104aa214c11588be810b042c0878c33024501d65aa8075010730cc0784081828a09ba03dc8c1115622dc17188b080eb03cc15f80f480e7128c2578d3c80db003c0814061878e02a202dc035026501660a882031792054427885710f41010e2a48c4b06ca036a01acb2317a605f401a86b5027100d61378af702a2019c0ac8b2b02320c84217833100de2aca00ccc49018d00060008c990ae2003c02d4001800215b43898001006a010c0098019010e15b40d487ff075a02fc1ff85790cee2d042b8828908fe205201ac4190351006600081ad016d00060338af70086326401a854516560cc402c800101b215c400c800f0ff60e34083405996562d84591801f00b1010e0078042806b326401a405980b215c43e640598ae21dc43f8880f16d61fea021c5710ee100de02f8052806b15c459188028027004c021828d05220a4c13e827500ea08a401a80d3006e0b8402c806104e10166149803501a6010c1488013051a01d401b82e1033a016201bc275006e18540468567034a30145e584a7034e02ec3858085016a033415b8709198e117438940378a922cec5d783a6806b0a4c146807504aa00dc009827500860404627829304fa0a3403a82290a9201b4637818300e6328407f803480e70a4c148807a80db0a4c13e828d008601d4114829104ea0164080806c806f0404149827d051a010c03a8229052209d42b680370e2601b65ec806117d100de22f801304ea010c0808c4f052609f4146807504521524637818300da328401ac08b01ae00dc1378b4f15ee156c01a8cb700de0cac2cd837280db0a4c1488571001e1c3a009c043051a0a4c13a807500263284068819080c302ac0c54013852609f4146804300ea08a4148801300b315b4389401384ea104461082cb06b2034c05680b50e1202741a884070aa2004a021c29300a5008e34580430045014e02981d70316000402981d7027602042ad8af700ce0ab409e83f500b2052c12a856519b634c404680d300e6053a02ccaf7027a2f4c595808d16fe0502029c00100a604c457b800f00d9014e000856f001e04ea000c001010209f42b881b9001e050c080825519cd000600780bd010209f42b880750a560164029818b00ce050c1fa8001075a34c43a94001887a00041038541022a1cac2b2808d00a22f2403089f880b3003c0418af70315014e0dc808104fa15c4007870f15ee1d14033814300b21cec0298bd30119019e0d9855a80b32bdc3a280810e1e06542ad82ad0a8a05a41fa8143087a05fc3a98bc9069e125c27f806700b22aba0a1c0d305d2336c595808d0e56177c3ad4081828635145918080810b1c2c0a68415010906e6007818a82ef22dc1038860807f05dc3d8401f803e018c01f417f875a05fa0bbc911107a23ec0bb892a836306c407d41b3806a09ba0d8c03b022603d407b817701c106ae20c8778819706ac454856d019505de0bb84e903b906ae0d58b23114906ae2b880ca815732dc05540318062258c1b341a9801e023a0cdc43d086e24420cbc639079d006e00d8394832703c41048b548323083c5af81fe81032cb40404017965a005a010cb2d0041012e596804a80b72cb402d418f965a0792022cb2d008900be596802e80db2cb4036418d965a0c5a081cb2d0205062e59681da83132cb40c940e7965a039a0c3cb2d0b850616596826c82fb2cb46514179965a1f3a0b9cb2d0de105a659682a882cb2cb4444415b965a20fa0accb2d0f59055e596883882ab2cb436b4153965a1b520a8cb2d0f45053e5968754829b2cb4388414b965a1cb20a4cb2d0e9d050e596873282832cb43ae413d965a1d1a09dcb2d0ebd04e659687b2826f2cb44894135965a21a2099cb2d0f8d04c65968762825f2cb440e4127965a21fa091cb2d1145046659687be82272cb43e14111965a20ca087cb2d1099042e59688ca81f72cb449040f9965a24e207bcb2d121503d6596884881e72cb44a240f1965a231a077cb2d12610386596893e81bb2cb437940db965a0aaa06acb2d11d1032e59688a681872cb440940bd965a0a9a032c21301ea1d22030c06100ca166a044cb2d011232f201ac54517a600d405e83d305d502f601a8b2b15ee33645f14035826a2d92018c135006a00c41764007834a001a05ccb2d105a106441940b7965a15c402d408f965a023a048cb2d012102d659680b50fbe15b43ee40b5965a1f742b88b230fb502c60348690814b09e40ca8b7a810b021438340a19a5e205204fc5230b020b042eb403385e20e0c176401d8066007204ac0c514fd023e04780918ade15c449a408f926615b449840898ade0faa041c5710e89020639885710e6501fe16680c504c501de20c80bf165e090202bc4330a7214ec12e854d00ad01ce03985e10c5a09fa039c19701c100f6002800986fe34c2002cc43007a00141f68569025e09ba002c00500e606b4225821115ca109400a81da800b))) (q (q (ReplayFast.packedGroup 6 0xdc0068005005a014c0028009001a002c0338af7006e040401d802d16c2023400c8744805b02fc50a8bf507bd00660058af70012040400f803b013a019c2a2838d006e028a005c00d000a00b40058419003100c620f8444803300643b0401d8bb6097c2448322801700643b0826f0016095400a400b8032002c491826f0766002400280bf02020fec1ad8b6501b20b1c018400b8072002400280bf003a0064080800d07be01dc318852b0a521684435893b01fa095400580a1007603fc02b88c8807304fc004403780120014219843711e9007600c800d098a12fc00e40098102002402c8af70205002604080d3001a02040098005083215b43e280670f56231431685790c9219dc5a087b908f6002200ec8eb001624ea002c01d1a6200741da8359000a326400e40098cd21ef2002c009047600dc163801d0a8e001400682ed0206022420e8355162202bc57381e10412003429d8539013a298452f8a6312b20f642a6865f0ba608fa01bc005006d007600e87b1007222dc326808e807300743d8800504b2017c3a9401d811e0014004810115ee007445b8b61007100762ad82ad000a2444004809d0a720034104823f0ba62bb41b88752800b00f4004823b0009002600e803f0086002401d40438bd2001201fc01d007b019c047401d807a223c00e80bb001a004c04785650ab6336457b883d05ce095445b88fb09de1ec443081770336014411782fd04b5007601e888f1222023c66d856515ee307c3d8883d11f6076445b801d0ea500f601e8d2d006d00f61da85470076107408483a716422d8a01ccb2b007d00662b6800c8017002c18a842707a9002e00c8af1008e002a016c0130019006e20c80528033109c578815d062a135400c8c5507720d3403e401995e20574049834d064d00360068255000e04ea006c26f001a019c0798b55057614cc00d801901de01c401c80f7005a04ec070818d036e1a0c33f864915da2ecc3298471131a03d418c816b01e221dc5bc4039801a019c0798b55057614cc00c80ef19e61a042ea8039047e025c5b2800c80732d5400c80ef001a14740c982270a92058200dc01901de003400d80f7086a019c079401b803203bc57b80f308720c3c0894019807a003600c83550019006609d80190036017c06c4019803203bc04382a116a90066006808716aa006461a80f280330064089813b027e03ec219800d003602ec0438b5505820124209841701aa0e741a58b6701f2010c07a828b0d061a142e085a7025a013402e84f901c6030c641803880bb00341ce83fb0036057c2ff81968087095402140498032044c160801b0176021c5aa80fb035e194407a826103190066043801916a9003600d80bb010e2d5407d80f7001a012407985310876017407783ad0d2a0b040898019803204ea02ec0fb01ee0124079843b0a62003400d80bb010e2d54067813b022604fc1608ad919a203d4342868704c20b5c62585a70af6038413a812d169a01340b581e303de0bfa024c00d010e33645aa400d801a017c09d400d81e203dc00d808716aa03ec089843d0276003400e80f5190a02d407080f309ce07b401cc2550269006e0438b5501f6006c0798cd90ab603c417282e715ee03d408980f7087a04ec00ec13f04f630f200dc09f01f6006c21f80390225006e04f8355013e00e40778095013e03ec298808716aa044c055804900360c6419980b701ea05ac658801d0181006e08980ab012a03ec02e867f16a61c541a1801b003b0d0c06a833f0926027c27c80fb00ea044c0558cf90abe01ac177801d01c605e2035c08716aa30cc0c080f112ba02941b280c280bb03ec298808716aa32c407a8c3304aa03c403f81348037017407d83ad0a620f941f38099013611b403a80ab19f2027c1ba808716aa05cc06e80d5073a2a141cb86110c1e16e400d806b0e2a15e43428cb10ac203d40bd848d1866051c33180f080d705cc06e8493068e05b40a380f50cc6020a00dc33d0a62006c1cc80bd00d616a42458b76809301d407081b70d0619240248652817b006c1cc812c8093027c07780ab01f601d407081b70cfe2d4c38a834301aa0e741a4833f1706063432884130a6202f407a80c70cca030c024836e817b021c5aa80fb186602f407840c781f60c6c03a81b70d0a169c0b980f502e205d45748075025604fc09d40b789f211da02ec09f00ea03ec298808716aa185c30c8b530d0206dc658856101c203d42458c3300ba1c5407880c50225025604f8095007300e409d409580ea044c05b809501e102de03a808716aa08546198273033a08040bc8ab0813f03dc05b809e80eb157c04382b500e902f6693813a816f02dc07884eb01f6031c05e8134818f021c12a8b54816f13ac07d843b0a620b042b086850b4e021c5aa8215186603d409d8a3f021203ba05ac0870aca2d52043c087013f044c063813a810f08ec0808087013e03ca043c0b7016a0ed41ac80fb087e021a05ec1ed027502de07d8135016a0814169809d0a720d5407b8b950d02175411f40b581de03ec21f813b017e04fc50a8c110b46122c1c440ab817e04ea051c05113ad027e57b8bc9165613fc0d8408781e20ac409d4085829202740a5401d81ea267407d40018102156c03682b905820bdc000801d007615c4091401d8102156c03682f70002156c0c5801184aa) (ReplayFast.packedGroup 5 0x1c0378016800f09bc5ed83ed006a00140378007001900660098005173200640188035044602fc0d4401793a614144e6400584de00141c78016800b09bc031800504de005c013819f002600d400e811d016100760028027002e067c1378069176900160298017003a09bc0378ab10ab6007c0d0819d011a00140f9803b0ad61c4a00fccbf008500762ad802904dd005e1378063002e004c1378035001603ac00e4017802e002e00581b8802f007c1378013006a005c00ec0690779005e00f826f002600d402080e5002e0fb400e806f002a08cc01e800e803b271c08b8a0a802f004c013803501d203b40cf80228027003c015801317220e82009c045007e007c022800d16ca2e6406f80210ae2004c00b802e801b009c1b3400784aa018c0038015001a00b400e803100c9002e0058052808b0954003826f001a00540dc4027804e2594024826f0a8a152417680070a4200d40378063008a252c0928954804f009c023404984de00d4024898712ca04740318950809309bc01a80490242047c031894e809309bc01a89630252018c4a540478a92014a022c23d042e09440394043804a3424053403f8016339a003c00700a500f62e485050b8900ee04681f3029900d601a8571001d00d601a806c8013140c00440058782001201cc503009500de281818e801f003c0024031835a0012017c199000900b6281818a803b068c002401b8a061f4200ccb230009005e23e800480270e7c002400b964600262ad8af71932002c16f808d05b60b8400c8009002e039c0c48067002500665b08bd700322bdc004c0090016056c0058111011a157c3268cd900b604bc21b813f021a02fc31885a9036a019c0ab401980f22bdc005855f0c9a2d840338cd90442062405c80130356016a009c005002615c40ad4013883202fc1a2843702ae0f8c38a400d85b608540c2400b8abe00142ad82e10ae2016c2ad82e1000a007c005805103ea2e442b8806705b602b44e68085001a10f44f9400d8ab60b84002801f001601440fa8b9113e2019c16d82ad027e15c40b2815502a6278405689cd016601c44f78391072603242c1803102de04dc0ea8313147d002e57b8067008a00140fa8af70ab60b6c1708549001a002c04e8571024d0036033838c80172bdc0338b2b04de0cc40378a4b149a0f6c52840098ae200160058545000a0fec00680090ab6019c1568af7006e006466c831d04920edc195801b09ee01ec00980c50039006e005801919b2003400d80048033002c0338af7006e156c1568009020200141fd800d00760064022874d005e1a8c16c88b116c220da00cc009020200ec005806715ee)) (q (ReplayFast.packedGroup 2 0xac000806f0472013c0b1806908be02a41e2847b01160c2c0018469038e00dc0198285065e00e406f8ad7055e0e441bc837680031ad40048091000a2c6c0088025006a00ac13a8bef053a09a403781e900021a5c21c801b00a9001e00286b501b10016137806304de2f6c1f68019006a004c002811b023e) (q (ReplayFast.packedGroup 1 0x182004c1450895001e000801101023172001c00716ca017a000c0010102001a000c26f028a005403180090022083c35a800516362d3c0128bdb0a92) (ReplayFast.packedGroup 0 0x2c007802b0002001c00185490012001458b8445041e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16946 : (runProg 6 (evenMask 217) (s16946,get4 s16946 0) p16946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h32 h64 h72 h78 h96 h106 h111 h112 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u72 (R u68 Z160 68) 72)
  have u66 := (R u72 (R u68 Z164 68) 72)
  have u76 := (R u72 (R u68 Z168 68) 72)
  have u84 := (R u72 (R u68 Z169 68) 72)
  have u100 := (R u72 (R u68 Z170 68) 72)
  have u8 := (R u72 Z334 72)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u112 (R u106 Z2280 106) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s16946 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5166,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z7013 u111 111),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2319,Z3674⟩,⟨⟨(R u65 Z422 65),Z5463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1506,Z7373,Z1506,Z1506⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),Z3883⟩,⟨⟨Z705,Z5741,Z705,Z705⟩,(R u1 Z1663 1),(R u117 Z2848 117),(R Z4751 u78 78)⟩,⟨⟨Z961,Z6553,Z961,Z961⟩,Z2001,Z3353,Z4936⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5231,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1310 u28 28),Z7128,(R Z1310 u28 28),(R Z1310 u28 28)⟩,(R u112 Z2377 112),Z3726⟩,⟨⟨Z517,Z5505,Z517,Z517⟩,⟨Z1535,Z7591,Z1535,Z1535⟩,(R u117 Z2742 117),Z4165⟩,⟨⟨Z721,Z5812,Z721,Z721⟩,Z1782,(R u121 Z2940 121),(R Z4787 u78 78)⟩,⟨⟨(R u117 Z1064 117),Z6781,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u112 (R u72 Z2065 72) 112),Z3458,Z5008⟩⟩,⟨⟨⟨Z228,Z5291,Z228,Z228⟩,⟨Z1367,Z7193,Z1367,Z1367⟩,Z2421,Z3783⟩,⟨⟨Z608,Z5577,Z608,Z608⟩,⟨(R u32 Z1563 32),Z7744,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u53 Z2759 53),Z4493⟩,⟨⟨(R u32 Z770 32),Z5865,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u53 Z1874 53),(R u57 (R u53 Z3123 53) 57),(R Z4850 u78 78)⟩,⟨⟨Z1124,(R (R Z6875 u108 108) u111 111),Z1124,Z1124⟩,(R u121 Z2126 121),Z3531,Z5050⟩⟩,⟨⟨⟨(R u72 (R u68 Z361 68) 72),Z5393,(R u72 (R u68 Z361 68) 72),(R u72 (R u68 Z361 68) 72)⟩,⟨Z1472,(R Z7260 u108 108),Z1472,Z1472⟩,(R Z2582 u52 52),Z3837⟩,⟨⟨Z655,Z5686,Z655,Z655⟩,Z1595,(R u53 Z2809 53),Z4645⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z6256,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,Z1945,Z3237,(R Z4900 u78 78)⟩,⟨⟨Z1164,Z6934,Z1164,Z1164⟩,Z2198,Z3594,Z5107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5179,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1248 57),Z7044,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2342 u111 111),Z3683⟩,⟨⟨(R u65 Z430 65),Z5479,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1511 32),(R Z7392 u111 111),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2725 53),(R Z3977 u78 78)⟩,⟨⟨Z709,Z5746,Z709,Z709⟩,(R u65 Z1700 65),(R u116 Z2904 116),(R Z4759 u78 78)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6722,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2026,Z3373,Z4962⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5257,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u92 Z1315 92),Z7154,(R u92 Z1315 92),(R u92 Z1315 92)⟩,(R u112 (R u106 Z2386 106) 112),Z3735⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5531,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7618 u108 108),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u117 Z2747 117),Z4185⟩,⟨⟨Z725,Z5827,Z725,Z725⟩,Z1808,(R u57 Z2951 57),(R Z4807 u78 78)⟩,⟨⟨Z1087,(R Z6803 u111 111),Z1087,Z1087⟩,(R u112 (R u72 Z2076 72) 112),Z3467,Z5024⟩⟩,⟨⟨⟨(R u72 Z270 72),Z5308,(R u72 Z270 72),(R u72 Z270 72)⟩,⟨(R u92 Z1372 92),Z7229,(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R (R u112 (R Z2504 u111 111) 112) u128 128),Z3789⟩,⟨⟨Z638,Z5583,Z638,Z638⟩,⟨Z1567,(R (R Z7760 u108 108) u111 111),Z1567,Z1567⟩,(R u53 Z2763 53),Z4533⟩,⟨⟨(R u65 Z840 65),Z5989,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u53 Z1891 53),(R u121 (R u117 Z3149 117) 121),(R Z4858 u78 78)⟩,⟨⟨Z1128,Z6901,Z1128,Z1128⟩,(R u106 Z2171 106),Z3539,Z5064⟩⟩,⟨⟨⟨(R u72 (R u68 Z371 68) 72),Z5413,(R u72 (R u68 Z371 68) 72),(R u72 (R u68 Z371 68) 72)⟩,⟨Z1481,(R Z7280 u111 111),Z1481,Z1481⟩,(R u116 Z2599 116),Z3861⟩,⟨⟨Z659,Z5703,Z659,Z659⟩,Z1599,(R u53 Z2819 53),Z4689⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z6312,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,Z1971,(R (R Z3263 u111 111) u123 123),Z4912⟩,⟨⟨Z1179,(R Z6968 u111 111),Z1179,Z1179⟩,Z2230,Z3619,Z5136⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5186,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u121 Z1270 121),(R Z7065 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2347 u111 111),Z3691⟩,⟨⟨(R Z464 u42 42),Z5486,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1515 32),(R Z7450 u111 111),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2732 53),(R Z4025 u78 78)⟩,⟨⟨Z713,Z5792,Z713,Z713⟩,(R Z1736 u42 42),(R u57 Z2917 57),(R Z4766 u78 78)⟩,⟨⟨Z1023,Z6736,Z1023,Z1023⟩,Z2033,Z3390,Z4978⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5264,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u92 Z1325 92),(R Z7167 u111 111),(R u92 Z1325 92),(R u92 Z1325 92)⟩,Z2413,Z3741⟩,⟨⟨(R u4 Z548 4),Z5555,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1555 32),(R Z7657 u111 111),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u117 Z2751 117),Z4293⟩,⟨⟨Z734,Z5833,Z734,Z734⟩,(R (R Z1816 u67 67) u100 100),(R u57 Z3011 57),(R Z4822 u78 78)⟩,⟨⟨Z1097,(R Z6826 u111 111),Z1097,Z1097⟩,(R u57 Z2102 57),Z3488,Z5032⟩⟩,⟨⟨⟨Z301,Z5338,Z301,Z301⟩,⟨Z1384,(R Z7235 u111 111),Z1384,Z1384⟩,(R u57 (R u53 Z2518 53) 57),Z3805⟩,⟨⟨Z644,Z5658,Z644,Z644⟩,⟨Z1571,(R Z7800 u111 111),Z1571,Z1571⟩,(R u117 Z2783 117),Z4601⟩,⟨⟨Z859,(R Z6092 u111 111),Z859,Z859⟩,(R u117 Z1907 117),(R u64 Z3174 64),(R Z4875 u78 78)⟩,⟨⟨Z1141,Z6910,Z1141,Z1141⟩,(R (R (R u106 Z2186 106) u108 108) u122 122),Z3570,Z5072⟩⟩,⟨⟨⟨(R u72 (R u68 Z378 68) 72),Z5429,(R u72 (R u68 Z378 68) 72),(R u72 (R u68 Z378 68) 72)⟩,⟨Z1498,(R Z7304 u111 111),Z1498,Z1498⟩,(R Z2635 u52 52),Z3875⟩,⟨⟨Z663,Z5719,Z663,Z663⟩,(R Z1604 u96 96),(R u117 Z2834 117),Z4713⟩,⟨⟨Z924,Z6409,Z924,Z924⟩,Z1975,(R u64 (R u32 Z3279 32) 64),Z4917⟩,⟨⟨(R u32 Z1184 32),(R Z6977 u108 108),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R (R Z2263 u42 42) u48 48) u60 60),Z3635,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5214,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1277 121),Z7097,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2358,Z3719⟩,⟨⟨Z500,Z5497,Z500,Z500⟩,⟨Z1519,(R Z7509 u111 111),Z1519,Z1519⟩,(R u117 Z2738 117),Z4101⟩,⟨⟨Z717,Z5806,Z717,Z717⟩,Z1765,(R u57 Z2926 57),(R Z4780 u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z6761 u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2055 u8 8) u48 48),Z3427,Z5001⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5283,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1339 u122 122),Z7184,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2417,Z3776⟩,⟨⟨(R u4 Z564 4),Z5564,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1559 32),Z7734,(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u53 Z2755 53),Z4361⟩,⟨⟨Z743,Z5858,Z743,Z743⟩,(R u4 Z1831 4),(R u57 Z3015 57),(R Z4841 u78 78)⟩,⟨⟨Z1102,(R Z6853 u111 111),Z1102,Z1102⟩,(R u121 (R u106 Z2119 106) 121),Z3501,Z5043⟩⟩,⟨⟨⟨(R Z306 u8 8),Z5371,(R Z306 u8 8),(R Z306 u8 8)⟩,⟨Z1447,(R Z7252 u108 108),Z1447,Z1447⟩,(R u121 (R u117 Z2544 117) 121),Z3830⟩,⟨⟨(R Z648 u78 78),Z5676,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1591,(R (R Z7834 u108 108) u111 111),Z1591,Z1591⟩,(R u117 Z2787 117),Z4617⟩,⟨⟨Z895,Z6197,Z895,Z895⟩,(R u117 Z1917 117),(R (R Z3206 u122 122) u128 128),(R Z4893 u78 78)⟩,⟨⟨Z1153,Z6917,Z1153,Z1153⟩,Z2191,Z3579,Z5096⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5452,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1502 32),Z7353,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u116 Z2693 116),Z3879⟩,⟨⟨Z669,Z5724,Z669,Z669⟩,(R u64 (R u32 Z1621 32) 64),(R u117 Z2844 117),Z4729⟩,⟨⟨Z941,Z6537,Z941,Z941⟩,Z1984,Z3337,Z4929⟩,⟨⟨(R u32 Z1197 32),(R Z6998 u111 111),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R (R Z2268 u42 42) u48 48) u60 60),Z3644,Z5159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5168,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R Z7019 u111 111),Z1235,Z1235⟩,Z2320,Z3675⟩,⟨⟨(R u65 Z424 65),Z5475,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1508,(R Z7380 u111 111),Z1508,Z1508⟩,(R u53 Z2721 53),Z3884⟩,⟨⟨Z706,Z5742,Z706,Z706⟩,(R u65 Z1689 65),Z2859,(R Z4752 u78 78)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6557 u111 111),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2003,Z3355,Z4948⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5233,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1311 u28 28),(R Z7134 u111 111),(R Z1311 u28 28),(R Z1311 u28 28)⟩,(R u106 Z2379 106),Z3727⟩,⟨⟨Z531,Z5508,Z531,Z531⟩,⟨Z1544,(R Z7594 u111 111),Z1544,Z1544⟩,(R u117 Z2743 117),Z4169⟩,⟨⟨Z722,Z5813,Z722,Z722⟩,Z1787,(R u121 Z2943 121),(R Z4795 u78 78)⟩,⟨⟨(R u117 Z1065 117),Z6783,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u72 Z2066 72),Z3462,Z5010⟩⟩,⟨⟨⟨Z248,Z5302,Z248,Z248⟩,⟨(R u92 Z1368 92),Z7198,(R u92 Z1368 92),(R u92 Z1368 92)⟩,(R u112 Z2495 112),Z3784⟩,⟨⟨Z609,Z5579,Z609,Z609⟩,⟨Z1564,(R Z7749 u108 108),Z1564,Z1564⟩,(R u53 Z2760 53),Z4497⟩,⟨⟨(R (R Z780 u8 8) u48 48),Z5868,(R (R Z780 u8 8) u48 48),(R (R Z780 u8 8) u48 48)⟩,(R u53 Z1879 53),(R u121 (R u117 Z3136 117) 121),(R Z4854 u78 78)⟩,⟨⟨Z1125,(R Z6878 u111 111),Z1125,Z1125⟩,(R u121 Z2128 121),Z3533,Z5052⟩⟩,⟨⟨⟨(R u72 (R u68 Z365 68) 72),Z5396,(R u72 (R u68 Z365 68) 72),(R u72 (R u68 Z365 68) 72)⟩,⟨Z1473,Z7261,Z1473,Z1473⟩,(R Z2583 u52 52),Z3840⟩,⟨⟨Z656,Z5696,Z656,Z656⟩,Z1596,(R u53 Z2810 53),Z4673⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z6260,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,Z1947,(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z4903 u78 78)⟩,⟨⟨Z1176,Z6936,Z1176,Z1176⟩,Z2207,Z3595,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5181,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1251 57),(R Z7050 u111 111),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2344 u111 111),Z3684⟩,⟨⟨(R u65 Z431 65),Z5480,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1512 32),Z7413,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u53 Z2728 53),(R Z3985 u78 78)⟩,⟨⟨Z710,Z5748,Z710,Z710⟩,(R u65 Z1703 65),(R Z2909 u128 128),(R Z4760 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z6728 u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2027 u111 111),Z3382,Z4965⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5259,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u92 Z1316 92),(R Z7155 u111 111),(R u92 Z1316 92),(R u92 Z1316 92)⟩,(R u112 Z2388 112),Z3737⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5538,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7620 u111 111),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u117 Z2748 117),Z4233⟩,⟨⟨Z728,Z5828,Z728,Z728⟩,(R (R Z1813 u67 67) u100 100),(R u57 Z2953 57),(R Z4809 u78 78)⟩,⟨⟨Z1088,Z6808,Z1088,Z1088⟩,Z2083,Z3469,Z5025⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5309,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u92 Z1373 92),Z7231,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),Z3791⟩,⟨⟨Z639,Z5586,Z639,Z639⟩,⟨Z1568,(R Z7779 u111 111),Z1568,Z1568⟩,(R u117 Z2780 117),Z4537⟩,⟨⟨(R u65 Z843 65),Z6040,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1900 117),Z3158,(R Z4868 u78 78)⟩,⟨⟨Z1129,Z6902,Z1129,Z1129⟩,(R u106 Z2180 106),Z3540,Z5067⟩⟩,⟨⟨⟨(R u72 (R u68 Z372 68) 72),Z5414,(R u72 (R u68 Z372 68) 72),(R u72 (R u68 Z372 68) 72)⟩,⟨Z1495,(R Z7287 u111 111),Z1495,Z1495⟩,(R Z2611 u122 122),Z3866⟩,⟨⟨Z660,Z5704,Z660,Z660⟩,(R Z1600 u96 96),(R u53 Z2820 53),Z4693⟩,⟨⟨Z917,Z6316,Z917,Z917⟩,Z1972,(R u64 Z3266 64),Z4913⟩,⟨⟨Z1180,Z6972,Z1180,Z1180⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),Z3620,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5188,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1271 121),Z7070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2348,Z3692⟩,⟨⟨(R u106 Z476 106),Z5487,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 Z1516 32),(R Z7458 u111 111),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u53 Z2735 53),(R Z4029 u78 78)⟩,⟨⟨Z714,Z5794,Z714,Z714⟩,(R u106 Z1743 106),(R u57 Z2918 57),(R Z4767 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z6738,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2036,Z3413,Z4994⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5266,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u92 Z1326 92),Z7173,(R u92 Z1326 92),(R u92 Z1326 92)⟩,Z2414,Z3756⟩,⟨⟨(R u4 Z555 4),Z5557,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1556 32),(R Z7670 u111 111),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u117 Z2752 117),Z4297⟩,⟨⟨Z736,Z5834,Z736,Z736⟩,(R Z1817 u67 67),(R u57 Z3012 57),(R Z4824 u78 78)⟩,⟨⟨Z1098,Z6839,Z1098,Z1098⟩,(R u121 (R u106 Z2112 106) 121),Z3489,Z5034⟩⟩,⟨⟨⟨(R Z302 u8 8),Z5339,(R Z302 u8 8),(R Z302 u8 8)⟩,⟨(R Z1393 u123 123),Z7248,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u57 (R u53 Z2524 53) 57),Z3806⟩,⟨⟨Z645,Z5659,Z645,Z645⟩,⟨Z1572,(R Z7805 u111 111),Z1572,Z1572⟩,(R u117 Z2784 117),Z4605⟩,⟨⟨Z864,Z6129,Z864,Z864⟩,(R u117 Z1909 117),Z3183,(R Z4879 u78 78)⟩,⟨⟨Z1146,Z6911,Z1146,Z1146⟩,(R (R u106 Z2187 106) u122 122),Z3574,Z5074⟩⟩,⟨⟨⟨(R u72 (R u68 Z379 68) 72),Z5430,(R u72 (R u68 Z379 68) 72),(R u72 (R u68 Z379 68) 72)⟩,⟨Z1499,(R Z7317 u111 111),Z1499,Z1499⟩,Z2639,Z3876⟩,⟨⟨Z664,Z5720,Z664,Z664⟩,(R u32 Z1614 32),(R u117 Z2835 117),Z4715⟩,⟨⟨Z928,Z6453,Z928,Z928⟩,Z1976,Z3317,Z4919⟩,⟨⟨Z1186,(R Z6979 u111 111),Z1186,Z1186⟩,(R (R Z2264 u42 42) u48 48),Z3637,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5218,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1279 121),Z7101,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2368,Z3721⟩,⟨⟨Z506,Z5498,Z506,Z506⟩,⟨Z1520,(R Z7528 u111 111),Z1520,Z1520⟩,(R u117 Z2739 117),Z4113⟩,⟨⟨Z718,Z5807,Z718,Z718⟩,Z1773,(R u57 Z2927 57),(R Z4782 u78 78)⟩,⟨⟨(R u117 Z1056 117),Z6764,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2056 u8 8) u48 48),Z3451,Z5003⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5284,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1341,(R Z7185 u111 111),Z1341,Z1341⟩,Z2418,Z3778⟩,⟨⟨Z599,Z5565,Z599,Z599⟩,⟨(R u32 Z1560 32),Z7735,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u53 Z2756 53),Z4405⟩,⟨⟨Z748,Z5859,Z748,Z748⟩,(R u4 Z1833 4),(R u57 (R u53 Z3110 53) 57),(R Z4845 u78 78)⟩,⟨⟨Z1113,Z6859,Z1113,Z1113⟩,(R u121 Z2121 121),Z3505,Z5046⟩⟩,⟨⟨⟨(R u72 Z315 72),Z5372,(R u72 Z315 72),(R u72 Z315 72)⟩,⟨Z1469,Z7253,Z1469,Z1469⟩,(R u121 (R u117 Z2550 117) 121),Z3831⟩,⟨⟨(R Z649 u78 78),Z5678,(R Z649 u78 78),(R Z649 u78 78)⟩,Z1592,(R u117 Z2788 117),Z4629⟩,⟨⟨Z897,Z6236,Z897,Z897⟩,Z1919,(R (R Z3207 u122 122) u128 128),(R Z4894 u78 78)⟩,⟨⟨Z1154,Z6923,Z1154,Z1154⟩,Z2194,Z3589,Z5098⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5453,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1503 32),Z7356,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u124 (R u116 Z2694 116) 124),Z3880⟩,⟨⟨Z670,Z5728,Z670,Z670⟩,(R u64 (R u32 Z1622 32) 64),(R u117 Z2845 117),(R Z4747 u78 78)⟩,⟨⟨Z943,Z6541,Z943,Z943⟩,Z1986,Z3339,Z4932⟩,⟨⟨Z1212,(R Z7006 u111 111),Z1212,Z1212⟩,Z2295,Z3647,Z5161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5171,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1239 57),(R (R Z7028 u108 108) u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2321,Z3677⟩,⟨⟨(R u65 Z427 65),Z5476,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1509,(R Z7385 u111 111),Z1509,Z1509⟩,(R u53 Z2722 53),Z3885⟩,⟨⟨Z707,Z5743,Z707,Z707⟩,(R u65 Z1692 65),(R u64 Z2879 64),(R Z4754 u78 78)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6560 u111 111),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2010,Z3357,Z4952⟩⟩,⟨⟨⟨(R u4 Z149 4),Z5234,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1313,(R Z7142 u111 111),Z1313,Z1313⟩,(R u106 Z2380 106),Z3729⟩,⟨⟨Z538,Z5528,Z538,Z538⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7609 u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u117 Z2744 117),Z4173⟩,⟨⟨Z723,Z5816,Z723,Z723⟩,Z1789,(R u121 Z2944 121),(R Z4797 u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z6790 u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u112 Z2070 112),Z3464,Z5011⟩⟩,⟨⟨⟨(R Z251 u8 8),Z5305,(R Z251 u8 8),(R Z251 u8 8)⟩,⟨(R u92 Z1369 92),(R Z7199 u111 111),(R u92 Z1369 92),(R u92 Z1369 92)⟩,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z3786⟩,⟨⟨Z615,Z5580,Z615,Z615⟩,⟨Z1565,Z7750,Z1565,Z1565⟩,(R u53 Z2761 53),Z4505⟩,⟨⟨(R u112 (R u72 Z793 72) 112),Z5871,(R u112 (R u72 Z793 72) 112),(R u112 (R u72 Z793 72) 112)⟩,(R u53 Z1885 53),(R u121 (R u117 Z3142 117) 121),(R Z4855 u78 78)⟩,⟨⟨Z1126,Z6892,Z1126,Z1126⟩,(R u106 Z2167 106),Z3534,Z5053⟩⟩,⟨⟨⟨(R u72 (R u68 Z366 68) 72),Z5407,(R u72 (R u68 Z366 68) 72),(R u72 (R u68 Z366 68) 72)⟩,⟨Z1476,(R Z7262 u111 111),Z1476,Z1476⟩,(R Z2584 u52 52),Z3841⟩,⟨⟨Z657,Z5697,Z657,Z657⟩,Z1597,(R u53 Z2817 53),Z4677⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R Z6284 u111 111),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,Z1948,(R (R Z3259 u123 123) u128 128),Z4904⟩,⟨⟨Z1177,Z6937,Z1177,Z1177⟩,Z2210,Z3596,Z5113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5182,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1265 121),Z7053,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2345 u111 111),Z3686⟩,⟨⟨Z440,Z5482,Z440,Z440⟩,⟨(R u32 Z1513 32),Z7424,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2729 53),(R Z3993 u78 78)⟩,⟨⟨Z711,Z5749,Z711,Z711⟩,Z1706,(R u57 Z2914 57),(R Z4762 u78 78)⟩,⟨⟨(R u4 Z976 4),Z6732,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2028 u111 111),Z3384,Z4975⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u8 8),Z5260,(R (R u4 Z158 4) u8 8),(R (R u4 Z158 4) u8 8)⟩,⟨(R u92 Z1317 92),(R Z7160 u111 111),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u106 Z2391 106),Z3738⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5540,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1553,Z7646,Z1553,Z1553⟩,(R u117 Z2749 117),Z4237⟩,⟨⟨Z729,Z5830,Z729,Z729⟩,(R (R Z1814 u67 67) u100 100),(R u57 Z2955 57),(R Z4811 u78 78)⟩,⟨⟨Z1090,(R Z6815 u111 111),Z1090,Z1090⟩,(R u57 Z2095 57),Z3471,Z5027⟩⟩,⟨⟨⟨Z281,Z5312,Z281,Z281⟩,⟨(R u92 Z1375 92),(R Z7233 u108 108),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R (R u112 (R Z2506 u108 108) 112) u128 128),Z3801⟩,⟨⟨Z640,Z5654,Z640,Z640⟩,⟨Z1569,(R Z7784 u111 111),Z1569,Z1569⟩,(R u117 Z2781 117),Z4545⟩,⟨⟨(R u65 Z845 65),Z6061,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1903 117),(R u64 Z3170 64),(R Z4872 u78 78)⟩,⟨⟨Z1135,Z6905,Z1135,Z1135⟩,(R (R (R u106 Z2183 106) u108 108) u122 122),Z3566,Z5069⟩⟩,⟨⟨⟨(R u72 (R u68 Z373 68) 72),Z5417,(R u72 (R u68 Z373 68) 72),(R u72 (R u68 Z373 68) 72)⟩,⟨Z1496,Z7297,Z1496,Z1496⟩,Z2613,Z3868⟩,⟨⟨Z661,Z5707,Z661,Z661⟩,(R Z1602 u96 96),(R u53 Z2821 53),Z4701⟩,⟨⟨Z918,(R Z6340 u111 111),Z918,Z918⟩,Z1973,(R u64 (R u32 Z3268 32) 64),Z4915⟩,⟨⟨Z1181,Z6973,Z1181,Z1181⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),Z3632,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5189,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1274 121),Z7072,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2356,Z3696⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),Z5494,(R (R (R Z487 u66 66) u76 76) u78 78),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,⟨Z1517,(R Z7471 u111 111),Z1517,Z1517⟩,(R u53 Z2736 53),(R Z4033 u78 78)⟩,⟨⟨Z715,Z5795,Z715,Z715⟩,(R u106 Z1755 106),(R u57 Z2920 57),(R Z4768 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z6745 u111 111),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2052 u8 8) u48 48),Z3422,Z4997⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5267,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u92 Z1328 92),Z7178,(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2415,Z3763⟩,⟨⟨(R u4 Z557 4),Z5558,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1557 32),(R Z7675 u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2753,Z4305⟩,⟨⟨Z737,Z5837,Z737,Z737⟩,(R u4 Z1822 4),(R u57 Z3013 57),(R Z4825 u78 78)⟩,⟨⟨Z1100,(R Z6845 u111 111),Z1100,Z1100⟩,(R u121 (R u106 Z2115 106) 121),Z3498,Z5035⟩⟩,⟨⟨⟨(R Z303 u8 8),Z5361,(R Z303 u8 8),(R Z303 u8 8)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z7250,(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩,(R u57 (R u53 Z2525 53) 57),Z3823⟩,⟨⟨(R Z646 u78 78),Z5661,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1573,(R Z7820 u111 111),Z1573,Z1573⟩,(R u117 Z2785 117),Z4613⟩,⟨⟨Z882,Z6172,Z882,Z882⟩,(R u117 Z1911 117),Z3204,(R Z4881 u78 78)⟩,⟨⟨Z1150,Z6913,Z1150,Z1150⟩,(R (R (R u106 Z2188 106) u108 108) u122 122),Z3575,Z5084⟩⟩,⟨⟨⟨Z387,Z5448,Z387,Z387⟩,⟨Z1500,Z7333,Z1500,Z1500⟩,(R u116 Z2649 116),Z3877⟩,⟨⟨Z666,Z5721,Z666,Z666⟩,(R u64 (R u32 Z1615 32) 64),(R u117 Z2836 117),Z4717⟩,⟨⟨Z930,Z6456,Z930,Z930⟩,Z1977,Z3319,Z4920⟩,⟨⟨(R u32 Z1191 32),Z6992,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R (R Z2265 u42 42) u48 48) u60 60),Z3639,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5220,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1280 121),Z7108,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u112 (R u106 Z2375 106) 112),Z3722⟩,⟨⟨Z512,Z5499,Z512,Z512⟩,⟨Z1531,Z7548,Z1531,Z1531⟩,(R u117 Z2740 117),Z4141⟩,⟨⟨Z719,Z5809,Z719,Z719⟩,Z1776,(R u57 Z2928 57),(R Z4783 u78 78)⟩,⟨⟨(R u117 Z1058 117),Z6769,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u112 Z2058 112),Z3455,Z5004⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5288,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1363 u28 28),Z7190,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2419,Z3780⟩,⟨⟨Z602,Z5575,Z602,Z602⟩,⟨(R u32 Z1561 32),(R Z7736 u108 108),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u53 Z2757 53),Z4413⟩,⟨⟨Z758,Z5862,Z758,Z758⟩,(R u4 Z1836 4),(R u57 (R u53 Z3116 53) 57),(R Z4847 u78 78)⟩,⟨⟨Z1119,Z6865,Z1119,Z1119⟩,(R u121 Z2123 121),Z3527,Z5047⟩⟩,⟨⟨⟨Z327,Z5388,Z327,Z327⟩,⟨Z1470,(R Z7254 u111 111),Z1470,Z1470⟩,(R u121 (R u117 Z2551 117) 121),Z3833⟩,⟨⟨Z653,Z5679,Z653,Z653⟩,Z1593,(R u117 Z2789 117),Z4633⟩,⟨⟨Z899,Z6244,Z899,Z899⟩,Z1937,(R Z3208 u128 128),(R Z4896 u78 78)⟩,⟨⟨Z1155,Z6928,Z1155,Z1155⟩,Z2196,Z3591,Z5100⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5460,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1504 32),(R Z7359 u111 111),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u124 (R u116 Z2697 116) 124),Z3881⟩,⟨⟨Z676,Z5730,Z676,Z676⟩,(R u64 (R u32 Z1626 32) 64),(R u117 Z2846 117),(R Z4749 u78 78)⟩,⟨⟨Z954,Z6545,Z954,Z954⟩,Z1995,Z3341,Z4933⟩,⟨⟨(R u72 Z1218 72),Z7009,(R u72 Z1218 72),(R u72 Z1218 72)⟩,Z2316,Z3651,Z5163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z5178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),(R Z7031 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2328,Z3679⟩,⟨⟨(R u65 Z428 65),Z5477,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1510,(R (R Z7389 u108 108) u111 111),Z1510,Z1510⟩,(R u53 Z2724 53),Z3886⟩,⟨⟨Z708,Z5745,Z708,Z708⟩,(R u65 Z1698 65),(R Z2882 u52 52),(R Z4756 u78 78)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6592 u111 111),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2025 u111 111),Z3359,Z4960⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5256,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1314 u28 28),Z7148,(R Z1314 u28 28),(R Z1314 u28 28)⟩,(R u112 (R u106 Z2385 106) 112),Z3733⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5530,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7615 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2745 117),Z4181⟩,⟨⟨Z724,Z5824,Z724,Z724⟩,Z1803,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4798 u78 78)⟩,⟨⟨(R u117 Z1069 117),Z6796,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u112 (R u72 Z2071 72) 112),Z3465,Z5021⟩⟩,⟨⟨⟨Z264,Z5306,Z264,Z264⟩,⟨(R u92 Z1370 92),Z7228,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),Z3787⟩,⟨⟨Z637,Z5582,Z637,Z637⟩,⟨Z1566,(R Z7751 u111 111),Z1566,Z1566⟩,(R u53 Z2762 53),Z4529⟩,⟨⟨(R u1 Z825 1),Z5914,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u53 Z1888 53),(R u121 (R u117 Z3148 117) 121),(R Z4857 u78 78)⟩,⟨⟨Z1127,(R Z6898 u111 111),Z1127,Z1127⟩,(R u106 Z2169 106),Z3538,Z5056⟩⟩,⟨⟨⟨(R u72 (R u68 Z367 68) 72),Z5411,(R u72 (R u68 Z367 68) 72),(R u72 (R u68 Z367 68) 72)⟩,⟨Z1479,(R Z7275 u111 111),Z1479,Z1479⟩,Z2585,Z3854⟩,⟨⟨Z658,Z5700,Z658,Z658⟩,Z1598,(R u53 Z2818 53),Z4685⟩,⟨⟨(R Z915 u66 66),Z6309,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1949,(R (R (R Z3260 u111 111) u123 123) u128 128),Z4907⟩,⟨⟨Z1178,(R Z6943 u111 111),Z1178,Z1178⟩,Z2215,Z3613,Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5183,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1268 121),Z7058,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2346,Z3689⟩,⟨⟨(R Z462 u42 42),Z5484,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u32 Z1514 32),(R Z7431 u111 111),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u53 Z2731 53),(R Z4001 u78 78)⟩,⟨⟨Z712,Z5752,Z712,Z712⟩,Z1712,(R u57 Z2916 57),(R Z4764 u78 78)⟩,⟨⟨(R u4 Z982 4),Z6733,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2030,Z3385,Z4977⟩⟩,⟨⟨⟨Z175,Z5263,Z175,Z175⟩,⟨Z1320,(R (R Z7164 u108 108) u111 111),Z1320,Z1320⟩,Z2412,Z3739⟩,⟨⟨(R Z545 u67 67),Z5541,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u32 Z1554 32),(R Z7649 u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u117 Z2750 117),Z4245⟩,⟨⟨Z732,Z5831,Z732,Z732⟩,(R (R Z1815 u67 67) u100 100),(R u57 Z3010 57),(R Z4812 u78 78)⟩,⟨⟨Z1093,Z6819,Z1093,Z1093⟩,(R u57 Z2100 57),Z3472,Z5028⟩⟩,⟨⟨⟨Z295,Z5325,Z295,Z295⟩,⟨Z1379,Z7234,Z1379,Z1379⟩,(R u57 (R u53 Z2512 53) 57),Z3803⟩,⟨⟨Z641,Z5655,Z641,Z641⟩,⟨Z1570,Z7797,Z1570,Z1570⟩,(R u117 Z2782 117),Z4549⟩,⟨⟨(R u65 Z851 65),Z6068,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1905 117),(R u64 Z3171 64),(R Z4874 u78 78)⟩,⟨⟨Z1137,Z6907,Z1137,Z1137⟩,(R (R (R u106 Z2185 106) u108 108) u122 122),Z3568,Z5071⟩⟩,⟨⟨⟨(R u72 (R u68 Z377 68) 72),Z5427,(R u72 (R u68 Z377 68) 72),(R u72 (R u68 Z377 68) 72)⟩,⟨Z1497,Z7298,Z1497,Z1497⟩,(R Z2634 u52 52),Z3873⟩,⟨⟨Z662,Z5717,Z662,Z662⟩,(R Z1603 u96 96),(R u53 Z2822 53),Z4705⟩,⟨⟨Z922,Z6361,Z922,Z922⟩,Z1974,(R u64 (R u32 Z3273 32) 64),Z4916⟩,⟨⟨Z1182,Z6976,Z1182,Z1182⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),Z3633,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5192,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1276 121),(R Z7079 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2357,Z3718⟩,⟨⟨Z493,Z5495,Z493,Z493⟩,⟨Z1518,(R (R Z7480 u108 108) u111 111),Z1518,Z1518⟩,(R u117 Z2737 117),(R Z4045 u78 78)⟩,⟨⟨Z716,Z5805,Z716,Z716⟩,(R (R Z1761 u66 66) u100 100),(R u57 Z2921 57),(R Z4778 u78 78)⟩,⟨⟨(R u53 Z1038 53),Z6755,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2054 u8 8) u48 48),Z3424,Z5000⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5281,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1331,Z7179,Z1331,Z1331⟩,Z2416,Z3775⟩,⟨⟨(R u4 Z561 4),Z5562,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1558 32),Z7733,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u53 Z2754 53),Z4349⟩,⟨⟨Z742,Z5856,Z742,Z742⟩,(R u4 Z1827 4),(R u57 Z3014 57),(R Z4838 u78 78)⟩,⟨⟨Z1101,(R Z6851 u108 108),Z1101,Z1101⟩,(R u121 (R u106 Z2117 106) 121),Z3500,Z5042⟩⟩,⟨⟨⟨(R Z304 u8 8),Z5364,(R Z304 u8 8),(R Z304 u8 8)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),Z7251,(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3829⟩,⟨⟨(R Z647 u78 78),Z5662,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1590,(R (R Z7824 u108 108) u111 111),Z1590,Z1590⟩,(R u117 Z2786 117),Z4615⟩,⟨⟨Z888,Z6193,Z888,Z888⟩,(R u117 Z1914 117),(R (R Z3205 u122 122) u128 128),(R Z4882 u78 78)⟩,⟨⟨Z1151,(R Z6914 u111 111),Z1151,Z1151⟩,Z2189,Z3577,Z5086⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1501 32),(R Z7340 u111 111),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z2665 u123 123),Z3878⟩,⟨⟨Z667,Z5723,Z667,Z667⟩,(R u64 (R u32 Z1616 32) 64),(R u117 Z2843 117),Z4719⟩,⟨⟨Z935,Z6533,Z935,Z935⟩,Z1982,Z3331,Z4923⟩,⟨⟨Z1195,Z6995,Z1195,Z1195⟩,(R (R Z2266 u42 42) u60 60),Z3641,Z5157⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5221,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1288,(R Z7115 u111 111),Z1288,Z1288⟩,(R u112 Z2376 112),Z3725⟩,⟨⟨Z515,Z5504,Z515,Z515⟩,⟨Z1533,(R Z7575 u111 111),Z1533,Z1533⟩,(R u117 Z2741 117),Z4145⟩,⟨⟨Z720,Z5810,Z720,Z720⟩,Z1779,(R u57 Z2929 57),(R Z4785 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z6776 u111 111),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u112 Z2064 112),Z3456,Z5007⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5290,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1364 u28 28),Z7192,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2420,Z3782⟩,⟨⟨Z603,Z5576,Z603,Z603⟩,⟨(R u32 Z1562 32),(R Z7738 u111 111),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2758 53),Z4489⟩,⟨⟨(R u32 Z761 32),Z5864,(R u32 Z761 32),(R u32 Z761 32)⟩,Z1871,(R u57 (R u53 Z3122 53) 57),(R Z4848 u78 78)⟩,⟨⟨Z1123,(R Z6871 u111 111),Z1123,Z1123⟩,(R u121 Z2125 121),Z3530,Z5049⟩⟩,⟨⟨⟨(R Z333 u67 67),Z5389,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1471,Z7258,Z1471,Z1471⟩,Z2560,Z3835⟩,⟨⟨Z654,Z5683,Z654,Z654⟩,Z1594,(R u53 Z2808 53),Z4641⟩,⟨⟨Z908,Z6253,Z908,Z908⟩,Z1939,Z3211,(R Z4899 u78 78)⟩,⟨⟨Z1157,(R Z6929 u111 111),Z1157,Z1157⟩,Z2197,Z3593,Z5101⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1505,(R Z7367 u111 111),Z1505,Z1505⟩,(R u124 (R u116 Z2703 116) 124),Z3882⟩,⟨⟨Z677,Z5731,Z677,Z677⟩,(R u32 (R Z1627 u28 28) 32),(R u117 Z2847 117),(R Z4750 u78 78)⟩,⟨⟨Z956,(R Z6549 u108 108),Z956,Z956⟩,Z1998,Z3351,Z4935⟩,⟨⟨(R u72 Z1224 72),Z7010,(R u72 Z1224 72),(R u72 Z1224 72)⟩,Z2318,Z3671,Z5164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16946 ok16946)
