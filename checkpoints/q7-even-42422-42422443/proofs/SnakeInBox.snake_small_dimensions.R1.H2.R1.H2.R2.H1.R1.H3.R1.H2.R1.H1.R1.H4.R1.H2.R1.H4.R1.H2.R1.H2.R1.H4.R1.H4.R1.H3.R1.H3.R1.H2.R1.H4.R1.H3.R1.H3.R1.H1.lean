import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s35668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 90117) (lf 90117)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 9371954895824997842998) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 8191345237617185357836) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686353) (lf 14362116182) (lf 16174686353) (lf 16174686353)) (node (lf 15101206729) (lf 9372081016405773746266) (lf 15101206729) (lf 15101206729)) (node (lf 7315693613) (lf 127553684439066) (lf 7315693613) (lf 7315693613))) (node (node (lf 14698111115) (lf 3449251) (lf 14698111115) (lf 14698111115)) (node (lf 12416639145) (lf 9298077842039919706156) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 1022407286104293408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 122057602613296) (lf 2023651) (lf 2023651))) (node (node (lf 96218610196643) (lf 95661001654277) (lf 96218610196643) (lf 96218610196643)) (node (lf 12685025441) (lf 1135002771931299886) (lf 12685025441) (lf 12685025441)) (node (lf 2072797) (lf 16845865020) (lf 2072797) (lf 2072797)) (lf 2056411))) (node (node (node (lf 106663500660870) (lf 3260711) (lf 106663500660870) (lf 106663500660870)) (node (lf 8707709976289488437388) (lf 131953073193006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 9298122885732774887482) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 8191201123528620867598) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 136354475212896) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761491) (lf 1022399588180606988) (lf 1761491) (lf 1761491)) (node (lf 7449927727) (lf 114359947362336) (lf 7449927727) (lf 7449927727))) (node (node (lf 12684894349) (lf 3506559) (lf 12684894349) (lf 12684894349)) (node (lf 105016045559987) (lf 9298276000423524368428) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043081) (lf 1022408385884373028) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564533) (lf 108864268189756) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825541159) (lf 138546787024901) (lf 3825541159) (lf 3825541159)) (node (lf 11953940559313576148996) (lf 981886979388424244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1843297) (lf 1022438075651555408) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700))) (node (node (node (lf 204817) (lf 3522869) (lf 204817) (lf 204817)) (node (lf 97318524477583) (lf 102266795671606) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415695) (lf 1008918473428697164) (lf 14027415695) (lf 14027415695)) (node (lf 1007725) (lf 7305658333195195957270) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 3375461) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 139654620758136) (lf 105015777091763) (lf 105015777091763)) (node (lf 2007237) (lf 1022405085873045518) (lf 2007237) (lf 2007237)) (node (lf 13577312605488510992432) (lf 104464611000356) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1843361) (lf 13690830855) (lf 1843361) (lf 1843361)) (node (lf 12685107373) (lf 8264961095818015064110) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 1022431475763118118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 127556100358206) (lf 16712130791) (lf 16712130791))) (node (node (lf 15637815465) (lf 1135019265344110668) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 1080981565829988404) (lf 1646665) (lf 1646665)) (node (lf 123710025212113) (lf 15571116136) (lf 123710025212113) (lf 123710025212113)) (lf 3227907))) (node (node (node (lf 1812045835) (lf 3195197) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688721) (lf 126456320278586) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978771065159822) (lf 9298140915524447191126) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056431) (lf 8191345243114743496726) (lf 2056431) (lf 2056431))) (node (node (lf 14362534022) (lf 3375473) (lf 14362534022) (lf 14362534022)) (node (lf 9076653869361651925142) (lf 1080958476085526572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1022407285433204758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 118758396592166) (lf 958563) (lf 958563))) (node (node (lf 88255274414891845003001860) (lf 16644104312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 9150548926545760272430) (lf 17114325179) (lf 17114325179)) (node (lf 68725718605901) (lf 1022435875017654328) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905641238713) (lf 120960238452816) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745452171) (lf 136347495727111) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 1135039055815114804) (lf 14564270277) (lf 14564270277)) (node (lf 811075) (lf 91268860657676) (lf 811075) (lf 811075)) (lf 3244301)))) (node (node (node (node (lf 548871) (lf 3178785) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9298276005921082507318) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 82472901722126) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11611021453) (lf 3211601) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 8855473106447699329120) (lf 16174948497) (lf 16174948497)) (node (lf 16980517101) (lf 96767761055776) (lf 16980517101) (lf 16980517101))) (node (node (lf 1319067) (lf 3375485) (lf 1319067) (lf 1319067)) (node (lf 136351858475176) (lf 9298122878036193493036) (lf 136351858475176) (lf 136351858475176)) (node (lf 66526963769431) (lf 1022420480244023328) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056403) (lf 104465953177656) (lf 2056403) (lf 2056403))) (node (node (lf 100617059360931) (lf 981880382318559237) (lf 100617059360931) (lf 100617059360931)) (node (lf 104466222612640) (lf 9298194936729743179822) (lf 104466222612640) (lf 104466222612640)) (node (lf 69825498701915) (lf 1022431477776384068) (lf 69825498701915) (lf 69825498701915)) (lf 68727329366077))) (node (node (node (lf 1105927) (lf 3457325) (lf 1105927) (lf 1105927)) (node (lf 34637904994343) (lf 12214255668) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1008908577824047162) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 108861181181966) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957263) (lf 3539291) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950764785700) (lf 16107044964) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134467) (lf 1022408384273760268) (lf 14430134467) (lf 14430134467)) (node (lf 1974511) (lf 122056528871456) (lf 1974511) (lf 1974511))) (node (node (lf 1810621) (lf 11677319173) (lf 1810621) (lf 1810621)) (node (lf 9224227824150620029082) (lf 918829986595897390) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930377) (lf 1022425978070679588) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 8191327249606954909756) (lf 2023543) (lf 2023543))) (node (node (lf 7046766629) (lf 1008908580172857402) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 1135009369000722484) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 1022438076188426328) (lf 53332690018385) (lf 53332690018385)) (lf 14093884496544902398014))) (node (node (node (lf 598041) (lf 3178809) (lf 598041) (lf 598041)) (node (lf 105015105904783) (lf 123157516910646) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040845521) (lf 9371954907919625748556) (lf 16040845521) (lf 16040845521)) (node (lf 909387) (lf 7674674279463350894614) (lf 909387) (lf 909387))) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 6862972516317008347180) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587159) (lf 1022418280012775438) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507192074449) (lf 118758262374436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (node (lf 16980091067) (lf 7896044228741662457902) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350227) (lf 11140882470) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783959) (lf 8191345268403510935620) (lf 17114783959) (lf 17114783959))) (node (node (lf 3154485291) (lf 1135024762902249558) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 119853479051316) (lf 7047028807) (lf 7047028807)) (node (lf 123710025113761) (lf 78074720927756) (lf 123710025113761) (lf 123710025113761)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 3350935) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 9371954913417183887446) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859755) (lf 87971265249306) (lf 1859755) (lf 1859755))) (node (node (lf 5972893719) (lf 3482023) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 1022425977131155478) (lf 135804653084887) (lf 135804653084887)) (node (lf 974931) (lf 127554489745446) (lf 974931) (lf 974931))) (node (node (lf 11275640994) (lf 17046683653) (lf 11275640994) (lf 11275640994)) (node (lf 105015911309487) (lf 981880382990008366) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305051) (lf 15235219512) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521933496) (lf 122060286967896) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1417261) (lf 1135033558995271782) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 1144052852273938484) (lf 15638143177) (lf 15638143177)) (node (lf 1859747) (lf 101164465455116) (lf 1859747) (lf 1859747)) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3326241) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 100067235512366) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 8486421110491804434490) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755045) (lf 87970459942926) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (node (lf 132505178579089) (lf 1144040757645852772) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484269) (lf 7969840204539308245024) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269901) (lf 3473789) (lf 1269901) (lf 1269901)) (node (lf 33539064487979) (lf 9298140892434703007788) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769369) (lf 1022435873407041568) (lf 66526963769369) (lf 66526963769369)) (node (lf 1728691) (lf 8191345261806441168952) (lf 1728691) (lf 1728691))) (node (node (lf 6715398561535624495238) (lf 1135002772669693998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294659) (lf 9298276001523035996206) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 1022431477910601798) (lf 140202833862875) (lf 140202833862875)) (lf 14020088513050675347516))) (node (node (node (lf 581639) (lf 3522863) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 14630469684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1116994970223149114) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465800) (lf 120955809267726) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288604689) (lf 3342685) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 131956831289446) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728709) (lf 1022431474018287628) (lf 1728709) (lf 1728709)) (node (lf 16040911023) (lf 8191147092427720228900) (lf 16040911023) (lf 16040911023))) (node (node (lf 158331889188880) (lf 1105972) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548349) (lf 1035923578652360750) (lf 1548349) (lf 1548349)) (node (lf 52233044189211) (lf 1022439172210409508) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147447) (lf 122058407919676) (lf 8121147447) (lf 8121147447))) (node (node (lf 11342766245) (lf 981896878013235276) (lf 11342766245) (lf 11342766245)) (node (lf 14430052551) (lf 112156897542196) (lf 14430052551) (lf 14430052551)) (node (lf 53332555800609) (lf 15235481688) (lf 53332555800609) (lf 53332555800609)) (lf 140203773386943))) (node (node (node (lf 1384583) (lf 3309881) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 136351656640566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 1135019264605716556) (lf 13624729743) (lf 13624729743)) (node (lf 614443) (lf 8191201127926667378710) (lf 614443) (lf 614443))) (node (node (lf 3422773267) (lf 3457383) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 9297942734051098345516) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470535) (lf 1022435872199081998) (lf 52232641470535) (lf 52232641470535)) (node (lf 132506789224625) (lf 96768163708966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (node (lf 16980091053) (lf 9297996778346138517550) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 1022425978875985968) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577650871) (lf 114362497499206) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959775267) (lf 1080983766396960858) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 123152013983796) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976714764496) (lf 84671790792716) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178761))) (node (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 13691027532) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632368042000) (lf 9298276023513268551766) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224444023323630321834) (lf 8191201130125690634266) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 837764095402262572) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976631447) (lf 1022439171270885398) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 103365904662576) (lf 679987) (lf 679987))) (node (node (lf 30239724216359) (lf 94567060111404) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019321196298414) (lf 9298140893534214635566) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 139103053766861) (lf 1022431477239513148) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121530463204868280) (lf 127558247841886) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 26941055082509) (lf 1135043454599921784) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 9150422830154240180278) (lf 6107521035) (lf 6107521035)) (node (lf 107598678076771388835266596) (lf 8191210129628363997196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 119858445107246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 8043744288718243676218) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 6936768483318561112078) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96216999387275) (lf 3211609) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266796662946) (lf 139652607492186) (lf 102266796662946) (lf 102266796662946)) (node (lf 1728595) (lf 9372063008604333998182) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 8191210140623480274976) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832607387) (lf 3383707) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124558541550665754) (lf 9371954890327439704108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 10738229280) (lf 15101272279) (lf 15101272279)) (node (lf 8121131109) (lf 7969849227131725791292) (lf 8121131109) (lf 8121131109))) (node (node (lf 8486322024707295297670) (lf 123154362794036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 981884780365135924) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 1044959921408114758) (lf 14967070935) (lf 14967070935)) (lf 1139548161054703836))) (node (node (node (lf 1630343) (lf 3309873) (lf 1630343) (lf 1630343)) (node (lf 97318524510375) (lf 16107044916) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 9372080998813587701818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 84672461881366) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10805715087) (lf 3440993) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 136355548954736) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777861) (lf 1044959917515800588) (lf 1777861) (lf 1777861)) (node (lf 1974385) (lf 7010609514903689986084) (lf 1974385) (lf 1974385))) (node (node (lf 1297089471455625232) (lf 12482723845) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810925) (lf 1144009971319865390) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909905995) (lf 1022413883576811558) (lf 52232909905995) (lf 52232909905995)) (node (lf 7986798679) (lf 114361960628286) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879653541) (lf 1035940073541779532) (lf 11879653541) (lf 11879653541)) (node (lf 15503777987) (lf 1135019264605519924) (lf 15503777987) (lf 15503777987)) (node (lf 12986944728738600517664) (lf 16846127196) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1148555359906676926))) (node (node (node (lf 1646761) (lf 3440955) (lf 1646761) (lf 1646761)) (node (lf 26941189365801) (lf 117660227125306) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040845455) (lf 9298239989218691383372) (lf 16040845455) (lf 16040845455)) (node (lf 2056429) (lf 108861718052886) (lf 2056429) (lf 2056429))) (node (node (lf 10256777027746147745798) (lf 3457387) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802505322647) (lf 918828887084269612) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 15234875406) (lf 65427317907479) (lf 65427317907479)) (node (lf 1085498367919390896) (lf 8191210143922015158310) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 918829988206706734) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 1044959919931719728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164280) (lf 122059079008326) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550774955) (lf 1035951068658057312) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 126450683117620) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976446263456) (lf 87970325725196) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293449))) (node (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 138552156323916) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432137) (lf 1135026961187111002) (lf 14027432137) (lf 14027432137)) (node (lf 7584194637) (lf 107762474844186) (lf 7584194637) (lf 7584194637))) (node (node (lf 1270064574753816586) (lf 3252619) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11511025036863824265240) (lf 8043699245025388494892) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 1022405086678351898) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 114361021104176) (lf 2007267) (lf 2007267))) (node (node (lf 56628540203047) (lf 1116987273641295879) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819308705) (lf 9371954891426951331886) (lf 12819308705) (lf 12819308705)) (node (lf 1843421) (lf 1022439173821022268) (lf 1843421) (lf 1843421)) (lf 1007707)) (node (node (lf 59927477723173) (lf 102266124582956) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 9150548930943806783542) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 108861046964236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227927))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 103915728511147) (lf 11543543852) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1035927976699265078) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394310) (lf 120955675049996) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887797121270329483268) (lf 3375437) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8855234388183685070992) (lf 126458199326806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 1035951066443448416) (lf 16174948553) (lf 16174948553)) (node (lf 8389501005) (lf 90170691190816) (lf 8389501005) (lf 8389501005))) (node (node (lf 14698373275) (lf 3473785) (lf 14698373275) (lf 14698373275)) (node (lf 16711622839) (lf 9371864818334892130348) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 1022408385615937568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 127555160834096) (lf 2023635) (lf 2023635))) (node (node (lf 100616656707747) (lf 95666571739182) (lf 100616656707747) (lf 100616656707747)) (node (lf 12416589985) (lf 1144009971320258606) (lf 12416589985) (lf 12416589985)) (node (lf 16980353229) (lf 1022435875420307518) (lf 16980353229) (lf 16980353229)) (lf 2056379))) (node (node (node (lf 106501) (lf 3309863) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8265123232001670463546) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 103363622961166) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140973581) (lf 3391835) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 138553498501216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794259) (lf 1022401787203895308) (lf 1794259) (lf 1794259)) (node (lf 8523735087) (lf 118757993938976) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832607393) (lf 3539327) (lf 14832607393) (lf 14832607393)) (node (lf 105015911276699) (lf 9372080991117006307372) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 1022413883442593828) (lf 15101272265) (lf 15101272265)) (node (lf 16980582645) (lf 7969930291925018607676) (lf 16980582645) (lf 16980582645))) (node (node (lf 7046766631) (lf 1008906381149601846) (lf 7046766631) (lf 7046766631)) (node (lf 13758931139) (lf 1008908577555300404) (lf 13758931139) (lf 13758931139)) (node (lf 53332690051161) (lf 1022439175163199568) (lf 53332690051161) (lf 53332690051161)) (lf 2089087))) (node (node (node (lf 335889) (lf 3408183) (lf 335889) (lf 335889)) (node (lf 105015240155279) (lf 112162400469046) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988999) (lf 8486511192379956658252) (lf 14966988999) (lf 14966988999)) (node (lf 893003) (lf 91269531746326) (lf 893003) (lf 893003))) (node (node (lf 14026940557) (lf 3391845) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 139654889193596) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854691524) (lf 1022407284896333838) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13577312605488510795824) (lf 107763145932836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15100813457) (lf 13691314252) (lf 15100813457) (lf 15100813457)) (node (lf 1548475) (lf 9150404811357684154414) (lf 1548475) (lf 1548475)) (node (lf 104576584825608357357895706) (lf 1022435873809694758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 8191291225207982391364) (lf 16712130775) (lf 16712130775))) (node (node (lf 15637881001) (lf 981902375571374166) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 1135024762163740724) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212065) (lf 16846225512) (lf 123710025212065) (lf 123710025212065)) (lf 3260675))) (node (node (node (lf 1812062219) (lf 3244349) (lf 1812062219) (lf 1812062219)) (node (lf 11215841098488869093392) (lf 131953878499386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978771065127054) (lf 1008923970986836054) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958091) (lf 120956346138646) (lf 1958091) (lf 1958091))) (node (node (lf 117659959222406) (lf 3408241) (lf 117659959222406) (lf 117659959222406)) (node (lf 9076626847213796245654) (lf 1135001672419278892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1022408384944848918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958547) (lf 8191345251910836518950) (lf 958547) (lf 958547))) (node (node (lf 88255274414894044227608580) (lf 16912449541) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819292335) (lf 9298122879135705120814) (lf 12819292335) (lf 12819292335)) (node (lf 68725987057741) (lf 1022438074040942648) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641107641) (lf 122059750096976) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550758563) (lf 138547525812324) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 1144046255204073524) (lf 15638012101) (lf 15638012101)) (node (lf 811043) (lf 7674638245168773726220) (lf 811043) (lf 811043)) (lf 3260685)))) (node (node (node (node (lf 155659) (lf 3211553) (lf 155659) (lf 155659)) (node (lf 130304007577765) (lf 138550008840236) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 9372080996614564446262) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870067985174806694) (lf 84671925010446) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758505101) (lf 3244369) (lf 13758505101) (lf 13758505101)) (node (lf 3557187619) (lf 139652339056726) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 9298194964217533874272) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177933) (lf 101165807632416) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805797005) (lf 3391869) (lf 10805797005) (lf 10805797005)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 1022424878290599968) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056371) (lf 108863999754296) (lf 2056371) (lf 2056371))) (node (node (lf 127005338427555) (lf 981880382318559239) (lf 127005338427555) (lf 127005338427555)) (node (lf 104466222547104) (lf 9371981913024715604014) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825498701911) (lf 1044959921273897028) (lf 69825498701911) (lf 69825498701911)) (lf 68727329235005))) (node (node (node (lf 122887) (lf 3522861) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 12482723892) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 8855446063959214129210) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915945) (lf 114358739402766) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731789) (lf 3195229) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 16643981412) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 16175194287) (lf 127554087092256) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832607373) (lf 11678048302) (lf 14832607373) (lf 14832607373)) (node (lf 9224227824150619963546) (lf 981880382318608430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454570696) (lf 1022431475628900388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817079) (lf 118759872987196) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825606697) (lf 102263641899066) (lf 3825606697) (lf 3825606697)) (node (lf 12027664485213765386246) (lf 1144016568389681204) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332690018337) (lf 999917871176597592) (lf 53332690018337) (lf 53332690018337)) (lf 14093884496544365527102))) (node (node (node (lf 598057) (lf 3211577) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 12214632502) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988943) (lf 1035940071327170636) (lf 14966988943) (lf 14966988943)) (node (lf 909355) (lf 7969822184643240591382) (lf 909355) (lf 909355))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505339063) (lf 8043564137036567134252) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775721031) (lf 1022420479036063758) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507191877809) (lf 120957285662756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (node (lf 1548461) (lf 8264979110216524578862) (lf 1548461) (lf 1548461)) (node (lf 122610379350171) (lf 15235072038) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783927) (lf 120959433146436) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959791659) (lf 1008926172358901850) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 1080983764853276724) (lf 5436416069) (lf 5436416069)) (node (lf 123709890961617) (lf 8191029985643268849676) (lf 123709890961617) (lf 123709890961617)) (lf 3514795))) (node (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 97318524526737) (lf 117661435084876) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192781) (lf 1035945568885309526) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056395) (lf 90170288537626) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 3539313) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813353) (lf 7527109346167288709164) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 1022431474689376278) (lf 122610110881943) (lf 122610110881943)) (node (lf 974899) (lf 101166881374256) (lf 974899) (lf 974899))) (node (node (lf 11544076450) (lf 17046683655) (lf 11544076450) (lf 11544076450)) (node (lf 140200551866551) (lf 8486484154289517969454) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305051) (lf 16845832248) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521802424) (lf 127557845188696) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33538124898341) (lf 1144040758250029158) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 7896044233139708969014) (lf 1663051) (lf 1663051)) (node (lf 57731139018789) (lf 7010609501709550452748) (lf 57731139018789) (lf 57731139018789)) (lf 3211535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 102266258800686) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625468997) (lf 9150503897146556252218) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642343) (lf 90169483231246) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1215980696489771014) (lf 3473751) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550856883) (lf 131956025983066) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 1135043453861691492) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906480301) (lf 8117414157129253093408) (lf 15906480301) (lf 15906480301))) (node (node (lf 1548443) (lf 3506557) (lf 1548443) (lf 1548443)) (node (lf 33539064422427) (lf 9371927868729675431980) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691792317210438467608) (lf 1022438072430329888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9224480056518695862450) (lf 120958627840056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8486285992611741450374) (lf 100064618266676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5570601027) (lf 9372062977818008420398) (lf 5570601027) (lf 5570601027)) (node (lf 15101321431) (lf 1022435875957178438) (lf 15101321431) (lf 15101321431)) (lf 14020088513050675216444))) (node (node (node (lf 1171591) (lf 3211569) (lf 1171591) (lf 1171591)) (node (lf 91277957880799342247591950) (lf 15033172020) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 1144016568390025274) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621465768) (lf 122055320911886) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5436088337) (lf 3318163) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 136354877866086) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 1022435872064864268) (lf 14832836805) (lf 14832836805)) (node (lf 2089199) (lf 96768029491236) (lf 2089199) (lf 2089199))) (node (node (lf 1297089471455625232) (lf 12214255621) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 1080959575597154350) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398278219) (lf 1044959919126413348) (lf 51133398278219) (lf 51133398278219)) (node (lf 8523800679) (lf 127555966140476) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879653543) (lf 1008918475777507404) (lf 11879653543) (lf 11879653543)) (node (lf 15503794375) (lf 1035940071326974004) (lf 15503794375) (lf 15503794375)) (node (lf 53332555735073) (lf 16846094424) (lf 53332555735073) (lf 53332555735073)) (lf 1148555360443678942))) (node (node (node (lf 1646727) (lf 3326265) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 138550679928886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966939791) (lf 1144026463994675276) (lf 14966939791) (lf 14966939791)) (node (lf 109412288176133264657432618) (lf 103364159832086) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3539303) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 9371729710346070769708) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470487) (lf 1022438071222370318) (lf 52232641470487) (lf 52232641470487)) (node (lf 1085498367919587536) (lf 101166210285606) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013854883) (lf 1106020) (lf 12013854883) (lf 12013854883)) (node (lf 1564735) (lf 9371783754641110941742) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1022435874480783408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 118760544075846) (lf 2039929) (lf 2039929))) (node (node (lf 3959775243) (lf 1117012563415990362) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 1080987063388209204) (lf 7047094345) (lf 7047094345)) (node (lf 8302034753247350751392) (lf 6051252709085342334988) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211529))) (node (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 126457528238156) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226405969936) (lf 1008926170010091610) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941613) (lf 103364428267546) (lf 1941613) (lf 1941613))) (node (node (lf 50031738707987) (lf 3473779) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136281) (lf 8855274919476792344620) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 1044959918186889238) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 104465416306736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 56628003282983) (lf 918828891043889196) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819341497) (lf 9371927869829187059758) (lf 12819341497) (lf 12819341497)) (node (lf 14832853197) (lf 1022435875286089788) (lf 14832853197) (lf 14832853197)) (lf 2056315)) (node (node (lf 33538393350157) (lf 95669054717996) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679563) (lf 9297996782744185028662) (lf 1679563) (lf 1679563)) (node (lf 1892455) (lf 104463000387596) (lf 1892455) (lf 1892455)) (lf 3326223)))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 123156980039726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 8265105217603160948794) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454227497) (lf 96766553096206) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745239183) (lf 3227993) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286643) (lf 15033204832) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107619411) (lf 9372081028500401651824) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 104464342564896) (lf 8523751535) (lf 8523751535))) (node (node (lf 1319053) (lf 3408255) (lf 1319053) (lf 1319053)) (node (lf 94905178124558541550600218) (lf 1135001672419672108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 15235022880) (lf 14564384969) (lf 14564384969)) (node (lf 8121131061) (lf 8191210156016643063868) (lf 8121131061) (lf 8121131061))) (node (node (lf 1384489) (lf 9060515892) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 1008906378532012084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 15235334214) (lf 17114587355) (lf 17114587355)) (lf 1139548161054703804))) (node (node (node (lf 139271) (lf 3375413) (lf 139271) (lf 139271)) (node (lf 105015240155307) (lf 16643981364) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854107422429315212) (lf 8486466156383682871372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117024664621220008) (lf 87970996813846) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 11879456911) (lf 3473761) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2007257) (lf 15234859020) (lf 2007257) (lf 2007257)) (node (lf 62129722499121) (lf 8117414159328276348964) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1297089471455625232) (lf 12482723847) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423171021246464044) (lf 6863008546213539004462) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 52232909905947) (lf 1022418281623388198) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798647) (lf 118760007204926) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416524453) (lf 1117004866834595916) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1144026463994478644) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738600452128) (lf 1044959923018727518) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 9408965512754617893054))) (node (node (node (lf 109962438246534) (lf 3473723) (lf 109962438246534) (lf 109962438246534)) (node (lf 26941189365777) (lf 119859250413626) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065159878) (lf 9372081008709192351820) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941707) (lf 114359276273686) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546404981246148614) (lf 3506539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 981879282806980652) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 9530466318) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367650955440) (lf 104464745218086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 55528894341157) (lf 16107044869) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 9150503890549486485550) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 15235153968) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 127556637229126) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11611234443) (lf 1080987064931844192) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 131948912345140) (lf 14564270279) (lf 14564270279)) (node (lf 1013430876934635680) (lf 7231862344203410636812) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3326217))) (node (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 139651667968076) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 9298194960918998990938) (lf 15101206733) (lf 15101206733)) (node (lf 7584194605) (lf 114359544709146) (lf 7584194605) (lf 7584194605))) (node (node (lf 1270064576834265106) (lf 3375481) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94300641405253634983526424) (lf 8265060173910305767468) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798002144061571270) (lf 1022420479841370138) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 118759067680816) (lf 2007251) (lf 2007251))) (node (node (lf 88858040197222780681601030) (lf 1135001672419213317) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819243169) (lf 1035923578652753966) (lf 12819243169) (lf 12819243169)) (node (lf 139103322218701) (lf 1044959920737026108) (lf 139103322218701) (lf 139103322218701)) (lf 1007675)) (node (node (lf 90673421238059478307651620) (lf 112161729380396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 9298122883533751631926) (lf 1663171) (lf 1663171)) (node (lf 108203214782563297027211302) (lf 8191291194421656813580) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277079))))) (node (node (node (node (node (lf 90119) (lf 3244315) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 9150620988537844842550) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 122055186694156) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11610988683) (lf 3457357) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 1080987063388242016) (lf 16175079633) (lf 16175079633)) (node (lf 8389500973) (lf 91270202834976) (lf 8389500973) (lf 8389500973))) (node (node (lf 120409073868939) (lf 3187075) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614297257) (lf 8043744281021662281772) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798001593970114710) (lf 1022413883174158368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 103366441533496) (lf 2023603) (lf 2023603))) (node (node (lf 100617059377319) (lf 819750798753185838) (lf 100617059377319) (lf 100617059377319)) (node (lf 855787295642878112) (lf 8855473078959908634670) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1826911) (lf 15235268670) (lf 1826911) (lf 1826911)) (lf 2072701))) (node (node (node (lf 303109) (lf 3326247) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 138550143057966) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 8855419042361449857082) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404873) (lf 104463134605326) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731791) (lf 3473755) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950966136882) (lf 139653010145376) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728707) (lf 1022405085738827788) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 8191345248612301635616) (lf 16175194343) (lf 16175194343))) (node (node (lf 1548429) (lf 9060122629) (lf 1548429) (lf 1548429)) (node (lf 105015911211163) (lf 819750793317351470) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 1022418281489170468) (lf 16711950553) (lf 16711950553)) (node (lf 2040053) (lf 8191291220809935880252) (lf 2040053) (lf 2040053))) (node (node (lf 3288670245) (lf 1035927978913873974) (lf 3288670245) (lf 3288670245)) (node (lf 13758963909) (lf 102261292744756) (lf 13758963909) (lf 13758963909)) (node (lf 53332690051153) (lf 1044959922079203408) (lf 53332690051153) (lf 53332690051153)) (lf 14093884496544902529118))) (node (node (node (lf 598033) (lf 3424567) (lf 598033) (lf 598033)) (node (lf 131404458762415) (lf 117659958689846) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730823) (lf 8855446073854818779212) (lf 16040730823) (lf 16040730823)) (node (lf 892971) (lf 6789194535126662774806) (lf 892971) (lf 892971))) (node (node (lf 11879587985) (lf 3424613) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 783720896652492844) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1022408384407977998) (lf 1761367) (lf 1761367)) (node (lf 13577312605488242360368) (lf 108862657576996) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1335331) (lf 14362001413) (lf 1335331) (lf 1335331)) (node (lf 16980091067) (lf 9297978763947629002798) (lf 16980091067) (lf 16980091067)) (node (lf 104576584816600607743361050) (lf 1022438072832983078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130743) (lf 114362363281476) (lf 16712130743) (lf 16712130743))) (node (node (lf 8560118009301034123428) (lf 1008923973335646294) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 1144031961552699444) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179345) (lf 5903597691702104670220) (lf 123710025179345) (lf 123710025179345)) (lf 3293443))) (node (node (node (lf 5033287691) (lf 3277117) (lf 5033287691) (lf 5033287691)) (node (lf 11216124826914795094032) (lf 136351925076026) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978770662473870) (lf 8855446079352376918102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958059) (lf 122055857782806) (lf 1958059) (lf 1958059))) (node (node (lf 2214797335) (lf 3441009) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651826838) (lf 1144008871808237612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1022413882503069718) (lf 119311441748119) (lf 119311441748119)) (node (lf 958515) (lf 120957419880486) (lf 958515) (lf 958515))) (node (node (lf 94569275629730) (lf 16912449543) (lf 94569275629730) (lf 94569275629730)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 1567305453124927564) (lf 999900278990553144) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 136904835801273) (lf 8191345279398627213400) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550758539) (lf 139647037456484) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 1135043453861691444) (lf 14564335817) (lf 14564335817)) (node (lf 1892579) (lf 8191147079233580695564) (lf 1892579) (lf 1892579)) (lf 3293453)))) (node (node (node (node (lf 286731) (lf 3244321) (lf 286731) (lf 286731)) (node (lf 130304812916909) (lf 139649520484396) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140421) (lf 8265060181606887161914) (lf 51132727140421) (lf 51132727140421)) (node (lf 1908841) (lf 6493974567954688507918) (lf 1908841) (lf 1908841))) (node (node (lf 13758734477) (lf 3260753) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 9372081019704308629600) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177901) (lf 7010609512704666730528) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684894363) (lf 3416479) (lf 12684894363) (lf 12684894363)) (node (lf 34638710399019) (lf 8265123224305089069100) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882073) (lf 1022425977802244128) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859795) (lf 114361557975096) (lf 1859795) (lf 1859795))) (node (node (lf 127005875298467) (lf 981880385338818606) (lf 127005875298467) (lf 127005875298467)) (node (lf 104465954111648) (lf 9298239972726016966702) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451415) (lf 15235317828) (lf 69825364451415) (lf 69825364451415)) (lf 68726792364093))) (node (node (node (lf 188423) (lf 3440943) (lf 188423) (lf 188423)) (node (lf 34637904994319) (lf 13690830900) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 9298167921729048674362) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 118756785979406) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473613) (lf 3244381) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796967) (lf 16912449636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 1022420478901846028) (lf 1777875) (lf 1777875)) (node (lf 17114718439) (lf 6936723459416915230756) (lf 17114718439) (lf 17114718439))) (node (node (lf 990895282853200012) (lf 425989) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224218816401005428890) (lf 1008901980485484590) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 1022435873675477028) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 8191345264005464424508) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046832169) (lf 1035930177937129530) (lf 7046832169) (lf 7046832169)) (node (lf 12027736542807803314182) (lf 981896874993221684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332689952801) (lf 1022439175700070488) (lf 53332689952801) (lf 53332689952801)) (lf 115457101795695841518534718))) (node (node (node (lf 79791760605869320014184452) (lf 3227961) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 126456051843126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 1080976068271964236) (lf 16040730767) (lf 16040730767)) (node (lf 811083) (lf 8560117995003019984918) (lf 811083) (lf 811083))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 8855220876281263800364) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 1022425976594284558) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856721) (lf 127554355527716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476967587) (lf 15033171973) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 8855274920576303972398) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 16845684774) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781975) (lf 122058944790596) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959808043) (lf 119855827943514) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1135026961187029044) (lf 5973286981) (lf 5973286981)) (node (lf 123709890896033) (lf 82472767504396) (lf 123709890896033) (lf 123709890896033)) (lf 3547567))) (node (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849709) (lf 119860458373196) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 9298194958719975735382) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056363) (lf 96767358402586) (lf 2056363) (lf 2056363))) (node (node (lf 5972959257) (lf 3359091) (lf 5972959257) (lf 5972959257)) (node (lf 31339772813337) (lf 8043618180232095678508) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 7010609521500759752752) (lf 811091) (lf 811091))) (node (node (lf 11544101029) (lf 17046757502) (lf 11544101029) (lf 11544101029)) (node (lf 140200551866543) (lf 8855419035764380090414) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 1022424880169648188) (lf 14832853197) (lf 14832853197)) (node (lf 9187586568371679461560) (lf 122060555403356) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33538124898317) (lf 1135039056553410672) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107537483) (lf 8264979114614571089974) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076773038304280644) (lf 8191201122429109239820) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244303)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 112161863598126) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458639373) (lf 9298077849736501100602) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243913) (lf 6936723447322287325198) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961448974183116652550) (lf 3490135) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388643) (lf 136354072559706) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353681) (lf 1144050653250650212) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135039063399170220) (lf 8191201133424225517600) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1810587) (lf 3539325) (lf 1810587) (lf 1810587)) (node (lf 32439015923739) (lf 8855446056262632734764) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495359512) (lf 1022439171941974048) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2007157) (lf 122058139484216) (lf 2007157) (lf 2007157))) (node (node (lf 8486322021408760414342) (lf 112155286732805) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5033746499) (lf 9372080992216517935150) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862871) (lf 1022438074980466758) (lf 140202833862871) (lf 140202833862871)) (lf 14020088513050138345532))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 819252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 9298239979323086733370) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110232232) (lf 127552879132686) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219409) (lf 3375457) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 138553901154406) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810649) (lf 1022438071088152588) (lf 1810649) (lf 1810649)) (node (lf 17114718383) (lf 6936804524210208047140) (lf 17114718383) (lf 17114718383))) (node (node (lf 158336117121048) (lf 12214255623) (lf 158336117121048) (lf 158336117121048)) (node (lf 68723570860085) (lf 1116988373152989230) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398278171) (lf 15235055652) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523800663) (lf 107764890763326) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416524455) (lf 112156897542151) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1080976068271767604) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 1044959922884509788) (lf 53332287299617) (lf 53332287299617)) (lf 1148555360443678910))) (node (node (node (lf 1384593) (lf 3359035) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 139650191573046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 8855473095452583051340) (lf 14966907023) (lf 14966907023)) (node (lf 1958125) (lf 8191210135125922136086) (lf 1958125) (lf 1958125))) (node (node (lf 47832447000599) (lf 3359083) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 819749693805723692) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1044959917650018318) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085498367919587504) (lf 7010609516003201613862) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013887651) (lf 15435874309) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 8043699246124900122670) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1022438073504071728) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 8191345269503022563398) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745468587) (lf 1135026961925505114) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 1135030259721961524) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976714764448) (lf 6493974566855176880140) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227913))) (node (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849681) (lf 131955086458956) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716473473078722576) (lf 8855446081551400173658) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194661) (lf 8191210137324945391642) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707979) (lf 3506547) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279119913) (lf 9150422824656682041388) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976533143) (lf 15234940950) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 107763951239216) (lf 2023669) (lf 2023669))) (node (node (lf 30239724199971) (lf 1008900883591462956) (lf 30239724199971) (lf 30239724199971)) (node (lf 12819341489) (lf 8855446057362144362542) (lf 12819341489) (lf 12819341489)) (node (lf 16980353243) (lf 1022438074309378108) (lf 16980353243) (lf 16980353243)) (lf 1024123)) (node (node (lf 59927477755949) (lf 11543150636) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980291) (lf 9150503894947532996662) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 8191237151226128269324) (lf 57731273252903) (lf 57731273252903)) (lf 3162391)))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 11677761582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 8855401027962940342330) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738633) (lf 101164599672846) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11745222795) (lf 3277145) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 126458870415456) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586627) (lf 9372081032898448162936) (lf 6107586627) (lf 6107586627)) (node (lf 7584210991) (lf 107762877497376) (lf 7584210991) (lf 7584210991))) (node (node (lf 1548449) (lf 3441023) (lf 1548449) (lf 1548449)) (node (lf 94905178115550791936065562) (lf 9298194935630231552044) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 10738425888) (lf 16711885015) (lf 16711885015)) (node (lf 8389566565) (lf 104466221613116) (lf 8389566565) (lf 8389566565))) (node (node (lf 2751782949) (lf 126452897726516) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 1144014369366392884) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 16845946950) (lf 17114587351) (lf 17114587351)) (lf 1139548161054572732))) (node (node (node (lf 204807) (lf 3424565) (lf 204807) (lf 204807)) (node (lf 97318524510351) (lf 16912449588) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 981896875664425036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909421) (lf 6936714444521079078934) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 3490145) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 139654083887216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810629) (lf 16845471756) (lf 1810629) (lf 1810629)) (node (lf 62129454063665) (lf 8191201135623248773156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (node (lf 1423205656064114740) (lf 7896026214343152943150) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 50033349713947) (lf 1022420480646676518) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986667575) (lf 120959030493246) (lf 7986667575) (lf 7986667575))) (node (node (lf 15637749925) (lf 1135019264605519877) (lf 15637749925) (lf 15637749925)) (node (lf 15503909063) (lf 981902372551442484) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738332016672) (lf 15235530846) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162371))) (node (node (node (lf 1138699) (lf 3506491) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 123157785346106) (lf 62125695688749) (lf 62125695688749)) (node (lf 999913480043151502) (lf 981902373222563926) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941675) (lf 8191327228716233981974) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238889312262) (lf 3539307) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7010591510958326464662) (lf 1008900880973856812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 16845488142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085497268139327664) (lf 108862791794726) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88253503491431971867082756) (lf 16107044871) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325111) (lf 9298077843139431333934) (lf 12819325111) (lf 12819325111)) (node (lf 53332555817037) (lf 16845766704) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775456441) (lf 118761215164496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745452195) (lf 1135030260460388448) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 138546787418164) (lf 15638012103) (lf 15638012103)) (node (lf 827491) (lf 8191093036038052151308) (lf 827491) (lf 827491)) (lf 3178765))) (node (node (node (lf 9887652990688889487364) (lf 3260743) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686381) (lf 119861129461846) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 9298239996915272777818) (lf 16174948557) (lf 16174948557)) (node (lf 8389501029) (lf 120956614574106) (lf 8389501029) (lf 8389501029))) (node (node (lf 1270064576834265098) (lf 3408249) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 11511308765289750265880) (lf 8855355984270085161004) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8191327264458147414166) (lf 1022431474957811738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007219) (lf 8191345257408394657840) (lf 2007219) (lf 2007219))) (node (node (lf 88859811084653856798556166) (lf 1135001672419213319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685090993) (lf 1080959575597547566) (lf 12685090993) (lf 12685090993)) (node (lf 15101305037) (lf 12617277500) (lf 15101305037) (lf 15101305037)) (lf 2072827)) (node (node (lf 90673421238059478307651596) (lf 117659287601196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794251) (lf 9150566945342316298294) (lf 1794251) (lf 1794251)) (node (lf 128108608413863) (lf 114358605185036) (lf 128108608413863) (lf 128108608413863)) (lf 3293463))))) (node (node (node (node (node (lf 286727) (lf 3277083) (lf 286727) (lf 286727)) (node (lf 103915460059277) (lf 131952938975276) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688581) (lf 9298239977124063477814) (lf 51132458688581) (lf 51132458688581)) (node (lf 8781695141208057757862) (lf 127552744914956) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13758472331) (lf 3178833) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 1135030259721994336) (lf 15101206673) (lf 15101206673)) (node (lf 7315497005) (lf 7674638256163890004000) (lf 7315497005) (lf 7315497005))) (node (node (lf 119859250946186) (lf 3219847) (lf 119859250946186) (lf 119859250946186)) (node (lf 16711622825) (lf 8265105209906579554348) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1022418281220735008) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 8191210153817619808312) (lf 2056419) (lf 2056419))) (node (node (lf 127005875314855) (lf 963865986829303854) (lf 127005875314855) (lf 127005875314855)) (node (lf 104466222612656) (lf 9150620984139798331438) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690034775) (lf 16845881406) (lf 53332690034775) (lf 53332690034775)) (lf 68727329366109))) (node (node (node (lf 565253) (lf 3440941) (lf 565253) (lf 565253)) (node (lf 26941189349391) (lf 139649654702126) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 9298140900131284402234) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 107761669537806) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473615) (lf 3490139) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530148) (lf 15435874404) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698602707) (lf 1022407284762116108) (lf 14698602707) (lf 14698602707)) (node (lf 17114734831) (lf 120957017227296) (lf 17114734831) (lf 17114734831))) (node (node (lf 1810573) (lf 11543830572) (lf 1810573) (lf 1810573)) (node (lf 9224227824150620029098) (lf 837765192095268910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 1022420480512458788) (lf 16711885001) (lf 16711885001)) (node (lf 2072821) (lf 114361826410556) (lf 2072821) (lf 2072821))) (node (node (lf 3825541157) (lf 918836587625283642) (lf 3825541157) (lf 3825541157)) (node (lf 112163609419970) (lf 1080966172666970164) (lf 112163609419970) (lf 112163609419970)) (node (lf 53332690051105) (lf 15235416144) (lf 53332690051105) (lf 53332690051105)) (lf 14093884496544902529086))) (node (node (node (lf 335897) (lf 3473719) (lf 335897) (lf 335897)) (node (lf 131403519221903) (lf 119858981978166) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027382927) (lf 9298167931624653324364) (lf 14027382927) (lf 14027382927)) (node (lf 909411) (lf 96767089967126) (lf 909411) (lf 909411))) (node (node (lf 14027071633) (lf 3457381) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 6715398563727063498796) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106587207) (lf 1022413881966198798) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312604388730732592) (lf 114360215797796) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 9371765740242601426990) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 1044959919260631078) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 118760409858116) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400875) (lf 1035945571099918422) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1008926169741606964) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179297) (lf 6493893502061884063756) (lf 123710025179297) (lf 123710025179297)) (lf 3326211))) (node (node (node (lf 9597722763) (lf 3309885) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 138550948364346) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 1859787) (lf 127553416003606) (lf 1859787) (lf 1859787))) (node (node (lf 3825410071) (lf 3457393) (lf 3825410071) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 6863008545114027376684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 1022418280549646358) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 122056931524646) (lf 974947) (lf 974947))) (node (node (lf 94569275629730) (lf 16912539772) (lf 94569275629730) (lf 94569275629730)) (node (lf 17114325167) (lf 8265123225404600696878) (lf 17114325167) (lf 17114325167)) (node (lf 1567320846489067596) (lf 12348842040) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 1121531563521933528) (lf 120960775323736) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6862972516324592599178) (lf 1117019160485757030) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 1144050653250650164) (lf 15638077641) (lf 15638077641)) (node (lf 1859779) (lf 96766418878476) (lf 1859779) (lf 1859779)) (lf 3326221)))) (node (node (node (node (lf 548875) (lf 3277089) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 11677368366) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 918836585276473402) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243941) (lf 6789122473134578204686) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828891648401546) (lf 3342673) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959840803) (lf 14630551642) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556881) (lf 1135033558256894052) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484301) (lf 7674692299359418548256) (lf 16980484301) (lf 16980484301))) (node (node (lf 14832378011) (lf 3441021) (lf 14832378011) (lf 14832378011)) (node (lf 34638710399003) (lf 8855419034664868462636) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 1022431475360464928) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859763) (lf 118759604551736) (lf 1859763) (lf 1859763))) (node (node (lf 127005875364007) (lf 95666572132398) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366442483872) (lf 9372026949020989390894) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321435) (lf 16845930564) (lf 15101321435) (lf 15101321435)) (lf 14020088513050675347548))) (node (node (node (lf 319495) (lf 3457327) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 14362001460) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 9371954898024021098554) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 8191345238716696985614) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957261) (lf 3277149) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796951) (lf 17046683748) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 1022425976460066828) (lf 1810643) (lf 1810643)) (node (lf 1958119) (lf 91270471270436) (lf 1958119) (lf 1958119))) (node (node (lf 1318945) (lf 425991) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 95664222928942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52233044189259) (lf 1022438072698765348) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121147479) (lf 120958896275516) (lf 8121147479) (lf 8121147479))) (node (node (lf 7046897705) (lf 1135009369739460666) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1008918473160097844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555800657) (lf 1044959922616074328) (lf 53332555800657) (lf 53332555800657)) (lf 140204310257855))) (node (node (node (lf 1187975) (lf 3277113) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 131953610063926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966939847) (lf 1117004865827799116) (lf 14966939847) (lf 14966939847)) (node (lf 811051) (lf 101165136543766) (lf 811051) (lf 811051))) (node (node (lf 5570224147) (lf 3424615) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 9150368781461153497132) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1022431474152505358) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 6936768496512700645414) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013838499) (lf 15033171975) (lf 12013838499) (lf 12013838499)) (node (lf 2072765) (lf 9150422825756193669166) (lf 2072765) (lf 2072765)) (node (lf 122610245001371) (lf 1022420481317765168) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154468875) (lf 1035947770123173978) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 1144034160575987764) (lf 7047028805) (lf 7047028805)) (node (lf 123709622460577) (lf 8191048000041778364428) (lf 123709622460577) (lf 123709622460577)) (lf 3383707))) (node (node (node (lf 10403045515) (lf 3195205) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 123158993305676) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192777) (lf 9298239994716249522262) (lf 62128917192777) (lf 62128917192777)) (node (lf 1663147) (lf 101165404979226) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 3391859) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136309) (lf 8264979109117012951084) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415255) (lf 1022438071759241238) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 8191201142220318539824) (lf 811059) (lf 811059))) (node (node (lf 1368103) (lf 94561490010117) (lf 1368103) (lf 1368103)) (node (lf 140200551833775) (lf 9150566940944269787182) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810651) (lf 1022425979681292348) (lf 1810651) (lf 1810651)) (node (lf 1121531562716496056) (lf 127558113624156) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33538393350181) (lf 1144046255808168048) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 8855274924974350483510) (lf 6107521091) (lf 6107521091)) (node (lf 107598678076773038304280612) (lf 103363488743436) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 117659421818926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 9371864826031473524794) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 91268994875406) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1215997189231337478) (lf 3178841) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 9298276032309361573990) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1957999) (lf 103364830920736) (lf 1957999) (lf 1957999))) (node (node (lf 14832328845) (lf 3359103) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124558541550665770) (lf 9298167914032467279916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987383320) (lf 1044959918857977888) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389599349) (lf 127555697705016) (lf 8389599349) (lf 8389599349))) (node (node (lf 8486322024707362447494) (lf 112159246352436) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13356277955) (lf 963870381587218484) (lf 13356277955) (lf 13356277955)) (node (lf 17114603743) (lf 1022439174492110918) (lf 17114603743) (lf 17114603743)) (lf 114852565098911132447113276))) (node (node (node (lf 1368199) (lf 3260721) (lf 1368199) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 15435874356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 9298276008120105762874) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117020816129196200) (lf 8191048005539336503318) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9731956877) (lf 3408225) (lf 9731956877) (lf 9731956877)) (node (lf 34638307680279) (lf 139653412798566) (lf 34638307680279) (lf 34638307680279)) (node (lf 16443449541) (lf 1022439170599796748) (lf 16443449541) (lf 16443449541)) (node (lf 1958063) (lf 101166076067876) (lf 1958063) (lf 1958063))) (node (node (lf 158336117121040) (lf 12214919222) (lf 158336117121040) (lf 158336117121040)) (node (lf 68723570860077) (lf 1135002771930906670) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398212635) (lf 16845668388) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523800631) (lf 108864402407486) (lf 8523800631) (lf 8523800631))) (node (node (lf 15637749927) (lf 112159246549068) (lf 15637749927) (lf 15637749927)) (node (lf 14430036163) (lf 1117004865827602484) (lf 14430036163) (lf 14430036163)) (node (lf 12986944728738600517712) (lf 15235514460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443547838))) (node (node (node (lf 1646737) (lf 3391803) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 112162668904506) (lf 1450033) (lf 1450033)) (node (lf 16040648847) (lf 9150621000632472748108) (lf 16040648847) (lf 16040648847)) (node (lf 1941731) (lf 104463671476246) (lf 1941731) (lf 1941731))) (node (node (lf 10256632912558071889926) (lf 3391851) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 837764092583641132) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 9530269710) (lf 52232641372183) (lf 52232641372183)) (node (lf 8892402629997261095088) (lf 103365233573926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 8265060175009817395246) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 1022439173015715888) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466164312) (lf 120959567364166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11611234467) (lf 123154362826848) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 1144037459110920244) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714698912) (lf 7674566187574735667212) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260681))) (node (node (node (lf 13624369291) (lf 3342661) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 136353133035596) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461164236816) (lf 9298167939321234718810) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389533805) (lf 104463939911706) (lf 8389533805) (lf 8389533805))) (node (node (lf 1270046982567772170) (lf 3539315) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279119897) (lf 9371783753541599313964) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653068439) (lf 16845553686) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056437) (lf 108863462883376) (lf 2056437) (lf 2056437))) (node (node (lf 56628003266595) (lf 1035922481355735084) (lf 56628003266595) (lf 56628003266595)) (node (lf 12819308721) (lf 9298167915131978907694) (lf 12819308721) (lf 12819308721)) (node (lf 15101305037) (lf 999902478013808700) (lf 15101305037) (lf 15101305037)) (lf 1040507)) (node (node (lf 33538124849165) (lf 100067101294636) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 8486466144289054965814) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798918) (lf 107761535320076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211543)))) (node (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 126455514972206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 9150548933142830039098) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 7010609502809062080526) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 783705509597364358) (lf 3342681) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 131956428636256) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 1022395190134030348) (lf 6107586579) (lf 6107586579)) (node (lf 8523735143) (lf 108862389141536) (lf 8523735143) (lf 8523735143))) (node (node (lf 1810593) (lf 3473791) (lf 1810593) (lf 1810593)) (node (lf 94905178124557991190806554) (lf 9298239971626505338924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930391) (lf 16845635616) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566517) (lf 107764756545596) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288670247) (lf 136347495333895) (lf 3288670247) (lf 3288670247)) (node (lf 11953832472922519257092) (lf 918836583665713204) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1144037465621479638) (lf 1022435876628267088) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1139548160517701820))) (node (node (node (lf 598023) (lf 3473717) (lf 598023) (lf 598023)) (node (lf 105015240155303) (lf 17046683700) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966989003) (lf 8855419052257054507084) (lf 14966989003) (lf 14966989003)) (node (lf 893027) (lf 90170020102166) (lf 893027) (lf 893027))) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 138555109113976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2007261) (lf 1022399588314824718) (lf 2007261) (lf 2007261)) (node (lf 13577312605488510992464) (lf 103365099356196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15100813457) (lf 13690830853) (lf 15100813457) (lf 15100813457)) (node (lf 1423205656064065580) (lf 8043600166933097791534) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 104576584825608357357961290) (lf 1022425978204897318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114800375) (lf 122058542137406) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416589993) (lf 1135019264605519879) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1008923970718318644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212121) (lf 16846143582) (lf 123710025212121) (lf 123710025212121)) (lf 3195139))) (node (node (node (lf 1006739467) (lf 3522875) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688745) (lf 12483067962) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074081079438) (lf 9150566962934502342742) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958115) (lf 118757322850326) (lf 1958115) (lf 1958115))) (node (node (lf 12215050374) (lf 3285391) (lf 12215050374) (lf 12215050374)) (node (lf 9076653869361651925158) (lf 94564711301164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 1022405086409916438) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974965) (lf 114360350015526) (lf 974965) (lf 974965))) (node (node (lf 88255274378863047984037892) (lf 16107233392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 9371864819434403758126) (lf 12819325103) (lf 12819325103)) (node (lf 68725987057755) (lf 1022421581366280248) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775325369) (lf 8191345275000580702288) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550791339) (lf 126452897726564) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 1080990361923141684) (lf 14027399365) (lf 14027399365)) (node (lf 843875) (lf 90169349013516) (lf 843875) (lf 843875)) (lf 3195149))) (node (node (node (lf 9887797105876965343236) (lf 3293511) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 123159664394326) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 9298276025712291807322) (lf 14027432081) (lf 14027432081)) (node (lf 7315693645) (lf 122056126218266) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550627467) (lf 3424633) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 9150503889449974857772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 1022435873004388378) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 120958090969136) (lf 2056439) (lf 2056439))) (node (node (lf 88859811120682653817520134) (lf 1135001673158066220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685090977) (lf 1116988373153382446) (lf 12685090977) (lf 12685090977)) (node (lf 1810637) (lf 15235252284) (lf 1810637) (lf 1810637)) (lf 2089211)) (node (node (lf 90673421238057828838834188) (lf 119858310889516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 9298167919530025418806) (lf 1663115) (lf 1663115)) (node (lf 131407143297191) (lf 118756651761676) (lf 131407143297191) (lf 131407143297191)) (lf 3326231))))))
set_option maxRecDepth 524288 in
private def p35668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12442b18c3c93cb1dfc37b86ff131e1da4317862d2172279433090ad218f122436c49cd939a016a85fc9d700b542ee4d590ac9b0f01340af88150fa5210e7c88842931f42fc31681c30cc20dcc1be8d870db212243bf90b90f063efc85d89ab06b2263a3ebc04d0fae2272860d0c10fa943161e880ed0b6a145c23b90c39136430647c888aa17f198485ec37d0da942ee33686611f92016c0198254902f23e440b50b993ca016a85bc37d0ed142d605e805aa167278c858c48900b542be139838ca15b0a0413f805aa15709b4854c6ab04a13dee3be85811ef5429e07082e6a14b1e0435983fd0f761c0c2a8508f8f0215542a98663211d428e0ed81d7004142861cc83970985427e42f886b115142763bf87470d5a1ed284dc77b06ae41327c5c77d0e4e3e2a831d0630f6922464808890a133032402d509790d6217a84ac84711a323a446850038ef60d5c8014917877a180a3d3c91710aa1ddc3d386eb062d424e7d88908a1231b0412b824ca11f1c0c3dd508d8936161c29f508b8686040c82d508982063e92843c34320b54216399869f0f49420e333870d0aad3ea61fe86709147228c7d450818dfa0a5c83fc4c320fb0e8c010507b8d6e19c23cdc6890f3541e623e845ea0ef0fcc219507587c6016a818c3f7094615b42ab4f798f063ddc1968f79052e40c2400c905100141ce09983c720e3203c837c7d700993dde3c1866f03c607947bb506d901a213647c884ca0d706f431c500985264022428c8b310a1138624d84e0a0d314642ea50678d161b4a832c69b1141418e3828326a0c31a6c3d2505f8d561b6246cc8d90ca5417635387b2a08f1a341fe9046a05f1d243d9490b8f061c4414b902f0ab11f263e4890aa0371de41f6868320351f3e3e789090f21416e3c181df06be0caa82cc1df0ce122863bc88a311423ea282bc47b0ba5414e3499052a0ab07641a39053811a0872450c8a10f4a1f3c36f89090f1d40a648c88a09f531de42a185410c9240a2082c783020a100c7d490528f571ddc3d550538f060794082832ca0a30ef47b94f9d8e4e3e72827c6a70f7110b6354842ca09b1cdc3d448a38eea245c48d87cf0f922424451904c8f971f2c45e504d8a86150432186e30f1d412e34d87370f4940ee17482570709140e342903b0f491296252802089fb140c38184fca0931a8c3bb873706b61e9a823c6a90ce141163bb878f1062410e3bb87330d3e1e9a2fdc5df0bf541062f286af077a1d34305503f8a32174a81ec3f3203940ee418879486df0dbc3da50398bca17a40c94fff9f021e92441c41d1ffe220c37688d58f9e235432950378ca6242448c88d4914f1f2c4535035921a228a819c3ff07f60082818c403205f100401043f587f20fd40104fab9f56228a816c60f0bf140ae467891ca0531ba43d250278bce17a401050259222221647488848af715ec347879ea0471b04810c90b121a238a80fcf7d11c14076349842ca037246c3e488a3122e1f3c48485610f1e1b8c29f50198d36405e3bb87a6a02b077c12850138122117a418cffb122d1f363e68830919f24044675011839a08c2807c1c904ba08c246bc8d70ca540363d68ff79fee08c2805c653114a23a446c50098cca19841ae8326a00f0d2c10c5005811a087a801c28d062d40060e6828d063d1e963bb87a49fff14fc20e88a11232220a7fec8a11ff72464484482f91d220ba7fcc777039a0d6411b87ad1fef20bc474891e9feb1d14181876c9fe70bf4026884f0faf237c3eb4ff18362052c0b44fef806e06cc11f81909fdb241c40540fd894e154a07dc0fd001603ea7f5c0ab02613fa606f875101c13dce3a78f729fcf1c1438884fa9faf17f41ee8fd69fcb052c0b34fe3806e07540eb81929fc3179c1d34fdf836606c410c444f889e3f7c1df8443072e10ca7efc3d707b210ca216c78303b219c2109c213085a023a7ebc0371fad3f760068001034e05727edc1d50d263f661fb86709faf065400f83be9fab00e41ee805a9fa73aac35e8ea09fa30de41c18ef2902b241c40a4fcd83623f327e7c3791db53f3601b814b03293f2e11f8fc69f9300dc0da805a9f8f00dc0d9819690f3241443c4fc58efe1cfc7e04fc38916016a7e0c6b506ce1ed27dfc30700b53ef61f3805a9f7718fc3228fb98de60c5c7dbc8f1120221627dac5250ba93e5e25185698ad21e042c78f969f671adc2324fb1923221520c1c2950602060c16f4faf8eee0a3439b831f1f261e9a7d6cf9b0b6d3eae3e4891a9f531c442ac4f759eea15627d3c3b700413e963c181d906820caa7c3c5dd0e421a047c34fa38ea21c4a7d0c78107ee155a7cfc77d0d1e0fdc3d086fb0aad3e762c0879c9f373df445a4f998f02129c2cc8f9787fa15427cac781094e16641fe85589f1f1c7c34283390f21215e3bb8f9486371ddc7c787cf12120c6c42b87c912363e563d487ab0dbe18f43c8431b86321b9418d4f9392363e4648688569f1f1ddc42a891706321bac3d44f8d85120c5a7c5c5810f313e263be85810f413e1e0ad85f086370c6c32287909f0b1ddc45088a30f9e1f24484891b0f1e18f43d24f838eee1a8c0e487a71f03194c48d88d7921a235a7bfc7170d061e427bec919122d3dee39387a09ef3155c388832c9eef155c7bac4ab00413dce2f286b1031e182a319c74b0f7518c631880590c65) (ReplayFast.packedGroup 6 0x43d286bc77f21ad43062f290c0a22711f488951078d16441a82ac69320a902263be8088a1570754855504f8efe413a3cdc77d0f3541763bf905ca14b166c852502f8efe40ba7f4c0351fd13e763be8f9c8af71df42bd40fd8f0203f27f2c1b11fc93f5e0db8fd68427030c1094fc18efe3f020c8c0370321064e01b8192832b00dc0ca4199806e06621dfc039077d1ede3bf87b68f6b1dfc3da47b98efe1ee23d9c77f0f651eee3bf87ba8c671dfc3194197806e065a2aac7810aa9154e3c08552865f1e0c19745598f0215622a8c7810aa1155e3c085569f3f15c47cf479d8efa1e720abc5e902ad0e6e2f3839a8c17179430540e1806a0382071c03501c5027e019809e81bf00d406f46098bca1822303c5e50c0d18162f286048c07179430143278f060c9a194c78306510cae3c1832a865b1e0c1964f8f8eea3e3a3d0c77d0f411e7e3be879e8f331df43cc4c818eea3202818c7812061420e3c09082a07300dc81c513f90a20bf289ec1f303de377a89dc34306e11ef63de8012a2731cfc89bc7250ed101ce04f807100e619c289acee90d7a3b7a899cf031df61d547754399877e179c1cc8712a26319a40f281e30e2644be2548020a25b3a5c79385b51e5544ae334866700f2409a894c69f0bf1449e37c87010ecd44960198037049d43ce2f2818f21e5448e340815b03f544865518589152d32063bc87771901245e3a186a90bca188c48b511f807213f2636c7330e6a31b288ece2504563b6a88dc74309fe1bec3b551198e861c9428e876a98171a8c34f8b888ee300741ff8c0a8edf1dbc37a8770a22b44542ed511787b60f841cd51158a52016a889c6a907e61182888c72509461c4a887c30500b544363a2862f060a1da2885c051002e05a2884c035006e0b9a883c6a908fa1b62882c7250a4e1d9a863c6a9218d1f3e3ba87cea2074214880cf7d118143fe2ef86a10e7605e42fc50fd84fa08823d3c7750f4d43ee37d84e50ed520ee2ee88c1107617bc151860d05d21da287cc71d0cfa1e463ba8790a1ef179487950f58e7e435a414c8e910511e4e3ba87929f1b07347c650f38c461d048604203840619c2878c257046143be35484850db143b631190eb8d4a1b527fdc49b0b1a15023d3c7911ff61e9a42ac58d0f491f3e3e78854a1d31dec0e68355062d439e15188c7918e23a441f4827918a240441350e58cca1b62871c82f10b543861e890ca9f6f3edc37950df8bd6370286ec19d1a8d432e865804ca1b701348658082a1b30c0c1ae82dea1af1a9c3da50d58d52121436950d38d521b52860c6a50c0936ce35582730da9367618187450ed1353647488c69023157c2c485028fd300ac48287e9012504e640781388fab1a7c2fb46f791f21f5402644b3911e04cc43488108257430402640898256022431786610dee1b64259828100b533de4628901121d26b611f8192933b225c3fac9050fe923be48688ef0de51bde044812b09121bda4c2c335066e25c2384c9ad066a267237bc6ff0dee26143b586d10e123efa5d2c133130f2e943fc47099b66357438486ff0cda198401a8033006e00e467b8cdd1a9a093c6ce85010456133c4c350d1866a2bba867cae5066a2bda866c3cd0a2d432e4d587d29137226c47c90c9901a04ea4c2c48913091fc641c88b30fe126163b286d10c5e261402d50bf8ac2157c4d949858cc200cc3368037049e00d437f870b05c635ac6ae8cf719ba353415a822b130942ee11182649b73169c6dc50b998ee16346334fed82621f7e7f687de98170efc2324bf3892a016a5a8c35b16a122f65f988bd181521164808844a1671c84478c90111e21bca6c7c8f9113531764048c11920a1fa25d2c8f910192bc6399869f0a0213fc2c283a90f5a40ac2fb49eb86aa302a4f2c0bb1fa912ce3358661096526ae48387de9337031402d498f8176016a4bbc357117b0d645a244b3806600e422f4089811204ac38386ff0cc21bdc36a86d30ed206fc06484b300b63f2401c8605117a27a2259c0c90dee1bfc3b481bf0efe1c1c330878300b63f2400b80390c0a0df4181827d06ee12cc45e89ad13d626744d2897702b60cd41ab8eb8917b370c6a685f51b3912ce0df827d02c902260958661096602240df862f0da904ae37f86610dee18b4369812387ca1d9a044c4b30246022445e87831b020a044c740898966048c33686610f061b648598d81131e030c10e808902562e92044c3350111263e7df89ab066a266a259c1230dfe1bdc3b4862f0c5a12ca45ec9e321591dce097838e896736043b988bd06660cd42598b1a8ee719843c189ab21761dcc02d48bd8cda02223b9c6d9018e0e3a259c66d04fa0e3c08d821c8113266c5ee833700b642b456f8089043904ae19c8af0824704ac37b86ff131e1da4316862f0ed62ab468f84b32172048c6dc44b38cd6198436c80c5096504ae37b86ff131e1da43b58aad0cc235ac4f2812b0db21bdc37f87690c5a18bc3358661050212ce02d8fd50066117a20bc7df120e1fda095c0eb0c4618b431786d11aba06ac05890b91b72172c85f8db90a0e1e043a9851d0966363c095858b0b123172095c0271b72119c19887730f0636fc2db844b088622f423e8cdd1b3a22fc01583c3122624840958ff30f2a421465e909b082e304285cc7810a4a42e42af90bf891242fa85cc9cd18e6)) (q (ReplayFast.packedGroup 6 0x1a447c4525385261c4a928c72b243d493e348834d869a3e227ddc6a31f754936149835d064d492e357874d077a180a924c3e90c75491e0ad87210bdd491614388f0a487194418f524186ba0c0c1a18388a47f0cd447f52278e8a489a91ec34123b5219e19f88670f890dbe3a586b506dd48ee39688f0a4730a540c952378606446291ac1d5043948ce0ea8250a4630754338522f8156020a916c74b06ca47e2915c74b23f148a60ad82a295fb1a0c57e52278e4a0c0c3b5522582f23b4a3dcc6b30f71488e8198670a4431c7c8ad521f8f1e20c43d4521da0361ea28e4c6af2391486e326853ea4171c7c342920aa4331cfc3db51e38d6a478a90bc6850f1d48563a0860aa4271a8c5c2521186be09a41c551f5851a47d28bdc68322f5483e38f8f859f0a228a57ec68515f9483639d817921fe425684a82baa4170ce43cb52098bbe1cec478520783ca0caa902c71f0f25480e459875aa403023434981d504d208728ffc7db121147f61e980b320e341c409851fb8e7e47e635987b4a3ef1c5c8ad51f5850e2e9a8f9c66f043947c60da8196a3df1ad40ef89aca3db191c3d251eb9ffa150a8f4c3a30985479e25191e587fa15428c4c3472311478e1b387baa3c3040c7bc51df87ee470a8eec10323b1476e0ec8326a3b30fdc2b98556825704ac23951d78e561c5c8e051d5869e1e7a8e9c91b0f921e3a8e8c67d0e3a1e3a8e7c1e303ca12928e6c74d077a128428c84faa39718ac3b451c9877a116a8e3c7470d5a1eca8e2c35f2309470e349808d087147067c2853f0c8619243c788310f4946fe7be853f0c921e928dec4a3098546ee4188790a3730ce40ad83431d7d46de0a78164a36b040c1a18f78a36702f412851b187d214aa8d7c79121260c628d6c6ad0e8e0f6c1f48602a3571ab43a3860b0c0606dc31d51a98942130a04cc1e1013209428d3c1b70321469681a853ea3470e7c43b804ca3431c642f6519f80e6117a2b6c4a3074a15b4261519d9d463a7c2678e3aa3271d0c290805900ae12848828fd52325466e477891aa333229c46e519780de027a8cac7250a4e1daa8c9c0df0a0146463e488fca31f050c7df518d838618d28c5c7190c221d628c4c1d90659461e128825303ba06528c2c1df064d460e8bd8542a303056c41d517f9d563a8c3aa8e8a84cb1f4c41c8264a01b40347b8517d90de0e7a8bdcffd0f2d45e61fe84a30ade15428bbc34f1f3945d63fa87c6a2e71a3c3cc51718e7e1eca2bdc34f0af545be292876ea2db09c4137805aa2d70fdc2b68550a2d315741f688e8a2cf15b48b2c4a30aa1458e2ae9146a2c30d9c8afc6b50f714576144831ea2b7158c8acc6830f1d455e3a48fc0a2971a3c393914aa2ab1c5c8a9c6830ac245248a8cffd0f1d453e2c1868f0f3d4536273852aa297160c3cc5149893615848a3c3ed0a7d451635985970f65450e3a4859d200144a60dc816ca22309ec13b805aa1fb0fb42a150fb8d06158c82250db894e154286cc1c10c69431633e8796a14f14243ab508d839a0c7a831c1c10c71413639f900088bb198c22e500f9dc217d47a9500d9e2a1d547b45005872e0efa800c6b30f653fee308875690771c8441d4af18eee2bc2441c77911053fe601190da9f771ddc80645038eea140a039c03300e51dc600a877090231dd44084bf389262fca7d7d109214d3dd63c08f748c8319047dd4f8d816643124d6c77f20c524663518ff8889f00e4227490d86ae3eba483c5df2251241638190fa92031e04888436f8efe0dba47fc77b1f191f562ef87d491f31a3487e48f7806e26b247ac1bf133523ce14990d891db1ddc7fd48e98ef24232473c69d201d237e349900491970d5480048c38eee41322f6c5dd0bd917de2ef85f682bf00940af4161804a05820aec02502b90e7e013839e8743009c1d040818046020203ec02300f901fe011807e8107008c04140db805a036a06cc02d01b1037601680dc81af00b406b409580560252049c02b0125025e015809682fb00bc0be417f805e05fa0bdc02f02f5058e0128162875b00c41d643af80620eba1d5c03107551ea63bb87a88bf3177c2fc48bf921a230a3edc9190fb5223648c88ca8f87237c3e1487391be21ca410c8df1041206646f88188fc7237c3f1483791be20da3f7c8df0fdd21f646f888c90e3237c43e47c191f21f02435c8f910e1207e47c881e8ff323e43fc484190d62102415c86b1055225645f889491b323a446c48c591d2239a459c90111fd20f6480883c91632404462486990d222c243bc86910ed227e434889e911f21a4447488190d22202433c8b310cd20e64598838904722cc411481b9166206a3dfc9070f7d22ae48388aa90df241c4374861920e2182401c90710051ef648287bc903b241440e46f391ee1bca46ec8f50de5236e47986f28fb723b4379465391ba194a3ecc8db0ca501363ed804c8fa71f6402647d18fa601323e3c7d10099004e3e380128f871f0c00947c58f8a004a3e0c7c100251efe3df8012a28305642f8485f90be21ac49187aca05b1a642ef902c862f1dec18b431f8ef60c7a18cc77b06310c763bd831c8f1f1dd43c747978eea1e5a3cac7750f293dfe3ba8f7e8f5b1ddc3d645438ef2150a2a3c7790a8d14fe3bc853e8a831de42a045458ef215122f7c5dd0bdd17c62ee85f0a22f179c88b50f58efe) (q (ReplayFast.packedGroup 6 0x1a481347d782020082300c69b0e56405a2ffc58d0b12306a2fecc190b16308a01dc02d0076382227cc7d70a250b6e32a865d04a10b56438889c807700c40178e291c2e00ec2fe85ff0c020b6c16a87670ed213b497a42d5805e385c9748e1d19b233740188e290076180416d85fd1c6a3fc470984f91c5a3f343aa899f13c20a7c0ad8e2312f212c41a3871305aa054c14c44f9805e385c66c8cdd006238a401d860105b64ddc16a84ad0e250b6e0188e29005e385c01d85fd1c6a1c949748ff11c3a4df4709403b805e385c0188e29006a337466c803b05b60b541668e1d26ea13b427c91191c5a3fc49bd8e1326f238d29bace1d005e385c0188e2926ea1c947f88e1326f638d49bed379097638b29bdc1b726f54dd60188e29200a38740178e1719ba0e641ed83dd232a38b47f88fcd9c6a389c9ba8e12807700bc70b80311c52337466c803b032a054c7e684f901c53f360188e29005e385c01d93771c5a3f34709872525d238749bc8e3526f70f7431b53798e4a4dd42608e26807700bc70b8fcd1c2600c4714803b1c5a4dde27680e2807700bc70b81b51c3a06dc71a85070eaa1dbc4cf829f1c46047401d8e10a6eb1d542f589e090e721cc44e537387fa118227cc4f309f21c4a01ec1b5032900ee0188e29007600f401f80e3098a13d427681311c6638b440685ab1b1e144a767c22f1d9d4dc60d981c10c113c8e24d8f22a6df0a4c3a782e0a6a70a5c0f18326a34f182c8d386029d5b1a4c10f4e3d9d723ab415c8e3ca6231c649884eef8e7e4d4a75ecded1d7a07c4777536d8172465a9b5c6cf0d9619c2485c71112154da633781e303ca3dd29b3c49b0a8d480e901891ca6cb0d8482753638db60e0c3b753619f7e016c317876ea6bf09f436a535d8e6e405a983d30711f54d6e0dd816ca6b31fbc40353578e8a0b827fec73509363ff28bdd1490ac245ea9aac685238346ec3d24ffd8abe470236ed0ad0db71b7432a86da9eef1a2c24686d28a931c442a4854d1eee0cba2a2cffd0a894d4e1b087b4a6a31cbc2af8509269f1e3c8c88756a69b0a1c39e87daa69717dc3ab83a90a0e13ea9a4c3bd268f037c2824615835218529a2c3a908ce116a9a1c88d12114d0648888c50d7d4cfe1b0921892171564201890aa67b129c27d48558e6a2152864c6f72191494e3a29252a677183435f53398c2e1d5a99bc29f0bdd0d161a2924c9b3b188c6ce52538f06494a99ac91d11661d5a999d0971246405a419c0ad04c601f44d58832a6634c3c3ab532fa02e192c18b532d91662392995c293064d40be353902ea6534a2480b53278b2e471a992c1bd02d94c8e14387daa6430f8c1d3531f8d3619e423586bea63b072c18b531b8c1a4c6612b86c0a62f052c0c852fb8d361cac30b92fb202d41de23d9076a6134c2448f5315917e238a94ed29d12394c4e30b85ef261e1d62988c6170bd94c3e45f88fca61b3df480b530b8c1e17b2984c8c50d814c1e7be87a4a60b1c7c19a8790a607407c3d25141873a4502980c10320614bfe2fa8f6ea5fb129c8ec52fba03e1afa97cc62f00b54bde24b80bd08c94bd63b2875f0c0a0b34071523187e61adc91852f387561fce44087f2a5e31ac412652efa5ca1f1a21ec635242a18ea21ac43d0cb610d2259c0b3096611c2976c29703c60cb2975c00500fd4ba60da82cd06114b9e4408824a5cb1fd406b52e3884e0e9a970c65d0cde10e296fc0b920e91b2636686c90ce14b7602580470086226e44d8512a5b722043ff446387220e7a22ec45d08c54b6635687ba902716d47b44615805e00940a3861502fa207440987c70c32057a96bc39f25ab21dc3f3500f8192125a7b5d00f1ed54b4e06b801102f5477e2b991dea2cf0fdc8b352d18caa198c21c52318d2648c2956c5312559361e35e8f708c2b009430a860f1b0d4b3e03187e8a04719dc81152cd8e9e1ac40c7860485cb196c337821885bb0b9438282dca597051c02080431046214440d817f05f618440b052c98a561c943a08712a58f0fcc21c52c58a62291a950c0b725414b0e0f48164a5831c4c95fc14f02d14af603e87e90fb94aee16782c50e254ae640d87e4a56f002c03f52b5856a051c0bf52af80be4aba3f5c9ab0fd54ace02f8094a55f024c95787eaa563033407c80d90ff22012957c9ab00fd4ab6030807d255703e440087dc8ddf1c3c38082e28dcf1b9c37792a9a02e4a9e7c98316a54b06e40b45023a0461e3a93dd03324f54a8e3a282dea543019c047457d87e615f48e1529f894e13fa94ec8b30eb1475e2c691d69e471cbc284858709b93a467948f230b5a3a4294dc63d202d4a663ed88faa52f33dc2f652958dd60c5a949c0cd01ad4a460318092a51f1fe406b412b833a04aa946cd931a8617d46d7528b839a08d2802c3d720094a26459891ca50f051c0ae52858412059a941c6850f294a063c182931f4549fe4188794a4d70a4c935527d8d5e0634305527b8d5e19c293cc6a30f5949de41e82a4a4eb0a4c1705273835241ba938c7170f2549be149835d065149b61b0834306520cac38286650f6949ae1b481df065d49968379264a4d32f4c642815b1629499e39587a8a3df03c4196436d86da47ba932c89d0a29498e8988326a4c31cd43d4525f8dd2192429f525d850e0af292dc921122649663d587a90c7a495e36f878ea4ab) (ReplayFast.packedGroup 6 0xbbc3988758a5f318b497c52c98bca4b2293dc5e524f5498e3c1926295e3177c57850818e224202441c3ed11053e063bb8f80a3a719dc8e954998cee5262439c3cd10e54efe07693bea7b70f0c9ed52b9833a4ae2898c78322610e6601c8398a6671cdc99952af81464aba5d2c0cd174950c63959430a83302a4a0c53e581564f922ffc0e5026517f62ff85fc8dcf191c373549d851a5272a4dc6ad29354d7634d935ca8ef03a4a3b54a181524a42a4fc0a901254f4e1e793d2a78703a49e142798d1a09e296fc1c325bd48461a09210a3171cb48c552e387ce4b8aa2bc3e728ad503e0e1940ea50f067494353118cea4c4286ec65721b949f63a7927ca62f028c959528583724a1257ec67715f948061a59200920f1ccc48347d58e661f5247bc1b311ed23ce3a288f291971dec46541b183624c5a01dc02b00754b663a392d881131964044533386ae4ccc801549d83960d5c18b549b8e8e469a7c0c5df1f02410a03bc077020d474e8e9935ca93346ec9ae54978e5e23c291ac26d2469525684b89150f25524e39f905ca9233ec418b548f83b20d04a46c3611359522e2a18fab0f59522631e86452551521e3a7860aa90b06fc02d5483874e0074047548183720592a3fc1c10c7551f627780e2a8a316bca28547b87a202d43e35479896213043895477899e033406d42d585aa144aa3ac74d0c1151ce01680e90ded51c60d185eb028e057aa37c6b708bd51b607786f68013009c43586f700120e7aa35c0bb232d51a6332866f08c9519e3ef8feaa8cb1ae413352af882a4aba8d5d1ab0c61518e32a86650431518641b880e9f7b07047de545f80ee01d4338545d88fa18c2a2dc0c903821b441415459818e125aa2bc6d120c5515611593ac8fd31fa409954538d060fb42b0841890870a3415f8843062d51461e5840d10e721cc1cf544f8e92435aa26c0ff204d512e12380bb00e5512681086c2a88f1bec381876a920b13f43a1890509f5511660887f50126510e00580d684a7015c295424b84a6199412554418bbe1a6446a543f92461eaaa1ec29306ba48f2a1dc3f7188d50d6149835d286946161499184a61719d49855439a0c23e6c2de50a984e642a2a1bc68b03821b4483a8432a86b0c0c17054338cee4c12a18c717238124360e6890ca85f1a94301542d89ea0382164c2c901bd50ae4d59406a8531044a13c05f014601faa12c14702f5508e01383cb20dd50869678808a83f4e2c03f541d87b6016aa0dc02301664f7607293dca83310449574c85990a2ac2a0bc07f0fce50564478470a5af103c96b940a844312441d34217842e1974110541381b64b6c1d754118ff621c41d5487390e6144aa07c76506114e869d083a0a81b0e441d55389a71204c2a05c0af081e01faa04c0af082201faa03c06100fd50163a4859d0f6d500e2988a8c974b03945d280d8a803070c02d53ff8ade4ff62518556a7f7028c95753f980be028c04953f787964f949f8506d826241b417e53f5901604c29f9c2d305b21c4a9f8c80b02754fbe206839e85830b2c1608712a7db06f47ea47e98fd22022259c3cb081a12ca9f2c9ab10de4f929f5c4a30aa54fa64b6805aa7cf0f942e7852aa7cb10541cf800f00fd4f8e0a78298a7c3005402d53df882a01fa9eec02d20e14f6e018839123454f660e1863698e731046398561190d01b6357860480d701ac03686709c1f02cc0548e0ea7af08bc04a53d5901a04c29e9c3910bea0eb29e8c7270f394f3e05f805aa79b11042268670a7974ac407c8041100e1f8c03f53c987860e441d593c7873e4e86437887aa5a311741f9845b25a21adc9d053c58e2e1e42123c23d048e19c29e1c4cf01b11086061842100da023a95cc08125724a1a9e0c01f0772064a9dfc5b111354ef627580e0a7771f4c42882f8a773208c0bf5273804a03a401683d524e54ede07280cd174a035a278c4f101c14ed61fe8556a767064c00d809e82c306740a38160a76302c48644fbd81923ef29d7c027079a41ba9d6c06301294eae65885b519654ea66d785ab1b754e9e037902699ff33fc2da8cfca1bb19a486e53a5806a00dc3775397814a333a86ec21f273208721a6c6910df20d326c5c60f18ad36266c48d8b07963692699d39721ba34ca9d1c0b72743019c04f539fa0de1d5442782fea73b02ac9cdc06100f94e662f492a4a72f06a40d18d209b130f4c1e78d88a72b02ac0598cb09a8f4e546ac819f1a8d4e560d681a31a714de61ed93789b5b36b46888d150b52343a6d6cdad1b3e16ac6d14dad8b6a16b46d65393a6ee202a9c8c8d910b60c7297dc67525f5267606c899d0a252f7e5ed861117bd4e3e051906ea71b02ac030807d27171f7c0995389a5ca2022644c5e91831320e6428c830c2e3222642c6110c263212685c5eb1a154e1e07280d8a70b00c40168ce89ac7341c2d88d62a7071c043868501088613fa6b4cdc11b621d546b44da19b4216d42d98da89b4336842d88d9ea70317a49bfc1bd02d14df62c3937b893615027f0d14b1fc14de62f285e709ce0efa9bbc9ab00f94dd66d88da70b6a346a97ac4251f9b0f7c1d3427984f2070c36a4cf1856a337a611c3df018610a424b49db8bca27644eb860f13b5306e7f8824c82471c0437c83e7024530660dd816893c31c842f582a2933f365c6d684cf19e125e613686d480d3)))) (q (q (ReplayFast.packedGroup 6 0x4cce0e59332abcf163c2eb55c9851a0d5ca4487912b92572aaf2c1d5049d578e2298670a6671a6c99955e18cb6198c36a55df80aa0c22255c4ab063d57761c78fef07111896312874d0d4a0ed430155db85d20e3aaecc38f071209cc1b855d781e22436351890cabab552450f55d3a496287aae8d24b14c1573e04383f9087154160819504ab9b15ac7cc525d85de4972ae5d48923755726484864b1f62400aae3c1cd261957160e6867d2619551e35792ed0e9a551aae1c613153957064048134a9cb166c1fe94e52a6156fe34686d4a61b0c5c8498796a5374a6c31f8647261a1e3a98ac6172629526634d9498a9e71ab43a394f2a997185ca6555bd83ae4dfa151c83d054556ee5778f8f174556e61dd860aab6f19dc3c7500b8bbe1a8480551ff8bba47fc8e855b5876e0e6aad3d277121d43063a690c0ab1f0d6ca9c4557ab1e18022a8c357051a15442ab858501e2569c3d445758aea564aad9c30904f306eca318278ab6305e442c88450575564e1a79592a437184c39888cf1166544c1588758826f243c48488f12052486a09ac135008204da81dc699069640ea0c5c1dd031556be2b99526ab5b0ce48dd51d38d36474aad5c4a70b324d22a9fd09b2a7e247432388f0ab53185c9989310ab4f3e4c18f53498e9a4d22ad2c64b063d568e0bc9512a5371dd447788f11236243c94d55a18c2617da7d5c72b20c123b647688559f562152acfc69b10a9567613e9106aa7f1de43d2891d2a7e246aacdc5e50c623702413c82722454c6e3a7931a918f056c92388c7055115c63478570a0bf09cc82f559985121cac954c3590d46073495455978bde0a743ac45419f561502acac49923c9564e344879eab233ec4460558f92363e4498e424b84e6092aac6c293130f0d0c8e240dd930e0372ac5cf99021e3e52ac4c5731f31561e3e1880eab0b199410e558383120b7aac0c68528614a6e94d878eaaff286c51994a7066a0a24a44557d8c22241aabdc68d043955e62ad8f98aaef184492355758d3e17eaab9c58d14fd450621d914111f155c61ac9538aadf1efc43d83aaaadb040cab5c34324dd55a614481cd063940ee309950b20761b02a63c573298d525619a9494aacf0a248ff9304aacb075413492f0aac719d446c55618d0a529aaafc0c52abb06cc141555b8e960d9486b555983aa3ea2aabcff1049d555614a8020aaa73cac79987551e0955462a881190ab1553e0818f94aa9b166c3db554b81e23e52aa4c3bd0e9a1abc8d35547877a469a7c0c69f1f01551635191ba8f771c143dd554392264562aa0c1790bf515c62b887a0aa7f23c481a921aaa7b1aa423e86d68dcf1ddc373553b9822025aa9cc6a3202d54de7be8600aa6b1a6c33b91baa61b4c3448446f390b254d2373c6e70de623c484b9535923a4cba373c64f0dcd12462488fc8a92b525447f50598d564162a59c6ab296554ce1ee84fc9f3f0d240818f9eaa63166c80052c78d1611f4963552f8b3a29faa96c47d2a570fcc21b552984da0754829552788fa0fcc8e15525a2ea0362a91c3bb234d5486a7a843aa6471cc4991551f8d5a180aa81d50301b110664428418a18305bc860523b8bbe48ea420c841122954162b59504a6371abc301529f8e864a7a0c5c18b26350f4e1e990c8aa3b0384170551b8e82180a0bfc81f02fd546630692ccaa2f00dc01c860a904305ec41087faa9d71a64a75551582de17eaa89c6990c261cb42fc55118c921072a87cc5d0265543603080ab283d542e309872d0eb153f62ef94fcaa13208c3e2550781e254161fe858f0aa9540e3e187fa9f531adc7d455018d6e116aa7fc0b3276d4c5698893150d7d53f639c88f0a9f7034c28254f990361f12a7bc6b329d153d632d866f043d53a61f994e8a9e705bc30254f18cf219d462854ef88f64b1a7ecc68b1fb149163989244a9db1d3486054eb8c261b02a74c47b08c14da60ef832a92174da4485832ca9cf185c64b54e58e061562218cab514a605e45124423884610c433853138cea4c4aa71c6550cc610caa70c69d0d81537e3a08604a30b0da48c254dd87a25056a0a804c877700e41dd8020a9b706d40c9488d911a2382a6cc6b70499467e33286690cde467a978c18f25e1535e0c4824aa9ab0fd421c54d3a6d2242c19751a590aa126c2c691a51235534613e94cf8d1a1b62a66c1cd051a05e4423c2bb046220bc42354cb9a9a23142f781ef0d8153260c7874f259a0b7c30682e90eb14c6e358824d26361812255c64b202d100e33e871d0bdd100620087d70aaa100c0104401895610042a854c787ee023493ec693087547ae1f6856123d647427e1c3bd239249f4819448f891e3f0aa62c6750c2e35344629311081a1afaa61c68d2983076410c54bf8c2e52f694e8600a7231dec9c853098d3619d43008617261152ee0e49122a973184487f50918d624b340c7860d212152de35581d504da1a341268ff104315246484864b292152d60ec932aa967075434686708afb11ec2be52a58e42185ca51442d8d1a0ff42164ead8d263ab4952821ca3070fb42b09182a9631e7c3ce86550dea1ed2987c6810e42185ca51930f248d52be9448600a95b0ce40e4825d1f1e448ca55c82b122952a63b785cf0db546ee8dd9016a12b1cec0bc90952949529e9829093247d529630790fea63b0a24199931ca947) (ReplayFast.packedGroup 6 0xbcc0af95d885e7584c0af8bd506ae09e414687310c022474422897d02be0c4c1798bd086270a3439883570e2e12ac0af8baf240250ea0afc28d0e620d5c13c8601123a21144be88b3107a584c3bd9125063203d4079882506260bbc38d92a50aae528c15e875b0c42187c4b7849b0dce491419a85e10bc625ec3e2881b02be0a9a189c82504f2584c5ee8825063244941ab82790c02247c34d877b0e2e5264b0c867723a60c4c29b88d90bba2b7a412d613104a193c0f49125063203cc07a828d0e620d5c13c8601123a21144be88b3107a1dec43382ef254a528c15e875b0c42187c4b7849b248a17842f182a7004a53e24b7c0e91339219e4129125063203cc07a828d0e620d5c13c8601123a21144be96130ef625bc33c88670dce532c478496f904a0c6407881412c261bcc2bc812d011a2ee2433d125063214d429e849d0dda209407980f502820a34398835704f2180448e884512fa247c34d96130de61dec46c81d1062615e474981351342561a412d125063203c40a0828d0e620d5c13c8601123a246c3e486f30ef61c5c33b91d3260a12ac2ad8535025a23c404685dd17610c66b0988670632193e38d8a3c8633219c146835704f2180448d8f91063e072c0e881d30c9e0c6448691250e622474422897d1166584c3bd88f1093e127424d94c505de528ca8582bd05761d6c310861f01d205f4289889f1049219e892828d06ae09e4300891b1f220c7c3988717095619143e4930510ce24344b78981240226524b7c28d0e620d5c300891d108a25f4596857d1761219e146835704f2180448d8f91063e072c32291250f92219c982896f051a0d5c300891d0e62072c422897d165a2b7a433c28d06ae180448d8f91063e072cb0988670e362b8a433c28d06ae180448d8f91063e072cb09897b03a2074c3278319121a1cc448e884512fa22cc3bd88f1093e127443387c505de528c411950b057618840be54cb83d2178c2f094c5867e218c4d087c090cf25ec433497d805e00b415f486792fa219a892c35704f2180448d87c9224a19dc9828f971461449613c83570c02247445996132c3e4a945564bdd86ae180448e8c610aae532c5ee4c6191662c6c9528ae285e71c5c8e98601123a22cc48f8d4d0d361cc498494bf25f64c4499c94c5016a0bcc17893af115e1592596c3570c022474459891f1a9a1cc4146877b0bba1c6498494bf25f64c4499c88f1016a0bcc17883cd093613e213ccc612be20cd413c8bd304f23184af883350e2e1bcc1ab8731051a05042bc8b2d224a12ac5da9201011a2cccaeb812ca24b57c419a8f9717952cb663082792be20cd4b0c8ae084f3318438b86f306ae1cc41468b2d095609e489295592a5229baaaccc61165a09e4398943b86ae55fa892cc61165a09e4afc4c8b851a1decac7890d123e322c48e4279851a1cc41ab8717095657c419a96190de61d4c0a0912504fa0e3c13c82ab0611449637987a306160aacaac857902821bcc8925243a486151a892c731158a25c456c958f091a24742ed88b30a0e148c3ad90ad2bb52cb663095f1066a50ec5e386f32876580c13e868d165a1aac0ea91252bdb08740428781204e3ea2596cc612be20cd42b78731165a0734af6560398c257e6af883352bb3586456e55b382964dfaa1dc6f30f461d4c18582ab2ab205043d1830b05560dc4aec838b04fe0c22630d6131576584c551943b18c155661399608a87750ec0a096130de61d4c1558a0b04fa56cc1c7543bac260d5ca1d891b1f224c7451e543b86ae57e2645c8f10a7a5852630d6132c46318463b856f0e620d5c58b868d2ab2247c6a6827d09461e043798c8728762ddc0ea92010432311c0ac96030c225874645543b8bba0734b0d85510cfe50eaaacc7812086563c645955916ed3186b0986f306ae1cc4146877b0282588448e884511663e5c63c8b110bba1c6413e88f1071e0ba415d82bd23161d6c3ac816f18f6132430694ed18c158962b795ecac47584c1ab9623190e0a8c5ea5623ac260d5cb10891b1f224c74b0f56218af2050484d8585090a175ab0fcf97179912ae3418561243e456494d853b12123df47d884aaac3b17947d455598bca5562b0dc1cd2c2a0fac2a855e78282579a2c7c3fd0b1e1562b0cc3372be1532e38c83570c02246c7c8891f0d3619eca6556178cc610eab0ac77b0d46073446c42a38e320a34177815b263a0ccc1518858ac271bcc7ce55038e36528a0bac73105760af43ad817501d2540ab08c6ed0a7a1dec0e5867b11b10e4e1ab8601123e353448e8731051a1dec2ee8719261252fc97d931111e202d417982f108de0e4c8d154cba996527299cc7192671583e38c94caac1b2c5c98e8bd4a9f353e40af560ba63a2f82b04c141090a15e42ed95d9281e1b6aa45c31f0c961944a45560783962b42834c57920d1579e24295e6ac0b18741cf56038e3219fc2f756018a32164c2e855ff8e4e1e6aafec1d5043148ce35b9232abd7051caf555fb8a1216da379c3312be21bcc1a78a3cabf3426c82185850b1a2ad48e68a88abef0754355826d049957d684b892310ba229c24d858d0f5a19242a355f38cde093aaf8c7310e2e5722379c71b0de5579e2b595e6abdf16248b155ed89460ff42a855eb9046206c0be918b02bd57a623592fa8de70cc43988357051a1bcc41e82ef0549)) (q (ReplayFast.packedGroup 6 0x412452855db90621eaaa7dc3590f554a563d587a90c964a522acc1030ab1400e1b090d69033206442742bf857e0ea4a7d4fb78eee0a347db9002abb3183c55955d784c211b436155c98d361eaa2b9c573161156c6307899cab4b1cdcae4558f86ca55327ecc6ab1fb1561e1ee81bd0c7555fe46885f6aaef1cb433b8613269d4d0e33b951326861e3aabaca2504ba282a94ec72b253a3eaaab2d01f202d324e309860f1925556629295438e4a1daaa9fc45b2a5f0f6c1df468f8d1e453c092843a87470e8ca63552d869609f4829552984fa55eaa5bc34b296d549e08f84c2a2a31a0c2ae86e90dbe45448b1525b8aba406c92d87a9114e1ba4af7551fa8be041aa88c06f020d505605a9414a9f30f9ca0054f18b16491e39a90608517034414583ef07e2491aa65c5250bb553162c69152a947157c8e84f8b8d123e2a189c1dd0625522e1d8845ca8ab03b40d69070a877128428e84fea677167c22d42398366054411c819097d7492c5f552d38ff2207c96952df8e461e6294dc0a50bfe31749d6529987e611f421951998ef245a424d9198a48f1f0c40380f6a48b176408f85d0a0cf11f43549066a0f7077c83d5243aa221afa911c8a72a8547962018cf723a147361e79452a283231499d4bc98d162f22892c3ed11b143a63409576a0b31e0c82c50e78b2e54ba7ecc7811fb1430605394549ffb16247fe509b8b26473282bc3632ac93f6e39995749f531a2ca964e938cee53c2645c681248d321e01992de9833053c60c4c7d84d257f2630c0550c7510761f6855d08393146340924702b6439a1a8c58106a22f76348879e97b70a34ad8897897971d1ca8f4bc9891a1b62596c47d08b52c6e1998b229613166c8f24af98772469a56fc3672a992b16309861117b526fe81a88e8937b0d5451049a1916e16da4cec6990d7d265e1aa8b3892fb018c958497b956a184c55d4979851a43a24b8c1410b26415a433c5dd25324ce22cac595205d1bce0e683168ddb33dc3c74393872e0e9a18ccf91206a490a13ccf131e1a16cc74541758d1a1aac4bc415fac26057c2d08279072605d418c42f38d52117a0bac35712363e440ba931d05e51546376916282eb2474459884502ea09e40af961306ae0a346308b1b0aa22c7a2f8c46b0cf21b0a1c9c27902be584c1ab82ab0be2246c7c8828d0e620d5c48e884512fa219c3bd85dd0e3223c41c988b302ea09e40af961312e2072c2a8cae30e321cc417794a305761d6c8c5860d02de142458e94ed16110e4e24c817504f2057cb0987310de610142b983f70aa2072c4bd8393163d1bce0ba82792c260d5c379960b163d265634d86be930319e45804867ac2609e40ba886712e31cc4b12486783962c6a3e2d24b15011bce13c815f2c260d5caf489bd072518fe3c085e50d623f6a0bac2792c26193c0ba4535889219c20bac17504f2057cb098357055617c4179891d1166057c17787310eb6142429a45f1a136410c2c58ab52b562a22179c2792c2628f20bac2792c26193c13c815f0b42584c18c82f303d209e40af85a12c26247448d883d108a22cc7c89121152e09e4b0983570e620a343bd948b2a7e28f407a80f3093a126c398897d05de528c15e82bb0eb603a406c81a30ffa0a9c01281752bd514d648e88b3108a09e4b098357051a2ab45448a3d0e620bbc95294a323160aec55d860d21822ad218cd12121350bce17982792c262a5a179d6130632057c13c86f306ae1cc4146877b0b12157484d8c51137e26f448f891d123617741798d4d11663e444788c590a6a127424f827d0d1a0c7c0e3864503a6074410c80131772056443b94a32c0a17c218cc57f063248041ab87a306160aac1b88f3c89570fcc21d43198ab61cc4b09815f04f24804255891b1f2224741ab828d0ef60c64322863f063e23c429a8c7905e6549c63e43198ab61cc4b09815f04f24804255891f1a9a1a4c04686f306ae0c6463c8b710bba0bccb0a8c7d07d64502255d09b2b1e16245b843198ab64804a93827902be584c1ab8731155a17741798c8b171909e613c856f063109e6146873106ae057c38b96192be20cd413c886709562b64341856307fa1f12255c28d0e620d5c38b96192be20cd413c886715b212ac56d490d8abe158c57c486784f2057c18c83f70f0257c419a96190e2e0d5c398828d12e22b7c33e87c505e62b8425190310aa204040e381cd204e3f643558ac4863309e4af883352c321c5c0af83570e622b7c18c8ada8f8b4a6c24c921f0f1e161448485591efa3ec43e243198cfa0c62412c57f1459206ea3081308f8b405c07895a48aaf1aa4911427984f257c419a871702be1bcc39885568dcf03c42f1c3fd0ab1155e1ab828d146a177433e83190aae158c8ad921f121216147be8fb1202e192c18f80f1146217862b793ea8aaf155c2bf856f1759155e2ab8bb5175a265c25185e11652563cb0d891e8bc31a3413e81d52bd9155e2ab890d01e240c4a938bca8aaf48045998b2b04fa128c1fb9053038e154218cc5890abe487a13cc73106ae057c38b91d305e6158c2af95f1066a09e40788bb120622f2213cc90d04f10c4e3c08fa885e7180448e88b325f616bc99c427997624804597415fac260d5c13c8601123a246c45987c902be0bcc9529433190d0bceb09815f06260d5c13c860112363e44179960c8627) (q (ReplayFast.packedGroup 6 0x5bcc9fd8caeade7267c0488109007244aab3bcd8d012259da809d0131b1959de08d811f2ced404eb7986670752197c80956f38bce0f7c1d3840527f65bcab7ac53109ae4ac2b79c99f19755a0e111822b2d0632a2b78c65f0cce117ab5bc5e52d6d51b61e3946cad6f1b4486c5691859a5adab47cda9099e33bab3bc6670cae179c21c83a700a65a3a967c0a908e24b3c4434ce99b8259dc6d3499f8bce0f7cb4846ed8e3a19f437644cb933e5bc426584cd19d15bc66c984d719d95bbe01a8068a57b017c95e47eb8fd601f2b76c6670cbe1182b75c4cf17495ba60558ba4adcf1c04386803500721402580cb01121a2beab72cc8315415b8e38686f909854e2607280cd27115b863fa8be8adbf0f942954c838bca320a2ffc5a70bfd4e9e01993a6ac6717942f39632adbb06cc1209038adb70184056807cadb3017c03e56d78486465ab6ac0b30265206617d881902b95b4e0d082b502f55a6e075881b8162206c1315697814a02c4663566b8cbe195cb4b966b2d061b52b35d69b0cae36cc82f81b72cd55a6e13987010df25b443b496c306c65a6c1c656d186065adab38c7010df259c43b456cf8c22183c55c56cd85de2bd2810c6c12042589ab65c2b919cd5b2632f86570db2031c97c56758e02179437c96750ed15b1e2f285e903660652678ccf11a0d5b160e5930cad8717942f481b703295b0605296bfad760252b5ec60f155d5aee6088be9901204c258dd0cf18722c6c5f456af99c633cc2fa8ce899e333c468154cd8e761a841aa94cc9b0b352cb578d84ad735ae46864daf87920f1c6d752f58bce4bd2b5ccd030bea345ab5ad6b51b815ade2f285e900795ad66a585f51b355ace2f58d2cad6337046c685eb1a692eae6858d1691ef19a438788f6932f265c5d556af8452356ab56c5790bb55aae41581feab23322cac8931cad530fa4b5256a7838659aab52c1c12bf952062f49480ad4734140f78d08a17b197c32b90bca19f433c19c8337175535c62f281c32d4535b66568d6d081e35c2b51c3e30c6d5a866528d0503e23402b4fc3e92bf95a7602b80552bf95a6e9d287010e1e0b7c32f86570bca1b6436a83e7018e06dc97c8636ad33069c0d58d22ad2f17942f4827f04e6064ab4ac7010df21daab49c18503895a4621483a6a89b17942f384ed077d08862f383df0442443a47bd44d06591bbe380870f0bca17a417088f70ddd342e6858d00ad1f046c084912aad1b1ce42fc568b813a0942043c6670cae021ab44c1bd27da5a1e1f4843cacfb17a42f3967c8ddb1bb42f656859a6a356c0f88cbaad0706dc81c56818bca59fe02b80550c6959f63eb9082acf7044c092912aacf30d2453056778d7a356ab3ac76b07d24362b39c51d01c159c638085e50df218c40db876b2cdf0fa431a54878d5e521ab36c363071959ae1f395fcacd3197433286d4accf184c55b566587ca42d2b31ce831bb207c474456619d4e3d842d68f6cacbf3a9c7b385b51ec11ede25087b6acbb482c67b90e8acb716cc2d88f5cacb314743b34fa3aaaa3e8a8ebc49b23ad57d634187170c264d048ac55778e2e55da8b1c3fd2be926862af89a1206a1f248b186e32c6941e6354803900660fcc83c4ffb8e5a3feab2bc6ad0e8e545a8b9c72322e5591e354865b087e1b4aaa7c3db07ca116a8afc3670b2e457aa8dc6232a3527be42082a88ab3298caa7855914c627bcb239655950a162c54f5647aa0a298a4f7c58513de591ab29c705268d594623d8434857f1ccc0bc904906b6247c48e88d1108a0afc7ed455994c60d842ac8a628f6f1c9494045598b0a1edc1fe87030ab14c56123807298cf0fbc2a34c658e8a2402631cc6318d2319c632867d0d364c52b27c4cb099e39923f4c05f0fd1593607492b0a83b00e4a0e564b94a20d6c5115649952a1624560564782060d0c48556458ade3e62b21c15b0551590624d94fcac7f1a14450563d87e611ec22f563b86c258e62cb87b8a1c71a848715637866e072c1ac87a78d461e9aad6c6852b5958d62b09158a40f027c8cb9206abeb1acc23243198b1a126cafa8319063e246c32587aca057410c8158906ac670f641df50af86ce42bab18c6e50f2158be2b78b0989462c22b16c7330f592f6e39d8bdaac57039483855638bba558a043c087087540de2ee867d206e43e23e7c9090f29107e3e7831c8837107c321841aabfb179431b52a7abfa24223d3c7a72c561b94953562ba02e1b7c3d3562986ae4d72b13c6770f214cbe39b932ea1c70d544bc817921c608c2b12d31d212e24547c756238cee529ab10c1c306110cbe14b81e3065d587e2c291c0ac3b06dc16e548d8d4e5232ae5c36322da0932a43c3bd290d217e37886e906b2217c8465491a912572ca488790ab0f492c52246058c16561c30242af89ba13841d682af25b6035a596c3f31659586e1b094049fbf3f7c0cb5619aab62aeaa90c6932a415856221839aa14f1cbc85352358d1a48d29a5c72d26954d7e346935eac2719bc219560b9dea17ac7595609855606c2b02c60d07522f2aa57c72b295d580e1ac8a24a317244448788d1116655f4158918aa95f52bc99c55fd9efa4122afcc1ff015a07ea8dfd029237d57c61db845aabdf164c27d55ed85ca1a4c21944e38a160eb427155eb8e563eac944933897f72d8c9668bfaaba7574c50b55e99446) (ReplayFast.packedGroup 6 0x32cc66a85eb0e021c3465f882307ca334428084cf1501208e0528c63196633540528cbf008e17ac6318043014217946948cc527a617d443f89df1046521495a8cc89a5300dcb6394850ddd320e02080451905349605080a518c6267c0238cb319aa17a49428cc30bd60f640938039008e0e7438686f91a4a51342614d25997e52143778cc92d8e331415a8a4a99c3090c04f4cb387ce5ada641d41101b1208641080d698c75a5cb47899f8066019c81349999fda509a023cd8d0972011a4bac3c520dd231e1e4906e913b17a46a392851a651f9605d96d6892350ac3e840479b1a12f40234221838641d20bfc65f0cd217942f481b5032606547e482c7019246ca095c4cf0a25026601a902680d31c84463404780d236342f285e7008e0f8c1d38405270202644cf8111011636849678c632bfa18d47ea8035006600a401b87530d72573c69d817f1b3e34b46c98d43078a0094095417f9f1a33f46c896eb19d5026602385e71b1a4e041f183a700d2199c32b843920265adcb4780990922354c6aa8d2301da16c411096c302fe067469c4221a70236341f186570bce0e9c33384392d6e348c334821b0bca1f948c68221091a275c4cc815b12e905fe1f196b71aa61794b6180df1a724e0c672802f200a05fc6a847e59b1a0f8c32b85e7074e199c21c96b700d25a3c20285e9274a008402e941e8923026403480471b1a0f8c32b85e7074e199c21c96b72d1e4e0420285e90922227401a80df0042017403f87e10fca26ac42688391016088481c93811b62320c0f88d3484430f8c2f2918d044235c2641d465055617943188753025e04ec17e8d62913b363402383e30bce0e9c9c086570cce10e4248809900d25adcb479013080a17949c195cf200a227469681f128ce020a248d6b70bca066cb4c81a5033e18d469284911a4122769c2889d03e234bc6708d290b6205fa44ed3851ff2020c1e389ab1b2a202c30ac5b10275026603480471b1a0f8c32b85e7074e199c21c96b72d1e4e0480985e5196632d46558ca701da16c40d2809927063284802802d195e05fe1e39396813336341f196b719564e0465381a500d203b4b479013006a026464f967b2d0632b40f7813b28c2098a04cc06901da36341f196b72d1e111c657803120e5011e0348d8d0e021c34641899f1d5a026402380ab0c2a327a023cd8d1906267c1ef8ead01be0aac04c85e70bd200d4010805d074e1014034889d008e03b481c8cd119663224166844700fe34b46a1928d0fc2051c0bf489d9b1a320c4cf83df1d5a02642f385e9006a008402e83a7080a01a46c193a719aa33446698c9f01c20f542d8807f098a22742894d839b1a00d4386899f0e0244ac30ac44701c2112c27d40999b1a320c1ef85e70bd23ab401a802100ba59f41d38405133e01a432b8091014a59ec86e80df02d6038426280991b0601246d7844308fe11f4a77805b0c2a0b2438086f90eda0d946b48d85154118562f490dd02d601a40978615036a06cc1c24d85ac9236f230ac7010cbe19a438782df04aa06fcb428d4b1b0a370469a86151599360e80980a500565174a1387e10fba1bdc60880ed20720b241668d8327ae350a04cc0350cbe066c6998fe100b60b5c0648098a8bb404c65c8cb3196a329c07685b12de53ab66c68c8307be179c1d3899f0cd217a4a2e80912cee05ac885967b1d5959de03480a50bca36349c190051b5e573c9c2899f202659dc65c8cb3196a32846578ca70b62133cb79c1a909f159de6c6899f202601a405285e707be0e9c202805f284e1f843ee86f718223f841118094a8bb17946c68c83270640144cf80690bd259dc9d3811328ba5b2e86e816aacef01a46c6899f0bca4e0c8028daf2d9659dca2e910b225559de03480ab004617946c683df270640149c285e7074e10144cf85e9006602f4010805b00ba066cb3b56cb993e32cc65a8ca1195e4e9c2d884cf0f66328ab47c0b1015632aab3bd5cf21921f444d5807f196616c465a4daf9b5e364c1ea8d98ab9f03b40728ceca8bb404c9c28cd519a2334c6618c9f197e33341ea80ed0b6206a40559397899e13e269fc031005e34fa97ad68f1b29320e0348da1025e197c32b85db224e2a843698c831b814b3e02c805118c540e60768d6181d63582809c0250046329a7f0c19b207234ca6afd50f275934ee0599396990f34ecb658d5e98af315cb678a7098af179462a8c570c2e312a631c6570bce0e9cae7902692df2b6c2af8adc8f6703344b7406980d21ecc68d489d8fc6227262fc34123891ece6c684b91b1a1ecc62f8c63190e3362631c5e707c60e9c37c87010bca1daca2e4c5f87c6317a3d9c7b30282047c32b865f0da6449c6d88da71b8236dc2d796e498bf199c32b85e7074e15fc80947b39b1a195c2f383df25ea267c1d394ef1b1a1c0438692cf19b2112c22384fb0bca363480283df25ea3f842f383a7224e459c0708db709961ecc62f8aa10abe31c23d9c7010cbe1ecc6c683df1fc2119c6318db10b4636f2967c3df0cbe195c36a8cd9006642b2809c11b087110be0cf81f3045620ca034cd8d0bce404cb3b8d0d07ae0e9c2028069133e4fec65240698bce0f5c1d384050072024432f86671a1e11849bc8d1107a25bcc2178d1300d216bc9678cf8ade7199c32b84bd087159de6c685e72cee0f7c4cf83a7080a))))) (q (q (q (ReplayFast.packedGroup 6 0x513601c80350a3a1d0c280542b81da03ac3ad541f9296157c4b354138236176a4f2d067220e070423e86a907e6444c4f2845aa8231164af153ef8452067c96953d789d6038a30ac0ed0c2943ae52e8a570ac6299a278c4f12576037a313c62721d54f4e0f996daa773135c5d242478176465c1f982468923008c2484d5f814a357a9d2c6cf0d290e861c883c307414e861e58027016603ac3e8539587224fba9c7c0ab016637f2915d22b0b3d1db63a2876ca70b015c02a8638a4730b7491c82e0a70702aca0353518e5e142499c53379166211439882ef2a060aec30694f2a59f01bc3b852b58e861c94b2c52b388d645a42c39029116a57ea946c3330512056c39089eea50b0a1c1778d82a49f0f341cf5229954a29241ab8a5c821f043c08680df01c24db403791851f32041a8d9c0e901b146660ef824ca307085c10e814d02d1438e02d948503821da2859c0c91f7a52143b45039806a016a809c0a9012d4016013840f0796468a7f0c6550cca087a7dbc71f066a571a7c6c25d29753ac638f95b69d5b19dc6d7c355294d36a639f87b49b471cfc8a2483ba63a056c7d8883a9b430bbc7824d918e960d943da4d8d9de2379c0fb8eb29b0b07348714d838e4248a26b8c72f2331355614492a891ab1c8c92748c9866a1e9a460c34b05051e9e1ac87a690570d0410b46538ac611ac7b0440b8e6a3552203c3390d0617740ad840b1f0e101c9058911105235c446c4407880e1054b55865288170ce434188c1119222c446a882b121e07fc205920a9ae310240ff4d638e6a162c8e04d578d4a546a3d3c1cd0f4d35562c587a49aa70d0c9264d51850e332a6a1d061106320c4adb4ca984e60d8c6544d3b8b8a10d269cc91f118a2652694c69b0d81349634492de9a2b1c748bd4cfd86be33c61a1838a99db1c748ad4ceb8d3619dc8e04ce78e6e3eda672c15b23c933661499051031e1d3c7d749e193c23e1a669c6e920c133462359340999f0ce4a184ccb8bba42ca664c1f31d61331e284872f0eb5331633b879499871a0c8c14cc18e8e478a65fc71726a132be34296c48fd7017c05187eb2565209e6458333104d32a6181838c993f16148bc4c878cee4112635c037006619bc3318254987702ecaae439387ae0e4a601c29f02b92fe6011802b271d2696115826290ff06cc1bd82dc8ddf12b425d871289971d2c8a242d58c2e1a6c33e872b20c2247ca18929d1a9a4cda021c8230086046c68d40439046011c1ce870d0df232ec05682d50086549c6824043934a0b549c196331046011c1ce85e51966132c02182ab2d8e0e0c66f8d111a2e5ae468684cf18d632246854043899632ec051882300865b741c18cc08087132c4d28cb305aa4e0cb1988230082011402180470dde0e0c6888d032d7234341c884cf075e504c43f801127711bbe26588230706337a265c9a519660b549c196331976028c41187010bca1be4377876d2d8e300c2658ced19e6339cb5787551809132e37796c70e0232cc37c876d270658cc2f28d69180a2fe494684cf0996112c6664c038dde5b1c6788c0319ea0ad46a54c038dde5b1c1bd8c86934b32a465d42d5997602bc6d3804705aa32ec05680a3198e111c6a88ce50896355c26b93c9082a12d46aa42d598760b5465d80a3014226942238cd8934b0e0c4d28cb30dde5b1c6018cd5199a17d466249a599660f946948383134a300e65983e50e021c3437c87690a56112c28249a58dde011c2f28cbf19aa331466482b5134a300c2f5899b0372330a61dccbb015a028c4118cc11a0a112c223882319665b74b5c8d171a1a00cc66f8047073a1c0438685e51a2a141426b8c6b1a1606e4b3242d5997602b405180af1046011c1ce86670cae179416a8c9f1952173cb1985cb0b8a337c6608d051a1a344c68a8cb32dba135c20a96b9087630ea654c0af1b4d327e6d387010e1a173c2e28cc1088e141216ac7010e1a0b542c984fe85ab32ec05680a31046011c1ce870d0df2327c6548ccb199e0b546578cde999f011c2f28d1119a2354c2e485cd19665b742658da9251a105461d4ccb808e0e7433386570876173468d42d58b4202b40518823008201140238ccb198234146868cb32dba0e4426796b905aa0eba665c047073a1c3437c8caf8b9a130a654cc9f197602bc411865f0cce343c65085c308b53286023839d2dc5327e2d08cbb014602bc022963319d6333c6cf84551b46318c9d38cfc98c713343d94823808a011c05580a518c6208c9ca8c9f19665b7465c8ca9088e32bc1c885f5199632849d38ca3019a334c1d792db270d334e2238caf09ae112c65b4ccb904602ac63180a5193e5b746549395196632e42238caf0bea00cc02387010e1a1794070844b09f659940dc8aa70bd6329a411c823133e34ea411c047014a267c6928ccd0722318c6598cd50bd24a1466185eb008a0284411803519960f9402d83a1036621b4662887927a5332e4cf85e918c64a140528cc31a4a208c01a8ccd1966335402280a11996334c6628d338366016a669c047072217ac9d093d29997267c2f48c63250a02946618d2510465bbc6668047196633542f586690e1e1794240848319a65a441be8cc519960cb49e985f510f6298440a8161066651c2669c0a5133e33446318cb319aa1c0437c876d2dca16c40938cd290470294666804718c6) (ReplayFast.packedGroup 6 0x4ff2909c359292945d60a1917525f214a42e786dca2eb050c9b092f909264d8a898c0f10bc1442607893fc92e314644b851058e26130c1ce8046a1e7183c64544c78e5e233c459923b0bee131c3ab4f9f8d42550275cc2ef0e621d6a64bc4850bb50956037825484eb122413a809b18df518436c4c1f8e3a454a4cec67908d626725d0c3551f6d09ae04d826b2bc92b6e56d8337174120c641894f093cf545c4f34c098512332a603c0e502612fee28e851915412c9e34f869b2425265e4cb835706b62c9a5f7c0ab27112fae0df81bb042d2f069f793d496c7008c056906e969f00b4a3b83c722e904ae07483c7025521ce2d880ed10e5155e19692ed0e1e155a5a4c3351f3d2bc625385991f8656aa46ad40501c1208606680f88693040ca6943458e561ccc3948ab3104225641a2834915690d16149872322620d121a4c73306921cac559943d140a23cc1ae8343146e3f9419c8eb902b62a9a410c7350e662a0a1a4c72b0e6a1ccc55982930e520d4c88488210e462a0c1a4926290431cac3998ab311e650f455a8a05154e3f948dc8a36812b16243cf87a90f56229c92f400d833e4b4c3f680950016003441048c386b249e2069c7370e86147488c84a1256a0ba430682bd01a62bc2128c1df06be09423cfc58912421e7c3d4485d86be1d048e286fd0ed20e241c3862b0c52266a3cfc58912421eac5a48589124258b4ae488c30f3e2ac439a8737149e4144637858916922484b1695c911861e7c558926715721a8c32587350e6e1bac42e8cd917d60c5c5a7833311a92d262c489212b92230c3cf86a31441230e49089130b12157c92c479f924216243d58b6316921e7c49085890f52230c39a8bee96c72d8c3cf8589124231b43d44b6396921e7c2c489212c5a245c55a4b498f3e16244909267169258b464b8c1f17f61eac3518c089693162449092671226157c5e0479f8d122d8c2c489212c5a21743cf8331252a59e42c4892110ba499c5b187ab0f521cd4344879f06624a5446195c906922d225f8c7410c5244125b1c58116c52f063d4873517812d8e2c4892124c21624490926716c6156c4898bc1ac5a1ea43d588c30dbe18f4351878f17812d8e2ad8589124257244898bf117f6307c3d487ab0dbe18f4351878f16c62fbc6379051180d307e2c4892124c12fee2c4892111852fc62c489210f56156c49089130b1218f45f892570f512fc62c489212c5a2ad25f7c6a30c46245c5fd4bc19812325a46ac8d5140d2d3e8288bc096932d3c5a44beb97de2d325a7cbf10c4643cc5f54b498d462d245a7891716992fc660f905117e12fbe5f7905118392d8e5b18917171930266388b9120a23022b16c69f2c595a5e07793baa227444c9d192c68a8b0fb4b1a85610a89521e1b29696a3931a2436c406b80d6023a897c3e7092d42d63a786af2a2e521c1de924b031a06dc7e1912f07fe472423283e721693f0e9259487036e06341de874f0d5e545c7e184fb2066599423256978d6618caa84c02f2a125092a70c25d29c144963bc9124ad230234a7a91c2ad1f0ad49c4568386c243d2b3bc13d25f149fe33b927f29e159667668ec50bea3abab29c7250a4a583e39f876aabf7030414155f3abe651baaf1c353247d463e18187452ab10a9e14382a6891f0c1c8c7848f0bb5576e3b2838e8847007c0a68423074d571e06680f6a19702b40cf90cb2db54e5e0749396ab6b37bc0f88ebea18b1c7486255a9aa06462e99188faa08b19f438c91d123164112a8dc70b052e07642ab48ef8bba1c8414388eeaa1f576cb13509987ca4262a79c0e701ad530e340960e92eb00c44ba53ef85724fba4d2c0a71349101e3ba84069f6f0a247db45ff815617faa36c03128d940de3ba903686331cd418c525b8e22594a347c58924b5160e2c1868ea3ff1c748ff40698d0201a28cfc66d233d4ace2ae92b2a0f71e0c83d48278396209a42fc6a310bd4d0e38b934297b70d545ed52a78e324a9aa06c3c32819338605d8ce09877090461d4cd986d23362a12c19d2849319e24e8c66895312a4ada51638b36458aa5fc02d1cc952f613e8341298547fe3ba91fe826f1de409b519f8cba467a628c72118a1527e38c95a8a92b1c7ca4a53238e364c8a989c71926254c4639594bca54f1caca5f5221804e4f6a881c3e90382266a802d49f0b5a543a002c40f00121f8403f8005001e4012166c2cd01bd25d605989749f3f1f247c88289260a191418b496da54e45622b8c033007211744b691030b3e00e401983fd08be1abc354869728de51844a889491256257c4ac873529e2247c48d8d4d118a1f24910894308660e74988896729e61c54372857106624aa47cf893ca9e70ff4019803928c2117c34b946f12561aa44af86af12b253c448f88c512361f24910894308660e746a6930b12a54c4633b89530c1e1c742f6522188d619e436186bf04ba184c493896111aa259c8ead2211261440e4b680330072518422e85851f32440c4a8894312964754a79896722a24c42a79d2df12c147564a589430e564c448ea8966a623406c84287a512b21a5c988544d8e461e82988c74d2a2d440e250944d07e600e4019845f0d5e5184219839d20f225b422e858512a6257c4ac896122064c42a77cfab22024c42a5dc039006a1d0c28e946589421402a30c6550cb6117aa2ec15f1279)) (q (ReplayFast.packedGroup 6 0x1494070811d024a3d1413c91772ea509e6ba88ea714de11a43b282791dfe380c73181ab28355d4e29294e52e755d467b08eff0d7a3dbaba7d3fb1c35582eb058f02ae9b0f9424b574b9c164ddc6e8573bae765ce453c855f14d910f605d90e285a31c4c16082d12aaa1da4028843cae9318ac02d4fd39fa63a22ba3c06f2de2517a006c0e700190fe621981272e2101e61fc80788867195c3338432ae8b195c333843a841b0fd483e906c801b0ad40064203841a080ab80c0590a55263e0e0898eade34de4b78527d87e649f210fc6570cd2087a8f9c65b23e5561632a95849897185c3098c4aa7c31034910539183964e4293ac14d02d52ee69f081068d6b1ad41274bafa066117a5d6cbb9175a157c5d74bd986d649d2562c6b9158a185c5ec54e793f20cd45054b2196420cd457a506d804212941cd49818cee19ec4c04c938cee4d048354c8f9926539c647506b8e3e589a726c0eb20d9375e00d810685870fa48354195836a0b0c0ca4dd59baa375a724c3e9229a46aa722ce4901ca03ac72286bd1c99002620a80089bab02c46ea4dd79baa02d40568dd69ab32804b808a329a47054c1688298877f11741ed83be9957011c10b8cab1a9e3564b4c8d22abb357645558613154d45361ed914cae870fcc22f573fae7e2a6a413ca29149a29044fb8a4b0c1e209aba0c55f14a55cfe5568aab151e2a9c2af9576ae7b280c5568a35143a292c52f867b1b5d5cee537973b1519576630b95d8ae77158455157398aba158c54b56138cba584a724c0e501d63922b9bc74b24715cd603196ba88d311bc2348a6eadc3054c01043bf8d66118422e83fb077d0f4e05983d29c8300b472056bf80a25552975d6e1270d037607280dd0261002600492eb234531767f58c5d27f14dde02f8feb2d7e202c12e9376a347009c37b87e1082a4f7c00791a2a5d71f849755733829e05ac2f48712ae632b240834e41806200bc7204d33806e34cab97c4551ded376e02f96ba9027376c409572d87c60e4c21e572b815e028c715539f835e4e7ab94c0af01663762ae1d5c315415c9e635946eae3b02ccb8e52d787964b5ab92c30f1de5263e019898eae474f8404756d3828e5b4a743d4d3168d38366ee8f0085f70ad417d4de39c364fec6f34dd59baa02ac0598de29bab37540578e869b8f371c70680a31ba915962988564ae43017cb5f571f806602dc02d571d814a38aa6e3c0ab014a371a363c13f00b51b16363863d0d8955962d98ef8a04319dc38b902097ef1a6c4ca8bf72ac95c6e33b867b12fd5c661bc91f8ae2f157c7b644ab8956125a94bd0f90e3a4a5ab8ac03907ae016a5e0c0e5178159e60f896789b8b029c0568dc4aa7754ec4045397805a4e5ab5dd6bb0125231e01888c6a73f0f549cf52ad8186125a94cc4f501c536ce06692ac978b1a2c94c42db9b6609cc16d4bbd977a2f12b89c3db09da14aab87c4cf138d3d2e7018f4b1cfa01841c892d6a8fb51f4b8780deae23195c3338436a8fb0b64a3e570f85a61bbab86ced3033e3baa0a5c14b1fdd5c2e0d98190ae13290c1ad8a14ab6b1d342805517ab923eacb25527b8d5e1e0c193927b0e0a545a89ec35f20f64d4c819400d845600327a2cf45227a380c2068df6a27b103c2088f4a9e8b3d146fe84151ec100161e580049b1b363489e95b4ae0f0f7c24b5631866e072c3429631062d40761fa901cae0b1c7c87d5703818e53e2997cfb11efa0a341ab932eae034a347c756ff8aba509ab1bc6852c6d15463bc846b07da1b0c47190350aa2235ab32c0332cc95bf61ef900eadf71bf438884c2adf31984335845eadef00b4a22809300021f1ab79c03907ba500244dc0ed1135559e3ba9566addf293c1778ab8a6771adc99d4ac980360a62563cac7159106560a98194a5a728cc52e8a012b222a6a1ccc39925a60efa3ccc6570f315bae73282b91dcd2c3673282b31e292c1e3d18b05160d2c2e02c8496960f2c1c5864b05961616242c58b0496172c4c2c38b0a97ef1cdc399873517ed2fb61448bec95932b2457b56e387a2145ab6bd1fb0b3d3776a998ddd15495b1e7458f0f0b6a3c32b62c0b901760e32b61c3f30d5e117ab5bc035006e0b725f6c28717d9446e01b81b700b52ba6574911aad5f3eb4ae4414f829e05aab55c28910770ccc41d55738c1a4ad275ec1cb063d2c1e2c68b069bcb121c240805a977f196c32a8033007211925decbbf0b12162c5de4bbf978e16345df4bc597ae2f3c2c38bc495d31d0c27e8ae90ece0ef48c64dddaae62a32664cebd199207bc0fb8de4999333246ee49e186662782409c8131ec55a660fb96798bd6280aad5c05700b20a0aa1dc743287539ee7368e7b0d7a3a02a99d5331532161c54555338b16162453e4ae98e862ba26edc5ad0b563d72574d5330ecd2b9e514835b141d2b26564835b15cd2b1e5638ae89803009c01280231bb52d2e5a58c2f18020d545bc4b4bab562d2c1ad8becab570d641ab8b40aa8351dc52054d386ae289aa3bc35906aa29529f7cfe502da09bc12653d58e6e0aea9b1c60f2b214606340918093c30a24ac8931d0c1a216c42c876f1a9a20f417489e0a5a7007c14c5279849211043384ae995d20d545694ac786b20d5c563478787da15742a146e38c861b8c3c3853ea4c715bc9da52618e3e0cd4ad2525f81e249662b7925787fa) (q (ReplayFast.packedGroup 6 0x374a1dfc33906663052191c03900da0ee4b7042c3a6061b0a03cc6750cf6280a03bca3f13ea28f45159637141d007603b80e1209a1ee435990010e9612d400e91770586049403c8111238e1ae48b0836127460ffc1df83e52dbe11ec02d85a10e4609dc1c786312bb23f244938f031dd208ac71a42c380ee41349d3801d096a2c2425c87b906a603848e386b922c20d84967812d06e60dd41a58df913020fa48d88639270a0b0c88d85a10bae066cba9968125a6111c72083231d4e3d5c73e8e6320c63db2191cdb32ebe2d8c6fb8415064537de6fb8ec31cf207c49c652cf8d66544408383bf07ca4b3a6fcc077209a4e9c800874b003a598c4c087b906c2458425a84b906a6471c6fc4b63816204d4baf880f16c643240138df6ad031ad46f1968106423a9ab40cd8b026a5d7c404974b18224a44b38ce27082a3722b31c34b042e0e3c0dd8308a74f12d425c93a6aca357647b78e071e9e4abc71a553f817a465a969d2d31de94e9eb2882989b6737647348e3b1d52598c0568db2a6ef3aac7818f711cce3a047ad906381624ee26c5cdd9082a3a72627cd8b189d0646aec81911d0214c47b84fe186722c826fcd7532bb234ea6e3c0e526ed1dc61f490628e474a843b8808e87ff1c8c49e4253815202d470d407984a6030c2eb401d80ee458403c91c70d664f9c1df80b9013e00741ff953e9b8b0f245b14d3b9e9e3dbc20a8e06977349e403949ad815a02bc77c47b5834e06847574723926e259c4958ead12611ad66e28dc686db09ec13b8bb886470f0c6fc4321aeaa398a03cd04d00ef01e4088807700f2045419084b91a760a62190c77f00f21cfc03b8115097212ec25697452a121c4c3da83230b3648b4b98407780ee0c8403c84bb095a166c2cb8253229a1ad4037951106da027a35ac59b0d661dfcb78946108be5d1c3378107022626b43d786b486db044c1b646b58efe1ec4b38407780f2044439f80790efe12ec2568077274e1c4c359859b0f6a0c8ca884077895a12ec292877f00f21cfc39186b91fc201dc35a87b10d2a166cb3896812e9a5bc2391c11502261c8a35ac0770eca149c03c86b9213a044c86c838680ef47ec39f84bb0ed20ddc03c81091fc21cfc25d87690efe12b49ad91fb0f62045408987231d261ae434a85270a4a166c03b974d009e59c433488f702fe1ad41819762ace31c4c191951e80ef166c25d80769fc301e435c8fe10eca47ec3d897570cae19a4b4096752ce25a2410d575780f23f8435c8527095a12ec39f877f0e264b04089821721b2595c88852c1837a4afa7f0c4ad09761cfc3bf876902263f843da92c11912087a960c4ad09761c4c60c8377042d3f865f5865f25823f82ba0c2b51dc95cf605280ab1b915c6e4d593deac3b0a7c95c53638ac615745b84b5796ee2d9c2b08b569bc73bd46f192d39dfe4a6e20a8de6a3974274b0e836e80ef1cfc3b4830700f247e4359836106ee01dca8880ca9c93465c22f407780ee5074a88845e80f3165c03c4aef9d1638ec15a8e84924f38d47408eab2536399a0c8c9ff1462296c5479363152105460a8819085a320244058c1113564a449c18dc884f328f44fa83371455022ebab8f0280f3022cb6f86b9011609e4818857f1c925c04916830901c6452c03c87470f5e57647a08f171cce3dbc1598a472e82292203cc279011601e41f986b31f824e8c8a6845e811709e403c808b07e61acc3bf873f0e4a149c9368fc5245a4e8c168845f024a022c39f872524da3f148fc8353011a452c08d89270ed2516c1c749278a4e1c947df8931127a5c6c4a996ab124d0e6634c869d143d0b4601c941d07323efc8e5407984f215fc03c8299adbe053e25c843480f309e42bf903107e61acc8a585850efe141c35c873f0e4a149c8fc8353097212b421a843b24fa5d1438984670886112c23f865d0ce60e6c03c814f05a249b47e282991a46005c30590b31f7e1da4306976306624b4cb9e8aef14ce5d945054aefa1f2244448988c50f961afc2db86990abe2a424b7caef066a25ba577caef0abe2bb2bb2d6ab14795d8e6c689f713e6282c4fc8daf13e937160588dc4aec31a4c10e575f81ca03ac727575d9cce391c35e8e5aaeaf3b442fa8ef6ac2f1af47a055098caa585a8d6c1472a112b2615c82b51e110ac672b8e430562393a13cc4b50b2e09e45648f9d0a5646c48d6859b2e765d5abadd73b2ea12b262cd85250e7e149c39282790efe1ae4bad8ac9025a4ab4256926d1f8a48b49d196f10e260a6400b8f4b2bb65d42564d75b0a4a1cfc392877f0d7249b47e2922d027a5d34bae809f159212b46db8712aebb046c25c8f451c624fec701575b8a4a09e47ce973aaeb31e744e0855d13a9438e2ae8b108f3b26cc4ee856113950556691829902aa093a391c7230f393d2e06090e284f3165c25a84b904f20c84295914d078204941a794e52e763d847a58f56aeaf57647b757379bfa3d149c14dfd9bce381c35e8dfcad0f166cb9d436f86de5cda98ac0530a5522be0599423081a22bc2b3445388a64c52190c3e50b8a14aa13cc12904f21cfc1ba91f884f309e42e2844b08861cfc35c91f9095a1acc392974d009e01543bf967b0e260c841b987691a465a1abaac0e51c064ddc718575394f228b452b94a71429506e0d5907084f3166c13c8f6122ee1494b9d42798972) (ReplayFast.packedGroup 6 0x2f0c8538be498274234b03831e981f1cac9838758976f1c643ac4bb3a6e22afa5d8cbb1066a29843088c1297632edc3088bb290ab2ec419a8c0e8a8f1a6c42a854698131dec60454e1acfe44baa1fd3831e5d4e2e9c5965ea70b4e14a1f54d38e4a46f2a3ec6fb0e061d9aa24d2f90ecd50fe7538f670b563db29edc4a3160e154a9d3d55518c94e3679d85b11d354e2eb2d8ea30b5e3a828f4c72523d1411e3c09046a70b4e149c64247880a1e0c0f49055011a1a4c09687231bba091c7548f691c0a5cf4076938b245d4e3675485b11ed14e162d185a71d454e0e79585b11d2d17f62fe8c2ea6ef2aec51c8ab11fa65c129b8ca6702be294a61cd6e52b3527ae5ca89eb1871495e354847d24ae441a1b7c365213a0dbc16e81b3071932c60238415081a32c29b1c047073a0234ba25349907a590a981c6a7299d4bfe72c8e670bea390a5aad36316aa157c5ae52d3991a2f5c9698b18a5a31a1496852eb8f52246c7c887c925d658345a4963115b94baeadd8c2ca5d32a8c5198a5d14024b4e38b868505124b460e5841ea59f38241158e42a56f0fa41f286da830306041275297808e0f3c1e18d98a4b72afc5328a3b292a288a086c10d2cca1b6292bd44b08bd492684b943ea48700cc01c845ca36f063401051019eae4bfc77250658de60c5c0e589f29fa7298c1ac8a208dc71e5437187929ec71ddc399919b21093d3e80d9084998b1ccc5304c318d1654f23cfc5b90f961e7a600cf9311852efe33e8a0290d31a04b5547718b122a4a21ed1011f0d0646b5a89de80d30d3c034410d806610f2034c10d06ea0df403486b90696064401996c51876410428d851d0ee245b443492a1232e3e5409484b91e8a3054b9d8f6e90d315fc9d1814e832304341ba838106fa01a4262819110d213ac2cc973b0252398c7188ea71e263d8479e82b301520372434c10d0a3a0e0435c845d22f20ef4b9d877102520b44ae18f6e83231ae428e857f236e492c28e8190904f129caa844ef814a4e22168d661056e3a842d38f62856f16942d98ea8848b19dc832423b847609143384191824a12e4b2840798cee5124662406982261ae408683e5201e452c03c8fd30d7204341f2837506fa0324198834b06860494699904100d2112c28e84b90ee25942034c6b907ca0324699904105ba3e548a1900f07e6095c28382d10a3a12e48db843b177e209c0c8973f2bb245b415882b7132e01a45634079821a13b41f286b90702403c20284c500f212e4434407986860d3c0868035213206e427784ed26e2066c7de83e522da444435c914306fa403c20281250a3a12e460080791862381c78b8f5b1e9e02ac07593da85a3450c233825720820b7416886770f2a244446286c3223b1a6c34c8ab69fa71ae408683e50afe403a73dc35514c13916722835b142537f688e8229045a385a6e3c0bd2e99370e1c883c3075d36e643c83ae821b12d4086497ba7f2386a3f9c97b157d1fc63f980928f33202440587f513564adc06c466181ca033497544e993564e0a190c0cd270d0b465298ac314ce4ccc5054263944a2b0c1ac8a66821b043428e85e50d725764acd410d821a147435c91b6821b04941a7851d04c65c4c27584a106620b44086813d0aa60c84ba892d12e750c8628d84a109d6154cb8986b90a0e1314a2c924b080a5cfcaec8f711eb63a047b793c90a6239f454b42d18a3a098cb8984eb09de128428d86b90226037c25c84bb06420dcc168879886430c841c642d1a8fa0b4432c80bd09550c8697492bb0c1236fc6e18d1f1b72570a168c66128f9098e08e8263098a0d3cbae81131bfa053c73d42638a3a0d2c1a78263022612e428382d1088e492caec87f085a33e64190935b05a10c869258dc684c7044c22584e709d2147428384b909760c841a784a104c63e867cc973a84c70d3c1a58fa104c65424b9986031b8f1ad4b9f95d92c16399c7038dc71d5539eebad852d1fa6039473d806125611fc63f88f709b8f371c71a51b78c6249240db9040a1671c3ca8d5063814a04ca002c0af000940160599004a03f1a6ca874fc38e223eba7a1cfc3269139f633e92969cf30a4c92d4e4586aa534a13ac6ab04e9390633d94e09bf70f0c9ca49a5833e269243fc30110fd37e6b7896ec9bef165ca7b4bd98e962f62596c6a9165912a61fd84a8855f1bc41574df587ca42ca6f1c6792485219e38c8866892302ac24842d58e360b5240cc1a71031375634c95f48e9b1d34a914dd38e9a56e264cd6171e710b4635a83211bc60b4464c4db38b4e500a6c3d25301bd21a674f93c91d390c8635a83208f333d14ba88e7b1fa61e64b9b84eb0fce313c43485658b4e15923cccdd51fa639ecb9b89ab10163914098466b8df21e62330c6610cd611923f8ceab26ee169c7b742638cb219ac21d4097845a029c04b87f104c50c8675383211dfd2086031882085a35d7c16896712e6a5d2a168d74b05a204c264ccd8b192b38449fd8dd8992316ccb6a4c4f9ec6361c7804b07a4ae167a582cb07160a2c624c0c9811ebe38042078f4898975afc8db4c31991e30c430b860f147632645c388c914c130c66188613158a2dec53088c9192130c651d8c95186223245bf4c159896313a5b1d019203e34a24c0c9811bea10346fd4981882210547a149278caa197412647238206167a1ffc1ef03e6)))) (q (q (ReplayFast.packedGroup 6 0x2c5c1c4830302ad08ee391854f01e21aa413990ad28d6120c22f83d729a605b20aac78101e206043f2815502da489c34a823b06e105b658b815682ab0ddc58b86a904e609fc856828106e2120c913845f15423f54aa940cb871604440c0858501e21c8c5ba8b1701960c6c260854d0a9e1e041c782c106e2055435b8695072619c4124946e82ab0d4c16083710d6e16142258155220a1ca49758aa481970444080854d0a9e1c8c5ba80ca82af4ba455040cb87161aa43c08c13071e1b6c36c81c30cba2f0c0b694d32df60c24163815720da11540658fd4978713041c982c10442518404d837097532a846918bd496eb167c0888b751752477a5bac1110a9e1e0439180f10b0a06045e18b7504d21adc0ea8217193650440ac8ff10ce6249c1a98bd3154621066368bed0e3e0aa4420879096eb161408887230a9e2f0c0c0837116962e8c5ba8bd3173f51ac7468f191c3e37ac05580ed1bb52dd65518b9f0f1a2dd25e1c18118522f0c13486b703aa0d8c60d8216978707a45e98b9f04ee09eca358aa317a237bc7958e971e3e10540768bc297a3095c26096fd2e2a41d422f8ff526361a5c5508a9f2b8640825cfc0f1042e561402a831b9bde0e2c78f841506a6311c606831b18912dd610b958502b22f4402a94d315420e2c1c7835305d22dd495393130e5e31a202ac3931a72117c5cf8055232d34e67e6970700ab007c02a8168985309f4585838e97a330a419a8bd0985b1d14a1a4bd5a5a630ba5d1c27d07152c5e5d18b17067243425d1cbd517460cdc56e4b17962e0ccc6164bd394ba2a8c19a8a3296eb30ac5e994a716e9348e39592ea991f1c7c144841e98db2f545d1831b17ad000ea2296f70f8e1fb4001928e98cb00048384c6181d603947254c5b9ece398c2678f56984302cc9c44be9814a51145f44c0ba72604c25eec90d21c62c025e1d467245d2ec624190b09753076c23c911096771c0c2614b2786b242320c0c181164d076e34991f303b6414a593c59f27092c2e13e868d11f208745f581d702d1076e0ed81d720fa10ea57ec3df08752bae3628abc95b334e4ae4471580ae31820c0c18127150fde38a83f713d60cd453443f797ca391419a83f6932f1c942b6916c8d8b293c1ab8a6288ff47a49d343f7aa822cea165c18f05b9098e7e98abc8303098c1fb93fd0302112c9c2418184c6060406482cb037e100623c805a8597098c1fb91650302098c8da8c210b0a1124221847922960e241a980c904ae119c7de91111a6645b43b78607287e100458d8b270596247c46286c50d8619dc647440195622ae48808f6b0b6245fa0c0c26307ee4594131847f08f204441fb91b508922b6421d84010cba016c0c0899695b3110c224826308fe11e408083f7236a1e042138671132e0774106499787160e3c63883708747075c1d187d684c7098c9ed4855814a5aea200c3fd08021f5c2a696148f573a1c509471595ce265c5ce46b581de4e7a165cb270f55098e0808c2122f2110c1318aeb184246d48bc844b04c61c54088858507fa1e04165822310aa534cb7e86b5287e2b647538f671c0638c4076972090ab0d8c1a98785161650fc1c790cf15b22f0c11d42cba2f2110c2248585094646d43c083710596534c3928c651fea5c1c69180552e590b2e42a837106a62bf43c2943f071e0b2c8678ba924b51c561318c2122f2110c080871515d72bac5d88d8b16160e225d8c3fd1a7646f4b7d906d0dea06247d74b0babbe2c2c1844aeb87162156ad5900e8e2b098c61091790892112c2c291b506a61c541b1885529a645dcb7e815512021ca456180f10f52246c7c88a3d14ce282c52982871d7921568da917706c650fc5d98b1a8e2b098c6109179088611248da83710e2a534c3928c650e8a3fd4b838d230c1659fa38ad17908861614078917706e20d4ca1f8b1b15d6183498d87f284c73084088917908861124225858501c246d45ee8c9b04c61c546c5838b071209dc7de96fd06124c6cb288a7526ee2af238ac78122f2112464d8443094646d41b882ab18da1c547538f671eae398cb9e84cf01b91c562b1938305960e3c7de96fd26361c52165c56305820b2c16384c10c16538438ac85518162ec42d88eaa84c7326c5ee80e10e2a316c1318f3c9b17534c69dd6fd0715316e131938c8e2b1e041fe8c9b0946316c1b88c6d19361c547538e031c620ddcb9e975f1bb5326e13481d52aae085a62dc4a307fa1e041b88c5b18db534c3928c651fea5bf414a937f042d316e38a96fd181616c474f8e9d233a362c9e44c0b9c5a37fc9578f468e2b2f741b88353071e085c16082cb06020b1c0ac87150982182c0b494e103ae19c43398c0b1936316c6478d3a9817302c63687ad155a247c6a685ef191e5b3c5584c21a36a3082854c1df06be42a21cdc3df07b20e6a5dfc685177d3f86368838e9c9306d40a84c718602016a5cfc3a70726015c7244aeb95d62e7a610cc711841304e1c78c13071531c613f828100b6120c9c54c2187164e149c5838f1827112c24184890d52500402d8fc92cd20c04127837097cb580c5334bc38ce62ea47f08a3a97531c5c9284b9f8f52499c39a8c7095d7247448d88b31f222ea256cc56315b22e7c19c8aea95b30cd419b8ad897532f0c3728c1317521c6c61b4bc397862f9461090a7186d2f961448c129787) (q (ReplayFast.packedGroup 6 0x3e4c6b08d10805700c40158ccc9b3f011c1e583cd1b3d2d460de966e92ef34046848ca52d32345a45ec8bd12ee2d421a2c34514993e4e07780ed1a0d337e68880e919bd338e017802d19c535066a0819d1a5534860d2819f1a413d9635b95f29ec7014c02784969eab4adc2954f478bea271a794c3d528e53c9655089d70c22276278cd6b12d0a280a776c65f0cae3bb436a4f0780a60144afe4eedad4e1b62772cdf31d8207c47794deb9e7216d479d42b185620acc6f54ed98566398a76ac0e701d638ea769cbb315851c5631887150c763f541f396c289ef13dc0714ecf9572142454249bd949e26f453146cb8d965c3275ec0c505052d0e0b48216967b2d0c59e850916813ae675c87310e6e2b0275cca510e562952573cae7147d2ef63548671087e1b62170cbbd05c13ad616e936f03252b2676d8ac91cad3a767978f2b0b5e3c9a748c05906113a3eb778a389d1b18dc36d4d9387860f346c943f587ea3cea743c069003939f6b80830897b728845588bdb14c5392e4fc8a0d13ee057c5044e21842e56f410e4e1f94f629dc52b815f148534e655c8a4f157a057c531422d845a34e270cc72b26521d6a70ac1a3118d37fe0d381af1d9937ae15c8ed2934b0c847394905920a3f543b7483580720ec488845fdae7a17f46ec417d833e08ac4d2817d103e20d26edcdfd1de63b441178e1a9baf1974872400d9cc63b947898eff001a38c21c9c5010726130a65fc1af03523ad21d7c39107864f1c1d744758a26430c23a422d845208b237dced51dda08ac70f45a98ea248e210ace910b5232fa0a8c1510c15081e10382150ce113fe37a86fb09fd1486290805a9b1718a4ba4422d845a38526b8cc1906591a461a6869096f7184c30b8b7a9a770f4427c45a98b5616a4747469183b21a44ac291f30ce134e67678e1897bf2f7c55c4d238d26460a0ffc15b0d0207fa673c5091d7132fe79285b51d2926fe8538cbf11fa190c4df4c9dac0a429a379c35924921bca64dc8a71242412a64cc49b0b0e04da646c71b1d7132163bb86a303923ffa636c72b0e2e350a634c7191ae1151e24d854697db184c5f64c498e9e4c6c03683b9236d10e6246868b0871311e39284a524a52f9e38b8be70e3e3272617c5df1ec525de4bb89ea98531cbca4f4c1b8e2e1d5a609c72b2a713036459871b0cea185cacb8cca911b2234a754c01850e4cda5f6d5a3111a39025eac88d0d7d2f4e35794de97a31c143b54bc380f63ea25ded4db05cd2ea630b8c8a973f3cac72984cd1e6114d6380853496eb43e43c8868514052d2e3099020960b1c7cab34afd873a39f2136c6ab04da533a203c1cb080d265e1ac8c0111fd21064618f93164d20ce7838e55056a3b62006c0a70019208632f963308c9196e32d86630da5204e38287688ec3591c179475d9542570c642472399323bca367d195223644da217c05f085d1b2e0d081ab1da117f6b9e80a31c21153e54b8a5b066a28c22a6c047073a5c4229ac6f90e1e1c34882447f872e4c82229c1bb02c906060c0845288bf075460d4457835620ca0c0c8130301114e4098ea288a301840318dc8884f110436786cb289509e6065827887eb3ce42d78f3c87af0f8c88d436d84860dc218dc0c90da244ba189c7610eba1c4a11dd2c1042d060675485a91d4105b641093592521032ea7383330672299a02acca122ee05b402a91b51bb9020e252907e80ab05b40658181236a320402a905b24de04b45518aa514fe2a3450d8a490e6a126c351835b0f5a247448d9035229229bc0468aa31466092438f82871aee23c202ac16d0196060411d8f2d1d4a3d940768055080a044470080ab0276202c4d5808303d2092202acf651d4a03b4796811101c2380473080ab0276202c40689ab1b1e04ac7aa831300aa0b1c12440559d4a38040558f2d049238040f4807d0106017c717946b088e115c228821700aa2602189cf2d0492091e0ec9528847705b407f91b52e7608ec84091c48477060411d8aa3154a29fc5008a331436092439a86850e3e1a8c8e0423b848e08ec0b642c786be09a48e283851832085a123c16d236a060412342499546280419c8a32847746d4b9d416d819605b411d93eb1bb908ee06582491e5205b411d81811ce23a540768d7701c239440668aa3154a29fc52e8a01146604d438f84c90396202467392e4849308ec0c08b16847705b409680cb011a4fac124818117a505b611d816d01e2060458b82c70bfa2ef4582828903960c7484b891506263e3c64643139f1e42e2163c18104762c5c06582c7080a05b408895111bda4fec71042c7830208ec0b680cb1bba2c5c124423b82da3774065818104762f4c124d73b1e5908ee6eb808d0d260fd40ed94d515fa0db20b6d1e7019745dc06541578e32185c34d8fab253a247c17488c526320e12065c59f236a032c0c08bd31e5d032e0658b0682ab0f9c95640cb8196167a080c4270a69032e08881010a9a1c8c5ba80f10b0a060458b80cb02ae05540b6847f132e09220aac35302aa489c4cb837082af0e2c9638181162e0404078835302aa47a423f87d706e20c4c3398c6d15462fb438f8841235e49a480f8c2e82ab2c5c5d440cb83022dd43918b170222153c3c080f10196055411d8157049209c435b826f07120c24a6996fd2e2a1a54229845e84931c8c5a58b9e82af) (ReplayFast.packedGroup 6 0x315a0f8c82307f2064402387010b42197c32b86d3008e0e746c4802b086602642f28dc11b4e305404c80470bca10340f88c4d18aa222cb67886b08c636621fcc1bf043f0264b54849083e3103423b41bf8e0e00ac29a41919b6e00ae25a802a82ff15fc7b1402b80565b9c04c8f07007200dc01a85e51b6233d4b5a970f1b3500ae2c0802b023e06442bc821f096a32cc04c817f03e206fc5d8417f813205fc61c421f823e04a409390dd07f107c66b4817f154106462c0811f024e00ac2bc86690cae17a4094821d11ee12d410f816b0cd2195c10e81f119561c3480f8cdf1406064458b43f98056045409488f70af212d46d68b171a223e4a10fc1290a99064602393a90b565aca0bfcdbd1a3616ac6d8410d81325a72015c437023e16040bf9399008e0e742bc817f025223dc0c883f9022a049c01584b5043e25dc1ff8d7b197e04321ffcccd162e0ffc7ff4191825223dc0bf857916a200ae04c865f0bca5aa431896a526ea1ae41ee802b29a259aca408127162e342441181908db303241f2948482ff047c25a85790252049c2a6817f086f0454093844b225505fe0bf86570cbe1b5c334821d191232ac21b8cdf0cae197c36b937519d22c520f8c6690cae0864023839d03e1153604c85e50c623bb432f86571fc21b620c8cd9f008e0e746b68d11032104364bb8047073a35b46888123136a0432248c0990cbe195c2f286d90c6110de2a68099008e0e742f28d6d024635ec60a8c4c832306446b0813b101e21f423b8d408323011c013804d2192223c23b8d0e82ff026432f86570bca1b643188ce91ad22ae204cc9db092210dc04c8047073a199c32b92df0322173c5d5843b0212420c0bf870f8f3a5d6485f8563136105fe5d5817f21ba10dc88586690e1e0264084832d127a276c32b92df1aea32d4697898503ee25fa5d5c11b013106462488191086d2bee19b8cae8e0310346d3443793b62eac04c8afb086e031c1f285cf0cae011c1ce87010df237d43b496c918152bee57d96949817046c2554bab813210dc0638afb07ca3efa57dc099086e031ca7c9126886f026438086f9092210dc88187690922026421b852711e910de21b89db2cfa05fc2488bab15f51c363868d7895f7011c1ce84330cae513404c866915f6086408d8db7196236345804bab89221d9404c8c8902362eaa4edc11f01311c360238dbb196e5a6469844918df20264023839d0e1a549a21bc141013105fe08e80988247011c69385eb1af5021e0439026821b011c6bd8cad19f60f3c248409981321c0437c810d0ed232cc0bf8123032300cc6fc417f81321c0437c810d0ed2048c1f490ad2ce9043604c81230e021be43b281bf191204341f280c902fe37d4a0e8047073a1794b588190821b302c091876519c6043468d865f0cae1b4c6e08da71b6e16cc4ed410d82461c0437c80990eca04342938c891e9610da671c123021a1d945a8cc89024e10de10f80471afe370465d96991a690266086838f02461d9421b8047073a2d4421983e502fe351c01385e50bce021c04c804319c61474a9792971a3633e48384b518afe10da57dc7010cbe195c2f286f90db22d443b4443782461c0432f86570df210dc36a87691912302c57d83e5255a2eaa66fc1ef03e6329a57dc4370e021be43b48657021a19a457d821d1fea2eaa57dc123086e1c0437c8769021a322432b866904324a846fc4437821a576c091410d808e0e740948afb021a04940918129008e0e7438086570df2302c66f83e51966032421b84aa99f3039467a4cdf821a1c0437c90b70246302c094865725be043409283e9131e36dc65881132cf6420c4d997590abe26c221bd0bd0ed104360918437181604a4023839d0cbe195c08686d515f6371c7b1967a821b04a4023839d021a2bee0929744821b4e0409181290cae4b7c57d843707ca302c2f287010cbe19a437c94e1024a18bc086821b19f2337cb428bdc99f3302c57d8cdf0f3a59ea66fc1290226420a57dc1291b6d10de32b865f15f61b5c0948047073a10cc38086f90ed233a46db8c89024a32c421b8c4c95f704a4023839d0866302c2f281230cbe195c36c966f037a36dc0928cb115f6346c650c5b31b4d2bee334865704365a1457d4c0b8a4a048a5d5c6690cae086c023839d1e3110de02390df1a69048e091969487ff208c1ff402b80565b7469f43ff99fe34ac03081f71815048e7d4812283e334045d596a31405048e6508437024e322409487010bca1be43b381231966070c8c6817f1a0a356c0f88d4b1a422ec40178047004e00d401c8cdf1b2641c467c8ca507fe432a0f8c047004e35cc67d8d11195a349c6a78d3d079a07c401790ca886f3ea438384370a6925de10f8977008d10de023839d0cce195c83e843719123f349ba8129043e34b46878d01194a342420781f715f534b683e8c890252087c32b86f91f1219a4387832d26ea367c7e68047004e208cb688b171a7a3444693802f033a4322695cd2d0b6a34aa83ec707024e14d280fc047195a349cb3c8d7a9a0b208c68280ad19493ffe9d58ca49feb17a42294fd59046343c05a8d049f9b1c0437c876b2d5a1c0432b85e50df21d9c0918cb321de46326c9cd93008d3ea638381150a693e4e023839d1a1235b4656950d19f53586680819d1a05344668480ed1ae5337eae78cde999b))) (q (ReplayFast.packedGroup 6 0x1a2c354907921de3ddc060943698ab315419b8a1d21f24a345074c558afa27ca1d1c3a3206116d62da94fe989b1c5c9a7424f9bae093a623c3e90cb6553a621cded1ce239445f78e9498834adc7464c3d8b1a28ba605cc0b150930e68b6966c981716345494bdda2da33f23d5c7ab28ee29a25e8c6fd05bd14d61a585348bb312142ec4bc1a06657c40104bbd8d0619f461e4bb984da1e8422090aa80af015c86c4bb186860d7c84391c526a603fc7d38e78975b293c8248a2097570edc73c4ba38e6249723e2c60d0f8a57625b0d24b146d2d5e181876e96ab5ba46f345d98b2e17623ecc5df0d421f625a8d66906592386a9b88e0969f1e841b846c98d6e4662015c02b0d912bfe0158bbc840f00ac1034ae98056311a189c02b0625277e01593f2884f00ac2134101805604024edc02b1fb126d60159256933f00ac823498580562ee2101c02b040525fe015913c92ef00ac80e4901805649e2211c02b084501ae015806a89e300ac27848f7805641ea460c02b25751bbe01586ee915f00ac7d147b780561eda44ec02b2a3d222e015903c907700ac82c48238056517a410c02b24611e8601594b2885b00ac216479d805651e23cbc02b27991d86015936a8e2700ac9404073805601ca386c02b120119c601586708e0f00ac38947018cee265237cc02b09421c946c3943a8de707348ae46eb816a537236ac1370f2d1b4e32e86650da50b06015838b071e0b041b8466b87fa5402334c1cd039227e2333c69f0c224d2a0b3c68d03b2059a32fca890b1a2a5a29acba304fa14d232bd4bd04fa0d040ec8d71071d1796523835b143111b638b95b7121e22cc48888c50cee55dc9a18dd529d6542c017819f08da17922f4c72d0b05179e50f835914c117960778d3a8b071a64ad04581acce2b022abca3f15820bbc52a45519f56491c5b0454d8e561d622a3c6fd17a114d61c7830306e113fe2c6854689230cd464744638d461bca21dc76108b910de05192bc858f0d04163405780b2015a023c0e7008d10ce0588bc087ff1a3485943f98e063f0a123c341048d0efe0768c60869b158480d90610dbe0fb437492230a7d0abe37582ae864716cc45742fb8d0220ea10fc6790aa1086e27f8ae883e3008c86541bfa6a649ea0c8d27527dd059e3c18556824703a45a7410d878e4e5a04cc1ab2d35021e5aa8b56810b1c14191405780ae2302023c1a105f5010e01291ac80571be432b8667008e0e740158043010e02140c8811d0212046c3d0908308761c3a043c0430056195c37c8087023a1e82043c02b2cfa010c0c88085008e0e743338657023610ecb9d40858282010e0158099008e0e742f285e903e20214028803700723c1c0218d132d72345c4ec89df1a16059c1a689e90ac64d8c4dc4043810a02640f8802b008e0e7433385e500863c94043810d2e8a160c0889083283d04360438085013217940f880431e4a00ac023870707fe157420a8535262a442c0868ca71f3217ac547410d8056021404381f1009e0144029972302220d34841870e810f02140f880990866021c26293148087021404c8f07006a33cc0198cd501ca00dc0158db500724a5c0218029008e009c9578cb9113a41c2043c0991e0e00e494b8035008600dc014802b008e009c6778d451b2a36d407281a3072217d46dc87c6810b00ac023839d010e17a4086860d010a048c0df96cb12ed06fe0238191010a048c6528415013206fc0f8821b2dbe1314b3d844727923432091c123010a086c015967d0322043402386570df2169c10f841507f232dc3d0844b2cf5087e0c881230b4e086c0f8802b2cfa06fc32b86f9043e1e84b9d421f81325b7c26280472cf6112c22393c91b2d048e042821b03e20644086802b2cfa18340238491082a087c47b90dd0245087e015967d2cf6044c2258ca3280632da042c099037e00ac0f88191021a086cb6f84c50bd2179c010967d0c1a195c37c8125010a1e8447b812317ba0fe45d6821f077e169c68443f9813217942b1855d18fe0fe463d421f8df200ac32b87a1008e4f245d683bf1ade4de46bc421b83220434306865f0cae086c6588436843717a42f3802b03e2064408680212cfa183402386570df2049404287a111ee048c5ee8ca11a1e342420683bf1759048e2f4816b0df200ac32b87a1162e048c639410d813206fc01581f1021a5b7c0c8866b1f4104360df802b032207c404c80470cd2195c2f285e90bce087c68b8d0f2d5204341f4846322360f2c2068fd527b2066c0de8d031a0e3404017967d004201742a68ca52d42086c8d192b905ee2bfa2a6c1f10056195c37c8125010a1e84b518b00843f011c1ce85e90bce208c10f8d891b4a10342d980210a9a32e49f2888908e1153601586570df2049404287a11af623dc58b449181322a842f28c410c22310a231c0992d3d0fe63088c7883e307c41fc81bf0cbe00e433380330b8a1192219d6e701323c1c01c8037006a00ac2f28db51a8a365497a8f4687ff02642f289bb137218444db43f987f207c40df819107fe195c32f86d507ca42b21ffc02b008e0e7432b90770b8a199c023851907fe105465d899f10410ffe04c83ff2b350fe604c85e50c62195c0df96a921dd07c60df85e50bce07c428c952e83e30fe40c8802b008e0e74219865f0cae07c468b8d0f081a10de36983ff8132) (q (ReplayFast.packedGroup 6 0x1ecc8d984172dfd043601181f7033a388c7908f2b1ca63cbc739805f01460f1c074810d28e6133c95887e12dfd222e75781f71dad198e7188e271bf638aa200c40111150e961d284348803198c200857f2385100682a80c9068e076446f81b908012f2e34e861317aa568a59ac56f23692c462bf911103b52bee528817914452bce7f895e493071044a8648259012144c02281328dab0c3cae345f9819a0ae406b45d99e4e3cc42d68e96877f385c15a8e08803717e41bd83bf003622342ec401b877e17e41a9837700361b545889177104a2bcc5504825877e0d4c1b383770bf2006c36a8b1106f60dd4146827d215a120c412898322860d8457d91b1229a10ec9d184b516692bee13e837506f609e48964af384fa0d4c5008a9b054628ca4c1c4830d6640044f28c470dea06043cd8aa115462804b9d871715f5209635989830b364dca1dfd14306ca038c36a801b0bf20ddc1b3837b06a62f2c38483bf1306166c57943bfa28600741bd85f90e120d4c1bb801b0daa2c441ba8361077e29f45468a950a1245dc2a78f2a877f450c00e837b06ca17e4384835306ce0ddc00d86d516220dd41b0877f04ae2f34800858517fe45dc412855b2e7610146058b35192a04b41df9731020e1e7402e927d10aa09e47114c0b8182023414182790382554a412cc0b104a2a8c50d94951465302e50b8a2f292a2a22412d2b30a123c3c7b382ef10492ffe5118aa10d3a073410f8a7722962afc2af949514752f368a1837b06ca17e4384835306ce0ddc00d86d516220dd43a387af1f962f345118a8715422acc2c381791dcd2f3600e8f9d15de2f345518a331d5a286a5e6d385030215fca2b900f201a0f645e685ab1ed52f36541858715392f2e588828d04ae2ae4510873117961d1c5588e8f29992f2e8a19531228a2a14549849b153e45dc55d855f23fe2aa2588d143051a1cfc8bb96530e4a465458895312c1e444400e8abb140e2a7c549855f15f62e6e38e8aa895e71acca98916326e61c0c1ec916b201d260e3f294e4911b148c85646d580360d9c1b28353111a58bc36a8a11148e157ca4a8a288dab0d941bd89830daa29224c1c88d00360d9c1b28353149e19dc4c18b41294e2e6a4c1c365149e0dec38449398cee2844469d4a7145122361ba888d2bfe24e2446c37706ca293c446873f11a522361b28a4f06f62234384d1430b2e1c22446c36506ea22347ce8bfe911b0d945278367111a19d4525493986ca294a446ca4b14a2293c508861704ae1a7436088e511664d448a18a4480370d941b0801b14811c2600e86688dab15e40a8c4850b2e175a00dc37706c2006c0a887091272368c8a1904d0b3616144468af3185630745d391f5184a0ce4342873d0e3e126c2af86d4911b1cfc446493982a2006c8bb873f06ee0d8461a88d3a2862232384c01b0bf20ddc39f8708911b0074aa14709a26e550c1f4911082a317e400d83770e7e2c4200dc36114ca006c13e81510f0a0ddc1ba8a2b04f2368200dc15106ee0d9c1b2836106f60d4c00d46698af2175200dc25714ca284c53186770cd2298400d88e5180228aa00dc257142619dc3348a610e8e1ab48e3801b0d3a24ec49c86c10d861834310861f179628ac94c82ef1c9e3a2c707962a8cd32234ad1415186c229941b0836706ea19a45308a1304ae05445338a5f14c61a748a18a59264e453c52e8a5726a24cb42f8415186c219a4530815114cd006e05d809f08aa006c8d3466986ce0d84509836114ca1a840bc837706ea0d841bd835314be52e446987cd175219a413e8a2b14c60bbc14390948bf30d8449e837706ea0d9c1b2836106f62f3449b96570bf21c24416c33512611c26027805113061c2441689909307013c02889e9105b1c9c3cd925505051c260e681790d422ea441688cf12c252e44a945f9a2ee259c19a89830e7e0734384873b02f21a845d4882d119e17e430691368e13595c3844bcd86ce095c6058bcd1255302e1b28936979b595c6c28958962346548564aed8e564354242860d0bb6141c60d4adb96222b6c19c833515d92c466138b1106662f320fdc685166652ac0fd4ba987120e3c1a990f0971f00d488f4b8d8d663bba5c3d14300392e1605a82f71a752d2e34c8b4a96fb4c6c01c8c4896f71c5c395953496db06449508ee48ba715e42e94b6586c25b5c99f4b5386b61cdcaa247cfa9124cbc3e7477da10a2ac2344c7430e4a189e250870682a31a247bd86a72ab61df43a391c7213a3f041ba91c90c4e2bfc221815089c3229c3e5889526fa16e42db8c2109c12d3638f8f8f0672569a59ad51102592cce3428790959b302c55e49718e9e01b221ec57712e1108e23d84230aee10f421a457b9f1e33dc5d4455196f65b3c5c28617170d108e2bb847b0846538c21ec1410972176a211d3a31bee15f40a08f972296320423d93a329d2164c2c284390af615dc2ed85070a4a148c5b68b8d0846584c599843d144657ac510443d8bba2d4c5c78b9316ca354c30b849b168e56a459c4423a2962e341ce8b33084610f45c98c2916c910f6af58551159e10f459a4423969a2b343c1842302d52cce5df8b8316fa280c5bf8b2f0d36333a566cb4d159a46e45994b8d97022e345c895eb17292db65b48b6d16de57ac5b94b7b96fe2dec5be457b98aa15ec51244398aee0fcc21c857707e6) (ReplayFast.packedGroup 6 0x185677f84551bce03f477d8415075d155606f845f9fd20b4c377445588be05b60b680b3014a3be422a8e1a82db03f477d83fb0aaa386c03184e51dfe12e477a878d02da04cc092880b2e36379a0b6c0fd1df603c427284b91dea3bfc00785a72aca185478083e52dbe2c1c0b6801d22e63494956929b14e91e362728eff0aaa386c1fd800f1de24f440b693d101e225446af85c115460d4c3c68a33294e0ce452e8a011ef24154b9d416d81fa3bec07884e51dfe155470d800f0b4e3c0430a80e1160e391c00e816d0ee714b42af973b220e2aea30ac4e51dfe169c78080fd1df612e477a85551c36018c1fd84c509d6139c7238ef7019a0364958839107861fdc2ae917c89cb03f4272455581fa3bec25a84551df203f477d83fb1dfe559425c84b31de9115607e8efb01e2003c220844b1e0212d477f85551b65081e7238443099e3bda07ec0fd040e231c73642078ee603f45ff83fb104a3bfc22a85b10c2a20346c790cd1dea081cb718ef8904b049c6f380fd17fe20941fd812f0262202c4d5939d03d236349ad838e8ee720943b98add1cda225c2e04add81fa231e08a811108a91dce4128772912f003c3a980fd17fe0fec1648e47112e25340998ba5276e203428582ab28e6066c1844897819a0fec2d885091dfe46cc09387f51bce20247f5482581fa0494094845489e74bcc94840fd81fa131478084cd118d03f678085ab07f603f477b83c71136144c05980ab112e3be46f38879040e503477a40fd8a0e3c042d5800f14fe03f45aa8e4709e6003c6ae80df0252045425f871313be3bc4736972514b911163ff87f5113e209207ecf01001e3bfc22280fd280639b23cec2b50d97039494944e5896a3bea23fc031004e0f0c864445f822239b2103c00f18461aa410343af89723bd2004c009021b046c6f3400988e2031c0049177021a0b3c01780611e06391c07382e90336003c25c84bd1df644cc3b78eff07aa2a842d18f010896386c5fc8abf100e157c07c410d80f6016400781bd22363acc76881091cda018425e811d021a3bfc7788217053e2b7495c856315c5002677a83af1dea3c0c1e7802f1c8e039c08f8eff08e201840cd80090146386c223844b1dee5bd478043af80f6016406381bd22363acc76881091cda018408f811d1dfe3bc46c684152c390b3e0178e47019a11c2045c2172b0a117a017c08b005e04741c382d301bd00be0458eeb1aba042416780e101be3fa408d86ef023e0b5c6f38efb1dfe3b44365802f075e386c272847f135a111c22584a109f513961e883c7184e3be21d7c0ef1dfe39b400780a3075e3be423f84e51e0203f429885a3151911fe0778d5d2346302a1d7c0a300464384a1442cf811604741c3408b801e35740848e6d05923bcc1678efb023e3bfc08e80df058a0ca4778830f183a3c04a168ef70236379c03080e1098a0b347f48035027a1e7477a841507220ebc96b847f011530762d18a5c88ff53e477c400f88fe3bec0078e470a32038223fc1410a0e15e42d08e890baa176c5ff84e508fe003c463c0e11c8d22be1f3911a8b9706bc46345c1825e0e2a007c141001e22bc77c85cb1df6170478084cd1d1216845aac115024e2d5473648af8282003c0938de702823a2405980e5001e1684099880b135622bca0584bd1de922be0a0800f00c20454736488b9df20f44736811b1bce26b40308411282d11c60848e6c801f3a2400784710b8a22bc77d447188e2176a007ce8901ca00b477f85a11e0217542eb800f1116386c05e84b91dea009c08881132cca379c0cd80ab0bfe1054864880b079e0f0c4d58f031dee48bc9f68d8c9117039477f888b1012304408893f91bcd11c674480e51dfe3be42eb8c91101626ac6148e6d08e2386ca148c2088e330740728eff1922203c43e80b30b4211c42088c2098533a240728eff1df23244407887d0bae02cc2d08c291c36307423884b9081a3bd2614c0b301ca5084648400f9d1239b477f85c51e021684298800f277205b477b84471c35003e06680e5014a386c2238ef709ae5bd40078c82979b26b4030898388224aac03f497b8a620184b2648af9dfe16c46158de7022239b42218ef7078e133c3d9447f898a226a22aceff1bce03b42d880ab0266202460884551cda260c6148ef888ab115472380e1098a13d45e68ef688ab03b46f380ab026620346c7812b1dee2024608845512f5111677f8efb0b6203b40978f010baa111472384cd14fe13f40888de7015617fc44d879907aa0f342028f0308fe3bd2222ceff1df616c409785d512a2357408880df01c2379c26280ab11360f541e883cd078e3c0c77c8ef51dee0e5c279844525c6208c26088ae985703b477f85b1015604cc4048c111853112c4bd4c27888e3bda612c01f26fd30860888de6983b0f14b974c0b8f3a3bd25ffc0b3014a3be45eac44b1c352f3601883fb022204546f38eff004602ac2d892dd20e513961e3842988863bda1fdcd5d01da03ac0728efb1dd6391c167c0df01c20b3c16284bb09ca1c1a103c0c308520f7ca4195bf040e0fec99042079aba030c21483df2906081c21483df074e006406194832b7e53e408d8fe0931f0294948488b8b4e418a086c3e300f6047c08e81091b1a222c06281c1131e5c5483a8035097204347098ecb1cd63b2471f8ec500be03341e384cf2c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cec4b64047aa6a52645bd873514922a843db8a7e805f1c7c5194003805a02a400140178dea2cea00ac0171c4600540238e1c802f036c708811b01b6384401c8e29006e385c01a8e09002e014401d8dc90046042408f8e0b1c621144066802f1c4e0f0c1c88415073e21b443587bd0fc2051c04092c31c2500be01a8e0901b638440848e0b1b92005470e80391c5200dc70b803b005e12e471680e9070600240f981f081b7036c8858e1281b7036c713810d007238a401a8e09024e044401784b91c62382c71684cf0b621eca086c0db1c4e00dc70b819d004a00d470480e5007238a401d973d097a00bc25c8e311c5a133c2d884f881b700dc70b819d004a00d470480e5007238a401d83c301b63724b9e81f71ff21f4420a89ab1c624e7408a8e0a81b7044401c8e29078600dc70b819d009e014402980db2e4600d470580371c2e067401280151c3a38249ee80b100120ddc7128fa5061e24f206dc0351c1600e471483910786382407280151c3a00dc70b840524420e7c058886d00121fd42fc83771c49011e1bf8e11002a387401b8e17006a38241b9837d1c4a10cc004402f87860f1c0868e26802b24c4174801700a200bc7098165002a0844104811b071d00566e48015006e00d41df8e0901ce011c708811d0212388c7058451019a036c3fb89ab10064f4c36a800906f63892023c015006e00d41df8e092e7a0372017c015006a3824073829f1c4604740928113025238446e4973d1c1638c42288ba506424ac43fb855d09d1005601b8035077e385c0d08e0901ce00e47148cd719b600ec26784d709b613547168e33008e005401784670b8a268c25c84b51c4e38c41e1910b1c260a74150829f11e2388c45c81251b92468cb9e85bc82431d4c17e402f9c5600d470480391c52133c71680371c2e0684073803b097212d4713866310de00149d08dc90236384200ac0351c1200e471484d71c66133c71680371c2e0684073802f1c5600542df85c71c623844b8e84b927c2389a00ac02f006a382401c8e29099e38b426293150ea61d1400a84b91c4d00be01a8e09007238a426b8e33099e38b4262802e808f00d470480391c52135c71984cf1c5a1314095802f0256048471380351c1200e471484d71c66133c71684c5006e385c0d08053007638ac023852b0b7e171c3318e1110de4e82095c037006a0efc4c9402f8b8a5b7c3a9802e824300d470480391c52133c086c4b91c59011e01c8e29078a00d401b82e905ba382470b81a101ce00ec3a98047109e2494086906e802b38ac01a803705d20b7470480391c52385c0d080e70076009c00a8047109e508c086c97504a60dec7084015804e00e47148e2b078a00d470482e9006e0b8c149893d05ba0d4c1df8e170342039c00a80190076043414f8e131fe6312cb95825304123722086c28500a2043495f8e12821b388c01a8e09007238a42678e2d09aa136c01b8e170342039c66b803b0542190425a811d160a38c41918e10805f00d470480391c52133c71682e9006e1d141718293127a1bf43b4828505ba0d4c26b8e3309aa136c1df80e71c2e013c00a801719ba335c66d85c5005e10fcba6802b038e442c7098147021a2074b69822303ce07a440c82a1053e3ee2086c1a101ce212417e402f807238a401a8e09099e38b426284d71c661714b6f8753006e385c202802f1c3a039c0d083bf0972389c1e18391073e44fc43a40fd90960be2017c4c5099e38b43b296de801f12fc096400980123bec07e8e89005e391c08d811f0212379c77f8e6d00c2003c78084cd0a625932007c0fd1d12003c77c811b1bce04247368061023e3bfc16780091df600bc723810d2c9a46cc3fb89ab02425bfc5ea412181fa3a240078ef9005e391c16780091df604348d987ff113e04ac214410d81fa3a240178206801f03f47448109023e3bfc0048efb08ce16bc445400980123bfc07e811f1d11002607e8e89005e391c004810d1de2003c06383e51fa23f241678ed10572046c08484b91bce39b477a8061061e1054ae38805100e1fe43f180d7008201fa086c00901fa0dfc744400f81fa3a24086800f02423be42d28f0109ce3bdc262841127920eba007cef9082203f474482cf024216947808009001e0de4ba7845902da167c2968bcd08e105b62ad90a5296200746d4909d0ee62a4cb808c40801303f474482cf1dd605b40178e4701ce0484007811b0212379c7368061001214c42ae8f010492131406c87f713565bfc03f8e1b089626b2124c52d0ab6167c9e8801d0ee5002607e8e890236379c0848e6d00c20b3c07c880709721f8c77a84152816509c77c8e1b001259920b6c0fd023a3a220a7d6b7126d048607e8e89023a003c4a881211df2053c07e8e89018e0f9402d816d1dd606ec5f58d8d140105b6007895102423be407e8e89018e0f94004805a829f03f408d8e88824303f4744812102363bc4233855b001e379c2088a6f25c2453cbb082488243119c2ad80fd1d12003c090814f1bcd03f600780fd1df611546f3816d1df20fec2ad9565029f10440a78a6e87f7139477f416d82da39b408a8eff0b82169c780844b1c3611546f3805f01560fec30a8fed00fd17060b68e6d01fa3bec22a8de701560fec0078d5d0266202c4d581130b8215547238615284e1e6470d84c508965b7c82691791c19) (ReplayFast.packedGroup 6 0xa241ac88411e723a6c2da8e18837f00dc01c82ab06b63b6c0bc89590d5e06fc30584290e82258223ac2f312551176072885488b3006401c803308ba257c22c859d003a00bc01c80350d6612dc4a4894308d63d4472d84cf1eb911ce01c8037006a3d6c7b584cf25fd11662cb924288a3097400442f3807200ccb934019803211642398451080a0bcca2790f5209e16142cd849f12910bce02780390066014402982f30cde31ac23a93e912560d6c6a9893688eb24f4019803905e631ac027805100a64fa41ac892a88e7006479c80391e6e0f140198015015200d472b86b908e6133479a84b9097a3cec1fa84cf01d211d2239c0a908e6221c4448c1113564a44a138e77022237ca266c40d081e3cf40938df288b33e2c4b343a78af2532a00cc039006600642c2845c8033006401c80330d5231bc00d8432862311544a4894b183e254a00cc0191f16259c1a99079006600e417983fd1f161aa463794610622499c38b891b0f9211641d3870f242e09f44b943a7806600e4a30835324ce24744598579074d116648d87c9123a22cc38b91f7203645644e5855b074f0504576431193a626ec80d90850f521ca44f34019a0f200e46ab87a306a6013c00c803300a2014c17983eb0cde0ff41d3917729760c44266891b206a1f2426d84590e1e406c272d1d11399136e2bc852528263d12266d0850f521cd44e34311938226e44d889b714d61ccc34f90850e3a19f424d891b237630bc7c0903506620a14188936723de269a22cc459138112de01c80332e85127e4b0894322aa252a238c9370606053a125c0370066092a214c429126d11a6144846288b352ec4e489dd22d227542b7857088ab257c228d079128510ce027805100a64fa2214c04f00a2014ca2e93e8880f25844a1882d1efd0fee820859e82af19d40ab43af8a322e3a1d5d55b0d4e595c019805104e60d9c8c343a3862658821c9c35f06f64db4ac291f308c10dce08185e086a31cec7cf43238e564cd430042fbaaea2aea172ca93152a185c54742e389423d0a167c5090b0e126c6468d6523150a868b4877907da0724805429d89c2244a0ebc69303ae19c2129c73d04a3157c64c4249986a2f841998b1e84234c148c88c8c840f042402a41f18ade4422080c3fd22f21e04a6391df074604020f3d05f1076110485441d38b12229448f8cd30a7d062e2b7908e82db1adc12841258cea1c842f6410d835606bc36040db9bd63a6a040c4a10725011e28e801c805f45dc519804714ba0204552802f14362a8c19a80db0f4d00be54d8aa3021a29bc3418081154a00bc0238a5d024a2a840af8a4906c628cca5b9305251a2802092c27315361aac55280470e4a02240928a9d0d3e28cc1398a9b0d56011c52e840714020d2c34694b729a21e844808af305c9049652e8d9d0e82188c52492292b7e0a3450082fb1465043654d804714ba2a8c9008d58810300bcaad8a33149258bc551802f008e297404080db8cfa2a6a040caa3066a1c7c0928a8d04e645848ab858514fe45ec8838a6e805f00bc2b78aa3153e2c2455280811f3229fa040c04714ba28cc33b930512123df464f9246805f2a7c5198aa3005e011c0868a3301b60d94546804714ba0a240178677260a020454e86ad25b236a455090e7008e29745198677260a243c54682890ef6126c3978ccb15350206487877b2c82020206dca8d008e297419a82890cee1dec4a7894d154a1a6c98288c91222242450d888511a223147be83632b3e29fc0b28a9d0bbe1ccc8428b05093e127429c853b0d6e23649c881c703a6074450087bf240209a443d8a6f049a036c0b783ab1fb505963a89091031e1ac40c581e11ba504365518a5d066a2a7c524810d24525264552410d95462a7c33b810d024b36bc50d410d95462a7c33b8fc515424c1448788b3254a2a6a06dc469239a324a040d40514fd011e09280ff12a2011c1a3835101022a7c06d9353004248f40818a8d080229bc1f68a3315461c7cb9d80f10a8a58d424d890914fe40a42a1858517550206519804706a22a8c38f81250206254420081d9068e1a34a1e948d12fe020452440838afe020a023ca33140205945248287024a040c1a1816d22ee2a8c38f83390d0a043454f80db03ce011c84e92b52326463488c404794661c7c4a88aa5008e1cdc34d835b2382286c2c28bb083cf2a343bc8a7f16ca37742cf849b0e7a2a949238d7723350436519917715461c7c0928103151a03fc07889512d0606746618a6f0afe04343a987830d122fec840419d8b0a1be46ee416d940245dc0b28a4914662a841778287169a2a8a0b2ca33024a03fc081895105260d0c8e28d53143619740f191cf1ef600845748aa30e3e0ce434281652ab62a7ca568a9a82cb2a845518aa50e561a8c8e085851bba1c4c3a884a9076e12dc27d412b87da13fa040caa50102286a092c12522ee2a8a092ca33024a25443c2871f02560d1c0ec84011f4a4624537973b01b60a4c54f8a4920b6523450d896d154904ae5198a0106721c7c3c28125068649bc82d8a4914360a1c54d815b02565cec0b2883f055105960e48d4d10523e1c7c681ff073a2f0c54f412b82b60a1c19c871f13de482a092c951166904362cf89e481b72a8c017835312a228cc1af836106ba2cd450d8aa514920204023840106722802040caa314de)) (q (ReplayFast.packedGroup 6 0xdc53a86a72ab6290c143873d026e1e4c90b833513f6523c52b40378abe3ac4484871f22a61acc4898fb10a5a16843ba803716ca3f146d48a572bc6285201bd02911d2193424d8a770a124c8c39784e0806b05bc1194029805200ce8bb8a52805324cc49a86b30eea00dc5288029148a167401a803305c6293201ac029148a1d2401a9145005d00a60238035005e165c2ad84c5003a00a42e88a4708f615845214047806e29443ba8933126a1acc0288033008e293496c835306c224e45204051806e294438b86770f1e244c3e589092052243c45988910e5e16142cb859b005e291c853850904a223a49be86130c3e16e43ad80d107de50ac1574047806e29443ba8933126a1acc0198cc1149900de7e28036806b157c01a859b148d00de50886770d663bbc6d48a4106a6234a01ac5630abe290c8b38a4680671c5c33b878f121e22cc48888c511a2177c34c8613268655dc39694eb2a1600cc08686bf01de0faca3d88d9103a08940a4817a80671a643098583268a1afa014c6770b36450c8268b09238e29140718a510ab6293438b95770f1e593c48888d10bd100569a093c480071a6c1614001805200d400a800108f61214019800312be0d344a140338066000c014858d129100a64a58f97002b00cc4a48003005e00548bb894b12ce3ff438f8930802b00bc001804707fa00dc2c5801500522564842891b0f924ffc081893d00a21ae48ea845480a3257ca198930809f162ca78877c807319d4ad840378066252200ac033129200bc4b080030b161cd401980012dbe1e8c01c803700a2014c284804f22f215bc2248b070206019400a863b0c0e3dac4ac401580061e8c01991790ade2c1c000857508fa00540a78909080e259a0a7c0031efa053c3d440658006000423385b7005622d434d8f7d0f52257c0a7893c809f1424001858b0e6a0004233804f0b6e00ac45b88b50c921a8c34d90351efa23a43d4898d13a20d4c125404f8002156c027834f229e564c7b1404f80ca1424001858b009e0144029870f20f22744af589cc80cb00042af91770e1e11f428480030b1627b4af589e2808f011c4b34033806600d68bb8966806701941d7806522f200bc3c28039006a019427e850700060004233804f006e00cc02981bf02fe125c1f9904108ca1a5c4ac8733283e00aa0bfc003037e1e1401c803500ca13f4283800108ce00dc82090790e1e16dc7cd817e837f16244a5417f800600042339085139e26844dc406580a6164c0bf80652b1200dc8208051008e52ec31c857f037e507c01741bf807200dc880895882ff000423e8064829f000c1a98359049624aa032c593008e259c2c28003006e250c2cc904112963d3c4ac40478002452c393834f0f363d8a015cfad0f4900a63578039006e485200ac70f020626bc4d385631351000e00180150865006676b82b51e0900566d191772cae000423384850996457c4b3895912c224dc495895f0cee2f2a001c4332cae000c000847d007200cc8b19143002a156c233805100a63e2c014852b0c6e252400c89d91e4a11ca00cc0532cae014431b89490a5600e401b8019139e274c2848f6a803325242c38019008d00a623e80390066458c8a1855b0efe119c39f8725209a161421f80470a0e1d9c01581c7129200cc01c914322c6595c35c806512961de40a789e913c6270433f916907da229c3ec8028829f00e401991630621011e027805100a6011c03285b7116e40d43e4814f22d213944ea414f938247444db406593ba272c4d98c1f13ad011e4e489c5138626845354019893e27744e4850913e1000e0018015acae0004027805100a600548a18047092e452c4f489ed1392007400c89e2808f0054ac9896680530eac4c84015802a00ba00cc6350c1e11ca00ad1431292000401c80330032458c01a8e6300723d5c26b8467099e16dc45b87c923a2131400a96df008e013c028805312be11f44e689a1128500663c284c50002157c00c96df008e41342cd870f20f2274200cc55f007200d40148e591cbe16c4b278509003238ea014c55f0f0a00a426b84cf1ed2595c01c803700a2014c2cd870f139e41e431a8f6a805300e401a8f530b4616c42848f59233a00662cd89d30e7e1c94b8c960e802b00e401a8c5a800705fc000c01912be00cc01a8015029e000400180291c76396cb8e901318222024098813501da16cc72f84b51cc500a60a78001000600cc00a8029007200dc019803512563d941b1837715de24da014d71d2a76301a001c039006e00cc1bd8f65125500060a78459248616140198015009e00e401b805100a606fc0008edd1dbe4fa405483c51a921a741a987772b92247c48d882f11a2000c00482270d7a1aec48388d7072a01943f883ac80070d4c12b837b04623a140e7845c800306fc0198015007200dc01a822b00120dec1bb80011d3e3a845778e8b078a06840738002800300cc00a803900525c74072813110aa2024000944502e20ad48388f0b078a3c320dfc033002a00e401b8029006a396c7218e59259e02a41e2800906f60ddc71d8e4f2ebe06846328854829f00cc00a8037006a06fc23a814f1cae08bc72141bf88b210ca0a7c2f3006600e4a3084592486161400c804f006e014434d84751bfa0024141834b233e06fc0a7893708e20ba41c1943d12c224c449e872b0e36) (q (ReplayFast.packedGroup 6 0x3c7c79785d727ca030c6f742cd804e0b32222c2ab0062394c25c8f1f079e3ccc7eb940f00310e5e0188e531d2e03940a48133101626ac40487f504ce2e949c383219ce6002c08a81111e5e37bc9ef82cc84cf00c45cf8f2b1d2e3cc40188e5301ca11141908e73022a04447978def0bfe02ac3cc889b080a10541ea83971e3e4c84799403180620382107c5a71e5e16ac25a8f2a829302cc1078f26806300c41338f3102923a5c2588f2b0b5600ba258c4ed1e4213140a48e9700623cc425a84b91e5e3c7c2d3940d10f25702166c4b91e3d099e0a4803120d1083e05880ab014a3bc46f78e2308f6083a117c3d1113505260a081491e5600c4798811f1e5e168c017422b888e388a0d7c4471e4105260a080e109da3c8426280310212047c2f08f9d09723cbc017973927923c7a018d3bd006205244168dee8293046c0a4403182921304018942d1e4100c611781af096239cc0a480e1023e131401841af845e06ba018cf2f1e560f1c018807b00463c14077946d09f2468c93287e11d3a3c7caa9939b018e0abc11581bd1b1908be0a482cd1dae0de478e880504ce388c0a4822f0983046c6f7422f845e1fac98b81e90fda207ca12935b1d7d12c6084814884cf03840a4811f02920e0c00484eb1e5613d4790810f1ce636042788f2f023613046f78f1f015a01841c893df082a4b549274149829203820d7cf05034e210475f414d8fc221ac40e414989d63cac27a8f21078e131474b883f1b0206bc0a4814d1bde13c426084bf1e3e3cbc1c8841510e5053674b883f098a13ac79584f51e420f1c0a642138b62049c797414d824e05320d7c0271e3e12f40a6d3bf1e5d052678284eb1e5613d479083c700623a5c07684c51136506c8968ef1055e41c40d78f328247033401680b325dd036606384970d72019c6f78023088e3c842258f3109ae11340168d81019a03643fe87fb107221c4a068f1f02923c142138009024602b478e85cb0bd21b347994123856637bc0118009015a06ac2e5826702463ccc6c6814d1e55052627f81491e6600240d68dc4816f039c0288f05037612c2033c0b700ce027c95080b710ba1a3422582132e0e15e408d84b90ba9084e78f821302363a5a109c85d041e002403382131d7e0694950868d03d202dc2258f31088e3c84111800901323c1442f802f1b8e16ac795485f801202c42d0848108fe03947e48e530592249a42ed2a103aa36043cb420fa5423604102c205041e1e5a42ac44b1e61213e08b8f2e90833c140d081af1dae56cc799482d815e028c416483f81660294416cf270896388a258cebf036a3b5c0e18f3300b2052400480250336042408d8e731bde363405696db0fc2205ca388f1f098212c472984b91e523caa258cd810962230406f4825823e3cba1cbc3c7079a3c841cb8f1e903b0e441e1839e90333094990480793be037a21fc12927090f869e192db099e370a188c06719c1053e0d9814e829b0f8421f937f264a06f400f814d06225d8499048058556037a120c24128d51fe63a08623226d15062e0885f0a811fc6a2a85ba8fb30184057898282ff15e40bf45bda5e207842de4535880254b4900827d0a6a1174b3447d7947e056c506448d891a1b6a3dec58908d6000a3cdc3f311ed1e3661e8a308ee309d43b88c748efb079407f832a84eb1624017424f8852122404d82751fae093a3b9c71f0e2e28ea3b4c56108d91c9e3a5958e8dc7157c371470f8b3a0b8a37cc579207d1ba62bc8fb48dbb0c0c3a28725223203846ce910d24711b662cd904c8a3f147c2e946d58936163461746c79456057c51446bd8b0a42d46ee426b8d6e09aa35dc6af15f11a265628a3a8a7f1ba429f42c3876e0b0a2f4c0bd130905ce39983592a72247c46288d10cee232438b861302be17a4a8994eb06464c440b98261078e5a5a331c3431b1919062cd94928c73156c17941fb866e072c0fd46379bae13fcb3446158b16429c94490848c171c6c39595ac8bf317e492088f306060d74a1e8343027a4614aae83868bf34904616830301c2147422e876e8b831a8ca7d45bf8666265a2decf7329920ee41d644558a4a1d045f884552ab10f4e9d883d30d8516d62af937c8b4b157c38b89be840f073424840018002081a080c0010201160e000888c8aeb000459a40838002020a200c001080115c60008b108a930004851454580022f022a1c00117b914ee0008c388a7300045d841678002059a290c0010db113fe000970289d300045d744e58002362a26dc0010a411336000944880ab000402a44b7800231c20edc00103b5129600094d4893f0004836420d80020832247c00112fd11f600086c688eb00044bb447380023792238c00122e911760009676869300041a4445980022172110c00104411156000848e87ff00041ff44498002426221fc001220510ce00094f88853000497c44078002572a1f7c00123c10f1600086dc875f000448543ad800255521d5c00117e50d3e0009484862300049e742f3800246d2161c0010fad0abe0008fbc849700049b0423380021522115c00120e9073e000916c837f0004888417f800244520bdc001221d053e000899a8293000447a4137800242b2068c0011ef10196000903280b70004252405380023dd2010c00100410146000805a808f00047df40378e3e126c262855f22a6) (ReplayFast.packedGroup 6 0xb420a80190fc21f7440080f90a623cc40318f2b07ca014441680b70336488406b81a50ded018e0268f270062394c9e1822a803310540268f270062394c9ef9427008202b471180d71de2006479593c3035d00660268f27009600c472983e50a42053c00c402780961fdc4d58803004e3cac25c84b51e3e3cbc08d8def00c202bc9ef4027809620943fb88030062394c07480631c46028c78f83cd0ffe227c43780cd009a3c9c01383e707b23ccc79084cf07c20e843088514804f1fdc40180311ca603a40318e2301463c7c1e680270ff6012c0268f27018e00b402880d9033641ba06cc80300961304057c0311ca60334030882d01f214c479840a38062394c066804d1e4e012c08d8def00c2028c79780f90a622152051c04d1e4e0f7c02580311ca6173421280d880c7012c03180a30981018e03180311ca603a43fd87ef0fee0334025804d1e4e031c01693ad044602bc77882af1e6649cc75f81b900a20f7c1ec8f1f1e42009c1c883e11c2a1efc2f98ed7028a064a057c0311ca603a43f7804b009a3c9c06390c11dae22bc79983d5035a2fe4260404d8096013405f8def0172388ca0c8824809b01340188e53027239cc06684670096047c79780af0b8e046c25c8def1e3e10d4030940b0fba200407c852d27a25cea057cf2f0062394c09c8e73019a012c798853102361f646f7404d8096047c79583d10062394c07481391ce6119c0168f2f1d3a01346f78023082202bca0387e10fce363c37b888f033611dc02885130a2e133c3108f2107ba3cca033c04b0212019c78f80fb1e560f340188e531ce605247988c6301f63cac0a48f310096168c41241498062394c73980cd01f6019c78f84c50096052408d8def00c23cbc79580311ca646cc3fb89ab105a4f7a0a4c11f009503ee0338f1f009612d479780fb09ce3c84084811b1ce637bc0308415105a05349ef40fb809604cc79884b51e5e019c78f84c5009600c4729811b1bde105403080cd0a624f2a033c4b90096130401880671e623cac262804b1ca60424739897b1049019e0188e531e5603a4262804b009a37bc07d85a10b923c9c1e88513113226ac033813281f701346f78f2b098a012c01780fb0266012c0188e5301d203348d987f71356047c2258f2f1c465bfc4be41398212012a099c1091ce503ee025811f1d39019e03085c90b863c9ca048f2e809b046c025ce9701f620fc02584c5009a3c9c0338f1f09723cac896822e80cf0134793804b1d2e03ec41f80311ca6039409c8f2b096a139c7978f210b6610341c88320809b012c2628e9701f620fc10780311ca6039401680c300ce3c7c0138139009a3cac28d805103361f1c3fa81111349019e0a48e97097212f40d08f2a809b0f341e18f2b09ce3c82025c0fb1d2e068c79584b9096a3c7c797804b0b663c9c02683c3045501360d18f2b041e3a5c25a8f2f009616cc79380c307ca01440cd84b91e3e009c07d883f0062394c072802d0dee01343f6887700ce101440e822a80cf068c7958e97096a3cbc02585b31e4e03ec41f820f00ce044471192911ce5012e0d18f2b096a3cbc25c8f1f1d2e03ec41f820f0062394c07281330222202c4078e7310de21f40d4819b0096084c79093951e4e030c1f280508427012c0cd80311ca603941ed941d2e3e03040618e2300123c9c6af840d04be11da0d4ce970062394c07280fb107e04cc40487f5041e044473986cb03463cac25c8f1f004e00b423f90c9034b111479041a39d2e052409c8f1f097a06861cb8f2e8273141c74b80fb107e083c0188e5301ca0f340d28ef1018204e40d08f0503465bcc2198f211e4e44b426783910f6651444278e7283473ccc0d481a304cd068610781a703423afc76b82091fc9069674b80b1034a04e61078e97042600c47298e9701ca00b49d78138834b06940cf82679d7e3fc476b420f859a12d41cf912d1e5603ec0188e5304ce37bc1e58e73041e3a5a1e5c11505990e7e1668115059a12f478f8def073e103c79384b51e560f3407d80311ca639cc13387b2873f0b346f780311ca63a5c07281152a1a39ca166ce9702923cbc1668f2b072f16c401742cd81f612e478f82cd1d2e3cbc2d98f271bde105474b80ab0062394c072844b1332388a166c02f029303ec0188e531d2e03942d081490af23cbc1668def072e12e42e28f1f27ee3c9a1cbce97029216842ed844b0062394c74b80e50fd2388a166ce970b4200c472980e51e5e0b3479385db097212cc78f432187960e7c43793f0859b3a5c0a485a10062394c1668ba509610b3607d85c51e5600c47298267899e08ae2218f20841f02ac01886611ca503ee74b8f31041e099c25c8f1f096a4f4425682cd1e623a5c0188e530642131426b84d909a63c8407d80b3014a08aa07dcf2f0062394c07281331012202c3fa89ab01f604446f793e527be1114a2140fb901622ac40488011e5e3cc46be8e730aa614c42b28bc718ee03ec2098b0486433a5c0188e53072e2e9419084b1822239ca1cbc0b3015602947938def1c46019c202844727923c82115c22b1e4d0c8679780311ca63a5c0728def0bfe10543cc42cd9d2e052413380311ca60394099880910161fd44d582cd276e0c8406b42cd84ce0e5c2628f310062394c26b8f21059a3a5c07281490266202c01684452192066ca0e84b9096a)))) (q (q (ReplayFast.packedGroup 6 0x3a0415a92c482d30f64084838e80b30764abd9585042e01647f8860480b30764abd83d1034a0764abd82172ec20f64a1e87f31fe20e3c0bf810906be4bb42a8816900b2047c0a0875d28b20f6c3298c1487b7293cb77922515610f665f5943d06110f2eac2836107950f463448bde87971eec8ed43c3826e0fa413f84490502507421d43bf8a3604da1d9c06307190e86b2a8abc873f197c561439794d61634536439188e20e44b5640c588e20314292855b0bb60e4624a8493008d03168b7862f075603148b7862d07220e9a062d16f0da20e9c0628428872311f431794a8870f1aa4a6843818396124216dc90f1166244c2c3872f0a12323427042b186ae0a3439b87ce855f1cd424d91bf12121e5431e86432349099e9c585db005d097e913826704be1494017426785621aac654836300c60c0c22e81910db62d5c16d96932cc9097e8bb85f90456099c03b83030ff20abc1c082670bf245dc12f822b15862f94533833111fe216484b8923155a20f419885a1070e1cccb168c090b0a448424c83fd2aa10e1e39082892c862c72157c38104ce17e412f833104560c0c3a28bbf0e3e0e1c3929227226e1b74886860d06a60abc3458391072e3edc91f82890ac63ec4581918118a50e5e6198af7182e158c67243918d461e9c66291ba870f0c0c3fc438186060e043fc838687030e041a9839706960e421cbc0630d1a43b41159177166e2ce45978b310e3a43ec29a8b2887230e0c2fc8a1307130cd400c43878bf2284c5079177144a0cd400c8a1d177e283c2fc8a130456177438f8331144e287c4f9869f0e66072c81b881123822c141f58a190b0a1264aa84383a2ee28921c0c303059b0d2c0bf42b181120d8c5dc40738d5201ca157c063256e431c02842678696097e181874500c60e3c22e9136845708ac22e822b21ea0de489c422b84561cfc82e858521ea0d4caad96831f8a45dc12f8267055e1904158828d070e0e0c1668a79142a0e0453843878e7e167482e438395022a2450b83818e3a5712166d1772d061cfc82e85850456097c157864105623f14aad90f506a6099c1668a25152e25e424d909f228d0b368bb8fc52d061cfc82e955b21ea0d4c115825f04ce1614157864105620a34166837b8e3e0c8638e8a34859b1a0c986917b039a2862158ca5714ce296c8a18a5f1a2a2962157c22b0e7e41748bb855b2d0e149464b42678b0a1cfc5298a111486290452581cd04ce15842b18a470b2200ba133c71d0d06431498689090de20a1481491470e1a291a12fc6a72d06018c8bb8331071e09e498195bf161608be06184328457441c031c063003643d2109c34302fd083e37e881283b70d4c0bf834301b22b1c3d581db142258dc52041db917a27aa0c0c181005d03ee04680fa835f1c647fd401f803e1aea0d2c7830d210636353935e82ff0e1c0268388829f22c4606414989b6241207dc57f03b502be1df8e1c80c70a0413f80630a4e0142031c28100c610a43b7406384fe0a0402680fb02fe0a04023862d01f61b4c32d837706fa018c9a9832706561bf43828711099a445c07f802080c70a0402380fb06fa02bc13e9177009a149c02a856f0b3e018a07dc2810906011a057c2812232011c31692b480c709e42ec802e809b0134916810906f60e0c02680af22ee018c43f80c500a20e040a482dd0032050407d8ff104f2053c0c685a91fc6237c931922b1bba5cec08f8f6c831b0b740c686af07664c6c15784e8829f01449d193b30d5e0ecca7a813926364ffc91582af08b503ee8bb837b07060e04031804d10fe052407d8018809b45dc1c08019009a0dec0a78a5314520ce44fb81091f49068e5298a41066e27da0d0c7ab14820d64508414f87020064026814d94a628a419a8a4082934d4c8c28eb480c7018c1c0814c80c7037c13e8269034604241c0801922ee05241bd8257034206a4031814f17ca158c2af833514ae40c42a740638ab606fc1c0801907060dec7848063053e3b040708ff10a3602bc05183f507be549a031c3810032052451e85630abe28b42a7806323bd06860d08263034a06a651f8a69066a2b0a0d2c1a1029e2f9434d83350e3e3ac441890231222242452c860d118a3df42f88a572ba24bf4842858914b5068e0a0802e8343047c79e4193947e053e5158359141d053600c917704f205261c080c507060dec9a980df230a52d414980e11fd20b7c0d98d332abe18940c941398942146c1da95b482472c3479f404d82460aac1c0838306f6042406f804d26a6416cb8580f8809b45dc1c0801901f60132099cf3d1db23c4a026c2ab070200641bd838301be03e409981b30236042408f814101b23af40d8804d1e7904ce13e827882470e041bd909d023e0424a58926d02450136a7a804d27fa5cea091c2ab01be0e041c1837b003203e47e380fb84d209e207cc2b1159103a659c8b9506722b4a06cc2ab1c8a1eaa05bca2b06ae28fa057c7110e061284a8e40a38dea2f42033c3650c65018e2bf804d00c6414c23c81be80c702342bf820103b5013604682172d2254841ef81be809702342b8403181ca048a013c44d0bd1008e1f4911a8033012c09980311ca60334013802300323c7a011c04d1e4e00c472984b91e5646cc9e1822b173d0066025811b1bde0184011811f1e5e009c0188e53019a013479380c700ce) (q (ReplayFast.packedGroup 6 0x2a5c54c8a5b0562291a26bc5dd18d11356284872f1126240c64e84dc88df11bc30c86be89a7322c52544cfa7c61c1a266c17914c113062cc929e86a31a840e6822306161dd452789bd12b6257451c828d02f21cec38f8335247e210c5ed8d8510b6216407381ab105e2344904823721fe0d4406780a709aa0f24a9244bd8d06158c7db43cb86ca0c0c3a29227226e59cc8e540818796020223bc5df0d3e44921d1c679074510463bb8f7d23da1f6a207c7510c4d0fd638d933119150f8e7898f0d082237a21ecc3e323550b9634d88e10d7d0986953930925f652bc17a8b84810b021454c81690e2e19dc130878f121e22cc52a8aaf254a28fa130c261098229ea130c55b14aa098451f82f314d20364a1992011c960a8e9468aae84c328fc1308a270ab629540b482f3240229a472582a3155d09862ad8a550cee28fc6d782f314d1021613083f502d2291c0af8a5b0d361e1404282e52e75021613083f502d2291c0af8a5b1d721c5c2078a6d010a0d0c0a0962714620ce44ff83d906a617949b48111058d0f665238a3102d20bbc3c283d8881f05a4523815f14b61a6c172c2e50bca28c4305840113fd0b960b487170d7228c42079627121e22cc1729502881f0ce490089fe87eb1a6c75c81690e2e19dc3c284bd0c72130470f91670b0a0fd423b8c0f06620ba420744c18ac60e6225ec55b05e605a438b83f5097a0c8a1fac6b90c2e0fd40af8a5e897b3ae434d9017123e231433b89950b5e0e667cb802e870316141a9834884c305a438b86770f1e24247be8fab0b0a02148bc8a5b2c52291a042c9091efa18041a98fab0b0a243c459871706860d242f28a4726d2471490d8a3101fe1c1454895030d621834042860282d345dc55f86770ee6098456083990f1e24247be838114ca05a454a908b2ada57a20b4c38114ca45dc55f87730cee0e643c78909205209845608169154216244518d4301e255ac75c4381a2ee2afc3b9867707321e3c4848f7d02d22a841308ac110622a1cb148a510702592484285c115664144511438184c22b0435c9177157e1dcc1cc8169154220c45438a3b066a00641a5954b07010e668bb8abf02d22a8435c855f0ac6133454a8a7714ca128c8ec8a3b01e20cd41c0839586960062130d177157e05a455082610abe1302130c4cf098a45dc55f87730cee1e3c4848fb11222234441784bd14ca1dd48ab86b30b3a5014511870f0732019c1a981cd15662944a208afb06a243fc4658231046e0f241ca826109e5133e0b48aa122ee2afc3b98a870cee1e3c48490290efe58bc54a916914ee133c4108a09097a299451d928d1555133e5438169154245dc55f87730cee1e3c4849029099e58bc54a916914ee03c4511857f147611e455594ad1411133e5438169154245dc55f87730cee1e3c484902926fa1306b178a94897b45dc55f87730cee05a4550834306c213343c78909098240a43828749065212f454344cd8ab6157c1798a9489830d842609405150d1306484902906c20d0c8bb8abf0ee605a455084bd2ad60ca452882850e7a55341288a94897b03c408185b5152901be1a18539249a55ac80493530cde07940378021076e1192259ca09085f0ce451d4169947645dc55f816914ca0cd400c8abf14ca1ae42178a950ad60d2ca838380885f02f4560834b157e2994a1989091efa567c5438fb11222231433b88c9144649845288289066a1a6c504842f06c6059455985df0e662c120b4cabf017a2b04a828a95092a1c7c19c8a0908020504a1e921114ee29440b48a22896345dc55f449f867212561a18018892712a40104491828233c223fc1410cd111e6046834b025a013407d4477a3822eca222c0f9149d1106144871b11e110ee34e95d6845b08b437d4381957228ec50486770701005633b8014886745dc9d243db82260f6a217c1cb2c220c72214c6bd1521109675b8ec90eaa3b3214ec55f053a1e3a05ec1410e1101ce3c18441017a20ec03944198cde07940f1849e882710a436d440f86a605fa206c2d10bae00ba1faca4f0c2e292a1e5c4a10e26037a1d1c3ed0aba11ac20c81d2852b0a54ac14393a6a62d0a10dcd911b523a420d2c11b000901667308ee3056a3c42002c21b096a0b2410b8ff1287a086c02c83cb03b25d840d283a307260b1c09680df0a3a12e46ee973b1dc63bf47008f2d085e067c717953f00090e4e0ec8217081a086c7f8957b2b0a0e4c09e9688872705fc10d8059074604f40ec957b2ec25d34107839306590e8e10d852500b10b2608183ae8437076410b83a318320fd40ec8217074630641968327043601641e582c90ba650ec1ed43a3871e01640ec854702120cb210dc05907461dbc10b81d90436103660c83f586f20c9a10dc05907461dbc02c83cb03b255ec10b8c1907ea076419382c90cd2086c02a43f583b2085c60c811506590f8639287668747085c0de83e703b255ec31a83cb2ec21e0ca1e92bf074611f4a2c43a38cd20f841d1838e87c312bc171805487b7045402a406f80de54fcaf8802082d315844b6405983b20164382816906590f6680c891b0f920f6c9538abf07b22a521edcaad151e0f663b985612b6d00167308e011e923a947af80e500090f462ac8acc80b350f40ec957b042e56147f886050c6201641ec80df02d20ebc1c7811f1dd23c5c7b88e671ede) (ReplayFast.packedGroup 6 0xfcc26e83a91369147e2ce82ce860b023469142cf801a00bca4984b1059e142418242cf8d7217fca49962f0b6a00348178559096200cc64688fb05de1c6c3bc802f0b86161c24d82cf269a39f46d54305a05e170a006c5950af2165c242800d02a105ee3a195590b261464a1d84a10e8657bc1d8817b0a3e037c182847c82f7121c0bd80de8b8314648d495cd073a2a64a2990252c6916be33b9431066223146a68a350c2e53bca6184030e0234a41ce89f502b2119c12b95ec88ab15dc22a411d945e15dc7c7811d13f915a633b8a35260a3e3c52f84011405157633b802f0ac629ec2ba8d63145a0cd430245519442298cacc8a3887d3151c1f4820e89f308fc7f792ed06e113d657a8457147513962b793da899f22a448a86e2897715a401744ad87fa209a255c48329151296094938a8647180c0af81a285670acc52a858b14890b9616d927085371c643088614833f33448ad40b58cee1dd439686130d321c6c300902b190e2d8c1729311064624740cf85af016a0bdc14d84c71a7511fe46888c52a2653ac0b782572331115e5a4891b066a4a54849885688a70dd4004406f8b2601ba217c42f066628ea217c42f0b81062e2cd818a8833023c80143d9a06a1f243714233846647721ddc3a5191a4a942458a8086d74a9427943018afe11e2173c7c91f1e281a170c1cf07190a86549856114e90a763b783e721b10a66ac6813f853217e46a9834317b20c0409f41e583ca0eec106429986d6235209fc08f05260dac9a982e105ce079401093c116fa0f6420c408f86c2023a006c13f001a4912047d639005e023c3a5847f13ee114c14c87470e7e1d2438286f5053a14246028361068615d48e2832726a62ff459e81e50542115a14ec74b13ee0a643a5873f0e521c141b083430652040c0198a51148e1a1438b8587053911fe382843488a71d243a5873f06c239f4109419985b63e3a047c47f05321d2c3a3873f0e921c141b084350686471419393530652038c0cc81e5020603e473e8115011d0d3e1c5936d1bb5023e01086f501064284aef8e9108a6023c62d834f1b1a2432245c50902d23b3a23fc47f0f5e0a643a587470e7e1d243828343238a038c0bf91f10962142473e8f3b1cbe0ae4770447fa6ca1d1c39f8705068610d48e2856b0962168c28a8bed0705115e0418bf485431a1c150443586c248f220ac6130cee568c5e5817911a24d0c48185af18350e960b48ab885331c141b0923d0e9227f439f82990e961d2454383a5093e2e5a1d2ca2f05de0cbe1438b4c85331d242e141f392123df448888c511a23534262869b0cee418480c8585216a2984307930b0faa241c20186c1281a08a49739424838b47443768911279255fa0dec5890abe350a090c7170e6e474c191931105ca2d8c17880ef0b5e1baa08fc59308fd04761a5808d0096122c1d2411b890a1b6c2c185da81a30cbc9b4832b065219940f282930e99008e09e800d8282008c08e800d02fe016629380468047046c084811f023a013400684b927ce0a640118b0727d637744c091b10cb2313c6228c3f2e2e1542011c17f245a39f2006c11d06a612e4026837901c2046c08f8109001a0344843926d2ad64bb46ee859f082a0014090852700a212b40e2860d004606f42728cc913ee01640f9867309ea10d42338249094a2b6422b855c894b2fdc58c44578abe2b645894249961e2c542af84f883e712ac25289810c4107169768783041e4b240cc816b03890486026845d041e2d42006c379009a04841b281f3001a08ac7aa400d803a1dfc084811f0236038402684b908ae11e414c84352a121cfc8b884bb095a1b3c22584cf003200346c6896f0491115e00e974d1e8a29d20f9c121023e2c22090c109023e4f6c09083710446042408d8379009a37742cf800900323c5473f8e0503e6018422b44158b3e377408f811b097214ac9f391b105324adc4c08c4f176a5bbc78a41218212047c08d80e106f2013425c82ab160e178400c80091bba167ca5f8f151cfe39947a68f6d1c0a06ac07380ad03e610549e98ff90fc20f0442681210a5519662098f548433196433682188cb7030c1f280468ca70fa4028464f8ed613fc3b3439fa2ee0e7a074d17701d105368bb814c834745dc0d141dba2ee076a320d1770c9d0bee8bb82fa849345dc1244639a2ee2b6a31ad17717cd153e8bb854e84f345dc13c4633a2ee2f92317d1771765189e8bb8b168c4b45dc3f94621a2ee2c02043d177010d01de8bb80768c3345dc59040cba2ee032a305d1772e7518168bb90ea8c0745dc58d45ffa2ee58622ecd1771d25174e8bb91208b9b45dc4b245cba2ee258a2e4d17716e1171e8bb8b888b8b45dc59b45c3a2ee2a222e0d177186d16d68bb8a968b6745dc56145aba2ee2d122d4d17714cd168e8bb8ab48b2345dc5c84571a2ee2dda2b5d177157515968bb8b948abb45dc5914559a2ee28f22a9d17715c515468bb8c588a6b45dc5ae4531a2ee29e228bd17715a114568bb8a0a89f345dc58f44f5a2ee1a52279d177155913c68bb8b8089d71cdc954422d845a38f45078a1d02b627ca0d4d177035113a68bb8a13144e2844507926114490fde8bb83f6801f003c20780e0845f48d40ba822f04d9139e51f8339141913868bb8ed2886345dc21844d9a2ee2a5c5478a9314620b5454a42b1a2ee))) (q (ReplayFast.packedGroup 6 0x405c83830a52050417040b9851a003427585b280cf000400685b3060605fc198851d0b861cd4033828507d2083c070860d05ba06dc05c92a9070502e60b78001060614742e1825f0ad600342d9818f0b46241c467891d29e200bc23e82e080cf0004181851d01c24d5a01ec5850bc60e7a000c00d0b66019c2d1873300020d4c05c803d0ede151c27980bf0b5218cc1ab803304be4a8c2b5967f02de06148168149119e161448e9060817f00f40008353042500f61818001001a16cc01983570b52037c1ad838301720d4c03380bf007a0d0c9a940bf930e1d0c37e87110ece14041ee81cf0d9102e60008067001a16cc2e180b9005e162c05f830301c600cc1ab835b0b520e0c06991c520b60654b75859f0a960fba069c001001a16cc05f830301a502fe913800106a605fc00680d30b6502e6000835300ce02e42ac80bf07660e3414e96ac81a700cc1ab83430b5102fe05f84710ad601343b7860d0a8e00041a980670b4600342d9835706b616a41c181df18be1454a6c816f120e233427988bf21e502e6183814108e65ab2000c0b900021204061400181a62d5c01980670b4600bc2ac947d001a16cc3998777256a170c2c5962d123a00042da849b01f7354427940018ade4ed4089800081a702e400685b300ce168c399860d0c5a0f741f3856b244e030c01790192056247c21888c5263e14c4392919307e615b499d40c382825ab205cc0b9017f489c01940b98ab2019c2d180b92232170c00685b30e66511c061962d123a1ddc14380bf0b6a126c66584f2817f02e488c85c3001a16cc03385a30ede511c061962d2a861bfc306891f11a20aac34f968d08621ccc2fb83a902de246c7c888c51a9a3e5c01780d3017e03ec2b5931f0a62208428a90f309e503ee13684f31916145205fcf970d6e003422580fb20620c6c0b695e5017d03ee08483da81a73e5c1fe86b7055619ac8b38fb301c64bdc41986cd0bd1030e2e1800d0b66162c25d839e81730aac00685b300ce168c17480470ab20a1c05c860d241a0e0c06180fb123a211406940fb801a16cc03385a30d3e1ccc80c87ad0ad60e4406f84c10ba5030e0e7860d001a16cc03385a30e66170c06190190ad61aa412740c3801a16cc34f891f123623447c8968d02de026c13580c281731564143804705d20aac00685b300ce168c39980b90ad6406448e891b108a3e449ea816f086209ac0e7809b018705b405fc515017b4c742d440b9808e12241e240678e820f842ac8741001a16cc3bb860d0c4618a42b584f30cea1c8403385f900661cdc14380b92032247c48e8d4d118a332c64585ef093214540ac954306821e0c2b5860d001a16cc0238313037e0a5ca31821708ea02fc06185312d5a4c7c01740b98ab2019c2fc8033050e13cc314862b0c1a00342d9835306b60e0c35880bd05d2011c0e790152e3e02e4163838b0a2a0cc462840bd80ce17e4019800d0b660d6c1c1834308b1019e91385590b520a2427987210c4615ac33a86290c1a1d0400685b30eee00cc39b835713c2145480c891f123a353441e8ccb0bde17b424c8159073a550c17481bf003a086419882a4803b1c9426187070252049c11d400da45a0074468800d0ad60a641c1803300ce02f42d195a3209a12c205ed1c700cf00cc033802f003a2314006856b05320e0c34e80bd01f61ab46d4859b0b3a12c42da85c30e6214243bc849b09e619d430b88670d820a1414682fb086a16a207dc0bd00660074468800d0ad60a641c185a32b4647ec25840bd80660074468800d0ad60a641c180bd0b46529427940bd801a0a6400d800905f61ec41b0834b059e0064006829900120bec1c185a9039a1dec00e856b0d3a02f429883ed2ac613ca05ec77f07e6075ca4d8443027d007600e802f00cf003405e856a803b03ec2d4800d0ad60074235853107e6119c42d82990706019c0198979027f15fc8e1827880cf00342b586b30b42240c3a5806706ca55342ce96d70b8612c49a884f2803b240c14c800d003a161410f813f077600ca23cc16f208210c21ddc00d06c24cfc96c83bb0961087e00e858510b6087c2da858709ae170a1ddc6252a06156210fc585290e16a42c28299070600cc89888ca803b00742d480fb92060a64006856b027e00cc2ac83610d6650146d483ba803b58bc2da91430b86126c006856b003a087c3bd830b10b60a641c1869d0afe156414480fb09ba03c423c851504f219ec4bc86c30066239491384b10e3648ec26a44dd90b60a641c1828909361dec452800d0ad61a7446593670066190c32692270d8612c4472871b292d03ee14c800d04ae0bec1a580fa89af1d24800421fac5e16d414c8383039a168445d88a5001a15ac34e85310c1619e444190fd043e16dc2dd80ab04ba5b6c0768fec89ab13542d142cf8b3616d214cd157053214c4006856b0b860d9cb1c802f1f8a12c4959962f0b690a668af829922ae170a14cc2990b6a0b3c3818ade859f0a642b985b485331314017800d0ad614b43bc849b0ab20b3c279829900661cf447788fd16ca0eea167c2cf0b51122ea8c85a2859f1564144849b0ef21314017800d0ad63f14258848b0e5e219c279400d8d7217fc28f85c300661cf420c85a9051a58bc2da849b001a0b3c2c28779005e1dfc11584b10a1213cc2ee871909ae237429888950d16) (q (ReplayFast.packedGroup 6 0x49fc52241479d3638ec74582b31d5104a61ba837d009a00bc08dc2dd036604a408d412f9d163a8c35a8eaa82374e1422482d080d300bc256837d06ea013408d812f00d2044c79f851b05c20d0c131412f809a10fa08dc04d077e10fa089c7711579036e2c282c91bb9031e5578ce51419025e0a080db018e0f94023852b2286036c29080c707ca3f241bc84ff00a20dfc0898507008e12dc2958019012e111c6ed84672496562c50f8a110e7600bc513838314321a7c2af85890055044e00c81bb0a42249c3648148812f13fca3a800906fe06ec0cd80c702260fdc06f92071bb6287c97f965903de284415c80971c2d044e1bf81bb09fe031c7a08f371f9e3b042fa81ef028e05f471293a3240e2fac13c40db804605c40a8837f022601341bc8507027a046c0da83070032036c8a180090db62884391913507ee15d406f81692eba0ae45a38b25167e2d042d5872b0e3606f206dc1b503760dfc36d812f1bb60d3c9d192071f2a50145f58d8d07ee189c31c86030e46092406d415182a205c609e851b096d05b604e849282a304f41bf804d06f2046c0dd81b5124e1b2400c814998fa09e208dc4db0611044e0e1813d0ca5036e2c4879e817300342d940b1816202fc38b80b1017215848ac89092052050475385a1090a175c7b085850b2602cc87e9155174a038473140c581aa050406286a914f61cac24286db04ce533c306850713f629c41fa8a2c81ab05040a840c58162054405f40b1818a168435c822b0af2050412f80631d4e04d44078837016214941c840b19d4e0024058838f071a3c4c1a181ab21760dc205fcac1017e2a1c24280d5070e12ca06ac0b90af21634157856114ee419c5e2860d15fa2aaa05cc0b9017e12147cb8a7d0e5e0e1c4ff81410af2046c133860d1462141c1fa8a8e81a70eac2ed40cf866e4b4205fc4850af2580205ecf970b6902e6af38a94811312c42d985150ab21cac2df40679456297c67289f8809716cc351804b0a2a003400084b1070600cc004825904b613841a1801903de019c177855880cf00cc006800109c20e0c2d9835b09621cac80b891d107a0d0c0338141005e00642e585cd0c821cac80b891d107a057c70c850f0a221bdc43182a70679019e00084b1071e0ba42ac871b054d012e0258383001a16cc019835b0002138428a81c909621cac3bb85cb0b9a095c13f804d0ab21c6c1778287108e05c40338377202e38647458d67123e2474076882f108a22cc478823517461d6426480cf014a0f54a92406786860166184817e80970e0c00685b300660d6c000851509621cac2b582fb203219ec004891f123a013446288b30d86119c2ac82ef191a141cb56802f2d8e0ddc06d4001801a16cc02c835300ce000428a804b0ad61a6c33d801904f217e41af803307060bec39b935d039200245b1891f06ee0134306882f02262ea2025c0010a2a019c2ac80d300b20d4c00685b304be00cc39b804b07061a8c0e480b90f5a247c0448fbb02de43dc21840b9801a0dc42d985850592174a044c0010a2a01642ac804b0706072400685b30d46097c1b88063011207d427985dd220e14c489280998aea16d2044c4f300ce35f44148d4d0002145402c855900960e0c0e4800d0b661a8c3bb8c8b0d023e1c0ff860d11b2102483385308097097c01982870d7214541a9800d0b66172c2e6822306be16a406584f303965274ac8815b0d02216c42c8d4d105220f47c391232bf2360c1e781ad05da0992000c0010a3a012c031868d21da168c044825f01a600bc02c85c3013256742984099801a16cc1a9858b2c5a246c81a91690b6a0ff42168b4e8097019c069802f00b20d4c0008507001a16cc2b5869b013202e42e187350b1653c448f891b118a40d4025853108d617c48b496af2872095c2da855b025e1c943c084a307fa4ff408182c08097000403385270095026600080d3001a15ac0f48559005e01641a985070b66088c1b1826900660024143935d123e24744628845240214c498f846b035a026428e85c281331cdc2c594390132206c06a82bc80cf15640698059000214741a585c3066200342d9851500ce097c0198287017a0d7c2d484f3293a1c849a48858817b097c006913a80cf14540178353001a16cc2b594f108a6246c17d8f9106be02f202cc00100ce01643b2821280b300342d9805907061a8c05f80670bf202e42e180330e6e034c017858b0f5a247c462814904ae018c2b58f3f0be2167c11985308293019c02c80bf000205242b587230012084c17d83070cb60d041c94149a56e1b6c1098489008d016602c8066817f019c2fc8033001a16cc1ad838300b3000405f8059042502fe138809b02d902e628e800080cf000428e80d3005e02fc1c1800101721d9417485a900ce00cc146800d0b660d5c39b85c30b16230c48e884527aa044e0b78bd30861034e2928000817f02e42ac80010ebe1d8c2d480670066034c05f851481a7034c00080b90eca16a400685b300ce00cc1ab822f04d2022c2b5865b0e45034e05c855900021d7c3b187650b5200342d9806700660d5c1be80bf0a2a05d42b5872307ca011c04d9232817f00342d9835710d213ca05cc5a9001a16cc033803306ae00040bf83310a3a170c05c802f0b160b3428a949d2666425c2b589232c5a1fe42d140b98b52019c019817f0662) (ReplayFast.packedGroup 6 0xf040038d3701ca0bf43a9837101c2117c21290410c610396429889f1a6e0dc407082d308be13142078ec9097e144c2d88eca800f03ac012829f05f2212c40a815d250e001c9dd80a50156385c1888de0805b07a402b83750032013468f8e83053e069c01680e505560b4c16b82d91d0a1bbc9438ea3102a03bc07e40e584d2006c1b8402d80ae013474181a706ea006414f802504fa09ec134827703d2006c1bb835304ae38ec01680e701ca0aac57782b5047257740a288df02ba205440b884b10c60bfc19f833b02be2f8c59c8bbb0d3a19dc028901107821f343e888eb0875039602b804d1c76039c74181a706ea006414f81e905f2212442587f5102a057400894f281bb384cb6c8dde81af0be4424884b0fea20540ae9287002253cc72140bb9bbe0814763407f9c7e4e2473540619d0638fc70984ef1cd5015e1bb804d1d16039402b8de9062238740528131101230444c781111cdd015e1bb804d1d160394055837500323fac40589ab00ae07a4076837700c2037c727406186ee013474580e51fd62024400801b00c20aac03f8e1d01761f94121836d013e39bc185805d2b8d01fe1bb804d1d16039462e406186ee0dd400c804d1d1602ac0728feb101626ac02b81f71d6e06e440487f500c2168403d801b01ae03745f7800b098a39bc03f83db022a11241f140ed86ba09e2030c377009a3a2c05580e502762024608807b06ea00bc2bc812d0fca0182072cd6b01da5d7c2aa8f0e80c34fe470e4057a73601f4737805f0fca3872027cdbf009e481c05d838a809f015c027806128d60e2a030d3a301ca39546f88e751d323c6c0558061019a301c404880b100226ac07b939d06660cdc2ac40e580d258e482792d92432003401789bd074a00a4398818b280a039420a86131432169450b40e59cf6287a034c0d90341015e02780571d524e8c1558c4301ca38dc6e580ab025a01a4405813101da12d472e4069935601a49ce40e585564e8c0728dcf1be21b2c18780cd0fee4e2440180a101ee03e602e809e81cb039415580ab1fd6202440587f51356035c005807d00d307a413c4057a2f25442027c04f2a2203841fe856f21b5013e06f93a301c204b400784b50af20b147f38447005e0e1410a883504f100d65348a3f141a1c7c067400380ae03e41a18069006a09cc03180030b0a0cc4027859108d228ea027c27304fa018c2c2804f159e0d6427a404f80c609cc12b96371476013c5bf405780d21cac07c8343006a09cc13e80570006161412b833100ee265c1c189f3009e287207cc34300d200d400183310b0a018c13e827314261a8c03cc9f914ca56042d440698686015c01a806304fa02e431a825714d228340348aae809f1c7407c403580ae000c2c28331006a0e9400080790236013c09188e30f9243e4557412380ae2adc88e80010cee095cb5e86c0809f00d41d280010662000c2c28057005e01e408d867706fa095c0918911121223147be8d29009e42143068a830a3a1dba091c001066243e48358a3482372ac455e908512361f2487c8aa880f300d41d2800100f219dc044c67d155101e61a58079006a0e94000802f0006161412b83310112046c09190f90686297a091c911121223147be8d29209653c4306924b14b217e4522411b8686298a044c035074a00041bd833100f200d41d280010f4e0c2c2f9802f0006161412b87912b4a244448488c51efa3ec494a811b1a5253c430695d324964b34044411b9472281c55480f982b607ea044c6c529e2291203cc035074a000402b8257155e1c7403c85f914d20d2c0348a0c80f30cc40008aaf21f224247d88a5500f20d041348a6912f213a203cc25700f20d0c5344079941a0004557871d00d31f5c0fd403580ae00bc3a9834b068600d47258d391d7213840428717037a295451f8557065d00d6001875306860d2c02b858504ae00d405c85150b5215ac33d80891f560e0c48f88c529d6122c694403580060d0c1a58057005e161412b83310e2e01a403c8abd141a29a433b9627039624444878829116607f401a869d144e4b34828860d214e2a2a01ac7172c4e2444462882f204217c430693fb259a25c401a8a2680f30cc412b80030b0a015c1a580690e2e1cac6758003068600bc02683310aa209bc1388f73283a110c25240698e2e01a45588abd140e1cb434f935480d3447433b8b4b28622ada02bd1430662095c1ba909d00ae1e8c05c800306fa00bc1a58079023601a491680f8823728e45a58a3681f31cbc01785090f4602e438b833101f21d6c78788fd1d0e0b9a07cc7531d1e0bbc5a58a4c80f31e8c05c909d009a513c85790d72ab63f1c2cd807909ee03e203cca45148e27dc514855f0331015e02b82731f8a0e9202bc375213a095c198805700c6556c20c8a2314a22acc6c28a6480af0e941ba909d00060df402680571d0e01e41b78fc7088901e61e593d680af015c3b7400386ea1ee40014069950a2d2c5414003809a0dd41be8069005e000c139827d00f23cfc0ed80e1023501e68bc9532800701a4070802f00d20df41ba804d04ae0cc40948147000654cc03c85e08007048c0198a4f14aa29140a486770e6a0adc0014079866254cc1d085ad0b4e052409980f90472090403c80b90b16170a03cc3fd0f02095c19880790d2e4dcc3388203085610ca0a4c03314aa))))) (q (q (q (ReplayFast.packedGroup 6 0x39a4066939b082e53ca01dc03b1ba25a3c9c496091bc100ee603880b135603e403e402d800e009410481e9009a015c76a8e3b1b9a02ac098880b135601f49ce805f1c721f947044025a252001a008c2ab02962bba003c375000e0064076804d00220ddc1ba801b00ae001c01d8045009200b46ec80c107820094052804d00220dd402b80191d060a7c5144025809a00441bb83750036015c003803b008a01240168dd9018200fc1e080191d060a7c01280e300a20704755812f079213b474f402d9d06069c00c829f03ee01fc42582f905fe0aac016830b064500ee1ba8019000e03b402b8375003201340088e83053e001c00d837706a6095c01d855315ca2b54016873706160c8c02e806315c219dc5b1860d0ede006c1bb804d06e209c4137823f09b6038c577403b80ae01340088e8306ea006414f855900760dd400c804d00223a0c0fb8dd900ae0a7c68f800706ee0c4470880a91d4209e41af80df01922bbc514403b86ea00640268011000e006c1bb803b03460dc411f8070807701340088e8306ea00640fb8dd90182015c14f800700360ddc1a9825706be0c4401d81271d4e0bcc03080a1173a2f3c5eb8561177610e421e95ab01c602966998aee81430064741829f03d6069c0fb8dd9024e3a9c3c581f9004a347468c80a1014a1cdc50790491f062474299852f11e20ab47dd40a5a776037c76a40a197322cac3519049123e20bc118816f00e3037c57740618abe28c2008c07100ae00440d3837500320a7c01280eb00c224bc83840618782015c1ba801900220a7c03880bb034e03ac00381311016203440a8861109a0be417f81370e621d4c1e0805706ea006414f801b06a6095c0e7806106160cec06f80a101650186301832315ae2e9c0fc806081431d4c15a81610c3a51fc73340718176015c1ba801900220a7c003801b06ee028405580a50fca090c1b68311013e13e41858783271e01c4213844b28b6111c226832d075e38147038e790c0e083c1e8878d0b01032621081b304721d84afd40a5800e0dd400c8279009a17f4003971d0842029405080bb00ae0dd400c8011053e006c1bb835f01be516c7048e35019213e47058e17015e1e7496587fc8193337419287612b5628a469980ae8177015c008837500320a7c003801b06c60d7403b407f902a26ac14f81f71fba01f2008c00706ea0064076807f1d5e015c00883750032037c71f82b500660ce4514407f80ae03ac0038375036608fcb85807f25da1f9470980bb2bf631746ef40bb86ea08fc0b7801100ae006400d835300c602ec51d8339096102ee12b80b38aae02cc1778339006502ce5078c130d4602ca03fc375047e05bc008805701d6001c00c801b06a6095c30181a30e6e01fc031842f0646284c3519539016707247fb407f836605bc12b8c3b2bf60a0c7098ddf0192017c0f68ec72d8240147dd405d8c3228ea008c0110616001c1ba804184f20062008c00700ae0044757804113ee0ad406f8e3e8083001c1ba80ed003100460038375003203b41bb81b306ea08fc69b805701d6001c02689f72e16065c0a9801100ba4bb43f280dd00810176b668ad680230ddc3a086ef2a85001e02b837500360ddc026825703d209dc13e800706160d74008803b005a010407580a500ba01fc06e84f880ff0294075803b06a61ed475780df1c7e0ad47268033149e295449990710e5619dc030c61f16c5017600c8025053e069c19d8863109a205c37b82ff01ee058c94383c10ea618740a2863b2bba3ba2020c0191c260a7c19d8863102e03dc94381452bba385a016c0191d060a7c19d8863102e03dc94381452bba3a12008c00703b20ddc1ae8783061609ec13481e900ae0dd400c801b009a1f9404f8311065a13e402e86fd0e221ed40088041005a0a7c19d8863100e213440b82f9250e2bbc0558de0805b3a0c0558dde802300440168e8301d64fd2016c29f0676218c43288170fc64a1c03e8de0802326ac430807d06760a7c6ef400780220c4403f805706ea006c134802d000e004403080eb03d20ddc0268131034e006414f880b101a26ac40a884d01ee3f7494382f9028a01f46f082ab2bb901fe0088007005a09dc00d804d015601fc9c784470fca112c22485e11c0a19a427e8ddc80ff0c4400840619a6e018405980ab017501863f280e500fd00460038057005a03ac13d827703d20dd400c804d01ae0aac0088e1300c20376052811102621f7c06e4011807603ac012829f034e0be4424884b10a21fd440a805101ee0f0400887d3014a53cc70440d78076001c02b802d01d607a41ba801906ee039c3da80ef004a0a7c06b80af014a41c41e081be81df03ac71f8eaf1c260ad45f440e784d2001c016827703d2015c1ba8019009a5c2c0cb814501ce2024405880d182226ac40a8d8f01ee384c05280dd01de044403040f7853e069c0ae40ef800e015c01680eb04f609dc0f483750032006c1bb804d0222049c028813917e203bc07b82eb05e228ea07bcc031c2639aca508ec681df00641f3844907be37fc02a85a11806109476490cd1d85039e02b80eb04fa09ec13b801b06ea013409881352e7a5c742d0808d024e125c224813900a9001e00d8269000e03961558370800f09a400d800705ae0dc2003c0570f6a00b4075827d04f609a413b81e906ea006400d837700a2) (ReplayFast.packedGroup 6 0x1f6183807f00de01145c6828321121004513807d0705021e09e80970ece0884a93407f86861df4001838b02fe04f422e80970c6e092c20995e128fa0c9c1cd806080fb28641a68a1480df0114037807d010e01fc044858506e502260388b66810f0114037807d00fe16141b9898b1312172484d8b6b16561c7c0a0803b0dd22cfc2f28b6f016a526203fc58904ea24a41c184c50846426c50a817b143e1584236816880fb0094513406f804a289c012806f144e163450b406f9432285c031c58b2a0a00ba00fc045004a018c2c2806f03b242247d2923d068e4cac20080f101fe1c14030801f010e01f4a8b891b206a1f2403f87732b6d01fe2b885c90f0e14d203ec56517262de45c58b5f0cee1c5c34c8613033d01be022816900c61614012806f0d363eac48e88b3068605fc174807d0b8a1c6c2ba8c0f2a16167c306924b0b8d01f62c2804502d23eac48d87c9123a22cc395869b004a1c5cadb8c0f2a16156c30682f30b3e00bc92581bd16d501be012807c80c70d240128063052648f4037807d868603a400c406f808a00941a48063052648f40b4802f00e23eac48d87c900de2b2c2e48f8f165501c62c48a1880df0094022869b0692018c149923d005e01bc2c885171f560d0c48f8019298613c2037c55f069a3db4636857f16b5018e0178045144e0e0c0318f3f2c9617942af8c6c80c716240424061852e008202fc6790f7901762e7864e8017002c1d240598c5e02e202bc00321d9013e001848c809303c41804045809e01142b5877500b201243d19639228658ec2659145264e368c1a98a8514c6293c3948ab11572126c14685df0e2e015ca7e88db039a1a8442c890f11b20c7c29b878e80b302242b5404980ba2af40278049087a2a1439a856b15521c7423d805914c605040618343074e141c291800f1572150c1749203175901762b5805914c650f4503849f1471012602c8a63157a013c022852d0ad60a8402e85f9287a2ae45038a390e2e475c19c9283150a244448784a10b26426c3a888d111660124558405d808a14b42b582a114ea01645318abd009e293c02e8ab90e2e475c4b68a851442164c29c405d80b2298c02785250282030c1a184870902011c0074059957a013c022856b00b210f45548a850bba19f424d8735160a28e202cc30b157a013c022852d0ad629d402c8d39149e2bac0bd8737159a487202cc0450a5a15ac150804f231e2ae48eb8a850a32047a02bc04f1442457c55e40558b1248141ec8909123640a429f87a4809f013c022852d00aa044ca028365009e01142968055022650142c282e315621d242b591e306c228841a88a6280ab15ac022802f00ae0f6448d855f009e01543c989092052016455e8095210a228c1a98ab101e2017457590511fa50176027834301a1016602c961b14c501662b58045099e425ca02836506ce293c4bc8a2080af00bc02780591212015c55e856b2c36298c19a8a3880b301142b594a31551015e198856b008a157c8148f7d1146025484280f1061e0d4c55880d114c501565cd856a809f01142b58a85005e0164542802f00aa298c2b5804500ae2ae40278a3880af00bc02a8a630ad601142af91fb1f8a0d4c5109495147101560178a8500aa15ac022805700b32af45cd8ffc80ab15ac3418055080229d202bc56b008a157c5c68ab90ee628e416d878e80ab2efc2b5404f8abe0cd41724045808a58bc5494045808a15d4549404594c62af42b5804524c228e2022c0452c8a2a4a024c667155101165498a4f1f2e1c9c2b58a8514722af438f87352ada139453180f105120cd46aa80cf1442009c503404181e2033a007c00f071d00fe487920480770d74037402786c60d2c1348027011500b62c784e4804f042c1c54025811e0d848fc401b81e21392008c677005e56dc3c8855f0a9d002e05f84b0800709fc026800b0006160c1d596ac801704dc005827d00c6003c748926f0081003e003817e801704dc00583bf000e0a0413f8273001e00443548483076212aca3096f9233e51942cc88230e0a0c9c0834011a0720ec425585990d52120c06f94612df2467c926889c801f09cca35400b801609cc007946b0785003e026800b000e09fc031800f0b0609cc2728ddd0b3e013c1e1400faab60162005c27f0502001c007800b00a1003e09b8483001e15e40268181001e15bc2bc859e801f09fc003804d026e002c069805480171a9c10d817e800f002c070802506ba001c1ba8019001e082413c400f804a002c16c82d306ba0d8c003801100ae0dd400c801b06a6013412b8279035209f40df83c1001e00b40139237074900b649783351275009e3958027147224b45158a0f0cee05cc5b18a370c1a0ed43044027866a298c9848a5e801f172c2ac85cd000216a425883830ad60bdc17a872b039a1a8c80c891f123620bc7c8928b22ba024407885fd001e41c468f402581be002a008c23f05ae06c2005c02d000e0094104826903d2013402b8ed506ee00442fe800b1bb210dc708400b841207a4603880900163724a2282ab056a06c46f0400b901626ac40487f500fa002c02f94f3055606c40574011800e00941058209002200ec055938f197a009a01dc007004a082402680112e5208041058d1f0f2e3a82008c7e5005a001c012820904f609a40f4805706ee013401d80111bb2)) (q (ReplayFast.packedGroup 6 0x19fc4789125050a0c542d4926b23120e0c6428514805b004c07885c301720004258872b001a17342e5840509e61c6402787a5123e24744628891116600b499c861726a219d4286850b0eb22654694810d282900b600980f1206216d42e1800109620034022802f0b3e3c8c1d480b28027170c00084b1001a016448f891d123620bc81a8033005a16d41cf937b26ce319c32886490c9a0fb41f8864101721ddc00084b10e5616a42da849b1166224400482ab0b9a172c4788291051e1f043e180130fda22b43fd8881009a17cc3a780730c1a4b3403683830c6605bc1188237014e024a039c7590eae53cc271404d8a6202e400084b10b46013430a8566809b000430680bb0097000c05f402d8ab200242e180590066012c3a785a912363e4448e88b301720004258872b001a1c6c1448b2707064b340c78f730d621834251856f005a1d643ab82e90a0e0d8c05190a100e5012e2d1852d009a012a035c55900c70a24065831c809b000425880b9053613ca019c0092ada170c02c804d00c601d405c85a30d3e246c81a800d0b6a23b49b3855b07da00cc2984063923e018c0418514806700cc03580e3012e021c2cf844f274658f2041d43d0011018e2d188c5000212c400480bb0cf639041c183690d6e11fa026c5c301720034031800906ba002402c891b206a170cab683430b6a1df49a9936707da0134298405981720004258872b001201642d48083210a1e942d186a319b20e0a041c0b90b860034031c063073d016602f805900ea020605c800109621cacab883830616002484285a320ae09e202fc2890ab1016605c800109621cac02c88a9212e0c7432580750f4901662e180b9000212c4395800925520e0c35b805900be0d4c03a90850b461d3c0c78f73077201ca03ac5c3001a02e403a839e80bf02e418c805f0b6a01d62c5839880e73ebc1d6807504a9016605c85c3000212c4395800d009e1ea484287a506a6168c324805926ce16d201ec00d01e200f418b90971246013c02fc0b90002499c258404f8b0a17841cf403d81e20c2c2e180b9000212c43958009001a0d4c319804f259a063c30683f90ab200f438d80590b6a126c20888fb0eb20ba407082ca80b300240c783f9001a00b2027c0f10b8602e400084b10e561ddc00685a30d3e01640278499007a1e9448e84c700b71844279405980021904258404f8b86003405c86d5185e16d4251803c809702f4017403380d61e6a015c91f1a9a12842bf8559098613cc1ce81248013002400080588013156401980090a6200ac025891d1166211400084b100d6000c05c82870e360bbca81860d009e13cc017861119ce168c2e180830142016c0b7807327aa03341ad8382809701ac05c90490f360e0a015c033001a02e401580010962012c8248fab0706161429c839e8097156448e88b306d500ae00493010a6100262ba80090cf202e434d840500661cdc2e685cb0b6a0fb4025802f0c16174c23581d30746017c825802b110a231449083cd083a4c7c3e580ad0fe1012e2da80b9001200cc39b87770096170cacf849b123a03ec2ac404b8096421c05c803307060d6c39b9539123e20bc02580090b2611e4473851506820764976832d2a920a143828711057e168a025c009017200cc39b80f1020616d409585c3009602041c1835b2a72247c468817b0962568c84d85a2810300cc00480f10206012c1a180b90b6a04ac2e18405238a1bf438285190af20202025c5b5017200bc2e98c9b0f0d002600483ed01310026279867f0006101401980b900121954037851500960d4c1ad83830322033495086628097002403785150caa13cc2ee8003017200cc39b8f8307060d7c5b680cc801313cc2ee8003001202e401987370eee003407283830d460d6c02595390682076410e94c1123e4e8c0d888d9044e089470b40458006021c05440238046011203fc07f00890316062804481ab035402240b18162011207cd44f0089000e001804480af015c02240f78d721362077d0d3008901ce039804481db097c02240eb84560112074c18d0089013e027804481cf56bc02240e583ce0112071d1130089037e0b3804481bb195c02240db8d721c5206bc6b902a9034e57f804481a350bc02240cda1520112064c9db0089030e12380448183267c02240bf9862011205dc6b90c4902d65e2804481672cb402240af87fe0112055cd57008902a65e48044814b567402240a1a9da011204fd5f70089025e9638044811f1e84022408b922e0112044c8f90089021e354804481071a94022406f8d1a0112035c68b0089016e36b8044809b00841dc820c8047000c248401f80fa0d0c3be93530046007c7d2926f065605ac511804d000601145088a0f13e64c3c50e404d870a577c06f8e49013e0e0c5088a0f13e60ce4116401f80fa0134012801f00de011407880230aea0d0c211805b00d6055c2788b69069a2d62035c59116de2dfc8f58b5a80b715945b98b5f23d62e0a026c3430046000c1c5402382123e941a1832b00fa050400f877d26a60ca493a86650cba1bf420c813d009a15d43c1805b0b3e036c011808300d633244f9405b86861df49a9832900c21c1493780df00b6021c25c84a8810f0edc280407d868601f491e8089003101f61a1817f0dfa1c1438880870716006403e827b01130e0c507833913e5) (q (ReplayFast.packedGroup 6 0x15d400080130e3e10043058d4301be02bc078923d241e0d4c5de921e804715d400080130e3e00bc3d1858504ea54cc29c80712092246c3e4915b080229b2009c02b002615d451840138056008c50786a300260cc401780010f46157c13a802d15ce50f493789f501e258fa016c0010abe025448d87c9294628d2015c023141e004c01780010f4628ac03b81930056153c2af82750d1e15040248a2c8057000400980230f46064c01780771456283c016802b0ac60404516402d839a1a8c00087750dbe1b8437287892a72247c48d88d91f220fac0f8908c80570004015802d01da28ec609891b0f92474451a402d800220c46438a2f15e228da015c001029a25b48e980a51459008e00987a3005e00040118a37005609e40ea90572402053451680b70ac61a3c518802d23a60302016c321000100ae0098331005e00041af918520b628a4078908b0e6e28c42af8275048a3e1403f877280471a7c009802f0002008c48d87c9005609e49008a2d19da28d2015c013066200bc000905b091e03c433985751462157c13a88a080471a7c0098331005e1e8c84290430816161413a8a2f14623e5401191c5020a2eac030402384f202dc013814c802700bc00080131476008c51a867d0e3a43e4488890911a223147be802d146200ac51595a514520d8c076869b29e228bc0b28a370c1e00e484287d508ce16141d4866a805700bc0098a3b004600ac016c001005e28d487c89091efa1c740098a3b004609d47fe9085145e28dc0459051209628a2015d08b1461008e5078023146a000433b87a714561a8c38e90f916a6358c4888a29145e2314a1e89f51c8218343078b60804700040768a292092246c3e490f91469004e0008013141e1a8c011867d1469004e00980030e56000438b802b0f22008c487869f116628dc01684950d8d00b61b185bc805700043418685145a48044fa40238e56000438b91c10b0a09d48bc8a3080271cac0008717005e19dc00c869b037a33ac6b18a310b0a12b4517400d800229ec25e8a2680134a3450e400180120004011803b0025000601180b9000212c4395802d001a405c1a98009002618cc28c84a10d6e1d44af783b1076e073c015802103c25a2a015c1cf29ae060c04d8050804702e400084b10e5600b40069017004618cc00987a50ba60ff47ca8009094e161401382792aa20062011c0b9005a0004258872b001a1e942e98381202d00362ac800d0b52002400084b1017200ac28a835d0066246c81a891f1a9a004cab6956b1aa6008c2da85d301e2078c01787870a62079427990e90b4500ce004800d0b520a4c48e88b3123e23440098751000212c4019836919b2168ca89816f05be0ba4320950a806700342d4891f118a004c0008009070650f428a8e410c1a492c05d402b801a020c2d4400d92363e4405c830b001a00ac1c186330de61562015c043001a246c7c8891f118a0134017802b0ab200cc8ae402b817200f402685d3123640d42da800d005e1e1c2988043123a22cc48f88c511a20024009800109621cac1a9804f0b4602eca89816f0ab21c6ca85875705d2141c051802a809f00b4009800920ae059433d8514809b246c006803d008601341a985b51f222474459891f118a00b40098001096200240a085590e360a24027831d0c8a072c0b285152076168a027c55901720c2c004830d0196480482b85310b46176423b404d802602e42d084c5000212c42e685cb0ab209842794043801a0c2c48d8f9101720134021863322ba1562021c04d001a0c2c48d8f9100d600241b1891f11a202e400080430961013648f88d1017200042588009039a072c1c1851506c6010e82b809f0b4605bcabe84f2807b0034185891b1f2202e42ac8289164e0e0c01e80430a2a072c031404383aa030201ec91b1f2202e40068009002615641448b2707060004185891f118a5734017803300c6480482b85310b4602ec4ce403380120d8c0168013000202e432281cb02ca145405d9201263e14c2006c0010962003430680132496016c2d1400d801a1774279400d8ab203c448f88d1017200342d1890702de00f41c1804d0b6a03cc07a830b0faa2474459883d005a00240098751098a0004258872b05561ddc2e685cb0e360a242208759093a14f4174804306c60b7c14a870b0d6e019401981d111b219cc33882a903aa09e2026cf95002500f605c891f11a200342d187d5120e24740bb801301e2131405c800109621cac3bb85cd0b963e542da80f501e61564019c8b30e3611043ab849d078e55ba006c0f1123a22cc48f88c5105e00b400980b9000212c43958009001a00f41ac909b1f2a4104925802f0d7a05bc0c390111232029c04892910fda00cc98f80db0a6100ce009909b005e0ef405c800109621cac2e685cb006613cc2878511176e06ac37b403d802600248288382805b004c00480b90d461a7c1c190510b45004e05c800109621cac00487770b86004c078802d0c8e1a8c34f83830b4649ac96685a909e6183438c803d123a22cc853802f1f2e16d424d84410ab100f6006801301e202e4016804f00121a8c1c1926b0b52192c02f8081007900ce004874f01720004258872b01a218343208756805b00b4298801301e2170c006804f24b216d424d84f307da02e400084b10e561e9448e891f01e200243bb85dd0e32) (ReplayFast.packedGroup 6 0x4c38f802f007a1e4c4848f7d005a00cc0219213001227ca019c013003e0084011803d005a000438f8793121e01244fc803314820a1c9a48a5e8067000401992cc8093004c000802f24c2007c0108023007a00b438f879312123ec47be89111a9a0ff457880490816192c0f880628093291402492cc805b008457880210002008c009802d242649840268a1720ae2912026c02f0002008c009802d05121c7c01e879312123ec47be840b0c960ff40f8831c805b0004009871f005e008400f804d005a295a026c01f0002004c38f8023005e00f43c989091efa008431f804394261a8c2058af114b100f6010801f0002004c38f802f01960cd401e802d8f0200048ad89091efa0ff45788a5929e2102c04786a31425008e00f80130002008c01680cb066a0102016c023000200bc2b18021003e004c016804124c2010c5219057142a56644648a770cee03b2021c023020200b2020c1010c0900b601180010ab6007c009871f005a27e430286851f1e459c48889090b0a297c6a68f7d1f0e322c1ce860d0082284c3518b53295a01e40768a4080831614010801f259a290482580b4805b008c01780010ac60084009871f051200b44fd925f019d00b6144800124c21c7c8b390310b0a2dd45df80f108ae118c488841f019e0d4c46281c70c9627dc4f990910191008e00080210be600ac00f80130f46153c52d92610512291c21484631432010c0164021805600040098023009a0084016c9ff1f1e4a345474021805e0004009802d0046007c13c80210ac6013414492610ab61a7c38f804124b203c406789f713f603b48b38a090b0a2efca18404d8002008400f802304f200b4399869f0056004c38f89f914b61814342961f22cd008600f802304f200b4399869f0002004c38f802f0f461e4c4888909105223447be90852086102c2c2802107fa013403480d9009e3e54078805113f2014c3998001010e07cc52f40539426072402983a90bf608a48918a5e80a71194a9f845a80a3000438f82892552033c4f9404f94b2355450b404d805e00b400080130e3e007c01182790f2624247be908500420ff43c085850d3e102c39985df0d6e01343388673009e29644fe8289160a033c24c86e6809f007c011827900423e547cc8119003101361fe80010e3e1e4c4848f7d210a16147d881c703ba078402980f100c6296416180010e3e1e4c4848f7d210a16141fe81dd03c2014c35b904306a651a411e809b009a2904027874314ca411452f404f894e4d1a026c4a707fa1d4499e85052a9e043c25b955107090086017802d0002004c38f801f004609e43c989091efa42142c2891111a2353448787330d3e177c01587a30eea296c4ff82b12a660a249548685039623c450c88d909320fac02681dd03c2013c1db8020809f1a7c399804d03ba00ac009946902da0e747c38a8e809b1adc3a8804d09f6119422d954f2cca0614203404d8d6e0ea41d885fb02de101a011c02d0e661a7c2ef802b003e0004009871f005e1e8c3ba80230a9e296c9308289255252445238a1906a609a40ea80430f262444487890911a223c47be8499210a1614a9986b724661d44126809d02de06140c485fb075213ecb328544808748043054023805a1ccc00f8001002600bc011855b0ac600f419a8289255201043c083fd01ce023c50a404180020cd439985df0e3e19dc6758b050b0a565201ec10114ad008e016801f0002004c64f908512361f2490291d1004500b6015801f0002004c38f802f152229849308289149a00b42c58a831f2a3e64078855b019e484c5028027143d00b6009801f14c20a240158a9100021c7c0178457007a158c53984a3005a47640208a04807b007c009800114c2115c2f39261149a00ac548871f007a28140ea80430e6a2a0c0138f94808700046a180c0807b0004009871f003e298419a802f0f26244c3e5890f11664984526828912aa255c0158a91019e03c401e8d4301da3e545598a83198e142485382f705ea16dc8fe85b8807b000438f8289019e03c439a8f95150500ae00f800100261c7c017855f04ea3ff401582790f260f6448d9085008600f45308a05251a2a9a01ec0010e3e09e43c989111a9a00f49308049259a561a024c60d009241444fe8c8b1501012626989f68087000438f82790f2624446a6803d242627ccae9860d1916287201ec00114b25744019c60d00cd00ae0178013003e09d40158394805b179c9008a72805700042af871f00561e3c4848f7d210a243c4598911118a3ff4198833514b22984ae883bd208218340db8a5f23ca0a7c2a68a6501561a6c1a686c114ae095c182402b8002157c31e86430cfa0154011c33514bd007e0118575002600041a1802b002615d4011802d068600bc00087a30abe09d400f835f210e4614078920f048a01fc75c401f80021c7c7fe855f003e291450b86a30065007e000855f0686007c351803313ee1a1419c88a10a0603c43999547068900ce000956b01e2483c12288a10e5603b43428a08803f28441ae801e805b0d0c000871f005e0aac39b802d0abe09d47fe8f8501e2421c976803d0066285a01ec0010abe1c7c39b835b177e487a019c00113e6575419c869f102100b61a18001005727fc19c8018804700bc011943d0aea291c13a8001080200ac8a88a4280471cdc011802b8682)))) (q (q (ReplayFast.packedGroup 6 0x4c5458509035e2aba009c007001228fc00d81a90002005490289091f6229a4144801900263e540788035063a071c0604015800e002451f801b14d20a2400c802f0002158c53d903101e2040401a40138012001c0068ac1003255e400a400d800e002400d81a914d200640008a3f0e3e0014076962712123ec400680131f2a03c4ab48027144d004e0038009147e006400d81a9001a000453482892a9600d2006c001000a03b438f962712261f2c48888c511a2243c003800914d20a243ba8a8b29fa0034009810114190036392800700122a2c39c800501da1a64017800106061c7c53d800d0aba2674235860d0eda141c07085b705ba1344a8a401b803255b40024019800e002451f8005005e000454c855f003203b4560801b287a2834b2e8aae8037001c0048001003e29ec341801a803f007c00c80a48037006400f806f005e000400480071532157c51f800501da06a490289111a9a006c24d8a8b1582000c55786112342100c1ce815909521524803400d800e0014004802f06a60d8c006401f805e00040048007153200762af8a3f0352481400f8a68803700240038005003203b4560872d005e000454c855f0bbe28fc3ba801b14d206a4220803e8037001c0048005003203b45608a3f000250f45068f8f122235348748aae803300bc0008009000e2a642af85df147e1c7c4b4896b0cee3ac448490290032126c39c825111d24df4582828a8033002400396bd000e0024545802f000228fc54c855f1d62244446280151582243c41e86990cee1c7c0cf86bf14f6119c1f98001000e002451f871f000a1edc09f857f14d22abc8e182890fae0aa200ac02f0002001c0048a3f0d3219dc38f872d2aee184c284819f038a2aba008c3350029001e9168005805e0014008801d0002006438f8025000e47ec532816914a2282414480cf01f23e3c0788a870316094c54a400780320094000835306ce001c50489f313f2588c075400786ce001c1a9802500023e3c4848fb100364c740758451142500660128279147627d40758fc523f6283c00c825d08a500760028025002209e401780010e2e00745148a2b13ea0a3459981cb019e24240788fb1062e25e41a98a0f22ae062c5178253146100760008717005e00440028025003a008452089f705123e3c06780f1280a291439782510316291a010c005002200bc00e802504f200a4010940500450086010800106aa27cc34282110a12501450b402980021c5c0028025002209e45ba802f000a009400891570046000438b890f1166339c4fe928d1501008e0008717005100860008717004a00848ab8023005327e452c8f8f2322339a011c0010e2e2d2447e8ce72c4a27f2010c2ef050e000438b802105de0a1c39880250002284c4fc8f8f121e211460084cd05750076012827900020d4c1b3801d050e0bbc0118b4d13f1008e177828700021c5c010d06524ee216200ec001148227dcab08a108037000451d8a65247e288a008c01b000a009401780010696004400180e90c1a008c8a1962f0032153c00e85870b4a00dc51d401d8002296419a8a2e8023000400d8773000a00bc0b48011121e00742848021005222cc0b492a50f8a540a010c02f003605a400e8509000a00043b98011122223445148a2f146a185c8ab870f141e43fc51b401d800a000400d87730022243c4598169003a28a439893391469004600080252c5e004200ec01b02d200043b98005004a00745208c8d11fa1f247588041002100760008677000a0844014401b800a03ac5c380050e7e0f84002801b06960094017800101d600642a7802123f60de42af80070e7e07a43bf80230056049c1a58023042e2064257801c805700bc9c282670896035c71884371c05008e349808d1c41008639f954280371b64002401380021c7c9a48aae800b00040048a3f0042001452a828700260d0c01a80f11f2a002452a8005000228fc010801306860a1c00d8034802700240108013000100860028575001228fc52a8005069600840008a690352008c53d9201011a289c03496230111008e000871f001200bc341856322b62e844888a27110a23141348c7d042e01bc03d846b155e378c20d85eb0ade3aea010c00914aa00140108a3f005e15d40808a6900d20032010c159001228fc14380010e3e00bc8459201035229ec4f7915a800b00141a58009000200bc52a8a3f1532157c506920b121e20f4002833100420024000802f14aa28fc38f82871532157c9058253151624446a68a3f155e55cc645402195824a14557401f941a0a8c51f4005801228fc52a8001005e0014560801909ce06a42008a7b23ee243c45995030c1a007c9528aae803f000c03780ee800b000400480050027139c00c4005805e00040048a990abe28fc0098a69003e19dc7588911118a100453d846b000a095c00382690d861a7403e400580122a640178001147e157c7588911110a19dc2008a7b08d6107403d88c5105600147f883fb155e00e455b401f8012004c53481d90f062954001806f01ca015c7ef8a27156e05e406981a50f060764001806f01a6030c017800100122a642af819d1dc6045c06e4013801228fc1c48000801300043d180130e3e007c0158021004600242a78a5b05621e4c90989111432353482b92cd13fe18346458a8e8013008c010801f0002) (q (ReplayFast.packedGroup 4 0x14001800102821a6c33b86e9074e16142338481090e491c023891f228245ba004c72b00021c5c0028f9700061a6c33b85a1028200242c290690baa10343c685070a46121c239819b001a1584a6296351d4e31344a289471222243c30f88c5116650ac1e9400d800a05043a980030002021425b800f0a760cc41a18a192b32296a004c00300021d4c1a680f6800700140008003008a001c05880c4800f15e4002c009000e0054557802f0002001400c80ed000e002451f80131532157c75889130f962424814890f11222444462800d156e1abc33b872506061af438f89691516167c24d915311d24df453d83eb0c9211bc00d86bf19ca1bb42338a0d073a118482b8693274654aa00dc2ab0c1a186c98d876d0752141c26f85b7006216e200cc009000e003455b800500261af454c8001147e1c7c0178ac1002a2a2c2d291530c1a29ec5578617009500560038009001a2adc925860d002a06a41ca8009000e003455b8013005e2a64000924b0c1a007400ac02f0002002400380131532157c51f8005287a031a009c009000e003455b8af1000e002400280132ada29a2009c007001228fc144830b001a2adc0028001002603c401a9057144e081c33e8aae8027001c272400d8002001c0048a3f005e006c0d4800d15820054902890f1166) (ReplayFast.packedGroup 3 0x36001800d0b1a567c48f891b0f920014004847b0aee000c34d8001028215a41d3800b05aa16ba006c0050012000408e800500122a040018001122235342be8a2f13fa43cc2bd8a8308aa002a004c0050af20014004800f14d60044006800a80230004004800f000600147cb8397145a0b54538400f8012250449f80050002000c33b8593213605ec539800b0c26003c5218e1f024214e4b84400f800a426c53986130b261a6c0008a2d02821be401d84670022295a004c0051f2e000c00080090016463c392852502f603840068a7d148a15841a68e630b0a1ba42e8814309020174023801722de3c4c1eb9740801b))) (q (ReplayFast.packedGroup 2 0x17047cb8a8b22a62a62004c00314f6003451f8001000a1dd438b80091f2e2a2c54c872f093658d4487814f155d0036002857901620002004c4c5000629ec4b480050b4200047cb909b15321da455b4003800a0024001843d0019000e002800908f63e5c0018001151e05042be83a7146227fc005c57b0015) (q (ReplayFast.packedGroup 1 0x402280048003000c00280090afa28340a08001147e11ec55783a70015002600285790282000c0008a7b147e002438f8ac10e4a1ba41d3858508ce) (ReplayFast.packedGroup 0 0xa050400180010e120012001c0050002001c06a40018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35668 : (runProg 6 (evenMask 217) (s35668,get4 s35668 0) p35668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h74 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s35668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1103,(R (R Z4914 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z5493,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z6878,Z2659,Z2659⟩⟩,⟨⟨(R Z253 u14 14),Z3651,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1228 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2061 103),Z5837,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2760 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3861,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1425 96),Z5136,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2239,Z6294,Z2239,Z2239⟩,⟨(R u121 Z2936 121),(R (R Z7686 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z944,(R Z4189 u90 90),Z944,Z944⟩,⟨(R u96 Z1646 96),(R Z5301 u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z6568 u64 64) u128 128),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3503,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1128,(R (R Z4933 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1954,Z5557,Z1954,Z1954⟩,⟨Z2684,Z6998,Z2684,Z2684⟩⟩,⟨⟨Z334,Z3733,Z334,Z334⟩,⟨Z1303,(R (R Z5039 u15 15) u79 79),Z1303,Z1303⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5962,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2819 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3885,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1474,Z5190,Z1474,Z1474⟩,⟨Z2276,Z6350,Z2276,Z2276⟩,⟨(R u57 Z2955 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4305 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1736 u42 42),(R Z5332 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2454,Z6658,Z2454,Z2454⟩,Z3209⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3570,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1161,(R (R Z4952 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u103 Z2007 103),(R Z5687 u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2723 53),Z7220,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3775,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1368,(R (R Z5055 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6042,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z2881 u64 64),(R (R Z7538 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4075 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1528 96),Z5215,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2318,Z6426,Z2318,Z2318⟩,⟨(R u121 Z3027 121),(R (R Z7796 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z1015 68),Z4508,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,(R Z5386 u90 90),Z1818,Z1818⟩,⟨Z2482,(R (R Z6710 u64 64) u128 128),Z2482,Z2482⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3599,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1192,(R (R Z4974 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u103 Z2027 103),Z5794,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2743 117),Z7287,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),Z3826,(R (R (R Z541 u73 73) u76 76) u79 79),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨Z1390,(R Z5084 u90 90),Z1390,Z1390⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨(R u57 Z2916 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z888,(R (R Z4112 u15 15) u79 79),Z888,Z888⟩,⟨(R u96 Z1583 96),Z5282,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2356,Z6514,Z2356,Z2356⟩,⟨Z3093,(R (R Z7839 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u117 Z1065 117),(R Z4683 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R Z5413 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6817 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,(R (R Z4918 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1931,Z5506,Z1931,Z1931⟩,⟨Z2663,(R (R Z6916 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z268 78),Z3690,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),(R (R Z5027 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2066 103),Z5843,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2781 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z3873,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5163,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2248,Z6310,Z2248,Z2248⟩,⟨(R u121 Z2940 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z954,Z4221,Z954,Z954⟩,⟨(R (R u96 Z1655 96) u128 128),Z5305,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2404,Z6606,Z2404,Z2404⟩,Z3176⟩⟩,⟨⟨⟨Z88,Z3531,Z88,Z88⟩,⟨Z1134,(R (R (R Z4937 u15 15) u79 79) u90 90),Z1134,Z1134⟩,⟨Z1963,(R Z5566 u114 114),Z1963,Z1963⟩,⟨Z2700,(R (R Z7021 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z341 4),Z3741,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u10 10),(R (R (R Z5043 u15 15) u79 79) u114 114),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7487 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R (R Z4053 u15 15) u79 79),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨Z1496,(R Z5196 u90 90),Z1496,Z1496⟩,⟨Z2285,Z6374,Z2285,Z2285⟩,⟨Z2999,Z7760,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z986 4),Z4396,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,(R Z5338 u90 90),Z1765,Z1765⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3581,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1169,(R (R Z4959 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u103 Z2011 103),Z5692,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2728 53),Z7242,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3783,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1373,Z5059,Z1373,Z1373⟩,⟨Z2193,Z6058,Z2193,Z2193⟩,⟨Z2891,(R (R Z7560 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4088 u15 15) u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u78 Z1536 78),Z5226,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2322,(R (R Z6445 u64 64) u128 128),Z2322,Z2322⟩,⟨(R u121 Z3037 121),Z7812,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u53 Z1027 53),Z4616,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),(R (R Z5391 u90 90) u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2489,(R (R Z6730 u64 64) u128 128),Z2489,Z2489⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3613,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2042,Z5801,Z2042,Z2042⟩,⟨(R u117 Z2748 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3830,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨Z2221,Z6206,Z2221,Z2221⟩,⟨(R u57 Z2921 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u90 90) u114 114),(R (R Z4117 u15 15) u79 79),(R (R (R Z914 u66 66) u90 90) u114 114),(R (R (R Z914 u66 66) u90 90) u114 114)⟩,⟨Z1590,(R Z5286 u114 114),Z1590,Z1590⟩,⟨(R u106 Z2375 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3100 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1076,Z4704,Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R Z5417 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6838 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,(R (R Z4922 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1939,Z5527,Z1939,Z1939⟩,⟨Z2668,(R (R Z6945 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨(R u57 Z1254 57),(R (R Z5031 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2072,(R Z5856 u114 114),Z2072,Z2072⟩,⟨(R u117 Z2788 117),Z7448,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z3877,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1452,Z5170,Z1452,Z1452⟩,⟨Z2261,Z6330,Z2261,Z2261⟩,⟨(R u121 Z2944 121),Z7727,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z964,Z4248,Z964,Z964⟩,⟨(R u1 Z1663 1),Z5310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6630,Z2430,Z2430⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3543,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,(R (R (R Z4944 u15 15) u79 79) u90 90),Z1151,Z1151⟩,⟨Z1969,(R Z5574 u114 114),Z1969,Z1969⟩,⟨(R Z2713 u114 114),(R (R Z7033 u64 64) u128 128),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3749,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,(R (R Z5047 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6006,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u117 Z2845 117),Z7509,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4060 u15 15) u79 79) u90 90),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1500,(R Z5203 u90 90),Z1500,Z1500⟩,⟨Z2299,Z6390,Z2299,Z2299⟩,⟨(R u57 Z3003 57),(R (R Z7767 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z999 68),Z4484,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1796 103),(R (R Z5357 u90 90) u114 114),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2467,(R (R Z6686 u64 64) u128 128),Z2467,Z2467⟩,Z3257⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3586,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R (R Z4963 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u103 Z2016 103),(R Z5696 u114 114),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2735 53),Z7254,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3789,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,Z5071,Z1378,Z1378⟩,⟨Z2200,Z6082,Z2200,Z2200⟩,⟨Z2904,(R (R Z7577 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4096 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1546 78),Z5233,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2342,Z6466,Z2342,Z2342⟩,⟨(R u121 Z3041 121),(R (R Z7822 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u53 Z1041 53),Z4636,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),(R (R Z5397 u90 90) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2501 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3635,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1216 96),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2052 u39 39),Z5814,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2752 117),Z7359,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,⟨Z1403,(R Z5109 u114 114),Z1403,Z1403⟩,⟨Z2228,Z6222,Z2228,Z2228⟩,⟨(R u57 Z2928 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z922,(R Z4128 u90 90),Z922,Z922⟩,⟨(R Z1605 u79 79),Z5290,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2382,Z6546,Z2382,Z2382⟩,⟨(R Z3104 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1088,Z4724,Z1088,Z1088⟩,⟨(R u53 Z1891 53),Z5428,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2585,Z6853,Z2585,Z2585⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R (R Z4929 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1945,Z5551,Z1945,Z1945⟩,⟨Z2678,Z6972,Z2678,Z2678⟩⟩,⟨⟨Z310,Z3726,Z310,Z310⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z5035 u15 15) u79 79),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2083,Z5867,Z2083,Z2083⟩,⟨(R u53 Z2807 53),Z7458,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3881,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1470,Z5177,Z1470,Z1470⟩,⟨(R u106 Z2269 106),(R (R Z6345 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2948 57),Z7736,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z969,(R Z4288 u90 90),Z969,Z969⟩,⟨(R u65 Z1700 65),(R Z5319 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),Z6646,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,(R (R (R Z4948 u15 15) u79 79) u90 90),Z1156,Z1156⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨Z2717,(R (R Z7187 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z365 68),Z3760,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,(R (R Z5051 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6022,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z2859,Z7522,Z2859,Z2859⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4065 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1518,(R Z5207 u90 90),Z1518,Z1518⟩,⟨Z2306,Z6402,Z2306,Z2306⟩,⟨(R u57 Z3013 57),(R (R Z7786 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z1008 68),Z4496,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1803 103),(R Z5361 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2477 u64 64),(R (R Z6700 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3593,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1183,(R (R Z4970 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u103 Z2023 103),Z5703,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2739 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3806,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1386,(R Z5076 u90 90),Z1386,Z1386⟩,⟨Z2208,(R (R Z6098 u64 64) u128 128),Z2208,Z2208⟩,⟨(R Z2909 u128 128),Z7602,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z864,(R (R Z4104 u15 15) u79 79),Z864,Z864⟩,⟨Z1568,(R Z5252 u114 114),Z1568,Z1568⟩,⟨Z2347,Z6486,Z2347,Z2347⟩,⟨(R Z3074 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u117 Z1058 117),Z4656,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),(R (R Z5403 u90 90) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2505 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3357⟩⟩,⟨⟨⟨Z225,Z3642,Z225,Z225⟩,⟨Z1221,(R (R Z5000 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u103 Z2057 103),(R Z5826 u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2756 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3854,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1415 u32 32),Z5130,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2235,Z6234,Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z935,Z4179,Z935,Z935⟩,⟨(R u96 Z1638 96),Z5297,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6558,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z1094,(R (R Z4907 u15 15) u79 79),Z1094,Z1094⟩,⟨(R u117 Z1907 117),Z5478,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,(R (R Z6868 u64 64) u128 128),Z2635,Z2635⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1104,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1104,Z1104⟩,⟨(R u117 Z1917 117),(R Z5494 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2660,(R (R Z6880 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z254 u14 14),Z3671,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1231,(R (R Z5024 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u103 Z2062 103),(R Z5838 u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2761 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3862,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1427 96),Z5137,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨(R u121 Z2937 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z945,(R Z4192 u90 90),Z945,Z945⟩,⟨(R u96 Z1649 96),(R Z5302 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u78 Z2394 78),Z6582,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3505,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,(R (R Z4934 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1957,Z5559,Z1957,Z1957⟩,⟨Z2697,(R (R Z7000 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z335 4),Z3735,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R (R Z5040 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5966,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2821 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3886,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1485,Z5192,Z1485,Z1485⟩,⟨(R u106 Z2279 106),Z6354,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2973 121),Z7754,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z980 4),Z4344,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1743 106),(R Z5333 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2455,Z6662,Z2455,Z2455⟩,Z3211⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3574,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1163,(R (R Z4954 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u103 Z2008 103),Z5688,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2724 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3776,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1369,(R (R Z5056 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u106 Z2183 106),Z6046,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2883 u64 64),(R (R Z7545 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4076 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5219,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2319,Z6430,Z2319,Z2319⟩,⟨(R u121 Z3028 121),Z7805,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z1016 68),Z4592,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),(R Z5388 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2484,(R (R Z6712 u64 64) u128 128),Z2484,Z2484⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3601,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1203 u32 32),(R (R Z4975 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2028 103),(R Z5796 u114 114),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2744 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z3827,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1391,(R Z5086 u90 90),Z1391,Z1391⟩,⟨Z2215,Z6182,Z2215,Z2215⟩,⟨(R u57 Z2917 57),Z7627,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z890,(R (R Z4113 u15 15) u79 79),Z890,Z890⟩,⟨(R u96 Z1584 96),Z5283,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2362,Z6518,Z2362,Z2362⟩,⟨Z3094,(R (R Z7841 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4688 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R Z5414 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6823,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1115,(R (R Z4919 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1933,Z5508,Z1933,Z1933⟩,⟨Z2665,(R (R Z6931 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z269 78),Z3691,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1244 57),(R (R Z5028 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,Z5845,Z2067,Z2067⟩,⟨(R u117 Z2782 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3874,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1447,Z5164,Z1447,Z1447⟩,⟨Z2250,Z6318,Z2250,Z2250⟩,⟨(R u121 Z2941 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z956,Z4223,Z956,Z956⟩,⟨(R (R u96 Z1656 96) u128 128),Z5306,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2407,Z6622,Z2407,Z2407⟩,Z3177⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3534,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R (R (R Z4938 u15 15) u79 79) u90 90),Z1135,Z1135⟩,⟨Z1964,Z5568,Z1964,Z1964⟩,⟨Z2701,(R (R Z7026 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u4 Z345 4),Z3743,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1341,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2836 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4056 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1497,(R Z5200 u90 90),Z1497,Z1497⟩,⟨(R Z2293 u76 76),Z6378,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u57 Z3000 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4400 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1787 u39 39),(R Z5339 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2461,Z6677,Z2461,Z2461⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3582,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1176,Z1176⟩,⟨(R u103 Z2012 103),(R Z5693 u114 114),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2729 53),Z7243,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z384,Z3784,Z384,Z384⟩,⟨Z1374,Z5065,Z1374,Z1374⟩,⟨Z2194,Z6062,Z2194,Z2194⟩,⟨Z2895,(R (R Z7563 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4092 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5228,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2325,(R (R Z6446 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u121 Z3038 121),(R (R Z7814 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u53 Z1032 53),Z4624,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),(R Z5393 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2491,Z6761,Z2491,Z2491⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3620,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1211,(R (R Z4993 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2044,(R Z5802 u114 114),Z2044,Z2044⟩,⟨(R u117 Z2749 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3832,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1396,Z5103,Z1396,Z1396⟩,⟨Z2222,Z6210,Z2222,Z2222⟩,⟨(R u57 Z2922 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R (R Z4119 u15 15) u79 79),(R (R (R Z915 u66 66) u90 90) u114 114),(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨Z1592,Z5287,Z1592,Z1592⟩,⟨(R u78 Z2378 78),(R (R Z6532 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3101 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1081,Z4708,Z1081,Z1081⟩,⟨Z1871,Z5422,Z1871,Z1871⟩,⟨Z2576,Z6839,Z2576,Z2576⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,(R (R Z4923 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1941,Z5529,Z1941,Z1941⟩,⟨Z2671,(R (R Z6958 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3721,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1274 121),(R (R Z5032 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2073,(R Z5860 u114 114),Z2073,Z2073⟩,⟨(R u117 Z2789 117),Z7449,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z3878,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1455,Z5171,Z1455,Z1455⟩,⟨(R Z2264 u42 42),Z6334,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2945 121),(R (R Z7729 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z966,(R Z4256 u90 90),Z966,Z966⟩,⟨(R u1 Z1668 1),Z5311,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u103 Z2432 103),Z6634,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1152,(R (R (R Z4945 u15 15) u79 79) u90 90),Z1152,Z1152⟩,⟨Z1971,(R Z5576 u114 114),Z1971,Z1971⟩,⟨(R Z2714 u114 114),(R (R Z7035 u64 64) u128 128),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3756,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,(R (R Z5048 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z6010,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7511 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4061 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1505,(R Z5204 u90 90),Z1505,Z1505⟩,⟨Z2300,Z6394,Z2300,Z2300⟩,⟨(R u57 Z3010 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z1002 68),Z4488,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1797 103),(R Z5358 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2469,(R (R Z6688 u64 64) u128 128),Z2469,Z2469⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3587,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R (R Z4964 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u103 Z2018 103),(R Z5697 u114 114),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2736 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3792,Z493,Z493⟩,⟨Z1379,Z5072,Z1379,Z1379⟩,⟨Z2202,Z6086,Z2202,Z2202⟩,⟨(R Z2906 u128 128),(R (R Z7587 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨Z2344,Z6474,Z2344,Z2344⟩,⟨Z3052,(R (R Z7826 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u53 Z1043 53),Z4640,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),(R Z5399 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2502,Z6779,Z2502,Z2502⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3637,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1217 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2053 u39 39),(R Z5817 u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2753,(R (R Z7361 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,⟨Z1404,Z5111,Z1404,Z1404⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨(R u57 Z2929 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z924,Z4144,Z924,Z924⟩,⟨(R u96 Z1633 96),Z5291,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u78 Z2383 78),Z6550,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3105⟩,⟨⟨Z1090,(R (R Z4904 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5429,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2613,(R (R Z6855 u64 64) u128 128),Z2613,Z2613⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R (R Z4930 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1946,Z5552,Z1946,Z1946⟩,⟨Z2679,(R (R Z6981 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u103 Z317 103),Z3727,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1289,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1289,Z1289⟩,⟨(R u57 Z2095 57),Z5871,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z3882,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1471,(R Z5181 u114 114),Z1471,Z1471⟩,⟨(R u106 Z2270 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2950 57),Z7738,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z970,(R (R Z4292 u90 90) u114 114),Z970,Z970⟩,⟨Z1706,(R Z5320 u90 90),Z1706,Z1706⟩,⟨(R u103 Z2441 103),(R (R Z6650 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3563,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1157,(R (R (R Z4949 u15 15) u79 79) u90 90),Z1157,Z1157⟩,⟨Z1975,Z5675,Z1975,Z1975⟩,⟨(R Z2718 u114 114),(R (R Z7201 u64 64) u128 128),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u68 Z366 68),Z3761,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,(R (R Z5052 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u106 (R u74 Z2178 74) 106),(R (R Z6026 u64 64) u128 128),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z2875,Z7527,Z2875,Z2875⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4067 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5208,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2308,Z6406,Z2308,Z2308⟩,⟨(R u57 Z3014 57),(R (R Z7790 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z1010 68),Z4504,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R Z5362 u90 90),Z1805,Z1805⟩,⟨(R Z2478 u64 64),Z6702,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3263⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3594,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1185,(R (R Z4971 u15 15) u79 79),Z1185,Z1185⟩,⟨(R u103 Z2024 103),Z5707,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2740 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z517,Z3808,Z517,Z517⟩,⟨Z1387,(R Z5080 u90 90),Z1387,Z1387⟩,⟨Z2209,(R (R Z6099 u64 64) u128 128),Z2209,Z2209⟩,⟨(R Z2910 u128 128),(R (R Z7604 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z882,(R (R Z4105 u15 15) u79 79),Z882,Z882⟩,⟨Z1571,Z5255,Z1571,Z1571⟩,⟨Z2348,(R (R Z6490 u64 64) u128 128),Z2348,Z2348⟩,⟨(R Z3075 u64 64),(R (R Z7832 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u117 Z1059 117),Z4660,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R (R Z5404 u90 90) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2506 u128 128),Z6798,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3359⟩⟩,⟨⟨⟨Z228,Z3644,Z228,Z228⟩,⟨(R u96 Z1222 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2058 103),Z5830,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2757 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3858,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1418,Z5131,Z1418,Z1418⟩,⟨Z2236,Z6254,Z2236,Z2236⟩,⟨(R u121 Z2933 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z938,Z4181,Z938,Z938⟩,⟨(R u96 Z1640 96),(R Z5298 u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2388,Z6562,Z2388,Z2388⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z1098,(R (R Z4909 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5479,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2639,Z6871,Z2639,Z2639⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,(R (R Z4916 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1924,Z5500,Z1924,Z1924⟩,⟨Z2661,(R (R Z6882 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z262 78),Z3675,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,(R (R Z5025 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u103 Z2064 103),(R Z5839 u114 114),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2762 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z645,Z3866,Z645,Z645⟩,⟨Z1429,Z5157,Z1429,Z1429⟩,⟨Z2241,Z6302,Z2241,Z2241⟩,⟨(R u121 Z2938 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z948,Z4196,Z948,Z948⟩,⟨(R u96 Z1653 96),Z5303,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,(R (R Z6598 u64 64) u128 128),Z2401,Z2401⟩,Z3158⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R (R Z4935 u15 15) u79 79),Z1130,Z1130⟩,⟨Z1961,Z5562,Z1961,Z1961⟩,⟨Z2698,(R (R Z7008 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z339 4),Z3738,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u10 10),(R (R Z5041 u15 15) u79 79),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5970,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2833 117),Z7483,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z3910 u90 90),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1487,(R Z5193 u90 90),Z1487,Z1487⟩,⟨(R u106 Z2280 106),Z6358,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7756,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z982 4),Z4352,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1749 106),(R (R Z5334 u90 90) u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2456,Z6666,Z2456,Z2456⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1164,(R (R Z4957 u15 15) u79 79),Z1164,Z1164⟩,⟨(R u103 Z2009 103),Z5689,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2725 53),Z7227,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3778,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1370,(R Z5057 u90 90),Z1370,Z1370⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R Z2884 u64 64),(R (R Z7551 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4085 u15 15) u79 79),Z811,Z811⟩,⟨(R u96 Z1530 96),Z5220,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2320,Z6434,Z2320,Z2320⟩,⟨(R u121 Z3029 121),(R (R Z7807 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z1018,Z4596,Z1018,Z1018⟩,⟨(R u4 Z1825 4),(R Z5389 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2485,Z6716,Z2485,Z2485⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3602,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1207 u32 32),(R (R Z4976 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2029 103),Z5798,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2745 117),(R (R Z7291 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3828,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1392,(R Z5087 u90 90),Z1392,Z1392⟩,⟨Z2219,Z6186,Z2219,Z2219⟩,⟨(R u57 Z2918 57),(R (R Z7629 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R Z4115 u15 15) u79 79),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u96 Z1586 96),Z5284,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6521,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3098,Z7843,Z3098,Z3098⟩⟩,⟨⟨(R u117 Z1069 117),(R Z4692 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5415 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6826,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1117,(R (R Z4920 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1935,Z5525,Z1935,Z1935⟩,⟨Z2666,Z6934,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z274 78),Z3692,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),(R (R Z5029 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2070,Z5852,Z2070,Z2070⟩,⟨(R u117 Z2783 117),Z7444,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3875,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1449,Z5165,Z1449,Z1449⟩,⟨Z2252,Z6322,Z2252,Z2252⟩,⟨(R u121 Z2942 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z958,Z4224,Z958,Z958⟩,⟨(R (R u96 Z1657 96) u128 128),Z5308,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2413,(R (R Z6626 u64 64) u128 128),Z2413,Z2413⟩,Z3178⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3539,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,(R (R (R Z4940 u15 15) u79 79) u90 90),Z1137,Z1137⟩,⟨Z1966,Z5570,Z1966,Z1966⟩,⟨Z2709,(R (R Z7030 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z346 4),Z3745,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1343,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1343,Z1343⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5990,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u117 Z2843 117),Z7491,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4057 u15 15) u79 79) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1498,(R Z5201 u90 90),Z1498,Z1498⟩,⟨Z2295,Z6382,Z2295,Z2295⟩,⟨(R u57 Z3001 57),Z7763,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z989 4),Z4404,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1788 u39 39),(R Z5355 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2463,Z6678,Z2463,Z2463⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3583,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,(R (R Z4961 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u103 Z2013 103),(R Z5694 u114 114),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2731 53),Z7246,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5069,Z1375,Z1375⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨Z2897,(R (R Z7566 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4093 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1541 96),Z5231,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2334,(R (R Z6448 u64 64) u128 128),Z2334,Z2334⟩,⟨(R u121 Z3039 121),(R (R Z7816 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4628 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5395 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2495,(R (R Z6763 u64 64) u128 128),Z2495,Z2495⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3632,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1212,(R (R Z4994 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2046,Z5809,Z2046,Z2046⟩,⟨(R u117 Z2750 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3833,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1397,Z5107,Z1397,Z1397⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u57 Z2926 57),Z7643,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z916 u66 66) u90 90) u114 114),(R (R Z4120 u15 15) u79 79),(R (R (R Z916 u66 66) u90 90) u114 114),(R (R (R Z916 u66 66) u90 90) u114 114)⟩,⟨Z1594,Z5288,Z1594,Z1594⟩,⟨(R u106 Z2379 106),Z6538,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3102,(R (R Z7850 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z1084,Z4716,Z1084,Z1084⟩,⟨(R u53 Z1879 53),Z5424,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2581,Z6845,Z2581,Z2581⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,(R (R Z4925 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1942,Z5530,Z1942,Z1942⟩,⟨Z2672,Z6961,Z2672,Z2672⟩⟩,⟨⟨(R Z304 u39 39),Z3722,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1276 121),(R (R Z5033 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2076,(R Z5861 u114 114),Z2076,Z2076⟩,⟨(R Z2805 u114 114),Z7450,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z3879,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1464,Z5174,Z1464,Z1464⟩,⟨(R Z2266 u42 42),Z6338,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2946,(R (R Z7731 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z967,(R Z4265 u90 90),Z967,Z967⟩,⟨(R u1 Z1672 1),Z5312,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2433,Z6638,Z2433,Z2433⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R (R (R (R Z4946 u15 15) u79 79) u90 90) u114 114),Z1153,Z1153⟩,⟨Z1972,Z5582,Z1972,Z1972⟩,⟨(R Z2715 u114 114),(R (R Z7036 u64 64) u128 128),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3758,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,(R (R Z5049 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6014,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u117 Z2847 117),Z7512,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4063 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1507,(R Z5205 u90 90),Z1507,Z1507⟩,⟨Z2302,(R (R Z6398 u64 64) u128 128),Z2302,Z2302⟩,⟨(R u57 Z3011 57),(R (R Z7775 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4491 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z5359 u90 90),Z1799,Z1799⟩,⟨Z2472,Z6694,Z2472,Z2472⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3589,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,(R (R Z4965 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u103 Z2021 103),Z5698,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2737 117),Z7262,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z503,Z3801,Z503,Z503⟩,⟨Z1381,(R Z5073 u90 90),Z1381,Z1381⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨(R Z2907 u128 128),Z7588,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4101 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,Z5250,Z1564,Z1564⟩,⟨Z2345,Z6478,Z2345,Z2345⟩,⟨Z3072,Z7827,Z3072,Z3072⟩⟩,⟨⟨(R u117 Z1053 117),Z4644,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),(R Z5401 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2503 u128 128),Z6781,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3639,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1218,(R (R Z4998 u15 15) u79 79),Z1218,Z1218⟩,⟨(R Z2055 u39 39),Z5819,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2754 53),Z7367,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,⟨Z1409,Z5112,Z1409,Z1409⟩,⟨Z2233,(R (R Z6230 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2930 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z928,Z4164,Z928,Z928⟩,⟨(R u96 Z1634 96),Z5294,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u78 Z2384 78),Z6554,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z1091,(R (R (R Z4905 u15 15) u79 79) u90 90),Z1091,Z1091⟩,⟨(R u117 Z1903 117),Z5451,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2623,Z6860,Z2623,Z2623⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1126,Z1126⟩,⟨Z1948,Z5555,Z1948,Z1948⟩,⟨Z2680,(R (R Z6991 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u103 Z323 103),Z3729,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1290,(R (R Z5037 u15 15) u79 79),Z1290,Z1290⟩,⟨(R u57 Z2100 57),Z5872,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2810 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z3883,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1472,Z5185,Z1472,Z1472⟩,⟨(R u106 Z2271 106),(R (R Z6347 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2951 57),(R (R Z7740 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4296 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R Z5326 u90 90),Z1712,Z1712⟩,⟨(R u103 Z2444 103),(R (R Z6652 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3566,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1158,(R (R (R Z4950 u15 15) u79 79) u90 90),Z1158,Z1158⟩,⟨Z1976,(R Z5681 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2721 53),Z7205,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3762,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,(R (R Z5053 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u106 (R u74 Z2180 74) 106),(R (R Z6028 u64 64) u128 128),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z2878,Z7528,Z2878,Z2878⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4068 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5213,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2313,Z6410,Z2313,Z2313⟩,⟨(R u57 Z3015 57),(R (R Z7793 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z1012 68),Z4505,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z1808 103),(R Z5382 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2479 u64 64),(R (R Z6706 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3317⟩⟩,⟨⟨⟨Z175,Z3595,Z175,Z175⟩,⟨Z1186,(R (R Z4972 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u103 Z2025 103),(R Z5790 u114 114),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2741 117),Z7284,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3809,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1388,(R Z5081 u90 90),Z1388,Z1388⟩,⟨Z2210,(R (R Z6100 u64 64) u128 128),Z2210,Z2210⟩,⟨(R Z2911 u128 128),(R (R Z7617 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z885,(R (R Z4107 u15 15) u79 79),Z885,Z885⟩,⟨(R u96 Z1580 96),Z5256,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2350,(R (R Z6492 u64 64) u128 128),Z2350,Z2350⟩,⟨Z3087,(R (R Z7836 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u117 Z1062 117),Z4668,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R (R Z5406 u90 90) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6803,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3372⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3647,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1223 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2059 103),Z5833,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2758 53),(R (R Z7394 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3859,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1419 u32 32),Z5134,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u121 Z2934 121),Z7682,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z940,Z4183,Z940,Z940⟩,⟨(R u96 Z1643 96),(R Z5299 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u78 Z2389 78),(R (R Z6565 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z1100,(R (R Z4912 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5485,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2649,(R (R Z6873 u64 64) u128 128),Z2649,Z2649⟩,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1110,(R (R Z4917 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1929,Z5504,Z1929,Z1929⟩,⟨Z2662,(R (R Z6883 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z263 78),Z3689,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R (R Z5026 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2065 103),(R Z5841 u114 114),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2763 53),Z7428,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z3868,(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R u96 Z1438 96),Z5158,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z6306,Z2242,Z2242⟩,⟨(R u121 Z2939 121),Z7702,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z952,Z4220,Z952,Z952⟩,⟨(R (R u96 Z1654 96) u128 128),Z5304,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2402,(R (R Z6600 u64 64) u128 128),Z2402,Z2402⟩,Z3175⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3530,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,(R (R Z4936 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1962,Z5564,Z1962,Z1962⟩,⟨Z2699,(R (R Z7015 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z340 4),Z3739,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1312 u10 10),(R (R (R Z5042 u15 15) u79 79) u114 114),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u121 Z2121 121),Z5974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2834 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R (R Z4052 u15 15) u79 79),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1495,(R Z5194 u90 90),Z1495,Z1495⟩,⟨(R u106 Z2282 106),Z6362,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4376,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5336 u90 90),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2458,(R (R Z6670 u64 64) u128 128),Z2458,Z2458⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3577,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1165,(R (R Z4958 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u103 Z2010 103),Z5691,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2726 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3780,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1372,Z5058,Z1372,Z1372⟩,⟨Z2191,Z6054,Z2191,Z2191⟩,⟨(R Z2885 u64 64),(R (R Z7556 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4087 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1534 78),Z5221,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2321,Z6442,Z2321,Z2321⟩,⟨(R u121 Z3036 121),(R (R Z7811 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z1023,Z4604,Z1023,Z1023⟩,⟨(R u4 Z1827 4),(R Z5390 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2487,Z6719,Z2487,Z2487⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3603,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R (R Z4977 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R u117 Z2747 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3829,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1393,Z5088,Z1393,Z1393⟩,⟨Z2220,Z6190,Z2220,Z2220⟩,⟨(R u57 Z2920 57),(R (R Z7631 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R (R Z4116 u15 15) u79 79),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R u96 Z1588 96),Z5285,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2374 u14 14) u42 42),(R (R Z6529 u64 64) u128 128),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R Z3099 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1070,Z4700,Z1070,Z1070⟩,⟨(R u68 Z1863 68),(R Z5416 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6828 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1118,(R (R (R Z4921 u15 15) u79 79) u90 90),Z1118,Z1118⟩,⟨Z1937,(R Z5526 u114 114),Z1937,Z1937⟩,⟨Z2667,Z6935,Z2667,Z2667⟩⟩,⟨⟨(R Z277 u66 66),Z3696,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u57 Z1253 57),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2071,(R Z5855 u114 114),Z2071,Z2071⟩,⟨(R u117 Z2787 117),Z7447,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3876,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1450,Z5168,Z1450,Z1450⟩,⟨Z2259,Z6326,Z2259,Z2259⟩,⟨(R u121 Z2943 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z961,(R Z4232 u114 114),Z961,Z961⟩,⟨(R (R u96 Z1658 96) u128 128),Z5309,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u103 Z2429 103),(R (R Z6628 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1146,Z1146⟩,⟨Z1968,Z5571,Z1968,Z1968⟩,⟨Z2710,Z7031,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z347 4),Z3746,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1344,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1344,Z1344⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6002,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7500 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z758,(R (R (R Z4059 u15 15) u79 79) u90 90),Z758,Z758⟩,⟨Z1499,(R (R Z5202 u90 90) u114 114),Z1499,Z1499⟩,⟨Z2297,Z6386,Z2297,Z2297⟩,⟨(R u57 Z3002 57),(R (R Z7765 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z990 4),Z4416,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,(R Z5356 u90 90),Z1789,Z1789⟩,⟨Z2465,Z6682,Z2465,Z2465⟩,Z3256⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,(R (R Z4962 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u103 Z2014 103),(R Z5695 u114 114),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2732 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3787,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1377,Z5070,Z1377,Z1377⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨Z2901,Z7568,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4095 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5232,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2336,Z6454,Z2336,Z2336⟩,⟨(R u121 Z3040 121),(R (R Z7817 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u53 Z1039 53),Z4632,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1834 4),(R Z5396 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2498,Z6776,Z2498,Z2498⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3633,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2047,Z5812,Z2047,Z2047⟩,⟨(R u117 Z2751 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3835,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1398,Z5108,Z1398,Z1398⟩,⟨Z2225,Z6218,Z2225,Z2225⟩,⟨(R u57 Z2927 57),Z7649,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z917,(R Z4125 u90 90),Z917,Z917⟩,⟨Z1597,Z5289,Z1597,Z1597⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6542,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3103 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1087,Z4720,Z1087,Z1087⟩,⟨(R u53 Z1888 53),Z5427,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2582,(R (R Z6847 u64 64) u128 128),Z2582,Z2582⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1123,(R (R Z4928 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1943,Z5531,Z1943,Z1943⟩,⟨Z2677,(R (R Z6970 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3725,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),(R (R Z5034 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,Z5866,Z2082,Z2082⟩,⟨Z2806,(R (R Z7452 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z687 78),Z3880,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1469,Z5176,Z1469,Z1469⟩,⟨(R Z2268 u42 42),Z6342,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2947 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z968,(R Z4268 u90 90),Z968,Z968⟩,⟨(R u65 Z1689 65),(R Z5318 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2435 103),Z6642,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3183⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,(R (R (R Z4947 u15 15) u79 79) u90 90),Z1155,Z1155⟩,⟨Z1973,Z5584,Z1973,Z1973⟩,⟨(R Z2716 u114 114),Z7185,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3759,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1353,(R (R Z5050 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u106 Z2176 106),Z6018,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7521 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4064 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1509,(R Z5206 u90 90),Z1509,Z1509⟩,⟨Z2304,(R (R Z6400 u64 64) u128 128),Z2304,Z2304⟩,⟨(R u57 Z3012 57),(R (R Z7781 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4492 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z1802 103),(R Z5360 u90 90),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2475 u64 64),(R (R Z6698 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3591,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R (R Z4967 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u103 Z2022 103),Z5699,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2738 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3803,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1384,(R Z5074 u90 90),Z1384,Z1384⟩,⟨Z2207,(R (R Z6097 u64 64) u128 128),Z2207,Z2207⟩,⟨Z2908,(R (R Z7596 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z859,(R (R Z4103 u15 15) u79 79),Z859,Z859⟩,⟨Z1566,Z5251,Z1566,Z1566⟩,⟨Z2346,Z6482,Z2346,Z2346⟩,⟨(R Z3073 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4652 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),(R Z5402 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2504 u128 128),Z6787,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3641,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2056,Z5821,Z2056,Z2056⟩,⟨(R u53 Z2755 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3841,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1410,Z5114,Z1410,Z1410⟩,⟨Z2234,(R (R Z6232 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 Z2931 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z930,Z4172,Z930,Z930⟩,⟨(R u96 Z1637 96),Z5296,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u106 Z2385 106),Z6557,(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z1093,(R (R Z4906 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z5476,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2634,(R (R Z6862 u64 64) u128 128),Z2634,Z2634⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,(R (R Z4932 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1950,Z5556,Z1950,Z1950⟩,⟨Z2683,Z6992,Z2683,Z2683⟩⟩,⟨⟨(R Z328 u79 79),Z3732,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,(R (R Z5038 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u57 Z2102 57),Z5954,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2817 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z3884,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1473,Z5188,Z1473,Z1473⟩,⟨Z2274,(R (R Z6348 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u57 Z2953 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4303 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1734 u42 42),(R Z5328 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2450 u79 79),Z6654,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3568,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1160,(R (R (R Z4951 u15 15) u79 79) u90 90),Z1160,Z1160⟩,⟨(R u103 Z2005 103),Z5683,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2722 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3763,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1367,(R (R Z5054 u15 15) u79 79),Z1367,Z1367⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6034,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R Z2880 u64 64),(R (R Z7530 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4073 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5214,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2316,Z6422,Z2316,Z2316⟩,⟨(R u121 Z3026 121),(R (R Z7795 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z1013 68),Z4507,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,(R Z5383 u90 90),Z1815,Z1815⟩,⟨Z2481,(R (R Z6708 u64 64) u128 128),Z2481,Z2481⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3596,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1189,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1189,Z1189⟩,⟨(R u103 Z2026 103),Z5793,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2742 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z3823,(R (R (R Z540 u73 73) u76 76) u79 79),(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨Z1389,(R (R Z5082 u90 90) u114 114),Z1389,Z1389⟩,⟨Z2211,Z6174,Z2211,Z2211⟩,⟨(R u57 Z2914 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z887,(R (R Z4108 u15 15) u79 79),Z887,Z887⟩,⟨(R u96 Z1581 96),Z5257,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2351,Z6498,Z2351,Z2351⟩,⟨Z3088,Z7837,Z3088,Z3088⟩⟩,⟨⟨(R u117 Z1064 117),(R Z4676 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R Z5408 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6805 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3373⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3649,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1226 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2060 103),Z5835,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2759 53),(R (R Z7396 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3860,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1420 u32 32),Z5135,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨(R u121 Z2935 121),(R (R Z7684 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z941,Z4184,Z941,Z941⟩,⟨(R u96 Z1644 96),(R Z5300 u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z6566 u64 64) u128 128),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z1101,(R (R Z4913 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5492,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2658,(R (R Z6877 u64 64) u128 128),Z2658,Z2658⟩,Z3430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35668 ok35668)
