import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s20856 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 801734203301724323) (lf 1130517866014703642) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 5973352521) (lf 8191246166121964421146) (lf 5973352521) (lf 5973352521)) (lf 136355080093864)) (node (node (lf 13758734477) (lf 1144052852877934716) (lf 13758734477) (lf 13758734477)) (node (lf 6936768500368374268044) (lf 8191147079233580695564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 8191327236412815376420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 811091)) (node (node (lf 47830836387863) (lf 8043744282121173909550) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416606359) (lf 7969849201842958352398) (lf 12416606359) (lf 12416606359)) (lf 972895731106496662) (lf 115457101795695841518534718)) (node (node (lf 14832607381) (lf 963883577471844430) (lf 14832607381) (lf 14832607381)) (node (lf 69823216705567) (lf 6936696430122569564182) (lf 69823216705567) (lf 69823216705567)) (lf 52232909938767) (lf 3391803))) (node (node (node (lf 172037) (lf 1135002772669693998) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 1130525564609478712) (lf 11745435815) (lf 11745435815)) (node (lf 1679437) (lf 7231916398394055458848) (lf 1679437) (lf 1679437)) (lf 1958091)) (node (node (lf 7600842271574514024582) (lf 9371873817837565493278) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 8191020979543525720078) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027440272) (lf 7969849224932702535736) (lf 14027440272) (lf 14027440272)) (lf 8389566517)) (node (node (lf 2214797335) (lf 954862084565925940) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 7305586274501646270484) (lf 12416622745) (lf 12416622745)) (lf 1794139) (lf 3293443)) (node (node (lf 34636831121423) (lf 1135023662652325972) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325151) (lf 8117360108436166410262) (lf 17114325151) (lf 17114325151)) (lf 140202699579551) (lf 3457359))) (node (node (node (lf 598033) (lf 1144027564110495822) (lf 598033) (lf 598033)) (node (lf 15637749925) (lf 6493893502061884063756) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 7305766425083811184672) (lf 130306155323533) (lf 130306155323533)) (lf 16980484301)) (node (node (lf 10805715085) (lf 9372062969021915398174) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 7010456380421731205134) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 8191345265104976052286) (lf 14698569923) (lf 14698569923)) (lf 7986798679)) (node (node (lf 1269787) (lf 954865383100809274) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 8191075026037589147668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6241869909) (lf 3211535)) (node (node (lf 88521357615255) (lf 1135026961187209306) (lf 88521357615255) (lf 88521357615255)) (node (lf 104465954111648) (lf 8117450180428713984022) (lf 104465954111648) (lf 104465954111648)) (lf 729169) (lf 3514795))) (node (node (node (lf 11476770955) (lf 1144040758250029158) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 7674539165976971395084) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 8191327234213792120864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040911023)) (node (node (lf 14161207443) (lf 9298140892434703007788) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 8191075022739054264334) (lf 12550824083) (lf 12550824083)) (lf 9002984002601856041108) (lf 2072827)) (node (node (lf 12684894363) (lf 9371873843126332932172) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 8117504222524730900500) (lf 16980091067) (lf 16980091067)) (lf 139103053717709) (lf 3211553)) (node (node (lf 8191210140627843072142) (lf 1130525561656688652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 8560009910810986151962) (lf 1630279) (lf 1630279)) (lf 134155989450916) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 86870479208478) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1130507970812559392) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302214723) (lf 8560289133987883630618) (lf 5302214723) (lf 5302214723)) (lf 892971)) (node (node (lf 81604190059559036492267526) (lf 9371729702649489375262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 7674701295563557027852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465229) (lf 8117423173124600873008) (lf 5436465229) (lf 5436465229)) (lf 2056437)) (node (node (lf 10256777027746147745798) (lf 9371927869829187059758) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819259543) (lf 7674728318260832927758) (lf 12819259543) (lf 12819259543)) (lf 5973401685) (lf 140204511576254)) (node (node (lf 990895282853200020) (lf 9371927887421373104206) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17114325179) (lf 7969714098252183502870) (lf 17114325179) (lf 17114325179)) (lf 69825364451359) (lf 3522875))) (node (node (node (lf 1220741) (lf 1135006071070359604) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1130517868430622782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 8191147090228696973344) (lf 51132727140365) (lf 51132727140365)) (lf 1663147)) (node (node (lf 3288473615) (lf 8043744273325080887326) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 6789077437138304417806) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 8191345261806441168952) (lf 6107603027) (lf 6107603027)) (lf 16712114389)) (node (node (lf 3825475609) (lf 9150620987438333214772) (lf 3825475609) (lf 3825475609)) (node (lf 2039993) (lf 6493947549655459119124) (lf 2039993) (lf 2039993)) (lf 104576584816600607743361050) (lf 3383707)) (node (node (lf 34636696870935) (lf 9371927891819419615318) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819341473) (lf 7674674279463350894614) (lf 12819341473) (lf 12819341473)) (lf 1144036915530088606) (lf 3408215))) (node (node (node (lf 1384583) (lf 117656670568534) (lf 1384583) (lf 1384583)) (node (lf 3154485291) (lf 7231790286609372577804) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 8191210140623480274976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211047)) (node (node (lf 14027071633) (lf 9297969755648862617644) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 8117261024846317568014) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 8191291225207982391364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8120901689)) (node (node (lf 10671579283) (lf 981886980865081402) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 8117306064141126238228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68725718605909) (lf 3277077)) (node (node (lf 105014166282383) (lf 9372081016405773746266) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161633475) (lf 8560226081394077073430) (lf 14161633475) (lf 14161633475)) (lf 12986931216839938277408) (lf 3359083))) (node (node (node (lf 13624270987) (lf 136348502524016) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350157) (lf 7231844329804901122060) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 7674638258362913259556) (lf 114912858267791) (lf 114912858267791)) (lf 7584210993)) (node (node (lf 10182836929063844724740) (lf 1144008871808729132) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 8191093037137563779086) (lf 31339638464533) (lf 31339638464533)) (lf 103367511432038939215151174) (lf 2072701)) (node (node (lf 14832328853) (lf 9371900864724097204300) (lf 14832328853) (lf 14832328853)) (node (lf 12685058221) (lf 6493947550754970746902) (lf 12685058221) (lf 12685058221)) (lf 1135028616763703500) (lf 3309861)) (node (node (lf 10805829777) (lf 1130506870092955662) (lf 10805829777) (lf 10805829777)) (node (lf 98531217821732469624815622) (lf 8117360110635189665818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108203214782563847118798886) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 1144001175831429150) (lf 1204363) (lf 1204363)) (node (lf 11611218085) (lf 855775195309785126) (lf 11611218085) (lf 11611218085)) (node (lf 13758980291) (lf 7010501426313609642016) (lf 13758980291) (lf 13758980291)) (lf 811051)) (node (node (lf 113811198713999) (lf 9371783745845017919518) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770711055) (lf 8560226075896518934540) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965263) (lf 8191291214212866113584) (lf 7583965263) (lf 7583965263)) (lf 2056371)) (node (node (lf 14429659287) (lf 1144009971320356910) (lf 14429659287) (lf 14429659287)) (node (lf 101167016493206) (lf 8117540248023215046670) (lf 101167016493206) (lf 101167016493206)) (lf 119311441764505) (lf 1040509)) (node (node (lf 1302559) (lf 1135020364117442638) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 6789140491931134230550) (lf 12819226783) (lf 12819226783)) (lf 122610245099727) (lf 3342661))) (node (node (node (lf 188423) (lf 1135009369739460666) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 1130522267685158992) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 7674674284960909033504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194637)) (node (node (lf 5435957261) (lf 9298140884738121613342) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 7305586271203111387150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 8191345264005464424508) (lf 6107586579) (lf 6107586579)) (lf 16980549813)) (node (node (lf 14563877015) (lf 1144013269855240244) (lf 14563877015) (lf 14563877015)) (node (lf 16711622825) (lf 6051252713483388846100) (lf 16711622825) (lf 16711622825)) (lf 122610245066907) (lf 3260681)) (node (node (lf 52231030431771) (lf 1135024762163953750) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685090993) (lf 8117414151631694954518) (lf 12685090993) (lf 12685090993)) (lf 6376071249) (lf 3359067))) (node (node (node (lf 1384593) (lf 119855693824090) (lf 1384593) (lf 1384593)) (node (lf 11745468587) (lf 6493929530858903093260) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8117450185926272122912) (lf 1695823) (lf 1695823)) (lf 8523735143)) (node (node (lf 1812111379) (lf 918828889500385324) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 6493974567954688507918) (lf 1482931) (lf 1482931)) (node (lf 121510599237829) (lf 8191327260602071187536) (lf 121510599237829) (lf 121510599237829)) (lf 136905574121656)) (node (node (lf 14698111123) (lf 1116994970223247418) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 8560081965106489327636) (lf 1548349) (lf 1548349)) (lf 8389369933) (lf 3227927)) (node (node (lf 122608365592731) (lf 9298276032309361573990) (lf 122608365592731) (lf 122608365592731)) (node (lf 46734412161093) (lf 6493974574551758274586) (lf 46734412161093) (lf 46734412161093)) (lf 15906709701) (lf 3506539))) (node (node (node (lf 9887652990688889487364) (lf 138547525812336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 8560009903114404757516) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439695047) (lf 7674692301558441803812) (lf 122609439695047) (lf 122609439695047)) (lf 111225344864161882050265136)) (node (node (lf 14295408787) (lf 810743597954924590) (lf 14295408787) (lf 14295408787)) (node (lf 103915996995733) (lf 8191147080333092323342) (lf 103915996995733) (lf 103915996995733)) (lf 122610110882003) (lf 139104664395965)) (node (node (lf 10805747853) (lf 1117004865827897420) (lf 10805747853) (lf 10805747853)) (node (lf 16980091053) (lf 7305604289999667413014) (lf 16980091053) (lf 16980091053)) (lf 8523604059) (lf 3440943)) (node (node (lf 1319057) (lf 1130524462279262222) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 7674674281662374150170) (lf 127008023109831) (lf 127008023109831)) (lf 130857454854310) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 1144008872412823596) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 936845487771353136) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698537163) (lf 6494001599448057430048) (lf 14698537163) (lf 14698537163)) (lf 2056429)) (node (node (lf 6420178585566483398790) (lf 8043708244528061857822) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 5903624714399380570126) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858316945) (lf 7674692312553558081592) (lf 114912858316945) (lf 114912858316945)) (lf 8389599349)) (node (node (lf 14429708439) (lf 9371783757939645825076) (lf 14429708439) (lf 14429708439)) (node (lf 1405189058262794264) (lf 5903633724897170210836) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 119311374647448) (lf 1024121)) (node (node (lf 52229017165851) (lf 9372081009808703979598) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325087) (lf 8191093041535610290198) (lf 12819325087) (lf 12819325087)) (lf 122610245034143) (lf 3375437))) (node (node (node (lf 1237127) (lf 113258624057422) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 1130525567025397852) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 7674692299359418548256) (lf 121510062301381) (lf 121510062301381)) (lf 7315497005)) (node (node (lf 9731956877) (lf 1116979577060458526) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 8559964868217642598414) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 8117504245614475083838) (lf 14295916691) (lf 14295916691)) (lf 8121147495)) (node (node (lf 12416458905) (lf 9371864826031473524794) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 7010483405318030360596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9224371956933029609626) (lf 3195149)) (node (node (lf 52231030431759) (lf 9372081014206750490710) (lf 52231030431759) (lf 52231030431759)) (node (lf 855787295642878112) (lf 8117423158830949711894) (lf 855787295642878112) (lf 855787295642878112)) (lf 761945) (lf 3490139))) (node (node (node (lf 1812045835) (lf 1144034161180262490) (lf 1812045835) (lf 1812045835)) (node (lf 11745452195) (lf 8117243009348296425484) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 8117504229121800667168) (lf 52232104501263) (lf 52232104501263)) (lf 8523735087)) (node (node (lf 12013707411) (lf 8043735273822407524396) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 7231844330904412749838) (lf 1532083) (lf 1532083)) (node (lf 119311307415701) (lf 8560289163674697580624) (lf 119311307415701) (lf 119311307415701)) (lf 1024123)) (node (node (lf 120409073868939) (lf 9372062984415078187066) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570810925) (lf 7969840197942238478356) (lf 68723570810925) (lf 68723570810925)) (lf 14832853205) (lf 3473695)) (node (node (lf 7010483411371519295630) (lf 1144050653250650224) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13758931139) (lf 7674566195271317061658) (lf 13758931139) (lf 13758931139)) (lf 16443285669) (lf 3482023))) (node (node (node (lf 13758472331) (lf 139647037456496) (lf 13758472331) (lf 13758472331)) (node (lf 103915728511117) (lf 7231916387398939181068) (lf 103915728511117) (lf 103915728511117)) (node (lf 131406606491791) (lf 7674701308757696561188) (lf 131406606491791) (lf 131406606491791)) (lf 958547)) (node (node (lf 117110136316053) (lf 9371873826633658515502) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 7674692289463813898254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441649815) (lf 1139548161054572732)) (node (node (lf 14832377997) (lf 9372062994310682837068) (lf 14832377997) (lf 14832377997)) (node (lf 16980091053) (lf 8191048005539336503318) (lf 16980091053) (lf 16980091053)) (lf 6376054815) (lf 3227961)) (node (node (lf 11476967587) (lf 1130524462816133142) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 8117423161029972967450) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 66528037642343) (lf 3539325))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1130525562596212762) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8117504225823265783834) (lf 1663051) (lf 1663051)) (lf 893027)) (node (node (lf 7527046280383705464964) (lf 9297933719155262193694) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 8560081960708442816524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 7674674288259443916838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 811059)) (node (node (lf 47830836371475) (lf 9371909855430677545006) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819308711) (lf 8117423154432903200782) (lf 12819308711) (lf 12819308711)) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 14832607373) (lf 9371909873022863589454) (lf 14832607373) (lf 14832607373)) (node (lf 69823216607263) (lf 7010483406417541988374) (lf 69823216607263) (lf 69823216607263)) (lf 69825364451415) (lf 3440955))) (node (node (node (lf 303109) (lf 1144009971924451374) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 936852083230507068) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 7305703374689027883040) (lf 42336231399437) (lf 42336231399437)) (lf 1958059)) (node (node (lf 1187857) (lf 8043735266125826129950) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 5682272792713718054926) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027423888) (lf 8117423177522647384120) (lf 14027423888) (lf 14027423888)) (lf 7852433461)) (node (node (lf 3825410071) (lf 963869283820683316) (lf 3825410071) (lf 3825410071)) (node (lf 16711622837) (lf 7674521155976508391444) (lf 16711622837) (lf 16711622837)) (lf 104576584825608357357961290) (lf 3326211)) (node (node (lf 52229017165839) (lf 1144030862041284692) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551768223) (lf 8191147084731138834454) (lf 140200551768223) (lf 140200551768223)) (lf 140202699514015) (lf 3490127))) (node (node (node (lf 79791760605869320014184452) (lf 981901276059746388) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 7674485122781442850828) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629957) (lf 7674701306558673305632) (lf 130306960629957) (lf 130306960629957)) (lf 16980484269)) (node (node (lf 11879456909) (lf 9372080983420424912926) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 7231817309306648477710) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 8560280146579838173246) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 32437673615379) (lf 8043744288718243676218) (lf 32437673615379) (lf 32437673615379)) (node (lf 105016045559963) (lf 8560009907512451268628) (lf 105016045559963) (lf 105016045559963)) (lf 6241869901) (lf 3244303)) (node (node (lf 88521357615247) (lf 1144034160576168026) (lf 88521357615247) (lf 88521357615247)) (node (lf 103366442483872) (lf 7674737329858134196246) (lf 103366442483872) (lf 103366442483872)) (lf 5973352481) (lf 3408231))) (node (node (node (lf 13624254603) (lf 136347495825413) (lf 13624254603) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 8559982881516640485388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609573945547) (lf 8191345248612301635616) (lf 122609573945547) (lf 122609573945547)) (lf 17114718415)) (node (node (lf 12013756563) (lf 1035922479812231212) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8560009904213916385294) (lf 1482805) (lf 1482805)) (lf 9003002017000365523092) (lf 2089211)) (node (node (lf 14832378011) (lf 8043735291414593568844) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 8191291198819703324692) (lf 12685107381) (lf 12685107381)) (lf 14832804045) (lf 3244321)) (node (node (lf 8191210140077751713934) (lf 1130488178395004942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687948871) (lf 6936714446720102334490) (lf 56630687948871) (lf 56630687948871)) (lf 134156257886372) (lf 3506547)))) (node (node (node (node (lf 1138823) (lf 1116979578067157022) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 1130517866417356832) (lf 11611185315) (lf 11611185315)) (node (lf 6107553867) (lf 6493992592248802672672) (lf 6107553867) (lf 6107553867)) (lf 909387)) (node (node (lf 81605370651179753903570950) (lf 810734801861902366) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 8191237151226128269324) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 7674728336952530599984) (lf 62127843434573) (lf 62127843434573)) (lf 2007251)) (node (node (lf 10256777031044749778950) (lf 9371981913024715604014) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12013854871) (lf 8191237152325639897102) (lf 12013854871) (lf 12013854871)) (lf 8120901719) (lf 1148555359906676926)) (node (node (lf 990895282853200012) (lf 1035941171509903438) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1564847) (lf 8117288050842128351254) (lf 1564847) (lf 1564847)) (lf 69825364418639) (lf 3350935))) (node (node (node (lf 1351813) (lf 102263507779642) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 1130525565012131902) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 8560081971703559094304) (lf 51132458639373) (lf 51132458639373)) (lf 1126030764565676202)) (node (node (lf 5435957263) (lf 963857189192777758) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 6936651389728249266190) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107619411) (lf 8191237177614407335996) (lf 6107619411) (lf 6107619411)) (lf 16712114357)) (node (node (lf 10268893333) (lf 9298194940028278063156) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 6936669407425293664276) (lf 16711622825) (lf 16711622825)) (lf 104576584825607806998102042) (lf 3178761)) (node (node (lf 52228882915351) (lf 1035945569556414550) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819308721) (lf 8117396137233185439766) (lf 12819308721) (lf 12819308721)) (lf 1144036915530023070) (lf 3424599))) (node (node (node (lf 1187973) (lf 117656804786262) (lf 1187973) (lf 1187973)) (node (lf 3959791659) (lf 7674512144379207122956) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 8560145022098342395936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523751535)) (node (node (lf 14027202705) (lf 9371756731943835041836) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 8191048001141289992206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237843) (lf 8191345268403510935620) (lf 121510599237843) (lf 121510599237843)) (lf 136905641238745)) (node (node (lf 12550660251) (lf 9298140900131284402234) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 7674638249566820237332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 68725718605901) (lf 3293461)) (node (node (lf 105014032031895) (lf 1117019159479058534) (lf 105014032031895) (lf 105014032031895)) (node (lf 945866985711370435) (lf 8191345243114743496726) (lf 945866985711370435) (lf 945866985711370435)) (lf 843875) (lf 3391851))) (node (node (node (lf 11476885643) (lf 138546787516421) (lf 11476885643) (lf 11476885643)) (node (lf 59927477755949) (lf 7674566187574735667212) (lf 59927477755949) (lf 59927477755949)) (node (lf 131406606508239) (lf 8191147092427720228900) (lf 131406606508239) (lf 131406606508239)) (lf 7584161873)) (node (node (lf 10182981044251920580612) (lf 9298276000423524368428) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 7010555459613533536270) (lf 33538661720085) (lf 33538661720085)) (lf 103367511432038939215151126) (lf 8389566557)) (node (node (lf 12684845197) (lf 963882477960216652) (lf 12684845197) (lf 12684845197)) (node (lf 1548469) (lf 6936669408524805292054) (lf 1548469) (lf 1548469)) (lf 1826911) (lf 3260711)) (node (node (lf 1319071) (lf 936826794463068174) (lf 1319071) (lf 1319071)) (node (lf 118211393151171) (lf 8191147086930162090010) (lf 118211393151171) (lf 118211393151171)) (lf 108203214782563297027211302) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 94566926385196) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 1130525563401519142) (lf 12148121765) (lf 12148121765)) (node (lf 14698520779) (lf 7674584212968361459744) (lf 14698520779) (lf 14698520779)) (lf 614443)) (node (node (lf 96217938911371) (lf 7600977379558972555294) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 8191345237617185357836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436465169) (lf 8191345257408394657840) (lf 5436465169) (lf 5436465169)) (lf 1728691)) (node (node (lf 10671546515) (lf 9298276001523035996206) (lf 10671546515) (lf 10671546515)) (node (lf 104465954029718) (lf 8191345238716696985614) (lf 104465954029718) (lf 104465954029718)) (lf 136903762043033) (lf 1040505)) (node (node (lf 18144022454295) (lf 1144027563506401358) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325167) (lf 6936714444521079078934) (lf 17114325167) (lf 17114325167)) (lf 140202699612375) (lf 3162439))) (node (node (node (lf 319495) (lf 112159112429644) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 1130524466708447312) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 8117396142730743578656) (lf 121510062301387) (lf 121510062301387)) (lf 7584194605)) (node (node (lf 3288604689) (lf 9371927861033094037534) (lf 3288604689) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 7674521152677973508110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 8117459209618201296958) (lf 14430150867) (lf 14430150867)) (lf 2007253)) (node (node (lf 10805780629) (lf 9372062981116543303732) (lf 10805780629) (lf 10805780629)) (node (lf 16711622809) (lf 6493974571253223391252) (lf 16711622809) (lf 16711622809)) (lf 122610245001371) (lf 3293449)) (node (node (lf 34636696838159) (lf 1144031961552912470) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685090977) (lf 8191201127926667378710) (lf 12685090977) (lf 12685090977)) (lf 778329) (lf 3391835))) (node (node (node (lf 1384601) (lf 119855828041818) (lf 1384601) (lf 1384601)) (node (lf 11611234467) (lf 7231799293808627335180) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 7674737335355692335136) (lf 52232238784583) (lf 52232238784583)) (lf 7449927759)) (node (node (lf 1812127763) (lf 9298077842039919706156) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 6789122473134578204686) (lf 12550840499) (lf 12550840499)) (node (lf 134705007239381) (lf 8560262142076933308496) (lf 134705007239381) (lf 134705007239381)) (lf 136905573990584)) (node (node (lf 14698111115) (lf 1135009369001164858) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 7674674278363839266836) (lf 33539064504365) (lf 33539064504365)) (lf 68725718556749) (lf 3277079)) (node (node (lf 122606218043535) (lf 9372063008604333998182) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926090784102505085681668) (lf 6936696432321592819738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906709669) (lf 3285391))) (node (node (node (lf 9887797105876965343236) (lf 139646433361925) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059301) (lf 7674584201973245181964) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 7969840206738331500580) (lf 113813078204559) (lf 113813078204559)) (lf 974965)) (node (node (lf 117110136283283) (lf 837765195719196718) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 8560081961807954444302) (lf 101716973625493) (lf 101716973625493)) (lf 119311441748119) (lf 139104127525053)) (node (node (lf 12684894357) (lf 1135019264605814860) (lf 12684894357) (lf 12684894357)) (node (lf 2072765) (lf 7674539171474529533974) (lf 2072765) (lf 2072765)) (lf 6376087583) (lf 3457327)) (node (node (lf 1335331) (lf 1130525561790906382) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 8191201130125690634266) (lf 963883583311200390) (lf 963883583311200390)) (lf 127558852591782) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 95666438012974) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 1130517867491098672) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893197963) (lf 7674593220167616217120) (lf 13893197963) (lf 13893197963)) (lf 1941707)) (node (node (lf 7600770206283894702214) (lf 8486430102297896402974) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 6493920524759159963662) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027440332) (lf 7969840217733447778360) (lf 14027440332) (lf 14027440332)) (lf 8121131093)) (node (node (lf 7895918115861830975622) (lf 918833287546896436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511308765289616048152) (lf 6493929535256949604372) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1117012018962530456) (lf 1024113)) (node (node (lf 18144022421519) (lf 981901274516242516) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325179) (lf 7305658333195195957270) (lf 17114325179) (lf 17114325179)) (lf 140202699612319) (lf 3457357))) (node (node (node (lf 1368199) (lf 113258758275150) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 5534662810227242549260) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 7969840204539308245024) (lf 114912724033677) (lf 114912724033677)) (lf 2072813)) (node (node (lf 10805715087) (lf 1134993975838375966) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 5903651735997144842254) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 8191291221909447508030) (lf 14698602707) (lf 14698602707)) (lf 8121147479)) (node (node (lf 14563942553) (lf 927843785336537146) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 7305631310497920057364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9224362949183415074970) (lf 3244301)) (node (node (lf 86441664369572614550798350) (lf 1035947768579670106) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 104466222612656) (lf 8191210135125922136086) (lf 104466222612656) (lf 104466222612656)) (lf 761937) (lf 3539291))) (node (node (node (lf 1812062219) (lf 126452763590758) (lf 1812062219) (lf 1812062219)) (node (lf 12550791339) (lf 8559964867118130970636) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 8191291205416773091360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449731119)) (node (node (lf 14161191059) (lf 9298113870836938735660) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 7674566188674247294990) (lf 1466531) (lf 1466531)) (node (lf 134704738771093) (lf 8191345279398627213400) (lf 134704738771093) (lf 134704738771093)) (lf 1040507)) (node (node (lf 8043618172539877081226) (lf 9372080998813587701818) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 8117414150532183326740) (lf 12685107381) (lf 12685107381)) (lf 139103053766861) (lf 3490079)) (node (node (lf 8191075032088930599054) (lf 1144052852273938544) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14295802051) (lf 7969714100451206758426) (lf 14295802051) (lf 14295802051)) (lf 134156258181316) (lf 3359091))) (node (node (node (lf 112711552835723) (lf 1135043454599921784) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 7305703363693911605260) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297862) (lf 8117423166527531106340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958515)) (node (node (lf 14295670933) (lf 8043735274921919152174) (lf 14295670933) (lf 14295670933)) (node (lf 9002839869819446395028) (lf 8117414147233648443406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122609976631447) (lf 1139548160517701820)) (node (node (lf 14832607393) (lf 9372081008709192351820) (lf 14832607393) (lf 14832607393)) (node (lf 1564735) (lf 8559982887014198624278) (lf 1564735) (lf 1564735)) (lf 8523604047) (lf 3277113)) (node (node (lf 12013838499) (lf 1130525562327777302) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 8191210137324945391642) (lf 4899528773) (lf 4899528773)) (lf 16712016103) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1130500274231050272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 8191291202118238208026) (lf 5302231115) (lf 5302231115)) (lf 1007725)) (node (node (lf 1171471) (lf 783713204097630238) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 7674674273965792755724) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 8191201136722760400934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 679987)) (node (node (lf 10256524826167014998022) (lf 981880383795314734) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308695) (lf 8191210130727875624974) (lf 12819308695) (lf 12819308695)) (lf 999917328870719638) (lf 140204511707358)) (node (node (lf 846764701211852940) (lf 981897975981359182) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1564859) (lf 7231844335302459260950) (lf 1564859) (lf 1564859)) (lf 69825364451407) (lf 3473723))) (node (node (node (lf 565253) (lf 98964972896308) (lf 565253) (lf 565253)) (node (lf 15503515811) (lf 1130517868296405052) (lf 15503515811) (lf 15503515811)) (node (lf 51132727140421) (lf 7674638256163890004000) (lf 51132727140421) (lf 51132727140421)) (lf 2056395)) (node (node (lf 1140973581) (lf 954849989938020382) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 5903633721598635327502) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 8560145035292481929272) (lf 1728595) (lf 1728595)) (lf 16980582645)) (node (node (lf 2214797333) (lf 981883682330198068) (lf 2214797333) (lf 2214797333)) (node (lf 1515689) (lf 8191029990041315360788) (lf 1515689) (lf 1515689)) (lf 104576584825608357357961242) (lf 3416479)) (node (node (lf 52231030448159) (lf 9372081013107238862932) (lf 52231030448159) (lf 52231030448159)) (node (lf 12819341497) (lf 8560081966206000955414) (lf 12819341497) (lf 12819341497)) (lf 1144036915530088654) (lf 3375445))) (node (node (node (lf 1187975) (lf 116557293158484) (lf 1187975) (lf 1187975)) (node (lf 15637815465) (lf 6051198665889813790732) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 7969849211738563002400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906480301)) (node (node (lf 14026940557) (lf 783720900679024684) (lf 14026940557) (lf 14026940557)) (node (lf 11879702673) (lf 7674539167076483022862) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 7674737355146901635140) (lf 1744981) (lf 1744981)) (lf 8121032793)) (node (node (lf 32437673615371) (lf 963872582355566650) (lf 32437673615371) (lf 32437673615371)) (node (lf 103916399648923) (lf 6789140490831622602772) (lf 103916399648923) (lf 103916399648923)) (lf 8389369947) (lf 3260687)) (node (node (lf 88521357582479) (lf 9298276025712291807322) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 8117504223624242528278) (lf 4765294659) (lf 4765294659)) (lf 729121) (lf 3424615))) (node (node (node (lf 10403045515) (lf 136348368306288) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 6493974566855176880140) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 8560280130087163756576) (lf 114912858300559) (lf 114912858300559)) (lf 17114718383)) (node (node (lf 14161240211) (lf 1116987273641852972) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 6936714440123032567822) (lf 33538930286629) (lf 33538930286629)) (lf 9003002018649834291348) (lf 2056411)) (node (node (lf 10403094669) (lf 954875278705459276) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 8560226080294565445652) (lf 12685107373) (lf 12685107373)) (lf 16980353237) (lf 3277089)) (node (node (lf 1318945) (lf 1130491476929937422) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 7674584209669826576410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892455) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 1134993976442454046) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 1130524463487221792) (lf 12148056227) (lf 12148056227)) (node (lf 5302214667) (lf 6789140497428692369440) (lf 5302214667) (lf 5302214667)) (lf 909355)) (node (node (lf 113809185431691) (lf 9297969747952281223198) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189316623) (lf 8117504218126684389388) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465225) (lf 7674737344151785357360) (lf 5436465225) (lf 5436465225)) (lf 2007219)) (node (node (lf 10671562903) (lf 1116988373153480750) (lf 10671562903) (lf 10671562903)) (node (lf 104465954128038) (lf 8117504219226196017166) (lf 104465954128038) (lf 104465954128038)) (lf 5973401625) (lf 8523849849)) (node (node (lf 990895282450497676) (lf 9371981930616901648462) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1564831) (lf 8191075027137100775446) (lf 1564831) (lf 1564831)) (lf 69825364418591) (lf 3547567))) (node (node (node (lf 1613957) (lf 102263641997370) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 1130525565414785092) (lf 3288670247) (lf 3288670247)) (node (lf 59928551661581) (lf 6936804522011184791584) (lf 59928551661581) (lf 59928551661581)) (lf 1941613)) (node (node (lf 2214731789) (lf 9371909846634584522782) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 7010438366023221690382) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151171) (lf 7969930291925018607676) (lf 5839151171) (lf 5839151171)) (lf 2072821)) (node (node (lf 10805780631) (lf 1116991671688364084) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 7305604288900155785236) (lf 16711622809) (lf 16711622809)) (lf 122610379350227) (lf 3211529)) (node (node (lf 34636696870927) (lf 9371981935014948159574) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819308705) (lf 8191183113528157863958) (lf 12819308705) (lf 12819308705)) (lf 1144036915261587614) (lf 3473751))) (node (node (node (lf 1384581) (lf 1135024762768031830) (lf 1384581) (lf 1384581)) (node (lf 3959808043) (lf 5682272791614206427148) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 7305793446681575456800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584211023)) (node (node (lf 7674638256168252850316) (lf 837764096207568940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 8559982882616152113166) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 8191345269503022563398) (lf 119311307530437) (lf 119311307530437)) (lf 136905641107641)) (node (node (lf 14698143899) (lf 9371927876426256826426) (lf 14698143899) (lf 14698143899)) (node (lf 9224218816401005428890) (lf 8117360107336654782484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6241820749) (lf 3162391)) (node (node (lf 122606218076311) (lf 1135033558256975974) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 8560280124589605617686) (lf 1613893) (lf 1613893)) (lf 811075) (lf 3441003))) (node (node (node (lf 13624369291) (lf 138547391594608) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 8117288045344570212364) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945487) (lf 7674674287159932289060) (lf 122609573945487) (lf 122609573945487)) (lf 7584161841)) (node (node (lf 10182981059645284720644) (lf 9372062976718496792620) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64324987297813) (lf 7674638246268285353998) (lf 64324987297813) (lf 64324987297813)) (lf 103367511432038939215052822) (lf 8389566525)) (node (node (lf 14832328845) (lf 981896876469731404) (lf 14832328845) (lf 14832328845)) (node (lf 16980091061) (lf 7010456384819777716246) (lf 16980091061) (lf 16980091061)) (lf 6376087639) (lf 3309863)) (node (node (lf 10805829785) (lf 936826796073680910) (lf 10805829785) (lf 10805829785)) (node (lf 127007486173379) (lf 8560081968405024210970) (lf 127007486173379) (lf 127007486173379)) (lf 131407277777063) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 94567060602924) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 855780692867924016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 8117306070738196004896) (lf 13758980235) (lf 13758980235)) (lf 109412288176133264657432618)) (node (node (lf 113810124955787) (lf 8043699237328807100446) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 8560280119092047478796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965261) (lf 8560280138883256778800) (lf 7583965261) (lf 7583965261)) (lf 137455329755314)) (node (node (lf 118208171532435) (lf 9372080992216517935150) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465551376534) (lf 8560280120191559106574) (lf 104465551376534) (lf 104465551376534)) (lf 136903762026649) (lf 1040497)) (node (node (lf 18144022454287) (lf 9298276019115222040654) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325151) (lf 7674584207470803320854) (lf 17114325151) (lf 17114325151)) (lf 122610245099679) (lf 3260743))) (node (node (node (lf 581639) (lf 1135019265209892940) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 1130525566220091472) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 8191183119025716002848) (lf 114912724082829) (lf 114912724082829)) (lf 8389501005)) (node (node (lf 5436088337) (lf 1035914783230836766) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 8117243010447808053262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698586323) (lf 8191246185913173721150) (lf 14698586323) (lf 14698586323)) (lf 2007221)) (node (node (lf 12416393365) (lf 9372080995515052818484) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 6789122476433113088020) (lf 1531963) (lf 1531963)) (lf 9224371956933029675210) (lf 3326217)) (node (node (lf 52228882882575) (lf 9298276023513268551766) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685025441) (lf 7674701301061115166742) (lf 12685025441) (lf 12685025441)) (lf 778321) (lf 3440987))) (node (node (node (lf 756688309946728580) (lf 1135026961791287386) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 12550774955) (lf 7305586270103599759372) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 8117459193125526880288) (lf 44535523106831) (lf 44535523106831)) (lf 7449927727)) (node (node (lf 10134659219) (lf 927836088755142700) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 6936696425724523053070) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 8191345275000580702288) (lf 121510599237781) (lf 121510599237781)) (lf 1121530463204868280)) (node (node (lf 14698373275) (lf 1144016568390123578) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 8117396136133673811988) (lf 68723570860085) (lf 68723570860085)) (lf 121510733455565) (lf 3408159)) (node (node (lf 122608365592727) (lf 9372081023002843512934) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953832472922519257092) (lf 7010483408616565243930) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16443580613) (lf 3408241))) (node (node (node (lf 81000834017446539126980612) (lf 139646903238768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 8191093036038052151308) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439694991) (lf 8117414159328276348964) (lf 122609439694991) (lf 122609439694991)) (lf 1007733)) (node (node (lf 12147957909) (lf 9298077843139431333934) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 6936804512115580141582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 122610110881991) (lf 1139548161054703836)) (node (node (lf 14832378005) (lf 1144026463994773580) (lf 14832378005) (lf 14832378005)) (node (lf 139100905971885) (lf 7969687076654419230742) (lf 139100905971885) (lf 139100905971885)) (lf 6376054863) (lf 3506479)) (node (node (lf 2617548835) (lf 1130525562193559572) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7674701303260138422298) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857387475110) (lf 3473789)))) (node (node (node (node (lf 7158066364012550996100) (lf 95666572230702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 1130524464560963632) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698504387) (lf 8117315077937450762272) (lf 14698504387) (lf 14698504387)) (lf 1941675)) (node (node (lf 7600842263877932630150) (lf 927828392173748254) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 6936642382528994508814) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912791199888) (lf 8117414170323392626744) (lf 114912791199888) (lf 114912791199888)) (lf 8121131061)) (node (node (lf 1253401) (lf 927840486801653812) (lf 1253401) (lf 1253401)) (node (lf 1515701) (lf 6789077440436839301140) (lf 1515701) (lf 1515701)) (lf 136354006220952) (lf 991345)) (node (node (lf 34636831121431) (lf 9298140914424935563348) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551866527) (lf 7231916392896497319958) (lf 140200551866527) (lf 140200551866527)) (lf 140202699579599) (lf 3408207))) (node (node (node (lf 1630343) (lf 1135020364721520718) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 5682236762817187397644) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 8117414157129253093408) (lf 130306960662733) (lf 130306960662733)) (lf 1941709)) (node (node (lf 11879456911) (lf 1144001175227334686) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 6493947546356924235790) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 8191327250706466537534) (lf 14430134467) (lf 14430134467)) (lf 8523800679)) (node (node (lf 14564139161) (lf 9298086856935755857978) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 7674566191972782178324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 9224371956382669815962) (lf 3260685)) (node (node (lf 86441664369572614550765582) (lf 9371981937213971415130) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 104466222612640) (lf 8560145016600784257046) (lf 104466222612640) (lf 104466222612640)) (lf 6241787937) (lf 3318163))) (node (node (node (lf 9597722763) (lf 126452897808486) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 5903651734897633214476) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 8560226086891635212320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718439)) (node (node (lf 10403111059) (lf 963864885774172204) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 7969714093854136991758) (lf 1466515) (lf 1466515)) (node (lf 9003002018649834406084) (lf 8560280160873489334360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007707)) (node (node (lf 10805797013) (lf 927853680941187148) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 8191201126827155750932) (lf 12685107373) (lf 12685107373)) (lf 14832853197) (lf 3522847)) (node (node (lf 8191210140627843104918) (lf 9372081032898448162936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295867589) (lf 8117288053041151606810) (lf 14295867589) (lf 14295867589)) (lf 134156258181284) (lf 3391859))) (node (node (node (lf 13758505101) (lf 1144050653854679160) (lf 13758505101) (lf 13758505101)) (node (lf 130304007577741) (lf 7674638245168773726220) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 8117504231320823922724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974947)) (node (node (lf 7822230218758660702340) (lf 954858786031042606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 8191201123528620867598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 999917878962176198) (lf 9335178535360133824700)) (node (node (lf 12684796045) (lf 954876378217087054) (lf 12684796045) (lf 12684796045)) (node (lf 34638576082975) (lf 6493974572352735019030) (lf 34638576082975) (lf 34638576082975)) (lf 6375989279) (lf 3309881)) (node (node (lf 12013854883) (lf 1130491477735243802) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 7674728324857902694426) (lf 5436416071) (lf 5436416071)) (lf 136904835915945) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 86870344990750) (lf 1204357) (lf 1204357)) (node (lf 10773132750418941878276) (lf 855771896774901792) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 6107537483) (lf 8560226083593100328986) (lf 6107537483) (lf 6107537483)) (lf 893003)) (node (node (lf 43433863667727) (lf 9297942726354516951070) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 8191201122429109239820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 8191201142220318539824) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 84023517438318590189256710) (lf 9298140893534214635566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819259559) (lf 7305793436785970806798) (lf 12819259559) (lf 12819259559)) (lf 1777753) (lf 140204511707326)) (node (node (lf 990879889287708812) (lf 9298140911126400680014) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819325103) (lf 7674566193072293806102) (lf 12819325103) (lf 12819325103)) (lf 52232909873183) (lf 3506491))) (node (node (node (lf 1155205) (lf 98965107114036) (lf 1155205) (lf 1155205)) (node (lf 15503581351) (lf 1130525564877914172) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 8117360113933724549152) (lf 44535388872717) (lf 44535388872717)) (lf 2056363)) (node (node (lf 2214731791) (lf 9298113863140357341214) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 6493929531958414721038) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 8117504242315940200504) (lf 5839167571) (lf 5839167571)) (lf 2040053)) (node (node (lf 3825410069) (lf 1035926877858742324) (lf 3825410069) (lf 3825410069)) (node (lf 1515673) (lf 8559964871516177481748) (lf 1515673) (lf 1515673)) (lf 104576584825608357357895706) (lf 3514795)) (node (node (lf 17044242358287) (lf 981902374027870294) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819341489) (lf 6936804516513626652694) (lf 12819341489) (lf 12819341489)) (lf 1004422578034032798) (lf 3424597))) (node (node (node (lf 1253511) (lf 1135023663390621780) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 6493920523659648335884) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 8117423164328507850784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 11879587985) (lf 810742498443296812) (lf 11879587985) (lf 11879587985)) (node (lf 11879686313) (lf 7969687072256372719630) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632900) (lf 8191246189211708604484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121032761)) (node (node (lf 50031738740763) (lf 9371909862027747311674) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 7674584206371291693076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 51133398294605) (lf 3195157)) (node (node (lf 122606352326807) (lf 9372063002007264231514) (lf 122606352326807) (lf 122606352326807)) (node (lf 13624729795) (lf 8191291199919214952470) (lf 13624729795) (lf 13624729795)) (lf 663585) (lf 3457383))) (node (node (node (lf 11476787339) (lf 136347495825415) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 6936696424625011425292) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 8560289137286418513952) (lf 122609573945543) (lf 122609573945543)) (lf 16040714415)) (node (node (lf 1220629) (lf 1135001672419770412) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 7674584203072756809742) (lf 33538930286613) (lf 33538930286613)) (lf 1761367) (lf 2056379)) (node (node (lf 12684845205) (lf 9298113888429124780108) (lf 12684845205) (lf 12684845205)) (node (lf 16980091067) (lf 5903651740395191353366) (lf 16980091067) (lf 16980091067)) (lf 16980353229) (lf 3227941)) (node (node (lf 1297054836638023696) (lf 1130500273023090702) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 98531217785703672605851654) (lf 7674638252865355120666) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 108203214782563847118798918) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 1134993976576671774) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 1130525562998865952) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893214411) (lf 6936714450018637217824) (lf 13893214411) (lf 13893214411)) (lf 811083)) (node (node (lf 113810124972175) (lf 837756399626174494) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 8191291194421656813580) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 8117504237917893689392) (lf 62127843434569) (lf 62127843434569)) (lf 2056403)) (node (node (lf 118208171548823) (lf 1135002771931398190) (lf 118208171548823) (lf 118208171548823)) (node (lf 104465954128022) (lf 8191291195521168441358) (lf 104465954128022) (lf 104465954128022)) (lf 136903762043093) (lf 8523849841)) (node (node (lf 990895282853150860) (lf 1117005965339525198) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 2089151) (lf 8560009908611962896406) (lf 2089151) (lf 2089151)) (lf 69825364353055) (lf 3195205))) (node (node (node (lf 122887) (lf 1135009369605242938) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 1130525565549002822) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 7010591498306157215776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389533805)) (node (node (lf 3288473613) (lf 981871587702292510) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 7231799294908138962958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839151123) (lf 8191291220809935880252) (lf 5839151123) (lf 5839151123)) (lf 16980549845)) (node (node (lf 12416393367) (lf 1135006070466281524) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 7674539170375017906196) (lf 16711622837) (lf 16711622837)) (lf 122610379350171) (lf 3227913)) (node (node (lf 52228882915343) (lf 1117010363386036310) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819243169) (lf 7674692293861860409366) (lf 12819243169) (lf 12819243169)) (lf 778333) (lf 3490135))) (node (node (node (lf 1253521) (lf 1144031962157006934) (lf 1253521) (lf 1253521)) (node (lf 3959775267) (lf 5903633720499123699724) (lf 3959775267) (lf 3959775267)) (node (lf 8707854109071898083468) (lf 7674728328156437577760) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584210991)) (node (node (lf 1543675923) (lf 9371783753541599313964) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 6051252710184853962766) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 8117540284307098763344) (lf 119311307530389) (lf 119311307530389)) (lf 136904835801273)) (node (node (lf 12550627475) (lf 1035930176393625658) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 8191147083631627206676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389369941) (lf 3211543)) (node (node (lf 105014032031887) (lf 1144040757645934694) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412128323) (lf 8560289131788860375062) (lf 46734412128323) (lf 46734412128323)) (lf 811043) (lf 3457387))) (node (node (node (lf 7453250302387237781643) (lf 138546787516423) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 8191075021639542636556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 8117396144929766834212) (lf 131405666967695) (lf 131405666967695)) (lf 7583965233)) (node (node (lf 12147925139) (lf 9372080991117006307372) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 8117360104038119899150) (lf 103915996995749) (lf 103915996995749)) (lf 103367511432038389123694614) (lf 114852565098911132447113276)) (node (node (lf 14832607387) (lf 9298140910026889052236) (lf 14832607387) (lf 14832607387)) (node (lf 1548461) (lf 7231817313704694988822) (lf 1548461) (lf 1548461)) (lf 6376087631) (lf 3440941)) (node (node (lf 1319065) (lf 1130517865209397262) (lf 1319065) (lf 1319065)) (node (lf 127008023044291) (lf 6936804518712649908250) (lf 127008023044291) (lf 127008023044291)) (lf 130857454854342) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 1135001673023848492) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 936845486160740400) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 8191093047033168429088) (lf 13893198019) (lf 13893198019)) (lf 1958125)) (node (node (lf 113811198828687) (lf 9298077834343338311710) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 5534689832924518449166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965257) (lf 8560289146082511536176) (lf 7583965257) (lf 7583965257)) (lf 2007157)) (node (node (lf 14429642899) (lf 837768494254080052) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 8560289127390813863950) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 136354006221012) (lf 8389599345)) (node (node (lf 34636831121435) (lf 9372062995410194464846) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325103) (lf 8117306065240637866006) (lf 12819325103) (lf 12819325103)) (lf 140202699612367) (lf 3342663))) (node (node (node (lf 1171591) (lf 1144026464598868044) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 1130525566756962392) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849541) (lf 7231970441589584003104) (lf 121509793849541) (lf 121509793849541)) (lf 8389500973)) (node (node (lf 5436219409) (lf 9371981904228622581790) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 8191029986742780477454) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 7969930293024530235454) (lf 14295916739) (lf 14295916739)) (lf 16443416757)) (node (node (lf 14563877013) (lf 918836586081779770) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 6936696429023057936404) (lf 34638710399003) (lf 34638710399003)) (lf 9224371956933029675162) (lf 3178765)) (node (node (lf 52231030431767) (lf 9372062999808240975958) (lf 52231030431767) (lf 52231030431767)) (node (lf 12416589985) (lf 7969849206241004863510) (lf 12416589985) (lf 12416589985)) (lf 778273) (lf 3473755))) (node (node (node (lf 1006739467) (lf 1135026961925505114) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 7674521151578461880332) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 7969930276531855818784) (lf 52232238784527) (lf 52232238784527)) (lf 8523735119)) (node (node (lf 10403094675) (lf 9371873825534146887724) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 7010483402019495477262) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 8560280156475442823248) (lf 134704738771141) (lf 134704738771141)) (lf 136904768684216)) (node (node (lf 120409073901723) (lf 9298276008120105762874) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 7674692292762348781588) (lf 68723570860077) (lf 68723570860077)) (lf 139103053766869) (lf 3440927)) (node (node (lf 122608365592719) (lf 1135043453861691504) (lf 122608365592719) (lf 122608365592719)) (node (lf 117111747289283) (lf 7231844337501482516506) (lf 117111747289283) (lf 117111747289283)) (lf 15637979301) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 139646433361927) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 7674593209172499939340) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439662223) (lf 8191201135623248773156) (lf 122609439662223) (lf 122609439662223)) (lf 958563)) (node (node (lf 14295441557) (lf 8043708253324154880046) (lf 14295441557) (lf 14295441557)) (node (lf 9002857885867424759972) (lf 8191183109130111352846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122610110881943) (lf 1139548161054703804)) (node (node (lf 12684894349) (lf 9298276018015710412876) (lf 12684894349) (lf 12684894349)) (node (lf 16980091061) (lf 8117261029244364079126) (lf 16980091061) (lf 16980091061)) (lf 8523604055) (lf 3309873)) (node (node (lf 11208532131) (lf 1130517865746268182) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 7969849208440028119066) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1908841) (lf 3506557)))) (node (node (node (node (lf 106501) (lf 1135002772535476270) (lf 106501) (lf 106501)) (node (lf 10847144904496058220550) (lf 1130525564072607792) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698504331) (lf 6789194540624220913696) (lf 14698504331) (lf 14698504331)) (lf 2056431)) (node (node (lf 7600842271574581174406) (lf 9298086841542593069086) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155303) (lf 7674512145478718750734) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912791199888) (lf 8191201146618365050936) (lf 114912791199888) (lf 114912791199888)) (lf 8389566549)) (node (node (lf 1677910037) (lf 9371873829932193398836) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 6936651393026784149524) (lf 12416622761) (lf 12416622761)) (lf 136354006204568) (lf 3162371)) (node (node (lf 52229017165847) (lf 1117009263874408532) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819226783) (lf 7674638250666331865110) (lf 12819226783) (lf 12819226783)) (lf 122609976598687) (lf 3440975))) (node (node (node (lf 204817) (lf 1135020364855738446) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 5903597691702104670220) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 8191201133424225517600) (lf 121510062301325) (lf 121510062301325)) (lf 1941677)) (node (node (lf 14026940559) (lf 9298275992726942973982) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 6936669404126758780942) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 8560262132181328658494) (lf 14430134419) (lf 14430134419)) (lf 8523800663)) (node (node (lf 7969822190145161576596) (lf 9371873833230728282170) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 8117288049742616723476) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1810525) (lf 3162383)) (node (node (lf 86441664369572064459407374) (lf 1117012562409291866) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 104466222547104) (lf 7674728322658879438870) (lf 104466222547104) (lf 104466222547104)) (lf 761889) (lf 3375457))) (node (node (node (lf 10403029131) (lf 1135033558861054054) (lf 10403029131) (lf 10403029131)) (node (lf 12550758563) (lf 6493947545257412608012) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929432590) (lf 8117540257918819696672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040911055)) (node (node (lf 12013723795) (lf 981879284283686956) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 8117288046444081840142) (lf 12550824099) (lf 12550824099)) (lf 8117540287063797563540) (lf 1007675)) (node (node (lf 10805797005) (lf 9150512914241415659596) (lf 10805797005) (lf 10805797005)) (node (lf 1548475) (lf 8117423157731438084116) (lf 1548475) (lf 1548475)) (lf 16980353243) (lf 3178785)) (node (node (lf 8191210140627843104910) (lf 1130524462145044492) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954875284410613892) (lf 8191075029336124031002) (lf 954875284410613892) (lf 954875284410613892)) (lf 129757942939812) (lf 3424627))) (node (node (node (lf 112711552868493) (lf 1144052852743716988) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 8117360102938608271372) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 8191291207615796346916) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974899)) (node (node (lf 1237015) (lf 9298113871936450363438) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 7674701296663068655630) (lf 12819308723) (lf 12819308723)) (lf 999917878962176150) (lf 2089087)) (node (node (lf 14832279693) (lf 8043744299713359953998) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705583) (lf 6789122477532624715798) (lf 69823216705583) (lf 69823216705583)) (lf 8523603999) (lf 3359035)) (node (node (lf 12013887651) (lf 1130507970409906202) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 7674737332057157451802) (lf 5436416069) (lf 5436416069)) (lf 16712016041) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p20856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9429d4cfb8ab633ea37cc6e10df1027601b809c814300dc050411b8072046a04fc037013d026601b8098813700dc04d4083804e020a07ec02901f90856015821487bf00b41ef43478dce0d1a1a4c6e706910d2e373834a869b1b9c1a646fd8dc21bf237dc6e10df51bde37086f68deb1b8437a4465806e11924a5c6d91295376e36c8dda9af31b946bc4de586ae378e0a3877f19d91c7e38f80029bc31b5c36886a90a3132b604c806700d301a43154c3b84c2097c34a84bf897a12fc00e4c39995a30e42e08c3a995b171c2e28cac8bd319442f44465817e11946ef43c7878e0fd26efc0690135252e36e86df129537762bf85711161376e36e86db1391376632a86bd0e01375e202848908b9375635485150da5374e34586d29ba31aa428786d2930f15ec2b889869b9f04c409786d2996b1aa425a86949883305c5a082e918692cee59e8a9908aa2cea5ebcb051976115465a4b8598822b5c22a8c4295b32b645c281a717ad2f765ee8b8b034e2b7a196c32d021a0c3a6e6c68b09e61b4a67ac24d19e9372e25585830a491e863ec87a09b930ca41e04dc7988617046224dc58ee61e126e1cad305d22a6268ccd190d0d36c66d880429b830ca41c2830c9b7f0ca41c6830c9b7b0ca41c683c09b770ca436847c58f8a1f9c3cf4db986fe28a2397c7e50e5e010a6dbc12f00a936d614f82289b6713d427c81e09b4b369c46786d28e9b1fa43a648cf827236923eec7f10fba1a1a3b1c7630ea11d1e3f587469197232c1aa88ce9b631ce43964daf8b6e28323bcc7e50ef20c626d6c0cf020d25fe371897f1b5715b42b78571130525fe37286e312df25bc4d48575131125be2bb857b12fd259e4b785410a86259a4b7c96f0a9a26726d4c03900760c523efc7e70fbe1a1a39fc7e90e7d1d8e3f287628e731fac39c4da78276369606380549b47032402a4da18e721fac3a747678fca1d9a6cfc0bf00a9367609e80549b37092c1ab833c9b330cf43ac852a89cb0c5418680dd025e046a26fc4df0d161392685c53b0c56130c260825704a7094c00e47ab819212820a5c14b1a151e260b0816f188d1d663c4878d0f751d5e3ac845f0b82171c27681bd0f561f9c3ab47598f3e1e843f387d90f561d6427685c50379365e371865d0e0d155e37285569b2b1b8435785650de9364e3f387aa8f97193424586150f96116a3d1c7c10f45364606580549b1f1e343c447c78fb21f1a6c6cd110fd9362e255856d0a45362636f81470ae6149a6c3c0cb094536161af8155070d35362e58d4c9b0702f404d4d8187c6179a6bfc6e705b20e141a74d7d881e11126bdc6e7070a0b641a44d79882612d42aa853a9abb1b9c672834d19ce0b7c1708d5c9aef1d942f6c5ed00853396373862904be09846724d6786be359a6bac2410c011f2e3e587f10f391df63de877c8f9f1f3c30a4d5b8dce1a4c16f82e11ab614f23f7c6e70a6e1a4c1a747258e4a1fba1c3c6e704b60e1c1a54d73812e12026b8c3dd0889359e0a58d669adf191404082848f631fec3d84d6d87e233826b5c6af0aca1be26b4c50909d5359e37382d907320d226b2c4b7097200726aac6e702ae35526b1c1190629105e20d8417003917ae2e585ea8f93197c1f885f48e531ca43e486148f7318543f687fb0f911c9e39387b89ac302041434d5f8fe21eca6aec41f1ab7107400e4d59882a104400e4d0f9a1e1eca6abcd4f0ffd355625d85950a791e6e3ec879a8a8f12a42a385229aa704641874d518d2614126a5c2d906c2352a6a7c7e70f8933be67786149a9b0f8c2f54d4b8c46187c1c283469a831c046a082929a9318543db87d90f9d351e25384e88aaf1abc2ab86f4992f19bc3358c969a8b1ec43fd87ec8ee71f643b94d438db609341bf82970e0235063b987d9100134fe050809f0022013c08d4d3d81aa03f2398c8c711961c3c46445ed8fa61cc217ec03b0bda0a8c11442f585ea1a3417e4d3b8e8e1fac3b04d39897614da06dc0ad03cd036606d80d90d2934de168830e9a6b13c434a4d33805204d402a4283847208dc1414c4d989a0ff41fd8c4e989b314c1ff8c4c88e311c41e383f29a63197c207862a9a5f00ec11d80549a5b05940b58b369a57119c2504d29807a015262ec66d0cde3172693c6e30d291e4e3f487929a471b8c6914d25868206fc3c0c7810fe21d523bfc6d90efe1e1c39487270fda1ee429285270cf2181c3774d238cca0e4c3834d2186fa021c0dd4d1f8dc218ec35686f686670cc419980549a3b0ca41c583bc8c23346c37787ed0e521dfc3ed83390c221a1a68dc6030c121a1c19c8d198fbe1f9c3c14d17809e146268ac4a70a1213a2689c667090934463fd877e9a1f1c943fe41e38232078a218c489080a10c2671cce30a7934363738d0b84aa0d741a54d098dc2190c1bc86a50ded1d0e3a887e50e85341e37284130a7533ee370864108261bf4345853a99e7273c67989cb19f61c444e686e10d4a18ec37b4d05828e0d02681c6e50976164420c85349a031b9425d8591083214f267fc21319fb0f742f14cfb939e0dcc38889cc99f31ff467bc7f10f0133d6167833899e71c4c4e74cf1828e09342928685068133be3f887ca99db1b740a3833c99d703ec17c4ce98d5e1bf2673c53b0d260d32672c53b19c71304261801c99c3198411385f499bf15d420283e308b5) (ReplayFast.packedGroup 6 0xca46e8472d8c121bba15fc37d057d0bf635a86948377399c0dd42bf849a051c205865b010e390c69084611ca206fc14b80b507fa08b415f81210e5906ee29f838f0e0e198c34387bb0e4e363c3fb81bb06a20dbc1b589210dde182431b88c7119a0b3c104c147067d06ee29f838f0e0e198c34386231b2e348c17e853f0d0e1c9c3fb87bb1b1e1ba42908569041224843e083291c7e051c0dd86ef0c120cfc67682cf06fa23c20ddce7b06aa0df40dd891c8f830ef41dd830d03e208e4165822903ee1f02104c31d077a0eec18681f102ea08e416582f5041208a2343ce6d028e25046cc893a85fb0e3c38386631b2e348c39382d112420b3436e85210322169c17e8e79028e25044a789510952172c35c86869cf314fc38c8e789cf723cc1aa88f09cf32544486898f06fa06ea17ec2db0d1a0ca46dd86d3077613dc17e83129ccf0e6c16c8e670e0d39de04383e308c1396631a8e589ceb1aa4739c3290da5394e25485249237246c725891c92d725ac293859d1ca50b4e1b182d29ce31c943774e6f8816196c2304e6d8a4a149c254840b12f939ae2038d889c4f197c713460f8c1e148a72bc6a10c6e395a734c37b0e11399e311834f02de0d1a490c6a10d3e2482732c2c1077d1c3638689be9cc718d43774e618c6a382272fc6ab065e1b4a72ec71313ad396e38889c29cb318dc4684e5786b21bba169c2d30691395638c871113b1138635b80fb09c125ae2938525080e12ac4b54e538816101c4ae4443888618aa67fc6b319fd3946043865b0529393e040864504a20b041424bb78326065c5db4e4d8d321a7c4cf4d779aee079a0ddc40b0376149c3db85c70f42390a725c0870cb6375a6b4c4a71ad1392638c890c9c8f191404084c9098e039c1e6818508920ebc722c6290509390e20580870cb61172720c77f067538fe38c89508377102c043852703761d743dd4e3d921a1c644874e3b8276147a71cc04f094538de16982f884ff09fc3154e358c7e178a719c04f0a3d388e2098e229c6304ec28e4e2f84aa0d1a716c4130aba14ea715c067014138a612f82611ac9389e1f8847a9bcb17ec6f24e258cba1c12711c6450102112a710c6a30fbd0e1e1af83869c3f1c9c29244dd896a137270ec6610bdd1ebe0fd82148f1f05541af8d5c8f17155425a8e0507ba147409b84e287ab1ebc34343d38f1e0f52021c3d30f16010a70dc63b1bed386636d8381059e1c043ee87fc9c2f1c9c3434e1580ca0262709c2470c011dde2748d930f691cb63bb872c9c23096c1a34e0f9c12149a706c0650141379631e8de49c1712cc1ee856309b938266a286ee9c0f18dc3774e05896a15541ee84dc9c071aac17c4e0182121d343914dff8a2637f635386d29ae318f46b84dfb80ca360a6fcc065013537de1b986fa9beb092c68d4df3858a0b0c02a4df18a86101c3e84def872619943854ded859e0d026f5c3730df137a61b98d1e9bcf18f43598de587ba176a3f5c4890fd5376605f809e9b9719042b086f49b83159c32086fa9b6b159c37a4dad8956152c20385229b371a943684d998952362e20585229b030b2416380549ac3131c6a1c7910f69350625d85349a7f09341a04d2d848a1802692c6630e091e7e3cf8d9309d111f605e809e8207188423e41018202040c38f87228a8f101c2a347578afa1d5a685c6e51a15346e36f8d988f9710143e54d058db6350267ac6df1a4933c61be8cf08c231b643084ce784963792656c037195913966d484e499c71b9467146058c0a346a66fc6c11b0132d632c8d42919f1b9c67347fb8dbe34123f5c65319bd17a62e585e88fd31b6c6ec47e78dca32d23f2c6df19e91f8e0188dac8fc300ec6da47db8486233a3ecc2d91b811f5e36d8dca8fa71b7c6cd47d18dba362a3e7c0391a7d1f063228d608a8f1b742a3479582be34b219ec6df067903a601080e88bcf172c2f34205804608121eac02507a90f4e01283d280eb007c03a4071803e01c2039c01f00e501de00f8076821300c408441078062041a085c031021504160188104811300bc044408b805e022a10fc033043d0876019821c81db008407642078046081a075c02101d50f9e01a83e687d300d41f443e5806a0f9239ac7fb0e691dae3e9876a8e7b1f4c39e47458fa61d123c6c7d30f291d463f287508ebb1e343ae47af8f821eba3adc7c10eb51ef63ec87ce8f4f1f643eb47918fce1e9a3c5c78b0f211e5e3c587968eef1ef43bb476d8f7a1db23b4c7bd0ed11e3e3f5878e8e3f1fa438f46878fc61a1a3e6c7e10d0d1cd63ed86868c2b1f4430a47338f9a1852021c73500851cb639980428e571cb402147238e56010a001c72300051c8639080028fe3201438047b38b120e040a3833b0d0a1b6c19e86130cfe183438087fd0fe21ecc29543398dbe0ce21a0c6df06810cee36f833a867f1b7c19f46ef8db21bba380c6db0e01149e36e85268a571b7429545238dba148a292c6dd0a4914a636e8528878f00f41e34ddf806e377a6c1c0371b05052e373814a85fb08e417e4ce98dc233a26b5c6e11ad534f60148d3c9a731b9469c4471807a11c2114c03b04510fde01e83f687eb00f41fa43f3807a0fca1fcc03d07f11c2637187088e0f1b8c38347058dc61c12385c6e30e1514e637285388a6f1b9429b434f8dce0d3a29ec6e50a7914d637285348a77)) (q (ReplayFast.packedGroup 6 0x136c741400d896a14da003c007001a0152777c00500160152773c1cd1dcd3bb621580728f873a9476f45eb8fba1f0c2f54eeb907e20f46d34e81824a3a02774c06100c618aa773c4f71dc51d463a881089d7f08dc75f405b834e016a241c02109053b960e78e149dc704c449b40c1804e030402a4ed98cc61c2a4b3c103081e11ec74986671db1258e2ce8d2485530aa44b3854f0aa2258a154c54512cd0a7614e82a90c5510d6062843500c6020a074c0d105d203a2770c04f09413b7e09884f702353b76114801301313b6e05c8ed980ba026276bc0ad00e301640384ed5826e135428f4ed380ba0272768c7bd0f0a0cfa767c75f0e9a0412766c73900e13b2e2d185a11d3a128221dc0c50876128a21fc0c5087d3b2611c82289d8f0de437d4ec582a6054400e4ec38cc6168c38549438aee250a760c6170c3a0ad269ec12b1a793afe0fb82149b971abc6e54e49895639221a3c2df04be0d1a75ec5e30482176a75dca8718ee099c6434eb982aa15746ae4eb78176385275ac1571ab6055c130834e9ab71a4c6ad42618c52097c1308ce29cc3104c29a4dad9b5a152c7304cdf8b96337a296c6930a5a14c4672834e9d6719ac22d4d5b8a7a107c6ad4cfd880a116a1b4c6b319f9084e35a821306d20bda734c22906191f3616c83468ceb1ef43e646158cf619dc33a86790c2a1ef439387850a460ce42b58e689d631e8422d4e858dc63a1267fc24b06710b5e3228cfe81df0b5c07782f89d5f18f4222844d0bb603142ff80549d5b0c8c69b4eab87ba138a470c4bb1c59236e7548131023613cc1848ea691b3238446c854511b523862a0854f11c13aa606f80e11d4f1b2c34a420585d20812752c0e101be1a5273fc66105611df609884f90235113e30b86210891111e227861b088d0c5e07483170e971df43a544839cfe1caa179c2f301f9040e08184829d4719743854ea18c023a7e029851c9d3b013c28e443f887e128a74dc0c509413a6635486d09d2f199474ac3a30e153a4e30b862108953a4602884a09d1f032c2504e8d85a20c326a8c1191aa2358a745c661044e17c2744c6b10df9135e21a84410c55133626684d70d291f1e3e387cc9cbb02e472e4e8781c61a52075c0cf01d53a1616886949d070c0434a4e8181a203aa73fc74701d5000600080728ed31da43a54e7980ae39e23a0c7390e810d260748349020d39f616e801c9cf71a341874e7981161d0439c80729cdb017405c809a9ccf10642cc853c9cc700b402a4e5d80ba020a10fc22d043d392635d850b0ada13a268ccd190fc916c651385b11449391e05480a71849016e02d808a9c7f02d40558ad09c5f12fc27f4e07849a0a520ddc1bb0a5e35ee1af8d7a8f771b9c3dd4e03894e13226d2c0bb013d365632f82250be91c3607483498e8e1d3a0ddc1bb1cce270c0c8834906be27046bd838502c60ef4194870c9a970e0c68ec6590e0134160d38ad699d71a7c73147498d3e381a39ec73d0e9125ae2858509133d253e1138314926f037408d4921849239423aec3230eb923ce1cd87068f7f093467647bb85b21a52101c203079a178a0ddcde903751ece32c8d048b930b641c283468ac3197c1f885ee869316ac2d4836105b20e146a5826b06920d1c7088da90c52097c1308163029e0ef41df83250596012c05e80cb003a0fac23f41bb837617242b046878c260d022b0c6870322148429f85a90ac2254c0a38d890a4a101c25489730ac626822b0c53f0ac21c444aa89a3028e394a355c38506520d7c1de45c983761a1c3d887bf0e4e200c3fb87bb1b1e1ed43c885c91caa39744ed45c98a7e1724355895313b60e043d983511a3a243c32c87fb0cff19fc38046ab832214842d487c106521aac1a8836f06d60afc49088f309ee1bbc18786090c6e0b3410488cc8d570ca40c885210b5234741de83c311e60b4472f86ab09ee36ec17b8311048a07dc2fd82288b9314840c885a90f8215a4194853f02f605d40b1875d0b92254c4ed892f0f660b3c1a987fb11ce393c48745c9865217246fe48f386f60e2c3888955122224c4462c3550fc917260f281910a4216a43e083290a0e13dc2e4830f07760c4c34682390076369438888748b931c442e4475d85a2380a2e4c37b1346255434f84a919ce172447484871c8d1a1e1c282d90d0e276c38989d706520d7c1a4816307791a1e1c282d906be0d240b183bd065239522b0c7c11ca90afe1948dfc84d70d7471741bb8376399c0c886e30a420e3c6918d970e0e185c32386630d0e23140a382bf04d612cc2d342bf8a7e25ac293856108162642135c7b70f761d746c7826b0d5e0afc34a48c59b2a254a343c38f0e0e198c3238d971a4606ec733853f0d0e1edc3dd875d1b1e23cc6f4826a857f051c34682cd0dee1fec1a88371067e092c462426b8f421dcc36e886f10d6243c4e6899106fa09342e5840b010e0afc67687bd04d60a52479c53f071e1c1c33186870f6e1e843238d2312a623cc49d80871bae159c49b491b85b608a2478c31d05a21adc1b58cea8ff70df412687fa8377399c0dd838f0e0e198c69186e30a4214fc0c885a709661f0447886950d6e38fc0a385631c9225ac1be824d0f6e1eec3d08d8f0ff60b3c48d48f1832214841c787070cc6169c3e08d230a7e0b342b18e3f028e39244b5837d049a1eec6c787fa8f83) (q (ReplayFast.packedGroup 6 0xf2a789c039006e0762396c51f0a011bde1b986f683db0dcc789410f821e07b47cd460f8fe61fb43ef87b10c1d1c7e67b87250e5a0ce2200c71f08013f5e36187171ca93f5636f824b186b101461a4eb58b363ad27b2c6ad0bc63d9479f4fd3871e3e527cec6411f393a261c08cfe9a870e346a9452383d60e341df437786ee3a22264c4c91a86148a7e8cd730c520ad27e7c2d1063a0c327e6c3a11f213f2e12e82b89f930d7c3e647d386ae1f4c3a44f7388163dca3b1c7070e12198c2d3410b8ec6042a7e3cd0302c634027e2c62305093f0e2ae8e609f83088c1864fbf8d2639f420e853c9da30f641e54e0f9c1e3b4429a4fbd82a6107c29e4fbb8446360a7b4c5cb1ed13ee63118d6e997b0e0c65e4fb786d60c741de4fb582aa35ea7d9c37d010e2c0273fc251058239fa7d8cd1104113ebe0c4818f00be056a7d6c23905951efe1be87be9f5712ec08c859509fd39f616d8e7c8d6305347d543758d62190c1ba86f69f4b18847d24fab8b2a34e23e9cd8d0fa51ee62e586530f713ea617786949f4f14d40b7853c878f0f1c2824fa58976164c29e4f0d9e1a18843824fa38b2e3b6279ec12b1e79078e1cf81e29f431c9c2a34f9f8b0a36627cec55b0df9343e6878d8a9f3707840ee8065013901d602b80a500e93e66040818a9f2f172c2058f6885a705541694f958b261c227c9c5971a4936c61d08db09f2316843844f8f82aa3392382c5930e093e361d087069f17166c7c4c14d1e693dc62098e2d0982130c7b8862a9f0f1d647294f8582823dea623cb031772066c6234105819e047c0824f818a823e02190c2d101ea0c8417c4e958cca168474a4f83805a00ac2f1414b873a052a7c0c56f1b313dfe209844a9efb172c329840b0f7926f64848227137917be32f85ee9e771a7c36c8737894e3d721a5c71f0e6d0d1600982db1e76088c0fc86210832360a12dc25b069e0d2c16f82e1068a188420f841d1b0600ec00e4f7b8a92394a7a2c5491e890e663538f3e82af055c1cc4f799d86263a7bbc4050f793dd604382969ee7196c3de4529807600f42fa4365895214a212ac36504a91c360fb8228820b1c340824f5d8b963d727b8c25d04b200727b7c0e709913db63ac833c9ed712ec34a4f698ca61ca27b3c01b07b23cfa7b2cebf05b6358a7b1c667083218aa7b0c22706193d7e72e81869ebb1b043ef4f5b81ae03f27accd3d030d14a620585289eaf319c57181b5171d3d56015802705013d4e0ad80d7031d006600c815a9ea303940ad4f4f984e3d36577819b17413d2e06180829e9330a45e881ab16f930d631c87bc975b2b545c081b5187d2bde56f8b8b036a318a569cad31766068c5554ad3833e066c57e4aa9955230d45bf81b515a52aa657b8bad03462aa254ccb19168206d454c4e1183462a9a6adc2611ab60d3261ec08715d92ec630b8621088917c62fd85f095f72bec61e819b17610e5e1cb8e109e8f04dc07e4e7f844e39fa7a2c4a90a511fbe01c803703c114e63f786290a710d1634983450a753d0e75f85e29b070ac46c182b89e8309846ad834e9e7f178c75e821487330b641cc834e9ae7199c6b9412f825e046a79ec0d502353cee12c822304013ce67078ec50a6e14e42618ed1883e0072707c4c1083a14d2685c645089923ce36f8ed08f9b23cc3118d0a84ab09543e6454b880e152c7074cff859e0d4c67f4101806204022f5c5cb0bd53abe3538eae8727075c1c94317824e0c5a61dc6e718751f2e31887ca99e31b7c6784289814a0a2278ec0ad1e39250e2b889428f171acc3c54da38072368a074c12701d139e60528e78840b08cc10241bb8ad606ea725c57d1c953cb638d8e5485e704d41794e8d86463a3266fc65319bd391e0558e469c7f02dc71f4e598c5e39626f2c6a71bc9393e1b78e4e9c0b1acc70245e98d7a17a23f1c11f0fc51f8611c87e0817302e47964ed381723b4a761c3a11d853cde333809705712bde0cd819f15ed342e1cd87cc84a702042098d0b089a18ac0a8815307b2094a721c5871c853c4e2af8f129e6b104c2ae85389e67343c380421385a20c741094d9d84863672798c23f0429100620080b70e453cbe35985e09e5b0174736866701313cae35385dc9e53199c23f4f27817a3852144c42b1cf1098e3b081e681db0a2407641ff83fe098a792c13b0192398a791c2451b2101b6036806b0c553c86065824505953c7e06484a29e3b115c0d18e789e3703f40c7449d88da02fc24e4da3825a368a78cc66507461c1a78bc0bd195935ae202842e8a07140c6e684fc856f0dcc6b542af856e188c15742958c9e0a5278ac5fb1d153c4e31d86fa9d8309441608ec105093c4629c853b097616b2135c2d9070a09aa787c63d08953a1e16c83851d0d384616c8e109e1b12ec2c985349e0b0c7469b4e8786520c3a6a0c5951a8136c62cd870881d7047c075474b885201ce02b807286d318f41b44073814a01ca18dc6cd01b1016602c80b11b623c12144c74b063503960728e8685030a0430e82889e1704ec0604f09827a1472767cecf03cd0bf616882fc9e0f04ec28c4f058162109c0394f0380b201ca2cec59d1db13c062ac8eff896a14ea1c9c09f072616b277ec8b90e3222ea77dc1c1126d022e02b80a501153be62368ef7817e1282752cea502353bd618486949de70bfc34a4ef1899e) (ReplayFast.packedGroup 6 0xa5c0de822d010e196c36083e304361002080c101037b40744e5410185ae22e41be824d042626fc43186551f26263c2be808706c6086410d854b135e06f436083e30f5a1e8422f8461091a124c206840902021d5a0dec2d71172084c4df8f93131e09341be83630432086c0de87751ca2021c2be86550b961b7c4338863135e1b041f184010f3a13b42578971080a33bc31686350aae275a276c99f12d6351a257c2d711720df41268213137e35e46e5814113ae0cf41a88614880315f422f8461091a124c2068409020213bc27684af0a1a10020dec8b9042626fc7c9898f010e15f432a88630eb61e8c2a589af0d820f8c22f8461091a124c2068409020206f42e184ec8a97084c7e989be86c722e410989bf1f26263c0438655052e1dc46a78d4d1fa626ba16bc2131b6226fa12ac71113ad084e6f482130ae215bc2b68e2e8427275c109892d06c6239479682d706aa095216bc2d704ab25441c4825485af1a842a282cf05ae22e40a38e410efe0df4104890d0c12393c2a5897085af0b3c35085450dba07ac1ca8fcd1cca365c4d7890d139612ac7ae87830f6a0b5a1b1c213125a275c2a28e570fda34443d88f2d202e0b5e16b88b9072a3f3474a89af0e163e5c331898e867312ac7ae42d799e23f244a8421393ae084c4a883630f9a3cb2109c21311ca275c19c837b05ae27641c08f3311710b5e4eb821311ca0ce472a89d70426239419c837b06ae092c31b854505ae1fb43d88e951d46272c75a8ed9131d0ce61ab824b0c6e151467388b91e5a0b5c3f687b11a220ce43428d8b1ef13a562d085a3135e3e5c4c74e55a02e0df445c4e4d87123cb2717c9af131e258c4ec47018ac6063a16bc2d70ddd1bb612182ca8dd71a4c343c38d1c5d19e618681cb062118561aa892d0d6a0b447b9831d1e7a0be2274cd631b050e8e0ca8b0485af3b0c4c782d70cb63c6448642d78d0e26fc33986ed1d86263c20586eb05ae19e430a890d1d2a0e8c74b89af1b2e15ac7cb89cb0f6e1ed41f187a11b2613a42e0845a8c2b102c12686148d0f36c472a42d78d4224b472686370c6a239416b89708c173acc48683831ace22e22c1c35f0b910d062c184ab0c161a1c1a087fd0c1a1c02817c2cf0d423f82710c6bf0b1a1c026a6c6c11a99371635e870099db1b9429d841d083e1a0e73e86948d0312a47104095883602542424677849a39446e28cec8c231a0433b867d0d06184216fcd970451097e16f825f069d2bd60ca8af4963f2c7c0cd8a9ca05b2bd40cd8ba689c70f6c2714d4d8ca63532759c35f072d337e11e83128e67194c1f185cb0e6633bc6a7879d1d66337a0eec1dd00ca0782815c6b5005600a417d488785a2221a6c6cd8d067d40a61c787089ee70e3c7824d5f9b2e27323fdc6df0ff514960a382090d0a14923fdc587028e102c7b987850f6e14ae3fd86850a551d560a3840b1a421d546af8cf70a561a1469f50278e3a276a812c31d0785408e15e88ee888b11140c18448a04318a4222501f8afa262280ec38f1b2d1ece1bf824d0f65330666081a11625400e1c890029c0714247014d41882615746a04d959fd20fc47138d95022e105a239c62908e60ae27b9c24d1ee51ef62a684c7894e1424263467f8db6195c20287bd0f0a200433f8338a0370e34799501984920af414a50179a46243280ac66320270e3c38350119c9624327f8cf2d13b924863278087124212447f84fb78f6234446784f618d1a3d82799c1eb1f6d221e18e8d428faf160c79987d69107221c15e88828c9b193432788f89bd71a946f5500f8aba340a806c38f0ec5402e28785a680db01b47a84fd180ca056a7b1c0f709bd37de2af8df69b6b1a946da46f78d4a1bda733c14d1ccd38be0868327061d354612c8f6283c704642cf8667012e0e7c0f181e11fa235441118221201638bc27f806b0d260ad43ed830ea01704ec02a4d51873e167c6a88d631e6e0fac12e8e7c9fa3025c33380c9018e3f42227c4d1089d402602b808886370c6c07e50078d4a1bd27fac6cd09e61a5270bc6dd1be212ac70b4f8f869a157c7c74e3782aa340235bc36301f61adc71b4f97895616046c54f6b880e1ef275ac6dd1f2d0e761ce8eb49ecf18f47b34f638dca3d8a2c5c6bf0b1539fe3728f6a9c47157471148cf871639fa1a6c55f06ce05541a6868d1fea233a802c36f05820f0a801c1eb077133a62b283790c8633a27cdcf9b017a0782800c3950e1139961b78e649fff028458747d19c2e1f42763c6431d8d3ff612082f49ff70dcc6e04ff986a623ba703c1951c0d125e24b8d769fab18ec7c14fb98ca63f527aacf550dca15747dc4d13812e344a7fbc4891ad53fd630d86fc9fe715344bd4ff188be1e8c3ba4349819e0d22358c55f0d613fbe2b889c08d0f33dc6af86869fdb18c44694feb892225ca67ec48919f900362ac800c8d0f1a1c2954f778c6a3dda7f3c6210899343e2448cb88b0b3f9c2c28d0e8c17363c40287870e4e12ac2c187010c1614aa7f4c3f10a093f9e32b85850e01162e32b858b0e01052606b8f46822b052408a81dc92430af44904fe580f21054225410f8c7a35647f2801c809f013c087458f810e163c5824fe587b211127d2c0871cdd1c167d287049fc709347f0c3391fbf36343774fb99f72094a7ccc55d1f313f762508e929fb7013c1654fd987d6)))) (q (q (ReplayFast.packedGroup 6 0x316a200c03d006e1002074c1f501d1114e23c84750c550bee35a82fa885b11f423c8f1686670014199435d8af615bc459432b8326041a176c32b06190b4e1f18e488493179c3e2845a82970c4c48d830e813b32cc5818455197101960568f02809b058c0b080dd03821cac75b806501760e5c04d8d0302b5012e00280551b3a09143684041800a032c7918d9d0da100b60b9816703b100ae00280391b6d00a634f85491c123d12002c77b000900260cd8a3c800b002443a80291b2e013400286ad0bbe20d2014c38f10e9002638d8008804f1a841aa8fe2801300144198875009a40742ef4005800a21fc41c86ad0e3620f2002c005121a206c356890d0e36207a002c6ad02961174014804b121a01340a582cb10fe108424f8875000a02742298009005a092471283f500820bb4013808705a61c9464884591919009e013802b14862b9c1338aec85db18e420284530d5a122c212886d10b61b6435083590f721bba014c4890ad6012c486804d02960b2c32d840510fe108424f8453005600b41ae808705a616841248725143231a450b8c350fea322c136802b009621fc210849f18d2114c0148b4b05da285c50c88750d5a00b4216842b191e33bc3ea86ef10da2034338859b0bee3cbc2b4472590ea00ac14782bd04ce201c1ca8c788b431ab422ec8130e36205a169c029004e00ac5258a7314fa0ba4147828d05a50d76025890d009a052c165865b080a21fc210849f000a027422986ad0052009c015802d1612290c5738a9f12d62bb422e842d04ce0bac176879d1ce2205a0a5c65b080a012c43f8421093e0014486809d08a61ab40148027005600b4244814b13da2c245218ae7153e27ac4b5842d05d60bb457c85a10ad611743ce872519de1bbc126835d105d16868148874829721d4043814b0b424004356882a8b431ab42d0882b8e3620322d0c8750d5a16842cd871b109a21546f887b7072a1e846cb87eb10bd052e043887508a61ab443688070d42272c2b585a10b3621244288dad06aa052c41549cb810e201c800887492d7009c0168b090856290a43ac6ad12d621d24dfc629089121fe4b5901510fd26be38d899f8e320402414c1a103662df2412c2e91815114e41286ad0e3620a2020c04116122c2c2298b0692d71c4438a86ad10d92436356896b121916162548584931f18f42f149718c8236d24b5c7110e2a21b23bdc2d10ef525a60188e0092a309a463545259b12184c2924945835e069c5c6493b95c206ac552492d981a0bac616491997aa34145c1490d9a4621fa472c16f1a0121fe356887590fe1c6c43a48cb8d4e38d230ac6370c290d8604b8667073e0ad41578629044e0d8245cc3f50a09219e30d85e290cb0c3c431c68d0da1177e015802d0c7a177a3ddc68d0da5177e7c185df0d4e18023d1c2cf0d46154c31a87a28f5b1ad41688e7e8f470d547ef833a8ef70c7481546ad8d5a3f523b4c03b00721a4c18a42b9807600dc31486210571081605e8fac81d308143b480e88eeb08e41d783128ee3064c0908ece8ed734f422bc4cf09b61a52020c04119921154663404188b2115c662403f807e01043b5810687cb0f141f2476b8ea61e341f2473d815a3a0439e8f028eaf0ff42f64685817a1a12241c0d109050d2608f83488e7f0d5c377472b825a3bea18cc1370a390876091821d06321dac3bd41d381aa074a358c4f70a391a161528ee4843b08bc10e462d828e15cc2a28e408c2b092c7f0408981121cfc305c75f03cd155e2ab895b1ff224d22e1c71b1229155e465835906ae24622a5c54f0aa225a2286c6c11c2d074e0e98ede89df08e41e044ed85ce0ba463a44af87160f02249ce330941123624685c70b8a333a246cc5f0b823162230c12503cd06f60de845f9fe23f5c81341bd8e261c540de440d8e2a0402204c01b044a0fd2200ccd51626115466643f7897639821e9c4bb07350e7632e852886c30fdc68942d394ee2a241818a84843715dc2b889a682af0b4c1b0821b02ae0e741e9857713610f4e1b381550ad615dc424884b1ab5055e0ab839d93b621e443a8f8e82af055c20c8d550afe22ec25d82d70d4a1eea0abc39d1aaa18a40ab439d8afe15ec44e439b807200f4282421b85a60d84388821a86c70f4c395421b8ad621e443a821a86c30b4c4aa83610e22254a1b0c2d312aa15dc2bf89450d62223a16bc71302010b4e169839505ae223c2bc857d128a258c49d42d787360b4e2b5870884b70a7465642559de234f210cc42908ae39e20f6c40f07ae3f62080c86510d2084c4df810112a207b44b8835f1d7106f64328213137e21a4080895103da25c46838d5d0a5a0d840de41ed8202254410989bf10d221940f68218843705541af8d5a843304044a88213137e21a4432821b04aa0864472810112a2084c4df886910ca3e3c0aa860b05a6275c4ec892d0aa20e742cb8e571172263c3fa81bb0f42096c8084255884204044a88213137e21a443282551f1e275c2a88f2d073a165c45c898f093606ec68742558202254410989bf10d2219410dc1551e8108660808951042626fc10c81551a1908660808951042626fc434886503db3e3c0808951037b39344eb41018202276412a821303da26fa080d0170a9604043c18d930f0a1e843b982d711720df41268213137e219c43189af1f26263c32d80871ca2) (ReplayFast.packedGroup 6 0x30441748b389037371c2e285c7196d200e2bd85710afe22623e8cb7903362b2a3dac0530a31149e42687b71be1119615584650c55101e20385430a4d1a0620e841f003919ce34087b48c072d741748c768b0732bc5b182eb18fd013e42385591036213c40d8583100619cc42385590aca376c26584a50ac614fc027871911e239d4499404f8d42214449c804f059e180c30387d090a318d402787191cea2562427c71b1385206e2b28847099639d481389dc8b071a4c2c183851b51160e40d85829007211c2b284cb0966200a027c6a1059e0d5437787f30bf21f7c2e5804e8ce7211c26584b30aca19cc401c9b90e3239d44db4673909e19cc42385630aca156435d8803138e25e44ee856d1b5a0d641aa88ed04d62562427c847099612cc2b2884f137224d435d8e5f13b9213e38d8719108e132c42788f11265213e72f8930908f1c4c38a81011007132c73a47cb84ce3b5a3ccc0a500e11d0e2f787e08e53172c1f187ca8e1b1a9c34a46f7885e15c470f4687885e15c47d04661924e198438e89288cc3185c493871b0dee24aa325c63f1e5518ee16882f68a5304dc26c851888e70dfc68e442f8ae2200c38987150202077437f8cf3081b0ca41f8c5fb07df1a9c36843ed8e2610321cfc1eb073d0fae0f58329073f0e341de436586be0dcc1b0c7110e2a254a0eec6511b8904567b68364809f15ac0278e250ad6013c2b785731a4a400444d404f8ade15cc2b8856d0ad6013c4d688b7131a045419489d30e3a33ca08ac38d023221846a186930a0a0fac41e81eb03b9025e11b870c809f025c1b085710ade15ac6d585731142264c145839f12c2221c1c681190e36266402781eb022a07847698dcb0ace0dcc78d439f8516192c6b3893f049a10842a184950c62126c1f6839f110e247c6b3893f11ae0d4c203838d0dba18ec1e6842f0f321ca41b98a2287db0e7c684871d132d0e7e38d899886c3025c14585710ada15ac04a89b30ad615b42b8828b012a1c6c38e89b9136e0ca42fd8d9a84bb077441e408b8e86022a0f1cee90105025632f85290f920fc4112809503c61a3c25f841b1c4e121405f8cad0c7a128a0f1c5610f9208f411283f10cbe14a442384fd1fd2045c0988417000a121204ac1190129025e2b785730ae215b42b581e30126197c2948097120622243e483f10232089404ac095097e141204bc65f0a523a2c67082271ada0fb4456839f06c2025c79b84730902097440f883d0d0d024e2b785730ae236ac450884111f20e7c08c8ce1044e19844a783ef107a024c7e541e3921626b443088b703c62632426c6dd1ed51e7e06182ca8b0303647a3445b8d820f8c3298581081612ac3cf845a800b00146cf4683800a1a0a424c00519d9211e0028d9483c700140f1410f800a043a421c0051ab520f60028e7c907300147074837800a3efa41ac0051ee120ce0028f38905f00146d1482b800a3672129c00504a51e3e002878e84c300141304823800a3b1240fc0051e4514b6002852c903700147144819800a3aba25fc005097d205e0028df2902b001461d4813800a3602408c0051b4d1f6e00287da901b00146724417800a105a403c0051ab11fa60028d648faf001467147d5800a34ba3dcc0051a510076002801c80ab001402a464d8cb219323bdc42714b11dc611682351905162e6a68d570b151d5e332865d04510b7e69182de8eab00146c8473f8afa2482097c035025d1a0636e86808e5b034c3b84027859e009a10ec22f04391bee1aa902e86831afc1a0467786fa19da37cc37d0ea9193635f87d6897b18dc39f44738cce11ca1f2c3fb07c90816150820483db12f40f6464b8c96193237ac0a520110c8635a832081df1ad407746ad8d6a3a1217bc6b505ed0be635a82f88c7718ec7b2460f8c7a3d522fcc6dd0c1d163e36c8f7686ef0e0c2c7434d800a09146d3412f816a1d5a03dc00507ba12e46b28d5900f61132070c315061a03840974213806e00f410981030ad619042fc86ad0b52106423f8f290c46197c37c86f5103a33cc1c187e90ffa33dc38888710df60d341bb8379105a209c67f88148deb1c542fc46ad842617e401b803d0c821ab437a4725832a2ad237ac047007a00e438887130dea21ea37cc71510111abe35785450a82211a357c8430a9e215a2fcc2130bf221e401b803d0c821aba2fcc8790dfa00f401b82130df2190432f8725200e213c4308879008e012443e86010a3a17e42858cdc8e4b16ec37c8037007a084c320865f200e213c4308879008e012443e86010a3a17e42858cd28d5f1abc37ec71b11011be601b803d04261904081847f083216a43ea86af86e61bf43528047007a00e435746f5a00e1bd4357c68b0d5e1cb2320c6170c3611fa109c0450076002c0248725102221043bd8213106e122432088810d4a21e480386f90c2e187432187b905960e9c6c147b9807600dc30b861d0c860acc40c8823057a30f2320c7250f71084e3bd87250426104c78886410fab22043dcc71b10f1190635286411f3a05ac7bf477b8e4a21f438e88788e4b1c4c38a88690d5b1c4438a8deb10e1179e0d081b3170d177e5368c59084e31422d0cc5508aa2b7a24fca5308522efa200c1a1033a2ada109c5ab04262164420856f0802150c2a288371ff62202109c7110e261c544388deb0426214a22ec5bf0b76)) (q (ReplayFast.packedGroup 6 0xb9c1748c0e8f2b1e5459a82e51661224e17382e9172522466128be703262e7a42cc5b710b121fe38d871d122521f65ba819d17ed21d60d38ba490071c6c401442d9a461c2438386170859049e0938125023e2dfa426c03710f9210649d8945034206745514811965e04bc59648038e3a22fa3eac66b17491796541866b14f902c605880ad016a29f2058ca65016230921cdc39b15a2029453240ab8bca02ac3ea47db892a124444945db8bb62b6a055c0b1015628fa3eaca6b014a2b6a2f2c0ad016a029c52145db8bce310a2d8c19b033e2bc227fcb4d1696291c5998a9b169e10a478e44fd949e2e2c10c8b8c88f704a40908b1c88bf22b444d44559c8e38fc5764409984a19ac61543ff96a219ac5a543ed95a22df40da8c28873702b40538a4086c31864312844a81230244066435d878604ec0f8805481db049c07640a981522b6a19bcac503362dca143ca57172a1f2c5b9402f805e2ac2084c0a9015e28fa067c0cf02110a0e0d1819b179d09b60d1819b164909a60cd81a1177908ee05f84a2838b031425141638cde2a4205dc66f16c9024e35385da809b0ffc049804d017616d42e08f07146d02ee02685b502c602ec063804d0b8228dc09d86e30c4a187c34486e10096012401b803d090227cc517845510821c4477540bb809a02ec2e08a3709a228b43138619143e19bc0bc817b0ac60a144f08a2704d2109c4684093809a024c0e241638dc61b8409cc3ed08bd024e026809302c602ea049c04d017605d409c868f07360cdc11d828306ba13e402680bb02f20d4404981390d1e0e6c37286e30d221b9c37082f9050e031c40980550aae08fc11c880310ea27845108a0313ea284c13680e886bb013405d8179012604e4347839b0d2213f419b8287075e204411c830c866f07c4147c32500a90a0e08c823b809a02ec11d8093027205d40bc8283050e1a440f883ad0faa0c52143c3510c4e186414286e50dc61a4437386e105f2155c0f5880313c2287c51089f50e2209a417388c88507013405d817902ea08ec1a8868f09fe024c09c839b0dc61a4431386190dce1a2437080c70fb62044025823f05f238ec14385570ac61c4c4ac423b809a071605d817b0b6a289a05dc5bb12d5024e09c86910c4a187c2408093017504e6347812d027613fa05dc1c50c4a187c24080bb0d1e0e6c02686e50dc201541d685bb047616d43888715027228e445d89c102c6051c501423b8dc61a24370845f045317fc36841c5809a16d40e286250c3e11ec0268a2b045217042dd8a37147213e44fd81630352280a114c6e30dc20726461871b1179071602686e10b6a28ac09c83810e221c5445d41398dce1b841b0404d8dca1b8451a804d0aee15c40e481c5023204e20e4ca350dca1b8c312861f0dce214442689431ae6120448081c91b71071651a804d0dca1a3c312861f0dc213fc0e2848112dd071609d86e50d221b8404981398e223772049c1c90176354c3ea8d62809b28d437286e30d22189430f86e7009a21fc4a685730ade224449f81190902024c1878315017604e2026c04d145228d404981c5071a08a20e2c6e50dc608ea049ca350dca1b8c312861f08f612040e480bb10a2228437186910d1e189c30c86e70dc213fc09d87b9064a0ea41888a25050608dc31d8556809b1a44312861f06f6024c24080bb009a071419b404d946a189430f809309020a3c05d847b06f61b9437186910dc2230c45985451466013419bc30f062a04e609c87d4809b28d437286e310a213e4518804d02f6280419b85b0851f06dc0d889f7009a2802049ca350dca1b8c0498229047715cc80f42298dca1b8c1ae4093946a25fc348837b1b521b94371868f0c4e187c6a981191ac604e428284ff04761ee440884090176286c15a822913de0a3c2f28093137925be3888986914313e42d98a3086bb0d7445043ff87fe171c4b743ff946a16dc505405987fe01624bcc6e30dca16a24b0cf3d061225824b7c5b5141d25ae2da8a3892c31dac35a893892bf09dc7a545338c5614cc036495d8e2a117a01fc3c5007d205616c88148def12a437b495982021254248895e92a319b45bd494f8cda2b324a3cad517a6069c5c0494596da2f540cd8ac0927724ec0d6819703522a9249dc919032a064c556493989e63bd2456c933115a064c0cc8ab6926724cc456893a92672aec5b381b517bd24ae4ae89651f0225b2494ceff2015249e2a082089243150c735491b8d1a1b44486c5ff00a9242e33287068eef12ac3bb8f968ddb030c376490384a218fc31548ed8a923dec6a2874891af1ad47d44005806e00120fcc1f9042922de30f862508fd22b60ca89449153014c7ed489b957a2f440cd8b68913331ec65182e916bd22262e586c10a12129c3d4c3e30fba1ea46a3488781fe2f740c9819b15912206627842b14d5120e5cf8bc3177e2c8c059803507f6120a43fc9470ada253243ec0bd00a921d663f85c1190121b628a8ea9023521a605d80bd0781218601c803b0625217e2fb8dba841315cc0a38f87041108f601d823d00a9216e0e885a884cb3aec42d826504da2a0242dc95114e921662e385c519a1215e42b866f0cda301a42bcbe70cd62fb242ac66d19212146428857f0af215cc4d4485190a222cc2b688ac90a315dc2b888a8909f15f42bc8982909b36ac4b74847985e) (q (ReplayFast.packedGroup 6 0xac0bd800903a63a7c74e8279000e01ba13cc02b02f6002428b84cb09a61b8c13c81d51d060f0213cc02b02f60e540ec402b801200ac71882790513348c4b5425b88ea096a015c0090056145a0f9c89b18b1074e71c851c8177365c70983c0805700ac031c38f00c501be19b880280c71c1c3b186211dfd00ae0048f191d3a3a7c0f5818712320e541e0802b03b1007e1ff866d0175002603181370a32018c0c08009099e1aa429481810dc603ec39e801f10ce3bfa00fc529003e0e9c3b1401f82fa05cc07d84cf0dc63b0c1d087071b2e007c311862107f2074c3b583cb136d007e0b986a9026e3c4c494802c801327d4031801f093a126c23184671c36126c7c98763026e146426785290796198c22886a909460324051804500a2071479e86c30dc603ec078869505fe09cc18385e31c6a187403782b3003a07cc0048725043a0a2423bc71b11050a26144872d17d108766138b8b15be3074619828d043900262a18895112e232423b842b001229340ca8a3a919311dc2158a4f14ba069c51f44778e3623d415e88d284e709cc3d7401f803e018c09b851888e3010c117c5bf0811007e03189f51e7a039c26284d9135a08bc77f847102e605f4058801f0b7e11da117c9ad00c627d479e80e702e605f405884771bd208ba23bc8c9178a1cb4601422f80c605cc0be89f50b4e26b426c84c51e7a150c448822f08ee16fc00f49ad935a3e4c4fa900c935b018c26786a913ea3cf42d387db02e6288401b884883c70aa4021c1e31359007e0588409184a29ac367801f008527d6031894582e636f244dc66f184d225e56c8945032a064c5574337912a2884117c89711360cda031c22f025e018a0f1c66f13e9018e0f18d170f6a018c6918a1293af275c42b406380c605ec041c38f1b91001e76f8131000d018e0f18d170f6a3c1c03182791a460b2a031c1e3045e169c7838d17030e0dbc04180630a761a2c6dd86cf14470e3c1e04a218cde225250dc66f15d5284e1b782ca845f284c0f1859b1e3208bc48c8187143337a42b4422f9426078c1d08a1880b308bc02c4a1983b2285e09885189427078c78349f58cd632524d6cc8f0cda335a241cc7d135a2d820f1c9f503c604be7c9900c81d7049c05880eb0cde1dc40978b2f17e203b45f2412f8326120a075c1e701d604ba505c2410f5d226e0ca81930cde2aca44bc66f1425225644d8a0b032a064c55345438a86225c2a2889494172b440d38b7c925302f402540e981d229aa0f1c36f13ea169c25a86a90dc6282c2ac8929030e186c31081e3008a2122509cb8715b6069c5ec4a0b93ea169c2ac89290c420ea438349d783262f22443c6d1047a0c42392c9d7110e1c945ee49fb83522bfa4fac3a113ea145435481eb1e26012c6de49f591e207a438386170d521b8c19483c10186061c26584d10e7a178a2fec5fd00a926de78989b68813317420449ef85de1eba458c54f0a8222c24eccb8b03662b7a074c0e904cf099c60942838506276455c49ed9802067c5b849bf8c3a26fa4f5c4151e1d2786297856893bb2e3c63381ab17c100c60238518805f00c401749d9833e2c5a28dc60100a6146a4ebc88716ed1d5e0fb8756920324040cf819317d5274e122884c9397103c685447b8c363912143c6171f89049e23d812684ff0a1c5c3427384e609fa479c24b11e5138e35984e2938f001c777815a882f105c23f49bd97ea32ec0d78afe936f01bc41e48a191422cc459a82e5166d25362308d3b1d011d1e4a6874716ae0ba463849ad85d2329a4c1c36f10260ee213cc18704f206224b7c765167920965998825183d116662d8adb08b2314a4a6c74705ce0b945a348118c5e18cc7f647cb908e31040dc8dc3159d1d9661882e9182503a60748b3c8e8f31b45a982eb19311cf611f82750f5e1a5205bc013130500961b783b880430084012801f149102c605880b6892f16f45814035833a066c57f402f806a00ba118c4f51d3a34aa097c96f00461d843b287390e8e25344d6881114961f2c5a340eb88f6008c0f3876501d604bc11a8231172104be23d8023025e12545b88b210e7a2952075c47b03ce1d843a3803101d6125c4d6c23504622d12093c1271632048c59a4043935a31346298c4f18b229ac6188b87078a10ac11a8123008526b601a8031178509a61348b149353136c2678ef2816302cc05840b7816202dc0578a6a80470084011801f1489006600a8018932f265c0c98199179d265e5bd819f181126365ec8c5b03562e1a27ecb8709fa2a924c3cae3171e06cc62549199db6168c7694841908224624c1c01702b5150e2a18551116125fe30e902092df04840948ba892d722a428e495985062b323cac16b02ca1e524a6ce8101d62dca49dc93b032606645e349459586066c5b740e9983630c45ec80e91825250e0d18aa2927f2acc2f38bb4927730140cf8b72806700c4019492d9786064c5ff44558166115248cc91912762aec0d98b66815302a422a479591421e52480cb6903322e8a468c193033a067c5fd447b824a11ea085c1210216079a06dc231046a3032054c0b70151022602b819b01b602243b082bd1d99232659e84d518b10a265288ba1173a0a2455348b38146128c05840ed84660ba40764033806a00cc5cd40098326002201dc03b04720152449c89317220bac5d348a1925a) (ReplayFast.packedGroup 6 0x3bdc74d8e91078200c42d58de906be0dbc0c380b707de0dac10a88db0dfa13642ef85b715ed1bf63d585ab1bd216bc38d85bf0e2a310449a45c38506177a27fccc118c509a637e82690cda20a4577426984d2261a180c3011fe9086645888a30a8a229a06cc21901b113f62d588b8890b171c65d44839032003c79f40318062143c1794461823207821fbc76b07ed00c6018813d0652147a1fbc8ff0a8a23ea1a4cd0307ee126a018c03105e70dcc03a4031806205dc6de40b5816602d464740318062143c03a82b7006101de03b8a3285e30dac2c042198d960862114c61f0c4a1212018c031026e251428f42199d4e0bc42c041d18c321894226403183d600c40c341cf8d4e08a20e5c7150b85070e6d080648383120c5b083491789022e0ec84f703bd00c601881c3039e0f0203acfcd12b900c601882b71f9a00c4023c50f12b900c67e6814d06e625740b0816b008e167c22881670322139c6f483c1039600c415480750b6e136203acadf167e2e2c536808b0fc500c6210845109ce00c403a84d90b6e1d8a03ac5bf0b5e01d2018c42108a2139c3c58030808f011c0e081cb0781011e0b088670a26059c0c884e7078207441c8816b008d01de3378a1c808f37a4066864b00aa011c21085ff03c5011e09382190cde0bcc0238c5d09fa2cf412087650691011e337804703ce11843b082bd0e72236403b8a8c8433011c42a84ff0432079c3af87610e9a1ce43f18b9f14a21d2c5534867894203246de478b8b7e21521fac5fb1ece0fd2230c5bf0f161362094c46103ce04a45aa485594fe2e845778b4d00e636843f1478b8f1615ec2b888f68f1724242b788f880eb29bc5708b41171a1f8c3a787530e721d1403a82bd0de91dae2a0854f120d1d8e56f8e7914d91bf6661866d19111a06189866b847a36ea325c7150df9179e64b885519b1177e38d8715118516c62d485ad08323bfa214c6b31d55109e2148cd51526109c6654219843230a206dc0db181608cc60f4219984a2994613821915a108c611885de885310a45458425151d10a6214842b1991165e75f87af061908c6118888081a32ccc0688bd089b304245898c93152632a46318bcb02520222172cb5b16aa0b945a444cd847e3afc3d78dbe88cb1a0477f42118422192a22fc68d06210a0e0e9866d05063d5a1f6c46519590e864cb89dc873725445b44343839e38320e9c1d307d90426084839a83a716c47088ba280b30164266406f8cde2cca02cc66f1832307c53280591841018e456893308be19b44ac4007800e40a2015c9011e91001e003802b02ca00ac18c802b026e1464003802b03a605a426c80630e0e074443381d300561364003816902ce111c0ae8e8f00de001c015816903a6136403187070dc6136c4d486d0846310a42128a6883d32be40cd8bae80df1b3c1e1406d83f218aa015c38f00da1dac003815f02d600ac037406d83a61dac00386e303d219ac2f383a11c62365c32e818f068601b411885170bea23c43c585971d7e0da2036c3a10cba1b8c223863d0baa3dfc036466b8ac6145a2f3c1d30ed6379c28b41e983a61dac2d18ecb0a2e3a740f48f8c83af075c5cf41d38ed6145c15b838f03a5165e359863f00d9074e43a81d30b2e1d8a0e9c8830ed6365c75088751d3a074c0038ee70b4e37e429788030cd6171c2df85e691071dac71848758ed63a7c0038ee703a2365c784814a8177365c69680ba8bcf32e42f38b0c8cd7261c33585da8ba7174c03648678b2e4032415c71b111920961b788a88ed70e3c3b586cf000e3b9c3eacd9719be052a3b5c38f0a361ed40038ee71b2e0bfa2f2c71b101d146e3548dba85e70dbc0c740d98d4e18f479580d905e61b421d0c51b0c0209041b4412f904a19bc4b740a990820e9c19b40078152345c00384a11d8604ba018ca651cf22b42003c0a90a2e345c01883330152348c68b87b50742001c04082cb14461ed40188f0a8743001c1d0900d09ab157431e8f7e874302a41d087b51b2e1464098813d0295098e032873904c513363378bd088ab14a40c340a9800e35e4054900c821302cc084444f96c219bc5a6431b8c8a0a120f4c44f1fb902a62d180070ac602a40f484a1063613645d88f8c8637001c2b180a903d606220f4c07d03d2062a054c5a3015212841ca85630dc61c1c30b86211d2611147f28177099a0f5c789883c8153158c03e81e9030e13647c680638c2e3f9a023c4550151001e0318517203a001c03187b509aa011c68f86e30b360e542b483bd031204f4197831a89ab018c7834047808e0bfa24ec3ff16e62b140d98bf487ff0ffc4fd8ab287ff06b40d38bb485ff0ca41c7814a85671f6c335866f10ea2bca023cedf002e037c194838f008d0a265718be1034e2e3a0f1c56903c5018e003806309aa134c2658559201a1b8c0f58395030a0ef469189191d060762037c3bf077a030c415406380c6001c1448189031623c43718395077a348c48c806e851307ac03142798186012a0b1c40910ae064c0b182558cde1f520b1c409112219b44eb40098bca19b40b1400780120c6400341d78cda2f220a5cd23029501be12a81d8808f0b7c186402b808e1472003c00700120dbc14440078056002428b8565001200ac0e985170ab205ec0c18007201a02c428b84c50322075c6cb8ea110ae10244a6801e800f))))) (q (q (q (ReplayFast.packedGroup 6 0xfc00f856512b9028e0058563007d022637b8708807f002400f803e80e31c7438a88c0807f002c71984a30926258c2b3895c8013002c0bd800909ee179c2db8408801300240c1800a8013002c004816f02f602c40e1401f801605ec287800b003e13cc27b84f9007e10240518071081100fe00f84f909ee13cc287800b007e0224051c4a3093602fc114805b0d4a3a0c6cd4089801600fc038c43d0872024a02dc8e50ad100fe00f84f70b6e179a000c12103ce1d7c000874d0fc6291a00fc00b02de002c0c084e7003e102401f805b00e219b444a8ef9005501c61d08ef90511016e204843f00e229945e88b330fc61d3c3a987390e8a1e3402d80a3021222cc250843908a211a461083e51845016e78184210946126c05f845100b62b42038c0710cda2f82038c089015e01c2044c66d14e101c63368a7116861f8c3a787530e721d14781807108420af425186f5017e2b8a01fcb8f0cda2df200fc00b0302007c01f8191015a02240c9819f0336253c77b80bf1df211bc25188d1140610f41f64089815a0e6c0ca866d011102b644a8ef9120102261d08ef9157100fe0058181003e10fc2738089014602b405981090942128c05a8a5f08a211a421c80d314f600fc53c40898016060400f843f09ce022408384210251041e13381250242079c000c75f0ec21d3439c8001020d04a6251849b017e167c0ed401f8016007c0948183016104a60eb84e702521f8c3a6875f0242079a044c4e70112099a092c39b024a098a133c0b50242099c1598a5e84cf0bc43368a62816b29443368a5a8113002c2738301024202241788b2904ce1f8a044c12109ce0bc4044832b016a253a195c2f1024202244a780bf0946159c2ef43018a1e002c1cd812504c6108412ac49b1a022862092c125163619b459341d784aa075a0e1c40909ce04a442b81c303ae0bc609082b381a6041c133c74d0c15070e12a812101a6041c24a81c2845f29ac10ec7e31b423c0a0fac75f0ec21d3439c81f300ca2dcc3f18b2e83e7298452b80d30655078e7de883680ef36cc08140318692283c4fe81b11411002e005803100ee0ea41d9837312ba1c2427b87d482fb0e3c4ae4077801600c41b9895d071e02ea018c00b006201dc0bb816b06e6200c4ae812912c63a6a03bc00b00ee13dc1b9902912b901de005803102fa0ea403b837302c207c442b880312ba258c6918707013e3a4c15983fe82fb01dc23840b592c63bda03bc37300ee002c4ae89631bce126a03bc00b1c7611c4005849312c60dcc4ae40438976341a005c5130016010c36783c100ee00e40f8890c80ef002c02186cf07821b2c28981f10d01018e38a871b12f5010e0058de900c6143c0188043016a13dc27c85e700ee0f040bb816103e2215c69c821903c606bc0d889eb12ce026c50d89bc80ef02d418086e500ed02d60318043001621941d9822e80ef1b341d98063008637a428780310432078c094816b0439002e031850f00620e941d480b503e61b2c00586e509763c3446d82f1042601dc0b58e7f1a06144c1c58343019a246a072ca6b04ce309203bc36f1a0e3d7c054400b83e61b2c05a835f06de0ea41d28de900c6144c28786c3006205f40b5821d055201dc46d80e51fa2056c06684d900160154120838f03e905f6018850f00c637a41d481f30d9605f405a86f909ee013446d46f98752018c01886f9015105f61b5817d0b02087415480768df3061c1c58eda88ef00ac337893a889f27dc0c98a0083e70ea403184708253102442b8163033213dc2f340b586de0dac1d483a51bd2018c287803109ce02d410c8f0d0bbd02d66f4804300ee07cc05a86cb11b61604094875f0e9a177c2278d230fc611dc5d046f78dc624e2070c69301c11abe5698bac8c7f150437b45d3828222b22e1c6dd1ef914962bf884e8a0b161c7d2432b82420caa22ec5af08b9138e1928774823f161c37c40cf823e033a25bc4b709c50fde2088ed0842317fc10843ef846e1d5a129c63f04a50926329824886c315cc29242698dca20d210ec35f06c227ac1788f51030d018e10e8063007202fc1998513039e0012031c21d09f213dc0318229060209a40e7882e84d300c4031821d09f213dc11483010782236c1f7421d80c6144c10e8037017e11b423483330a0a1a2c3498886843b08741d980c90752144c73d8680843b00c46f4806312c6177c1b7835f0d5e1c940b3816b021209a4093821d0d960fda134c6cf074a09a210ec72502ce258c6818de90d860f0409386d1043a136423585d303e9136657b85c309b1087608489f113f2283450e808913bd07d669a838b060e1d2c60e821d03ea30523a5cf4d0e361c5481181ca8d5f143c6f480631a06144c35782a9093213fe19981cf00a90d261a48199034a27fa1a4ca2b032e280a041c4ff15ee06940cf8bb880c7126c25080630dca12ec1a484131a0e054c35384f50105189e38d893c8c3f1c6c4ad4083808a3b4434140638f56020c03145c3833e068c55a43f79e9e19b458a8a9518ca02245e640639dee1eac6f4850f006216ac031861f0c4e1bf410c836f0b860fdc25783a505691bf62d58daf14710fde46c82bd07ed170e50289e70346287a031c0310b563bdc3d58de900c61b3c18085c280c700c42d58ef70f5637a428783c10dfa059c17889610d96018c2ef46fd8f56) (ReplayFast.packedGroup 6 0x1c1c7ca8d230c2e01942878803108202dc7648001074e13dc1d8831280cb0dbc454835f06d60ed42b482a90a3e019400cc0b700320f7c1cc406581521f6c62c8bc5161a300c053872c805b008c03884f509ee00041d383b512ba177c287884113c2019a011c07109ea13dc1b7836b00020e9c1da83b109ce3f340458075029a00b4032816b02de143c154802280e300041d383b50e122574031864b00ca144c2458817039601c42ef8087161e2bfc0d28ada80e300041d383b508c100be00083a7076200bc026c04d0dc63f34216404d90d200dc4ae85130096205c3468d43013d00be00083a7005e1c1c00f804d00df188430b816b02de112a026c001009a13c401786e306d60e9c38386210c2e007c22280711f2a3f3427b8421076a139c42088031056143c10c808d01b20e9c1da8841076201bc0c184910381023638d889e80df02ac093806f092225ba038c5d90e7901be0f385c703e900be02684f509ee00041d383b5003e00bc2d5855d00cf084c4ae85df00ca144c40b81cb010e019c2df84910bb5019e04e8ab5033a2b7a017c36f06d6013427a84f700020e9c1da83b1003e00b40ec816b02de139c0328023092225740c885bf170e2cec08284cd0ec9008e4ae80ab024e064401784cd0046070424785a1021635dc5cb82331755019638d87151331014e2da8c58809b00041d38709003e013402980598976104c7d3405380020ed41d381e106be00041da83b112ba192c2ef80a902d605bc05b801913d612fc1f884fc809b00041d3801f09e613e47e187090232011c1d38709026200e440b835f06d60ed41d8851f009a030c13c803b001501361a8804d01ba05bc4f5815a809b177c0e58715009a189c48f82cf00a50136043804d08b216d4570404d8b6e0132029c62713322624028c37d0c5901360438bd7032e2b2a01fc29b054e18aa010c5130081007e0008d871ff6000474789630042007c00083a70762032c01d83128043144c4ae401f86e600041d383b1026200e4065803b1d1e258c4ae804b00171a341864009835e2b5a000c00b02f6002c0b78000800b186431284488003002c0c1800b0002134425984d3000a002401080bb003e2572010c00b000a00042b2817c803f1b84379837106da1a5475e87af0bc50006002851f026238cc01f800b00a20164000802107be34043828015013602a403840018012002c0028ed500b217442ea80510a3e04f41e080530c0204c408e803f084238cc27380650dc2156c0008337003e34d4026809f1a4616aa032c95d10061b8c32e8d23195a0cda02cc051000a147c0298131023a38cc01f800b1daa139c02c80210e0a257425d86f10de60dc404485e280b3108431e844900ce02a400040518012001428f80530c0238cc00584930946258c3e4863d08722574378837106da3d0a01fc00505e500861b98568800b36f40024001816200840f387610e7207d4337800116d201945284021816200845c38bd9045e2cf2010c66f00de2df45e8821d14c90016005816f00121b2c010800b09ee13cc002850f143200e40f18e7e80430014287800b04aa0082019c1470c7d00860058183000a002436585130a1e014402c8337003e00dc02a80210dc21bcc2af836706f234d44f780330b56178c1ef8d23014500ce2298091011a07fa010c059003e13d42788009066e014400581830302001436586cf0a1e1b0c1a884e70ad239fc6808593059a018c1b7835f078202241838033016a00fc01085c71121008633780e9125a1dc43348033004618c40588127004203ac1e783d10e5e17b4391873b0ea61e4c38a871b04fe07cc1f4895b11de064c21185cb11e502d61ef80150716028202cc00b000a02d2028c00b000a0024367850f00a2033419b8de901a100fe011812700b200fa068c5691a0212bc04f40cd801602d62878de90ad21c142ef40ad8ba624cc3e8819f1285028e00a80a080cf103c6ef404d860e1f2201fc0e9112100865fe8193177d007e23b80da800b00242ff86cb0d9e144c005816f0ace008427b801f0bbe0f0446d804d000a00fc50789fd035e279201fc03f1406068c4f1403f832a06644f94021801615742b3816f0306060431e80090bfe1b2c2898067086610e400285e30042042405188951082225c056803f016a24ca01fc4f10b561c0c371803f1a4d02d6367812708421b2c2e98aa9046a02d41b5836f07e902d601789ed07f60f141b140ad92c6126432580548147002c00485ff0ace17ec05140678016159c0b78183001217fc2898067019a0cdc2f2805480cf002c0c180b10302002436781270aba159c0b784210d96139c05680b500ce036c27885ab1a4e034c0688b7d17a2299478187510e75034e05884210d961b3c3378a6b17b230c478180d3046a1cec0978c1301ca1d9c10340db805619bc4c64067816a0024367800b0ace02b42ae816f0d9611dc27885ab1a4e15742d586e30c7a034c2f1843701b6019c22187030781036e69180a081a718f42eb81fb05de0dbc79f40b580121b3c31e800b0302060c2b385130bfe00dc02a80ad02de1b2c4b1840f011a11241b5836f0bae0f6441e80b5025e036c39880e50cde01bc0688317183d02d623b8d350b8e113a056c5fb0bfe028e17f85de81131b9473f88d70f5d00fe46b8272803f13dc04440098012028c24d89630016)) (q (ReplayFast.packedGroup 6 0x2c62df85b9188902a623383ca814f16ec2df85b918ad02762d7809c8147336c2e28c62813b16e42df8c60813716f457f819b1769024657081b31719023e047854f0aa22592047c9730a9a2682045c38f1b2e052c277831280a716dc029408392ea12244c94077835a06cc5bb406f80b627643c44065925e1514492405b80b606740cd8b0280b72ee40d08ab480b30b3c49740478afe0242019c037007a040a017c4a9099100861af8de9005e008437180470a1e00041a88507076a0e9c0518d2312c610b438387091f2a3a3c30b862109ee023c222806f079a2104452889d115e086404d402f9f9a00866f480470a26143c000802f0042022a017c071102d0086000850f0a26011c01083b5074e00cc02c84f50b223a3c23e805b0a9e1c4443c8813005d016e4ed88bb011a243c4c88087170a171c57f40598002143c289804700420ed41d3803307a6204c02c854f0e2200be03287ad005d01661d383b500ee016402d403380660b141618817138e213401c8841101100ce019871110f2255445e89c300ca204c0a380828067276c4a989c11176023401940218a1e0004010808b813a268a010c047004216541e98513076a0e9c40b808b014d01de4ed808d00ed022e2ca850f1f12016a03bce8f132215ec2428c488043000401089c30e222702010c0470a2600041a883b1076a0e9c010856b09ee167c0458871102e01da045c5130152050404580bd003200ec22f40a991da1c4443c881311d101de2a089db011a264421787271f3d008602383a7076a02a435387ef0a26006401080768157097418740a9808e144c1d383b50fde205c053c1191f35026e34f84a91ac23e02023c0470136028e6918de90a1e00041a8836b06de0d7c0518f0d02de1c12051cfcd12c60aa40478e590146029c47e897d114a25043fd837d0c21029e72c89630d3e1bbc1c787ed0e121ec42b585471255028e4a488af124a24141be8026811f023c4d0409b808e258c1c783290e0e0f0430b862102f605dc3d5844a811f243c45d895313222704126837d0a82051c08a408999f211ca023c0470112143c0008711011d02462b888ae811f0d7c1b7836b1bd20d444a9892f1342239c4b9808f0d0e270402d89910af6012a047cde9012207ac6de4089808e0d7c1b7836b1bd2143c00083511262276c4aa8879134623a405189750d420b3c72c854f0496050472b86150fea1fb41bd879b0112264c02d80a703d6023c04540898f621a9c6f489db0a9e1b642028ff71f023da41e689c319e612ec1f885fb066202242f04047808e026a04ec7111341026e04e87111bd20004438851309fe0d7c1b7836b0a1e00041a881f100fa135404d409d86be0dbc1b58de90a1e00041a8893113b6255443c89a311d2028c35082cf0a9e1d240a086150fda0dec3d888e11386029c7c081eb0116264c047c3c1011e0cca025c6570c72092c67f867f1b1e19f43f84047808e012a02dc05b1a05012e1af836f06d637a4287800106a2126c78f81c500b6340c04e849b00b6340c00083510146029c0a08f590251011e1af836f06d637a4287800106a2011c02581eb0f560ecc7e385610da233cc34b85cb014e194435e871112a63fbc49789a1138222ec2548e18814f270c4aa88bd028e028a025c04706be0dbc1b58de90a1e00041a8804b0976350480780591c5a15ac27a814101461c444a988e7012222ec4c8824b067a195c3c28d8f0ee620140ee8cf30be6387410b8f75121d028e49889db12aa268c474824b059e153c6c6874880970d7c1b7836b0a1e00041a8804b013b1c4404dcde912a624bc4d088e71382092c1678541041236f445d404b9bd2270c49889db12aa21e44d188e90a8a395c12586370df61fb41bd87b107823e0419984991325011e1af836f06d637a4289850f00020d4436586cf0096011c12085d713de085431e8e7f001e005c24180551e8e189420184350192061c38683c1028212941bd80830e22254c7f788e71bea2702023c04b0d9e37a4000804702ee1eac207863d089a073c0388f248123254c1c088ba811b254c1bf890e80cb255445e837d1221011e02586cf0d960d7c1b7836b1bd2144c2878001078201940e785fb1ece33cc02386e50976340c716815309420114341408393b625544d188e900eb153c3e94047808e1264731807190f21c4443840479bb6172c02389c313b625544d188e91326102c7c086370496194c6a4404786f6011c38889a100cf15044e040658d96263a026c5451335012e36786cb06be0dbc1b58de90a26143c000853f087a10e40bd855d07820dec0e785fb1e7e003c02a8499071633cc01780478d7a1c444c889a10b0a2702017c9111262276c4aa88e90c6e009a016c23f13dd008e6ef829c803f01cc3a086f480030dcc0004019806e24a2000c02300320dbc000820512c60e9c1d88869006e2574289804b109a1a3417640198046258c023802f003e00041da83a700460d7c1b7836b12c6016c02684f709ea1904681802d12ba177c00c8840809b00b44b1810309f2177c420816f1a060aa4041402f8002008c00f840f076a0e9c0168963005e13dc27a847f00de02a42ef402f8002008c00f840f076a0e9c01689630206120427c806f015a177a016c59f00ed008e00083a7076201341af802f00020e9c1da801f00e213dc011802d1b2e) (q (ReplayFast.packedGroup 6 0x7ac404871b1bd2203a007c00f06f60bda007cd230066079c00787171039003e0f380330d321c5c1bd839d001e00e442e882d0caa0df440488610ed21ab46d8823520523f34761882710a60b342b5884b10760d540e041e7873a00e402481e705fe04020f3c71b006501161ce803900920bfa019cd23008a079c01982f99bd22082019c37d1bd220fc40785a30065011602281e79bd220c2022c39d007201240228de905fe21ea022c37b073a011417c85cb0d721c744388ce90c863b1c1ba8709108a37dc29f88270ad6079c42942f98e3a2172022c0491a460114165871d06f621c440e837d101207ac1b983be85ef0b646d442f383d6053478942f189761b943864149831605240c742ef86d6099a0ecc54503b10bb64a9892f06a6239a16fc6a30e6d0b5632c8e208573392c1be879d19ee34fa050c45101420dda15bc5731f6d0ace040856307ba272a0e0c24d03810a9e7118e8f0c1d00d62ed8035127d064e5d98193187d02566b68094853b38cc0108d1685373cf469e84f305f90a1e143847b12050a5e2a98cea848f01541238ffc852b1c6c4cd42918a160402147c1470b0e102c29542759b9e3a92116c6b5102a0d6c2e4402583d600920e0c6c10381010e79a855d008506fe126837d1a421e046f641b39ee60e3c8098fcf05a20c7479e81b2824315141b040699c5601a405040b38b0e102c32d80870f7e09341be81470cee047c3c287871a3602cc3b987a10eb612c414b85051c8606fc11683fd024225a2130c24b059e0d4c49341c187c6172c36f84ab08161f742f586750f3a070430241e7859e079a093c36b04e903a640b84ae80cf03a409380668487025c188404b86a6012a0d8c0870ee61e84721866f052900a60a3869f059e0d5437780290fda184c7d841a98d8206a20d6c2611afd06761268dec833306ec45d401b93a20f8c4da4015802a006c20e87d6823b090c0ce8cbe8207040c54c402388fa02f4011410b821606640cf8b6a80cf03a408e806711a22db2093c1a500cd00260048127036206940dc8aba824f00240938bdf035a2b82004c28f052200245ea42918332068c560428f824e312213ac31d025d052e6ea814a826b04d429c411d83320472029c5af00a500b613a802c851b057c3ca42898cba198213fc46d072509e61ab861484e701142514267863a18ea0eac1d51e79098e17e84fb1a6d010e2d580430b5909762368dd884ab40b4616425396d6066c55f4235871e0c9411a4249825a037a121c6c50d923292000c001000d08d616f8314845f175c140411b90063bf206fc11b002e037c734422980421b4a10cc7b9043101c63258070843b1ee428142199ba61402109c51300a9024e2fd8092840f081c64d420984820852103cb5905d231ca0fec313061e07f416f41ff8bae1b520fdc24100db18f403641f5893604920f9c24b0dbe3da20f3c6731b31028e24d80a283c712247f541db88163e5c3bb87b70b823ac20ecc4ab0ada17e20ebc7111361070e388892e83830a4473741bd8dbe0b3c3518d1880f7191403d41b387de0bea0d7c5cd095a1f7a0d5c41f083a0ae400e41a987c609220d0c2cf0681067636286c71941065e3e385e881130dfc04487e483130f7440c418388e633e4066417d8c06327a0b5c515102d02ae3f780aa82b71ad436841518d161b420a5c23d1d31042e5e981ab170103a6074810b1891019e08e8bd5036e2d9a026c04d0a9e019a09ac52d0a75013602689a080ef01dc5818bb9034e2fe203bc077159206a455a4107820e2f6c62281a91711049609a8859024904d642c8c610b6a315a082c105188a04145ed81ad15b903a608580e8825f0b4417c4129990e2bf41468c84824f049c0cb83a2824f2fec0d08aca8217042c4688b79034a2db2092c5c10b66316a08ec1ab03622e0a08ac2e31142257c13b80131e61042e0cb8193177504260ca81931555041e5db887c820b04145fb8195160104160cb81a1158d040e1368aa081d72c145dd819b189103661c681de81a3016c4ec8c46807f0274051803f01d637046c3403f814600fc2d480d90316031408181d501a20ee2081c5a508da16a41c681d881b300fc06c40eb813a00fc2d4839f065204e2074cbdf03522e32072cae91732066c60b40d990b60efa066c37f1a7d02ee2098419093500fe01f80a2815323341ac891680f3089c189403f8176104c0548cfb1dfe341c79a8189098600fc09a80fd065e06f201fcd070986062c03c84c1003a110403e818908263bfc7cc86e507860ef401f88a901d203f2054c14d01761b9406680cb01b2090c04e85ad08d634cc0c7843b0102135c05482590dd9036604e814d01b2063c06680cb02a202ec2d6846b01ca03a420986e50c7a094c702862b01fa096445440e985aa03d417b823f00a9039605d814d0b5a119c29883f710450366066814d01761b9421d80a9013a02042d6846b09ae096479086d71b8204e2054c14d106602a42d640cd829a033405d849901a20f0a05dc0bb038a062a054c4191066208c29880a8817702ec06c40db8a963fcc4d240d982a203646c3902481b338e407e81c5031d034e19486d68177054c06987e7017620f2069c2b702710346193828e819b16b404e40bb8d660f6c26e40a78a7614dc20c85ac8147029c246409d813a028c2d985b718bd02d625a85b10a6d) (ReplayFast.packedGroup 6 0xfbc17741b3917a222c371838f2052098c0d941c18e361c4412686a1059e07040f9833907c60b741f488bd202a22721f4c9af0e361c446d8838d13261a9c2cc814d1cce07ac6dd81df0dd6274c6de43e3935e0ca438d871107c636c41c689b306f200847d543e3917a3f4c4554339881a26ba16ec6e5135e1c6c38886d9067236c46798295029a0b744d14339865222f445a838f052a22940fece751d3207f43ea42958aea22220f9c2e3135e0ca438d8711138622bc1c79013202a3f346cb83790c8e26144d389bb03d60dbc1f18dbd11be133474783f903e6395c2df85bb18a507ce2e587f50fe6163c79d896d06d20a520e0c2cf0d4226bc194871b0e221b643748545038207cc80a88bd071a0de41b788e91cae1fcc35383f1045233cc19c81d683e7151435089af06521c6c3888993113a0e3c7e68d9706f226044c5836f0d8223540ec8e56838315144d783290e361c442b781f3117a0fac35383f1038208a44d941f388160ca41c78d9706f207040f983d58d4e08a20f9c9ab06de237431b8e5703e61fb20e0c3550cb60b3c35081c11f2e1c9c1b787f71cae238a199c5451bc50b762ac87e705ba0b6c199439d8b96143217cc2f90fcd0cee167838106750b4e25586bb0b960f5416941f586d23d9c1ce41db9aa209647dd41b1801e040200dc9371e7a061a007c71b0e3a37a400789571f920fa2007c00f07d21c746f4864f07d9003e1f4871d1bd2003c7618fcd072a26544da80071b2e12444e8801b03d606c44e2859b1f1607d20d8c6c103b616e422d400f8dbe0fa438e8de9117e0fcc81490131a4615ac331865d122626544e8824d036227142c989b500361ca439f897711d60dbc00743f386fa0fb6691891287d337a44ae43e58d4638621e7c3810343051c0d042f7863a0f3a147c0710649038e34982db01c60bda0d8c1b10f0a1edc14741b1849a06c21edc0711e95013e07d84e1009e137a158c0c9007909f613b823f0f3d04e66f4813884e309c413e82770942071421d8d3105610f661978138827b04f4367851c8773059c1dc43d38f4a3dba1e7c38b06f10f361c7837886871eb41a141ab835614f21e5c41f00390f1e1d783bd86ba35c21ddccd50b8e318a1dcc169007d0ede07d85688563232c69642af85b63f0205cc2af01720ac2142c251050a186414342eb89da31bc1758c9c859b0904166426d88ae3d1a081ca9904da2a5c0cf810283af075c4d943b5876a26142b68980876b15d42b789a6875f0f7431e8d71074b3a6c226439d9d7e0e72090c24b06ae15cc0a3877f02420cfc393867b0fee12f21d1cde506b5062620981890a2a38121d0cf3d126e06121cfc3e30d82076a1cec3f30be90b5616a858d0ffe32d46c981a709d50e6e0b7809c84ff02fc13f425b88f2096a124c38f04910e6646b873c87270e3c7e743798776031c1de41db8ade076a037c06f10810c5637186fc83cf079c1e3421d8426087212dc0bd04b50926371842c83fb143c43641c78a2a00f208fc18513c2063a063c3b5076e0ebc0f283791b2e031c3e68d23202640a40fe8663038e37a408d8373062a09247ca83930e361c744ab89c5023e26521c9c9af06ff27044a9811f13210c561bc83af076e404c30b823f0472091400585dc83fb0ebc1bc83b703f9031e1d783b7062a031c1bf4379875e0edc0638379062a0dfe0f7837e8387070c498437f80760c321bcc3b51a3e04e20fec4e303f90dc61098e7283930dc40e443778aae1c4438a82ec86eb1c5438d89d486e721fc71e43158f761a3418a86d086e31c441b6c71506cf37a445d43638e2a187a181c2a108f90a7e0108e5e802f0a7c3f08097002e0c0c7a3435d893200f21adc63d0d660f7475e8de7081e158c2268d7d018a180401e85151ec50c8e1508f2684c70c8c131422d86b608b2014c54900510d4e3e287ea869b129c2e586c10f51095e12b841b0c550c0e181863a86933d4c0c543438d6a3a9218fc5c70e8d083e18f820f0c75086e10d89c30ada26ca14acde9052a2672116c6b50dce0e1411683211d4a3c12096ce870d5604b43ec8329070a0d7c0f8803b07750a9e1a98088801f003c1534247801e091a116c00f045903a600780e8835b003c0d64015801e00521a0c00f082d0cf600785fc8427003c109416b801e05aa0c4c00f031104d60078134807f003c01f4333801e1192198c00f13050cae007891a864b003c1ae407b801e01ea18bc00f0ea90c56007834c8083003c0204307801e1a0a180c00f10910bfe007860e821f003c08742fb801e210a17cc00f10790bde007883884d3003c13442f3801e20ca060c00f01810b360078f0a84e7003c3c74235801e207a0f3c00f097d0636007881680e3003c4094055801e2032024c00f100d011600787e8803b003c00e403d801e015201bc00f066500ce0cf8ad6801f00cc0078037135e3fec43d4037801e1c747fd8036801f09cc0074039830e0ea40c64033808a01c4007897104e5007e0c8801e801f003c6f48070801f003c01990150e3637a441f4033a02a20ea007c033001e348c01e4037935e21c2007c39d007201240078de910e20bfc4d7400f801e021c01b8491071e2bfa01ec81d0e360be2019c033001e0e7401e803703ce217440483951f9a0bcc5c2884b10a6171c2e2845a83cf011438e880b072a3f34003881a8067)))) (q (q (ReplayFast.packedGroup 6 0x1b0c1d38d970762031c045800f06e60dbc1af88a9015e34b41be86b10239014e69181b1005a0e9c1d880c71bfa00840458d97026201443da80de805b3f341b783a70dc600241d8802d0e0e348c30b88a91bc2091416586a70da60a741b5805309a2132c1cc85e280a71e7c30b80c71f9a022c2cb81cd08aa178a016c35f0012166c7e68ec3074e365c1f4836b001e040405789af00b20f2c18d833305360a3c34e82d2801340a4029809d07620e9c063802d039204e400480319dc60afa004c009006202f413a800b04720c0c1508edd040a026432f827b04ad00b602983b1074e031c0e4813900ce0c4c1878ead005a059c14583231552040c3e582e90b6e0392029c3b1074e031c1b7805303c208141894053813a031c090839b01a605bc02940d38262032c28e823501a61462029c0530601048608680c7074e077c05e809d076200ec00581210a3a049412c8e8e82430064739411b82ce04fa04ec1210762031c04e811b0302044409f411b8762031c09280cb02360b0c10e81388237031c09283b1104a08d436b813880ef003401083a903d607c40bd817702c204cc6918709075a3e544b18da509ee1c1c7ee807707e616ec24e407780ee046a099c00d0243008409c4047808e04ca006ce31027614640f886a90cd607ac718813b0a321aa4006836d06260db403f8691061900361c781eb047a04ec28c80b510a216a40f8803d079a1aa4006815b070a0ea4063836d02ea05e409082411b7505d600681f1079a08f409d851906da1aa40ba803903ea07141ad8e9a83eb0db409d81f1079a1464354800d047a00e40ad828b03d602d442885a9075207d41668dba83eb07d42dd858284cb268c3888134847b38c40f8823d0e5604ec1b6832b0621091e67981dd05c100de1a98036824309941408120847b07c409d823d048e0f361c78138848f034c783415b86da04ec1d4824702b50eb64b187aa86db0ca47188329075a0db41cfc59d02710db619481eb06da0eb40f2839e877705e4788439f801e04e41b989af02363e547e4837e86db348c194813886a7127c215842514ad0006000839e868700041b6839e832f085c0cb4319857e003a000c367001e1a9c1b3800f1b760d9c007831900021b3c1e6431986ce39cc007425387a61c6c44e4109928e0424129430188ba0eea05ac55901690bce372832106850a2e0e182638e361c5412f42599d8604e2115c2d106523a346df820f841e0c42111cad7092e2bfa083c45105163ecc3e78e0d1b4a041a0ecc6c103b105d619e86d082e70ca41bc41719a7a098c79e415d86a63532071c15309760bcc29a80e30446096431084e8821f3f940874133839215cc4e1400d83e2003201bcbc50ef62f02006c13302e6003401b8378826705740ba851709b6133c09c81eb06024032006c17302ba35ec1c7800c815f26bc16d400d83d605740ba8171075a031c09983f9001a0c644288f3d0a521b0c01e8519045603ec069824105020ddc5438bf31962327c6438cab176602bc2158f0302460ff63bc873a87f725d4388822e87f316c4783400d801a3c1a1fbc7110e36009c4aa41b583960c143888910806706d401941938a520ee2085c10b03262fca1eccde907b10dd66f4837483af37a40eb43b79bd20eda1bbcde906ed0d8e6f48362838737a40e143739bd20dca08fcde9023d0dfe6f4837e839337a40e442ed9bd20bb20cccde90331046e6f4811a83c737a40f1404d9bd20132047cde9011d036e6f480da811b37a404640599bd20162031cde900c5072e6f481ca87eb37a440843f39bd2150a1f7cde90aad0fb66f48d5e87d737a47f742a99bd20aa21f4cde912950f8e6f4886a87a737a444f43cb9bd224ba1e4cde913490e7e6f488c286e337a448a434f9bd226e21a2cde912b50ce66f489d4866737a44d8431b9bd22642182cde9121d0bae6f4899885cb37a44bd42e19bd2276a16ecde911dd0b6e6f48952856f37a44e4429b9bd22702147cde913990a266f4886e84bf37a449a422f9bd225ca108cde911cd04d66f489a080ab015412f8135069e107420f82e1003906ae79e850f0535045e08b84bb0a7a0d140d5420f860a3cf409741fd8792130c1e541f585d60b920f9c6b303e904866f4837702fa1cc2069c0371d3103262d6852518b501fe0988ea480cb0d441bc4027851626bc19480650322009c1c78d9706f2014403f80d31b7600843da8e7b0262037a03fc329071e40a437187d5057e1b2c3e14051871e1b8c19481fc804f01941be8191135e0ca438d87110dd204840e182cf06aa231402887831b1e270c3fc807f03ae03244d187e705b607cc013853f0aa20bcc4ba83a30b5907ce31a8975031315540c440c9859e26bc38d87111e760fc44e7407f8e361ba40e18355135e0ca438887c11346153c3a4829711d225d410886a706e236ec11482c900fe0c6c1e1822f019226fa090c065135e1c6c38886e91cbe141c09087c10f5a0a7c4d1804d13861d7434f84a9056e0f4a090c9af05a21ad4032819106521c6c388828b0dd2075c09089c30dca09d417781c1862206ce1f88096824301942bc89af1cbe0df4194871b0e2209342a2833302420d44474820f06420a3a032c9af0e361c440e081b300ca406c49840658e361ba48098db1202a3f3432381f3123a0a240328925073e248a0f9d0130726) (q (ReplayFast.packedGroup 6 0x1c2c3328305010e2c141be8fc905b500161c680048023009c02b4005871e04e402f80110d6a0e9c1d580c7071622a409782671ce636ec168806304fa010400c8dd11cfe175c03680d503561df400288b7076e0aa418a406d85a20702031c267036608aa02fc0110d6a0e3c1d383ab027239cc031812e80230e34008405784ca00fe38a83c8806302bc036402387ee06d200bcd4b10021dcc32c82cf1c0e060a008c3cd07560e9c0638031002e00fc008838f00460a2c4508185070a0444184806e8063008c1d380c700220614018803e802f02c402b81a3007e008c1d380c70022061400b838f07560a2c2e2838502220c2402f806f80e23cc417880b680bf081c773817c80af008c1d380c7002206143428017007e0eac6e689e906121c3201fc023074e031c00881850d0a063c00b80b1071e0eac357852f051616a402f84e71ba208fc08f84211bfe0c5c01f85c703d100fe59b8a6715aa2e040398da1019d0046011801701620e3c1d380c7007e01bc02b81090216062c05e82a504ba02642d480110ab23d1c61c4057818e0e3c0378685002e02c41d3803f0d5e015c040808b00c60ee2045c23f01ae1ebc1dc897904d9015e063801701620e9c01f868502d22bec2df80c70756005c05883a7007e1a1412a823302d22bec03780230d860e3c5338ad51702048c1fe8057014a3bb40c98c368103303c572819b172501be1d58dd1007e005c05883a7018e0e2c6ff80fd1eb6004406581088047005c05883a7018e01bc0118165021200fe69e87c11e79008e011838f0516005c058808b00de0e9c1d580c71142017c01f808101860ba454e81951655030e572819517c5017e4508255163e0ba4449819b15c900fe0b6805f074e0eac0638ee71dc6373409880dd070a0f6c7e18fae80470e3c145806f0186005c05883a70756031c36b8245004600fc095808b11421714103408b871609f2040caf517dd00fe06383ab074e005c36b8245062e30e2011c10902ca05b409f8219007d005e01182c905820b1c058838f074e0eac063828b01be0afc0e38213020a218c0a8808101a216b408a81d501160c442f7801681a33ef406d80990f720e8408d80d081030e3c01180df057e0b1c16481c7042604141d5815105160204251811282373d6c0564113810209dc1c783a70756031c08980a702ca0c7c1464105871e1b9414582c901620e9c1d580c700c601c406d811504ee09c40408104822b05242ae811e822705fc082c31f0229037e15f838f0516008c16482c701620e9c1d580c7042616a406d807081a30c440688edd044a1d0c23e40db826204dc068868500de0612068caa905ce040a011c38f06ee034419a802281a709cc0aa81bb05f503461c7838507dd032e05e809881630e3c0e4408b826e1ee2037c2a51db5018e09b80708017002c1bc40538ac60eba01dc173000237241d983d4805b0ca41bc8001078201dc15f4023825a02ba005c0010781002634683c10f7608a40064001818e0e9c1d88009000200b40c8805306be008c04580d300da00ec1be800b036a0b14160806305320a8c0a5806f0162210473d816f0a66034431e80da81630a2c0368191061602c41e482dd04c20adc35382f104e902c616786df0e3623a44e782650c6e00a42a789c31cae1fcc16f82f103ad01be75686b5053e01fc72f406d86c6255201dc001018e0e9c1d8808b06de0024016802300760b0c00080c7074e0ec4045836b05160dbc004802d0322034c011818d00de3b8423584631b0e01b406580b101be044c42388990b8a05bc08240df82362102065c131026e037c423406f90360474098884102de01ba01dc19101a622a401d80cb023a206c01085190b521aa42ac807f01a104762df85bb1885044e0d58e7502e100ee454819101a600ec00540df908205bc2df80d0804700b40c8800100120ec406f802301a604e206fc001027218641b7802d03220ec41d382050017002c189822904e9034e344822912f1014e0298364815f1c5438882da8047096c01140a386de084203cc36b0795014e388802d000200242b583b100f2022c02983811d12363c4028715013b0fc4123408b800204e203cc71106de019e38a821080a70dac145402d800204e4029802d07620e9c03380210f76354a033c71500020dbc38882110db600242b583b1074e075c35f836b05160d7c16d82a7059e0c1416182c5055e018c147806710c636ec74c832d061a0c3c34b8265062e1ee410282a302260a541a0831a80cf0b14031828f0b960b3c35f86db0bee1a9c739818d02d604c41328313094e1a8c0cb40639d1601e47b08dcf0679014e016805307620fc2029c36b00a600041b788e905c21b646798009018e0a2c350835f07ee25540da824b059e018c4e185950b3205344d98993052a09946bc855902d6028a031c2e10d4218dc2a28e570fea170c4c9859f03b226ca029c00100120ec415d835100ce0dd438d836f05ba0d7c1b5834505161b7c12582cf01160adc1ea82cf0e360b7412586df0c92172c1a786a7013a0f24029852700c5027625586c10b96150435182df073a1cd43b782e50f4a09bc31e8203098d022e38d856b0b2a16640a6834f05d61ccc2018f0107921a8c14a40678c5e18cc1b782dc80a706241d185a4805b0724000c6ff005a014c03387190001019e691800900a6) (ReplayFast.packedGroup 6 0x9416d80170536000c27383e300aa0b842ce890b06360c141bf80b303ca17141a883bf04923eca02ac2d7007700ec001404b8652002a012cfc90049010e6918304804b0b8400b829b06be359c1b38025085e1c9c0108003070a17246bd83470c3a18a40358141029e18fc203801d026a08bc1eb81ed0ac60e944bf402587060e5c1824021802e0a6c010836707d615bc1708ec30635008600b829b0006161c2c4805705c1005e01282e10042005c1b380030afa015a012c021002e15fc1b3402180061eb41e58025008614bc0a0859106360164170801706ce012c1828e0d0706021c0aa82db059e09340df813919ea16fc2e285c7065203fc02d8b0d1622001474880210649012e00187ad0796010c02c82e1002e0d9c0aa82db0702012c1088e891b1e04e440283290139012e1c5836f058201cc1424043804a005c0218199070a0152021c003004a164402c8017008608bc02c82e1000600942c8831b0cae005c1b382db00be0c141c087ad0796012c108806310021e846eb808504a20e2c05182c11d820ad41df86210775018e1708381119e091a02fc003002e0d9c02c82e105b60e0401285910636195c25d808702720ca4716822f1bae1e84400809c804b017c18d805905c2005c1b38063060a009416d81ad02b20e14050402580061eb41e582cf002e0d9c02f831b00c60c1404384bb00d214f40a082b9004901a6372861b0c42104c05d806903c62c3a031c0030f5a0f2c02c82e100be0c6c00b83670976018c29e838708260b6c11783810096084425d853d083e188430d838b119e045c0ed81e680c7000c3d683cb00b20b8402f831b002e0d9c25d80630422055416d838100960092031c26b002e0d9c02c82e105b60e040a080030f5a0f2c02f838b0582233c14781dd0ffa33dc19d8351050a05b4071405f80b20b8400b836700063404681809502820a3c02f830500c60b6c1c081dd0ffa33dc3d683cb06760d4417682c102da0a12031ce370005017e0018d010282005c1b3805905c2025414786bd1a961ff467b805f02aa0b6a02fc05905c2005c1b38383000606743d683ca80b3000c4b180170006164c6f7830506ce12ec18d80871f863ef424d81e31ffd015e4b1831a804b3f0c117401780060534382814d0006165400a82e10e2604040f5838d0652046405540038666005c17086bf0006085c02b83050aee009414d8fb505b60234239824d0f6632d43ff87fd0576364c67b805907960a9c6f680a30a46050417083330aee1afc1b380b5034e35a409a4059802e0b8402b830506661afc2bb802505363ed416d84730ffa33dc3ff8d930f22000c10b8cb5010a023437288f1024e0bbc80d813501ce03d404b81f7046e0d9c25385091a2a0bf404382d507c207f418d80cd0cbe19ec23f8e0306ba023a017c7e70271009619980250a0e14241488e750269009600b8139005e0f2c290801705c20ccc2bb86bf0006085c02b83050652016416d82a70f660f3c10882bb06ce0e340124059802e0b84199857700ae0c141c28d671af63a1c1b385a91dc632f2017d01b066612ac290801705c21afc001821700ae0c141b3822d07060b6c16a864d11e2013200bc017201a005c14d8ec30636102c199838f0ada00b4148810100b2049c47880e7026a013434d802e80b33f2416d801705363b0c18d8333071e1b7401681010796016434e82d307d9005e1c78003042e0ccc7d1831b002e166c751828f02ba3e2c117401780ae0c141c78fa306360d9c0438333005a0a447e482db020e0df400685171d3a12842ac809f0445000e199800305c20e3c1c983cb005a0404148869d202a404c81483ed063618842b58fc905b61b7c02c82d3069a0a6c09a8db11e02139416c82db0d1a0e3c1998fa3063615d401682910dc6015c1828367020e021c1be800d1d3a128403f809f108203ac56b852f0136016a001c3330aee000c1b5822b05ad000e00183330d7e015c18283cb00be0b6c046808906a20bb4031801706cd018e36d86bf08e61ffc16782df026a060c0a088010f4219640d0829b1e02100c20c8e770635017e6b3806280070ccc35f8057060a000c1c68fcf0796359c16d808906a20bb400bc1eb071a005c1938071077d005e0f5838d06260434198400380060b4418e8fcf00be083a001c06305b6015c182836707060ccc35f86ff07960b3c0d081830536050405a83cb002e00141b38057060a0e0c199806305b6068414d86bf01120bb41a882cf030605140a18d4b0ffe364c3c888010f42196436d83e3051204d425386a307ca06bc2e7800305fe1e5c1178d151c961ef41e883e6802f0d9c03182db06661afc02b8305059e060c0a2814302820e0c0d0829b1a961ffc32c86ff0db60f8c14480b5026a129c35183e5035e173c50887210eda087c00b8a15018e281a031c38505b213946bd405786660e2c02b80631a460b8403782db00da01e41478f15027101e61b383810b1a0f2c0ee87fd19ee3a2410880a304a20b0405c828480db348c170805706ce01bc16d838100da1b94199858d00c60f2c10b8227051e07742c587fd063633dc33384191d12240c108407382be0efa037cd8500db0ccc02b83671a460b8403183cb05360f3c75982da80c70c741c5837900bf0b8c03c405780ae0e2c19481eb0015015e691813880830f6435b40198922))) (q (ReplayFast.packedGroup 6 0xa4098801a80330034016800b00130034016800906be009a004c0030e2a00b428b87b5071a0e2c003800506f600241a7834506e21574010804500320b743c28cff04be0dac17780ef06420d740114021894e188c32f83390b961b04020836b004101061a2825f037a0d446b783ee80331dcc003834506e2093432786df069e145c022801900860a4c3c182170082097c16782df0be20ce2022c00d005a00ea021c371049a193c00c82dd052633fc10b825f00830dac115402d80060ca40074009802612540048631001e00b43d3831900820ca401d800b07160dc400c864f0d4e217c338404180ee0db4021402d8f0a003c004834500820dac1b7825f05ba33fc1bd802c8083003c01ec6a71ce636ec0b983290bfe00f2009c0030082004c00482e480430ca4179802080831c54001403b86de009a01bc895006200d615e81ca806300c438d82dc806707ec10040318e1e019a014c231084e067c01b401f803e00a2012c93b0191007e00f8025155a068c5c1402981d6100404840219d5a0e2c168824304cd007e01281a503722a9200cc2dd057a0dc200bc34300271c6c0014009871e00b40074003807600240018021135d00260018009002e15140094017803209940018029002e0d5c1aa801f038603ec02481388053000c01481c306b209ac00f4029803201041324025836e00ca010c02100a1005e00b8954803f005c4744013802e00644d18003004a007c0c880090a42011c00b80130032268c00189b30b5200a43778dad0fda0fec3d88d110ac60d84658835f12a900a600c80171346000c35088f11261004e00b80030c6a004a011c63d041a043a00fc01f004600c2013c04506f1008e00c80031f9a0094132401f8046007c44780030e2222f40138d231109007e0118003003e26ba011c0230096000a011c0090a42086c0eb8d6703d600641328003135e1aa4388800900460e44732802912620ddc3508dad002700644d1801312e900a6197836b01f60bd4801816b03fe013a00fc01f039100963e08f2c8013002401a8003004a396a004c00300520022017c0770015002601d8009005e008c00140098076000c1c589af02e60ca43f38001001100be16c802e8077006401d8264805300944d7401980060064014804b872a00b44d7402980061c4400c80291ace2552014c003066a00640f589af07ee06d41c8804a8033000c01d8019066a00a41b583f705ee06d2024c36b065e0fdc0da900506f2397c0f8815a8053005c01d80030a9e00640188931004e244401489c30dca0b3c1aa869f00920dec02688e9049612f43f987ed1a220cfc0a0805312ea38b447080e11366089c79d8cf280a70064125800306aa0b3c2a7869f097a1fb4688833f02821fcc3fa8017007600c401389110052270c09c8f1519e6172c79d89b31a023ee44c9404d86de0b0412883bf050e07bc05c82210181012600b803b0006153c00c8031004e244401489c3059e0d5443b88730d3e1c7c13c879d11d2393c4ba8635052e1e8c37d87f50fe605040a181450c1a093c3cd8049136634044c980830afa33f46eb84311ad60f141a587988093005c01d80030032009c48882cf1e76233c67940318076072200cc03b039200ec02480030a9e00c4135822d002e24c44748e570fda1ec400c8d7b1f0a270a024c157008d011600283c280871a9c1bc86d3039e00f60028324806300c401dc003004a267a014c14700520d5416786090c0e0cfc3ac8f44804b0e3c0164021872a00b200cc35f01a5005e38880028027004c00b856306d2082c03d8428802f379c00b8019004a0da475f8a0b0482085400983dd004200ec209856309be04f46ba81c700fa111c3d58701030e19e41af80b68077005c0294021802e006401283dd0c7a024c01d4017802600941b48de704820f7431e840f0ac60d6c00b8d71089a10a432f81f90d1e135a009c013081e0da46f382410ac603dc1de401380420064009802506d2379c1208601007704e432e81f2802700640c483b50026008607883690416008200fc3890059004e09680250006004c054835506ae231a009c3691bce0904012821500263afc0c48de5003217dc1ee84210ac603dc1d7803d0806188403e8447090e0ac411a80bf003e16947c685a6803f007c0b380d9003602b44558253035222d200fc34915fa2a1c094801e804b158c0124035935e000a012c369041a379c12083dd0c7a009421484df0d1e12e402280491ae211340628061038e00f46ba8d311dc100961b4820d1bce090407980f900920f1a00cc4b30031008602480178ac60acc1d740038006005c259803b00331acc31e83691bce0f742b18e0b0482144401e807d089a074420a8411060d005e00b829b004a0b6c01a8367028e008409a804d0032394a01dc03506ce005c14d802505b608bc490801980320dec00b829b0e4e10bc1c782e0806b0e3400cc01900063e4401d81388033009416d836700320e041be804305c100661b3803b003204e4001859d0636009416d80170536139c1f1890b01660c1200cc05506ce00ec010800300ae016402d81390b3a0c6c7478035003232ea01ac003007604e42ce831b09ee13d401a85c71709016e01d800300b60e7c18d405b80b2015c1a88055007611446fd8e6d030a3b540c5405980ae0d441df405780aa0db4032405586ce) (q (ReplayFast.packedGroup 4 0x34016800b0002004400680228003003c19488f1098a0044004800d000e005c01d802706be0004009801f015a2aa40028167016e003c14181030d860824076885101c9004e478800d00160dec013808506be00ec003803104c60d8c67f87850ee640641c581ca80030034013803b002200240038131001e1aa44288001006201fc0748035143d004600480070b5100260068007002e00a40168d170022002401d80270016000400985ad142e0cdc01b846b094609a428c855d088204dc01c4013805200340088009002e285c05640098052285c008802d001a00ec00c80151e6a0f7c0098e5d0476006c29f8029005a003401d80111e6a0fd40138001000e005c015866f0012009200cc00d005200b4005802700020dac01d8011001e1b9400380170b5a11d423c827f142e058c3658581003214fc2ae83f500130034016800b06f6009c1b5835f0076001c018826306c6092c37d8009007d006637280a700721a4c26184c100ba3b6c72e801d055a0aac0194011801a00a40168ee302aa050468b80070076009c005800106f60e2c01085ad00620d8c0e5801100ea0062014c00f0ab2001c05a8029027a0034013816702a612dc17c40298a36003a011c003005a001401d8007142e345c1c58021802e072c01882bd005638540e9401b802e) (ReplayFast.packedGroup 1 0x6003c3538329000600f4739800504520e340004005865205cc0178e728003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20856 : (runProg 6 (evenMask 217) (s20856,get4 s20856 0) p20856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h100 h112 h114 h120 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s20856 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u113 113),Z6272,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1836 4),Z7380,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R Z2717 u100 100) u120 120)⟩,⟨⟨(R u78 Z274 78),Z4732,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1123,Z6826,Z1123,Z1123⟩,⟨Z2027,Z7558,Z2027,Z2027⟩,(R u57 Z2926 57)⟩,⟨⟨Z500,Z5277,Z500,Z500⟩,⟨(R u91 Z1370 91),Z7004,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2239 u123 123),Z3237⟩,⟨⟨(R u78 Z697 78),(R Z5721 u120 120),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1569,Z7192,Z1569,Z1569⟩,Z2412,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4248,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z948 91),Z6524,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1924,Z7426,Z1924,Z1924⟩,(R u117 Z2744 117)⟩,⟨⟨Z333,Z5011,Z333,Z333⟩,⟨Z1161,Z6898,Z1161,Z1161⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7700,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z551 4),(R Z5378 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1423 91),Z7046,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2295,Z3325⟩,⟨⟨Z713,(R Z5784 u120 120),Z713,Z713⟩,⟨(R u91 Z1598 91),Z7234,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2446,Z3684⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4552,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),Z6719,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z7454,Z1966,Z1966⟩,(R u117 Z2787 117)⟩,⟨⟨(R u68 Z371 68),Z5055,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),Z6923,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2126 121),Z7791,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z599,(R Z5547 u120 120),Z599,Z599⟩,⟨Z1473,Z7079,Z1473,Z1473⟩,(R u48 Z2349 48),Z3384⟩,⟨⟨Z732,(R Z5833 u120 120),Z732,Z732⟩,⟨(R (R u96 Z1657 96) u128 128),Z7268,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u64 (R u48 Z2471 48) 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4708,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),Z6773,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2003,Z7480,Z2003,Z2003⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z428 65),Z5170,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6943,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2186,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z681 78),Z5662,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1530 96),Z7159,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2391,Z3470⟩,⟨⟨Z756,Z6020,Z756,Z756⟩,⟨Z1765,Z7305,Z1765,Z1765⟩,(R u114 (R Z2610 u113 113) 114),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z6316,Z895,Z895⟩,⟨(R u53 Z1883 53),Z7395,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u53 Z2725 53)⟩,⟨⟨Z302,Z4936,Z302,Z302⟩,⟨Z1128,Z6850,Z1128,Z1128⟩,⟨(R u48 Z2032 48),Z7656,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z517 u27 27),Z5291,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1379 91),Z7010,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u48 Z2243 48),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u78 Z701 78),Z5731,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1583 96),Z7197,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2417,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4306,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,Z6580,Z966,Z966⟩,⟨Z1939,Z7431,Z1939,Z1939⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z340 4),Z5021,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,Z6906,Z1165,Z1165⟩,⟨(R u57 Z2089 57),Z7727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u4 Z563 4),Z5409,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z7056,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2320,Z3341⟩,⟨⟨Z717,Z5795,Z717,Z717⟩,⟨(R u96 Z1635 96),Z7242,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2450 u112 112),Z3718⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4606 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z6740,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z7458,Z1973,Z1973⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z378 68),Z5086,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),Z6928,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2159,Z7805,Z2159,Z2159⟩,(R u64 Z3071 64)⟩,⟨⟨(R u78 Z626 78),(R Z5562 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1496,Z7091,Z1496,Z1496⟩,Z2354,Z3417⟩,⟨⟨Z739,Z5837,Z739,Z739⟩,⟨(R u65 Z1703 65),Z7281,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u48 Z2476 48),Z3801⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4712 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1090,Z6785,Z1090,Z1090⟩,⟨Z2010,Z7506,Z2010,Z2010⟩,(R u64 Z2868 64)⟩,⟨⟨(R Z461 u14 14),(R Z5189 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,Z6956,Z1302,Z1302⟩,Z2210,Z3158⟩,⟨⟨(R u78 Z685 78),Z5671,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1537 96),Z7176,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R Z2395 u112 112),Z3495⟩,⟨⟨(R u78 Z786 78),Z6064,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1789,Z7339,Z1789,Z1789⟩,Z2635,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z903 114),Z6413,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u117 Z1903 117),Z7402,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2732 53)⟩,⟨⟨Z317,Z4978,Z317,Z317⟩,⟨Z1146,Z6872,Z1146,Z1146⟩,⟨(R u48 Z2038 48),Z7675,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z529 91),(R Z5309 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7027,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2272,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨Z705,(R Z5748 u120 120),Z705,Z705⟩,⟨(R u96 Z1587 96),Z7204,(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2438,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4416,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z6656,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1948,Z7438,Z1948,Z1948⟩,(R u53 Z2756 53)⟩,⟨⟨(R u4 Z347 4),Z5034,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,Z6910,Z1177,Z1177⟩,⟨(R u57 Z2102 57),Z7763,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z581 68),(R Z5414 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1438 96),Z7068,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2334,Z3355⟩,⟨⟨Z721,(R Z5812 u120 120),Z721,Z721⟩,⟨(R u96 Z1643 96),Z7253,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2459 48),Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4634 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),Z6752,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z7464,Z1977,Z1977⟩,(R u53 Z2817 53)⟩,⟨⟨(R u1 Z392 1),(R Z5134 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6934,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2173,Z7834,Z2173,Z2173⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u78 Z632 78),(R Z5581 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,Z7116,Z1500,Z1500⟩,(R u48 Z2362 48),Z3425⟩,⟨⟨Z747,Z5866,Z747,Z747⟩,⟨Z1723,Z7295,Z1723,Z1723⟩,(R u114 Z2598 114),Z3808⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4716 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1105,Z6791,Z1105,Z1105⟩,⟨Z2014,Z7525,Z2014,Z2014⟩,Z2882⟩,⟨⟨(R u78 Z473 78),(R Z5204 u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1320,Z6979,Z1320,Z1320⟩,Z2216,Z3203⟩,⟨⟨(R u78 Z689 78),(R Z5702 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1541 96),Z7181,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u48 Z2404 48),Z3539⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6088,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1808,Z7347,Z1808,Z1808⟩,(R (R Z2661 u113 113) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4188,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z6471,Z924,Z924⟩,⟨(R u117 Z1911 117),Z7411,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2739 117)⟩,⟨⟨Z328,Z5004,Z328,Z328⟩,⟨Z1156,Z6886,Z1156,Z1156⟩,⟨Z2060,Z7691,Z2060,Z2060⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z538 91),Z5339,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1419 u27 27) u32 32),Z7038,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R (R Z2290 u100 100) u112 112),(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨Z709,Z5752,Z709,Z709⟩,⟨(R u91 Z1591 91),Z7212,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2442,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z6692,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,Z7447,Z1961,Z1961⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z361 68),(R Z5051 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1181,Z6915,Z1181,Z1181⟩,⟨(R u121 Z2119 121),Z7783,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z589 68),Z5531,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,Z7073,Z1469,Z1469⟩,Z2345,Z3373⟩,⟨⟨Z725,Z5816,Z725,Z725⟩,⟨(R u96 Z1653 96),Z7261,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u64 (R u48 Z2466 48) 64),Z3739⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4648,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),Z6760,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,Z7475,Z1995,Z1995⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z421 65),Z5149,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6938,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2177,Z7840,Z2177,Z2177⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z645,Z5585,Z645,Z645⟩,⟨Z1518,Z7132,Z1518,Z1518⟩,(R u78 Z2381 78),Z3464⟩,⟨⟨Z752,(R Z5870 u120 120),Z752,Z752⟩,⟨(R u114 Z1744 114),Z7301,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u114 Z2606 114),Z3830⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z4720 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1116,Z6821,Z1116,Z1116⟩,⟨Z2023,Z7533,Z2023,Z2023⟩,(R u57 Z2917 57)⟩,⟨⟨Z482,Z5267,Z482,Z482⟩,⟨Z1337,Z6995,Z1337,Z1337⟩,Z2224,(R Z3207 u128 128)⟩,⟨⟨(R u78 Z693 78),Z5706,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1546 78),Z7185,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u48 Z2408 48),Z3583⟩,⟨⟨(R u65 Z843 65),Z6220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),Z7366,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2671,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z6284,Z864,Z864⟩,⟨Z1871,Z7384,Z1871,Z1871⟩,(R u53 Z2722 53)⟩,⟨⟨Z277,Z4919,Z277,Z277⟩,⟨Z1124,Z6827,Z1124,Z1124⟩,⟨Z2028,Z7582,Z2028,Z2028⟩,(R u57 Z2927 57)⟩,⟨⟨Z506,Z5284,Z506,Z506⟩,⟨(R u91 Z1372 91),Z7005,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2240 u123 123),Z3257⟩,⟨⟨(R u78 Z698 78),Z5724,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1573,Z7193,Z1573,Z1573⟩,Z2413,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4252,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z954 91),Z6545,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1931,Z7427,Z1931,Z1931⟩,(R u117 Z2745 117)⟩,⟨⟨Z334,Z5013,Z334,Z334⟩,⟨Z1162,Z6901,Z1162,Z1162⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7701,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z554 4),(R Z5386 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1424 91),Z7047,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2316,Z3327⟩,⟨⟨Z714,(R Z5785 u120 120),Z714,Z714⟩,⟨Z1599,Z7235,Z1599,Z1599⟩,Z2447,Z3686⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4560,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z6725,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1967,Z7455,Z1967,Z1967⟩,(R u117 Z2788 117)⟩,⟨⟨(R u68 Z372 68),Z5056,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1213 96),Z6924,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2128 121),Z7792,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3052⟩,⟨⟨Z611,Z5551,Z611,Z611⟩,⟨Z1476,Z7080,Z1476,Z1476⟩,(R u48 Z2350 48),Z3385⟩,⟨⟨Z733,(R Z5834 u120 120),Z733,Z733⟩,⟨(R (R u96 Z1658 96) u128 128),Z7272,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u48 Z2472 48),Z3786⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4709 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1070,Z6777,Z1070,Z1070⟩,⟨Z2005,Z7483,Z2005,Z2005⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z430 65),(R Z5183 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z6944,Z1288,Z1288⟩,Z2187,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z682 78),Z5664,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1532 78),Z7160,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u78 Z2392 78),Z3471⟩,⟨⟨Z757,Z6040,Z757,Z757⟩,⟨Z1782,Z7310,Z1782,Z1782⟩,(R u114 (R Z2611 u113 113) 114),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z897 114),Z6328,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u53 Z1885 53),Z7399,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2728 53)⟩,⟨⟨Z303,(R Z4948 u120 120),Z303,Z303⟩,⟨Z1129,Z6860,Z1129,Z1129⟩,⟨Z2033,Z7661,Z2033,Z2033⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z518 u27 27),Z5306,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1381 91),Z7013,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u48 Z2248 48),(R Z3263 u123 123)⟩,⟨⟨(R u78 Z702 78),(R Z5743 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z7198,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2418,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4406 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z6592,Z970,Z970⟩,⟨Z1942,Z7432,Z1942,Z1942⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u4 Z341 4),(R Z5025 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1169,Z6907,Z1169,Z1169⟩,⟨(R u57 Z2095 57),Z7745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z574 68),Z5410,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1429 91),Z7058,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2321,Z3351⟩,⟨⟨Z718,(R Z5807 u120 120),Z718,Z718⟩,⟨(R u96 Z1637 96),Z7244,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2451 u112 112),Z3719⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4608 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z6742,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,Z7459,Z1974,Z1974⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z379 68),Z5087,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1231 u120 120),Z6929,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2163,Z7812,Z2163,Z2163⟩,Z3092⟩,⟨⟨(R u78 Z628 78),Z5564,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1497,Z7112,Z1497,Z1497⟩,Z2356,Z3418⟩,⟨⟨Z743,(R Z5863 u120 120),Z743,Z743⟩,⟨(R Z1706 u113 113),Z7287,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u57 (R u53 Z2518 53) 57),Z3803⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4713 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1091,Z6787,Z1091,Z1091⟩,⟨Z2011,Z7509,Z2011,Z2011⟩,(R u64 Z2876 64)⟩,⟨⟨(R Z462 u14 14),Z5190,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1305,Z6973,Z1305,Z1305⟩,Z2212,(R u64 Z3170 64)⟩,⟨⟨(R u78 Z686 78),(R Z5676 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z7178,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,Z2401,Z3503⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z6077,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1802,Z7340,Z1802,Z1802⟩,Z2639,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4174 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z908 114),Z6440,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u117 Z1905 117),Z7405,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2735 53)⟩,⟨⟨Z321,Z4991,Z321,Z321⟩,⟨Z1151,Z6878,Z1151,Z1151⟩,⟨(R u48 Z2039 48),Z7682,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z531 91),Z5310,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1392 91) u123 123),Z7031,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z2278,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨Z706,(R Z5749 u120 120),Z706,Z706⟩,⟨(R u96 Z1588 96),Z7205,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2439,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4498 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z6660,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,Z7440,Z1952,Z1952⟩,(R u53 Z2757 53)⟩,⟨⟨(R u4 Z351 4),Z5035,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1178,Z6911,Z1178,Z1178⟩,⟨(R u121 Z2112 121),Z7778,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u68 Z583 68),Z5416,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1439 96),Z7070,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2336,Z3357⟩,⟨⟨Z722,(R Z5813 u120 120),Z722,Z722⟩,⟨(R u96 Z1644 96),Z7254,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u64 (R u48 Z2460 48) 64),Z3735⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4636 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),Z6756,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,Z7468,Z1982,Z1982⟩,(R u53 Z2818 53)⟩,⟨⟨(R u1 Z398 1),Z5136,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z6935,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2174,Z7835,Z2174,Z2174⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u78 Z634 78),(R Z5582 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1505,Z7122,Z1505,Z1505⟩,Z2365,Z3427⟩,⟨⟨Z749,Z5867,Z749,Z749⟩,⟨Z1734,Z7297,Z1734,Z1734⟩,(R u114 Z2599 114),Z3823⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z4717 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1107,Z6800,Z1107,Z1107⟩,⟨Z2016,Z7526,Z2016,Z2016⟩,(R u57 Z2914 57)⟩,⟨⟨Z476,(R Z5231 u120 120),Z476,Z476⟩,⟨Z1328,Z6980,Z1328,Z1328⟩,Z2219,Z3204⟩,⟨⟨(R u78 Z690 78),(R Z5703 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z7182,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,(R u48 Z2405 48),Z3540⟩,⟨⟨Z811,Z6092,Z811,Z811⟩,⟨(R Z1813 u100 100),Z7359,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2663 u113 113) u123 123),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4238 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z930,Z6472,Z930,Z930⟩,⟨(R u117 Z1913 117),Z7417,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2740 117)⟩,⟨⟨Z329,Z5007,Z329,Z329⟩,⟨Z1157,Z6889,Z1157,Z1157⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7692,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u57 Z2949 57)⟩,⟨⟨Z541,(R Z5359 u120 120),Z541,Z541⟩,⟨(R Z1420 u32 32),Z7041,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2292 u100 100),(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨Z710,(R Z5764 u120 120),Z710,Z710⟩,⟨(R u91 Z1592 91),Z7220,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2443,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4540 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z6714,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z7448,Z1963,Z1963⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u68 Z365 68),(R Z5052 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,Z6917,Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z7784,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z590 68),(R Z5538 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,Z7075,Z1470,Z1470⟩,Z2346,Z3375⟩,⟨⟨Z729,(R Z5828 u120 120),Z729,Z729⟩,⟨(R (R u96 Z1654 96) u128 128),Z7262,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u64 (R u48 Z2468 48) 64),Z3741⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4694 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),Z6762,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,Z7476,Z1998,Z1998⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z422 65),Z5155,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6940,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2178,Z7843,Z2178,Z2178⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z651,Z5586,Z651,Z651⟩,⟨(R u96 Z1527 96),Z7133,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2382,Z3465⟩,⟨⟨Z753,(R Z5871 u120 120),Z753,Z753⟩,⟨(R u114 Z1746 114),Z7302,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u114 (R Z2607 u113 113) 114),Z3833⟩⟩,⟨⟨⟨Z264,Z4724,Z264,Z264⟩,⟨Z1117,Z6822,Z1117,Z1117⟩,⟨Z2024,Z7535,Z2024,Z2024⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z485 78),Z5269,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1338,Z6997,Z1338,Z1338⟩,Z2228,(R Z3208 u128 128)⟩,⟨⟨(R u78 Z694 78),Z5707,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1553,Z7186,Z1553,Z1553⟩,(R u48 Z2409 48),Z3585⟩,⟨⟨(R u65 Z845 65),Z6224,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z7367,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u114 Z2694 114),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,Z6304,Z885,Z885⟩,⟨(R u53 Z1874 53),Z7385,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2723 53)⟩,⟨⟨Z281,(R Z4933 u120 120),Z281,Z281⟩,⟨Z1126,Z6833,Z1126,Z1126⟩,⟨Z2029,Z7594,Z2029,Z2029⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z514 u27 27),(R Z5288 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1373 91),Z7006,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2241 u123 123),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u78 Z699 78),(R Z5728 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z7194,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2415,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4298 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z958 91),Z6548,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1935,Z7428,Z1935,Z1935⟩,(R u117 Z2749 117)⟩,⟨⟨(R u4 Z335 4),(R Z5017 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,Z6902,Z1163,Z1163⟩,⟨Z2083,Z7703,Z2083,Z2083⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z557 4),(R Z5393 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z7050,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2318,Z3331⟩,⟨⟨Z715,Z5788,Z715,Z715⟩,⟨(R u96 Z1633 96),Z7236,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R Z2448 u112 112),Z3707⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4576 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),Z6734,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z7456,Z1971,Z1971⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z373 68),(R Z5069 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1216 96),Z6926,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2136,Z7797,Z2136,Z2136⟩,(R u64 Z3069 64)⟩,⟨⟨Z613,(R Z5555 u120 120),Z613,Z613⟩,⟨Z1479,Z7084,Z1479,Z1479⟩,(R u48 Z2351 48),Z3386⟩,⟨⟨Z736,Z5835,Z736,Z736⟩,⟨(R u1 Z1663 1),Z7279,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u64 (R u48 Z2473 48) 64),Z3787⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4710 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1087,Z6781,Z1087,Z1087⟩,⟨Z2007,Z7484,Z2007,Z2007⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z431 65),(R Z5187 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,Z6949,Z1299,Z1299⟩,Z2188,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z683 78),(R Z5668 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1534 78),Z7161,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u78 Z2393 78),Z3472⟩,⟨⟨Z758,Z6044,Z758,Z758⟩,⟨Z1787,Z7314,Z1787,Z1787⟩,Z2613,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z899 114),Z6336,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u53 Z1887 53),Z7400,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u53 Z2729 53)⟩,⟨⟨Z311,Z4950,Z311,Z311⟩,⟨Z1135,Z6870,Z1135,Z1135⟩,⟨(R u48 Z2035 48),Z7667,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z525 91),(R Z5307 u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1389 91) u123 123),Z7023,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u48 Z2249 48),(R u64 Z3265 64)⟩,⟨⟨(R u78 Z703 78),Z5746,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z7199,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,Z2420,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4408 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z6620,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1943,Z7434,Z1943,Z1943⟩,Z2753⟩,⟨⟨(R u4 Z345 4),Z5028,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,Z6908,Z1172,Z1172⟩,⟨(R u57 Z2097 57),Z7754,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u68 Z577 68),(R Z5412 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1430 91),Z7061,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2322,Z3352⟩,⟨⟨Z719,Z5810,Z719,Z719⟩,⟨(R u96 Z1638 96),Z7245,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2452 u112 112),Z3721⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4614,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),Z6748,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,Z7461,Z1975,Z1975⟩,(R u53 Z2809 53)⟩,⟨⟨Z384,(R Z5111 u120 120),Z384,Z384⟩,⟨Z1235,Z6930,Z1235,Z1235⟩,⟨Z2164,Z7827,Z2164,Z2164⟩,Z3094⟩,⟨⟨(R u78 Z629 78),Z5565,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1498,Z7114,Z1498,Z1498⟩,(R u48 Z2359 48),Z3422⟩,⟨⟨Z744,(R Z5864 u120 120),Z744,Z744⟩,⟨Z1712,Z7288,Z1712,Z1712⟩,(R u57 (R u53 Z2524 53) 57),Z3805⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4714 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1093,Z6789,Z1093,Z1093⟩,⟨Z2012,Z7516,Z2012,Z2012⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z466 u14 14),Z5191,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1308,Z6976,Z1308,Z1308⟩,Z2214,(R u64 Z3171 64)⟩,⟨⟨(R u78 Z687 78),(R Z5683 u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1539 96),Z7179,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u48 Z2402 48),Z3505⟩,⟨⟨(R u96 Z790 96),Z6079,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1803,Z7341,Z1803,Z1803⟩,Z2646,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4176 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z911,Z6457,Z911,Z911⟩,⟨(R u117 Z1907 117),Z7407,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2736 53)⟩,⟨⟨Z322,Z4994,Z322,Z322⟩,⟨Z1153,Z6879,Z1153,Z1153⟩,⟨(R u48 Z2044 48),Z7683,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩,⟨⟨Z532,Z5312,Z532,Z532⟩,⟨(R (R u91 Z1393 91) u123 123),Z7032,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2284,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨Z707,Z5750,Z707,Z707⟩,⟨(R u96 Z1589 96),Z7209,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2440,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4506,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z6664,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z7441,Z1954,Z1954⟩,(R u53 Z2761 53)⟩,⟨⟨(R u4 Z352 4),(R Z5047 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1179,Z6913,Z1179,Z1179⟩,⟨(R u121 Z2115 121),Z7779,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u68 Z586 68),Z5417,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z7071,Z1447,Z1447⟩,Z2342,Z3359⟩,⟨⟨Z723,Z5814,Z723,Z723⟩,⟨(R u96 Z1646 96),Z7259,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u64 (R u48 Z2462 48) 64),Z3737⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z4642,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u117 Z1058 117),Z6757,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z7470,Z1984,Z1984⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z415 65),(R Z5144 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z6936,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,Z7837,Z2175,Z2175⟩,(R Z3102 u123 123)⟩,⟨⟨(R u78 Z635 78),(R Z5583 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,Z7124,Z1507,Z1507⟩,Z2379,Z3462⟩,⟨⟨Z750,Z5868,Z750,Z750⟩,⟨(R Z1735 u50 50),Z7298,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u114 Z2600 114),Z3827⟩⟩,⟨⟨⟨Z251,(R Z4718 u120 120),Z251,Z251⟩,⟨Z1113,Z6803,Z1113,Z1113⟩,⟨Z2018,Z7527,Z2018,Z2018⟩,(R u57 Z2915 57)⟩,⟨⟨(R u78 Z478 78),Z5256,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1335,Z6982,Z1335,Z1335⟩,Z2220,(R Z3205 u128 128)⟩,⟨⟨(R u78 Z691 78),(R Z5704 u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1544,Z7183,Z1544,Z1544⟩,(R u48 Z2406 48),Z3542⟩,⟨⟨(R u1 Z814 1),Z6160,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z7364,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2665 u113 113) u123 123),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4240 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),Z6480,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1914 117),Z7419,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2741 117)⟩,⟨⟨Z330,(R Z5008 u120 120),Z330,Z330⟩,⟨Z1158,Z6891,Z1158,Z1158⟩,⟨(R (R Z2078 u100 100) u112 112),Z7693,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u57 Z2950 57)⟩,⟨⟨Z546,(R Z5369 u120 120),Z546,Z546⟩,⟨(R u96 (R u91 Z1421 91) 96),Z7042,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R (R Z2293 u100 100) u112 112),(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨Z711,Z5766,Z711,Z711⟩,⟨Z1595,Z7230,Z1595,Z1595⟩,Z2444,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4546,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z6715,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,Z7449,Z1964,Z1964⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u68 Z366 68),(R Z5053 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,Z6920,Z1186,Z1186⟩,⟨(R u121 Z2123 121),Z7788,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z592 68),Z5540,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,Z7076,Z1471,Z1471⟩,Z2347,Z3376⟩,⟨⟨Z730,Z5831,Z730,Z730⟩,⟨(R (R u96 Z1655 96) u128 128),Z7263,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u48 Z2469 48),Z3756⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4696 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),Z6764,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2001,Z7477,Z2001,Z2001⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z424 65),(R Z5161 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6941,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2183,Z7844,Z2183,Z2183⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z679 78),(R Z5659 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1528 96),Z7134,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u78 Z2383 78),Z3467⟩,⟨⟨Z754,Z5872,Z754,Z754⟩,⟨(R u114 Z1755 114),Z7303,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u114 (R Z2608 u113 113) 114),Z3835⟩⟩,⟨⟨⟨(R u78 Z269 78),Z4728,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1118,Z6823,Z1118,Z1118⟩,⟨Z2025,Z7553,Z2025,Z2025⟩,(R u57 Z2920 57)⟩,⟨⟨Z490,(R Z5273 u120 120),Z490,Z490⟩,⟨Z1340,Z6998,Z1340,Z1340⟩,(R Z2236 u123 123),Z3209⟩,⟨⟨(R u78 Z695 78),(R Z5713 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1567,Z7190,Z1567,Z1567⟩,(R u48 Z2410 48),Z3586⟩,⟨⟨(R u65 Z851 65),Z6236,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z7371,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2701,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4106 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z890 u50 50),Z6313,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u53 Z1879 53),Z7386,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2724 53)⟩,⟨⟨Z301,Z4935,Z301,Z301⟩,⟨Z1127,Z6845,Z1127,Z1127⟩,⟨Z2030,Z7649,Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨Z515,Z5290,Z515,Z515⟩,⟨(R u91 Z1378 91),Z7009,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2242,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u78 Z700 78),Z5730,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1581 96),Z7196,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2416,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4300 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z961 91),Z6560,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,Z7430,Z1937,Z1937⟩,(R u117 Z2750 117)⟩,⟨⟨(R u4 Z339 4),Z5019,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,Z6905,Z1164,Z1164⟩,⟨(R u57 Z2086 57),Z7719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u4 Z560 4),(R Z5408 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z7051,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2319,Z3337⟩,⟨⟨Z716,(R Z5792 u120 120),Z716,Z716⟩,⟨(R u96 Z1634 96),Z7238,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z2449 u112 112),Z3710⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4584,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z6736,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,Z7457,Z1972,Z1972⟩,Z2806⟩,⟨⟨(R u68 Z377 68),(R Z5084 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1219 96),Z6927,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2157,Z7800,Z2157,Z2157⟩,(R u64 Z3070 64)⟩,⟨⟨Z615,Z5558,Z615,Z615⟩,⟨Z1495,Z7089,Z1495,Z1495⟩,Z2353,Z3413⟩,⟨⟨Z738,Z5836,Z738,Z738⟩,⟨(R u65 Z1698 65),Z7280,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u64 (R u48 Z2474 48) 64),Z3789⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4711 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1088,Z6783,Z1088,Z1088⟩,⟨Z2008,Z7486,Z2008,Z2008⟩,(R u117 Z2848 117)⟩,⟨⟨Z440,(R Z5188 u120 120),Z440,Z440⟩,⟨Z1300,Z6953,Z1300,Z1300⟩,Z2189,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z684 78),Z5670,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1536 78),Z7173,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u78 Z2394 78),Z3491⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z6056,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1788,Z7337,Z1788,Z1788⟩,Z2634,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z6340,Z901,Z901⟩,⟨(R u117 Z1900 117),Z7401,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2731 53)⟩,⟨⟨Z316,(R Z4975 u120 120),Z316,Z316⟩,⟨Z1137,Z6871,Z1137,Z1137⟩,⟨Z2036,Z7674,Z2036,Z2036⟩,(R u121 Z2940 121)⟩,⟨⟨Z526,(R Z5308 u120 120),Z526,Z526⟩,⟨(R (R u91 Z1390 91) u123 123),Z7024,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2271,(R u64 Z3266 64)⟩,⟨⟨(R u78 Z704 78),(R Z5747 u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z7200,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,Z2421,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4414,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z6644,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1945,Z7435,Z1945,Z1945⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z346 4),(R Z5032 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,Z6909,Z1176,Z1176⟩,⟨(R u57 Z2099 57),Z7756,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u68 Z580 68),(R Z5413 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1433 96),Z7062,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2325,Z3353⟩,⟨⟨Z720,(R Z5811 u120 120),Z720,Z720⟩,⟨(R u96 Z1640 96),Z7251,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u64 (R u48 Z2457 48) 64),Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),Z6749,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1976,Z7462,Z1976,Z1976⟩,(R u53 Z2810 53)⟩,⟨⟨(R u1 Z389 1),Z5114,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z6932,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z7833,Z2166,Z2166⟩,Z3098⟩,⟨⟨(R u78 Z631 78),(R Z5577 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,Z7115,Z1499,Z1499⟩,(R u48 Z2360 48),Z3424⟩,⟨⟨Z745,(R Z5865 u120 120),Z745,Z745⟩,⟨Z1717,Z7290,Z1717,Z1717⟩,(R u57 (R u53 Z2525 53) 57),Z3806⟩⟩,⟨⟨⟨Z225,(R Z4715 u120 120),Z225,Z225⟩,⟨Z1098,Z6790,Z1098,Z1098⟩,⟨Z2013,Z7518,Z2013,Z2013⟩,(R u64 Z2879 64)⟩,⟨⟨(R u78 Z472 78),Z5192,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1319,Z6978,Z1319,Z1319⟩,Z2215,Z3183⟩,⟨⟨(R u78 Z688 78),Z5685,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z7180,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,(R u48 Z2403 48),Z3530⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6080,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1805,Z7343,Z1805,Z1805⟩,(R (R Z2660 u113 113) u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z6469,Z917,Z917⟩,⟨(R u117 Z1909 117),Z7408,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2737 117)⟩,⟨⟨Z327,Z5000,Z327,Z327⟩,⟨Z1155,Z6884,Z1155,Z1155⟩,⟨(R u48 Z2047 48),Z7685,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2946⟩,⟨⟨(R u91 Z535 91),(R Z5336 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z7034,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R (R Z2289 u100 100) u112 112),(R u64 Z3275 64)⟩,⟨⟨Z708,Z5751,Z708,Z708⟩,⟨(R u91 Z1590 91),Z7211,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2441,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4512,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z6680,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1955,Z7445,Z1955,Z1955⟩,(R u53 Z2762 53)⟩,⟨⟨(R u4 Z353 4),Z5050,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1180,Z6914,Z1180,Z1180⟩,⟨(R u121 Z2117 121),Z7782,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u68 Z587 68),(R Z5528 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,Z7072,Z1450,Z1450⟩,Z2344,Z3372⟩,⟨⟨Z724,Z5815,Z724,Z724⟩,⟨(R u96 Z1649 96),Z7260,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u64 (R u48 Z2464 48) 64),Z3738⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4644,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),Z6758,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1986,Z7474,Z1986,Z1986⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z418 65),Z5147,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z6937,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,Z7838,Z2176,Z2176⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z641,Z5584,Z641,Z641⟩,⟨Z1509,Z7131,Z1509,Z1509⟩,Z2380,Z3463⟩,⟨⟨Z751,(R Z5869 u120 120),Z751,Z751⟩,⟨Z1743,Z7299,Z1743,Z1743⟩,(R u114 Z2602 114),Z3829⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4719 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1114,Z6812,Z1114,Z1114⟩,⟨Z2021,Z7528,Z2021,Z2021⟩,(R u57 Z2916 57)⟩,⟨⟨(R u78 Z479 78),Z5260,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1336,Z6989,Z1336,Z1336⟩,Z2222,(R Z3206 u128 128)⟩,⟨⟨(R u78 Z692 78),Z5705,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1545 78),Z7184,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u48 Z2407 48),Z3550⟩,⟨⟨(R u65 Z840 65),Z6212,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z7365,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2666,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4246,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z941 u27 27),Z6484,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1917 117),Z7423,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2743 117)⟩,⟨⟨Z332,Z5010,Z332,Z332⟩,⟨Z1160,Z6895,Z1160,Z1160⟩,⟨(R (R Z2079 u100 100) u120 120),Z7694,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z548 4),Z5372,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1422 91),Z7043,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2294 u100 100) u112 112),Z3317⟩,⟨⟨Z712,(R Z5783 u120 120),Z712,Z712⟩,⟨(R u91 Z1596 91),Z7232,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2445,Z3683⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4548,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),Z6716,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z7450,Z1965,Z1965⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u68 Z367 68),Z5054,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),Z6922,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z7789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z595,Z5541,Z595,Z595⟩,⟨Z1472,Z7078,Z1472,Z1472⟩,Z2348,Z3382⟩,⟨⟨Z731,(R Z5832 u120 120),Z731,Z731⟩,⟨(R (R u96 Z1656 96) u128 128),Z7266,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u64 (R u48 Z2470 48) 64),Z3758⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4702,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),Z6767,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2002,Z7479,Z2002,Z2002⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z427 65),(R Z5168 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z6942,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2184,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z680 78),Z5660,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z7141,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,(R u78 Z2384 78),Z3469⟩,⟨⟨Z755,Z6016,Z755,Z755⟩,⟨(R Z1760 u100 100),Z7304,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u114 (R Z2609 u113 113) 114),Z3837⟩⟩,⟨⟨⟨Z270,Z4730,Z270,Z270⟩,⟨Z1120,Z6825,Z1120,Z1120⟩,⟨Z2026,Z7554,Z2026,Z2026⟩,(R u57 Z2922 57)⟩,⟨⟨Z493,Z5275,Z493,Z493⟩,⟨(R u91 Z1368 91),Z7003,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R Z2238 u123 123),Z3211⟩,⟨⟨(R u78 Z696 78),Z5717,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1568,Z7191,Z1568,Z1568⟩,(R u48 Z2411 48),Z3589⟩,⟨⟨(R u65 Z854 65),Z6260,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z7377,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u114 Z2707 114),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20856 ok20856)
