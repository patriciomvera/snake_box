import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s35376 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293509) (lf 7674728321559367811092) (lf 90119)) (node (lf 11476967587) (lf 1144052852877934716) (lf 999902477678002236) (lf 11476967587)) (node (lf 34638576082975) (lf 8486529194683838267446) (lf 34638576082975) (lf 34638576082975)) (node (lf 1062977070778040484) (lf 124807186726972) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11476770955) (lf 3424627) (lf 7305793441184017317910) (lf 11476770955)) (node (lf 15637815465) (lf 6715425585324827770924) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 981897974907617358) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 5903633720499123699724) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 95663954444293) (lf 8117315077937450762272) (lf 1812127763)) (node (lf 1071953480082833550) (lf 9371756733043346669614) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 1022424877082640398) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577798329) (lf 8191345237617185357836) (lf 16577798329) (lf 16577798329))) (node (node (lf 6241624091) (lf 1144026464464650316) (lf 6936804525309719674918) (lf 6241624091)) (node (lf 135801968320663) (lf 8043618184630142189620) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1022413883174158368) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 8117459183229922230286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3490127) (lf 7674539171474529533974) (lf 1335435)) (node (lf 99517413531813) (lf 9371756724247253647390) (lf 1044943972181000254) (lf 99517413531813)) (node (lf 12617908384) (lf 9298086856935755857978) (lf 12617908384) (lf 12617908384)) (node (lf 9076843046387410583718) (lf 138003473989694) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918813498284261508) (lf 3408255) (lf 720660606935629850) (lf 918813498284261508)) (node (lf 1417261) (lf 8412535047308448284716) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1144052852273938518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 8559982881516640485388) (lf 17114718415) (lf 17114718415))) (node (node (lf 98966046916740) (lf 1135006070465789957) (lf 8560136014899087638560) (lf 98966046916740)) (node (lf 3959873587) (lf 8412553062806469427246) (lf 3959873587) (lf 3959873587)) (node (lf 14027423888) (lf 124804502372372) (lf 14027423888) (lf 14027423888)) (node (lf 139104127525053) (lf 6936651389728249266190) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022454295) (lf 8926265430) (lf 8191291208715307974694) (lf 18144022454295)) (node (lf 1515703) (lf 981883680853770292) (lf 1515703) (lf 1515703)) (node (lf 53332690001951) (lf 1044959918857977888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178789) (lf 6493947549655459119124) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3318163) (lf 7674584207470803320854) (lf 188423)) (node (lf 100616656707747) (lf 918821191845249054) (lf 100616656707747) (lf 100616656707747)) (node (lf 11953940561512800755716) (lf 8486529196882861523002) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 109412288176133264657432618) (lf 1022438075651555408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124955787) (lf 1134993976576671774) (lf 8191147086930162090010) (lf 113810124955787)) (node (lf 103915460059277) (lf 918828888426643500) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 9372081021903331885156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 6936723446222775697420) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1144014369836744758) (lf 7674593222366639472676) (lf 3825410071)) (node (lf 33538661720085) (lf 8486430111093989425198) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960373522580) (lf 1130506870629826582) (lf 120960373522580) (lf 120960373522580)) (node (lf 1024097) (lf 6789122473134578204686) (lf 1024097) (lf 1024097))) (node (node (lf 34636696838159) (lf 1135026961791287386) (lf 990888681219276848) (lf 34636696838159)) (node (lf 103916399583387) (lf 8043618185729653817398) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699612319) (lf 1022424878693253158) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457327) (lf 8560009907512451268628) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335897) (lf 3539303) (lf 828744798969462806) (lf 335897)) (node (lf 3288670247) (lf 8486529181489698734110) (lf 3288670247) (lf 3288670247)) (node (lf 1035941177349128326) (lf 1026932871938179148) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 639588117061419020) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 94564442800135) (lf 8117450182627737239578) (lf 5436088337)) (node (lf 34637904994343) (lf 1035922479141093420) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 1022438071088152588) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566517) (lf 7674692288364302270476) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868947) (lf 1026922978682372154) (lf 882795691482005540) (lf 120409073868947)) (node (lf 846777897163571348) (lf 9371972905825460846638) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510733439131) (lf 1022420479841370138) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 7305703364793423233038) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 1035953267547095140) (lf 990893079265787960) (lf 122606218043535)) (node (lf 8389107765) (lf 8412643139197063512118) (lf 8389107765) (lf 8389107765)) (node (lf 843875) (lf 936845487771353136) (lf 843875) (lf 843875)) (node (lf 3211577) (lf 8560081965106489327636) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 8117504222524730900500) (lf 286731)) (node (lf 12013887651) (lf 8412490003615593103390) (lf 8560181066288524214332) (lf 12013887651)) (node (lf 69823216672815) (lf 7600977394952135344186) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 1130517868296405052) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3449251) (lf 7674737329858134196246) (lf 13624270987)) (node (lf 3154485291) (lf 810742496698466348) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 1144027563506270286) (lf 14698504387) (lf 14698504387)) (node (lf 1040495) (lf 675616914080448524) (lf 1040495) (lf 1040495))) (node (node (lf 14161191059) (lf 1135002772535476270) (lf 7674638256163890004000) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 819750795464851502) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436465229) (lf 936826796073680910) (lf 5436465229) (lf 5436465229)) (node (lf 1024123) (lf 6124985643284297842702) (lf 1024123) (lf 1024123))) (node (node (lf 4093911053) (lf 113258623926350) (lf 8191183122324250886182) (lf 4093911053)) (node (lf 9076626847213796245654) (lf 7600977391653600460852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1022420480244023328) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 8560226076996030562318) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3342673) (lf 6125039690877872898070) (lf 1597603)) (node (lf 6641602578041397330052) (lf 819741999371829278) (lf 999920069864292414) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 1026922976333447226) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 127558583386174) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3539327) (lf 6936714446720102334490) (lf 1171471)) (node (lf 59926672416805) (lf 7527109346167288709164) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 1144034160576036954) (lf 114912724082829) (lf 114912724082829)) (node (lf 909417) (lf 720652910354235404) (lf 909417) (lf 909417))) (node (node (lf 47832447049751) (lf 1144013270459334708) (lf 990879885126254624) (lf 47832447049751)) (node (lf 12148170899) (lf 7600977388355065577518) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 1022438071625023508) (lf 1728707) (lf 1728707)) (node (lf 1139548160517701820) (lf 8117243010447808053262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022421519) (lf 138546787303429) (lf 828759092620623920) (lf 18144022421519)) (node (lf 12416622761) (lf 8486484157588052852788) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938767) (lf 1022420480512458788) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7674539170375017906196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3539297) (lf 6936723451720333836310) (lf 1237127)) (node (lf 127005875314855) (lf 9298086841542593069086) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369609413) (lf 9372080998813587701818) (lf 15369609413) (lf 15369609413)) (node (lf 1941707) (lf 1130525566220091472) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 810742494416699397) (lf 8117396139432208695322) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 8412643133699505373228) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 1022399588180606988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056439) (lf 6936768482219049484300) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 918836587625283642) (lf 7231916400593078714404) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 95663954772014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248573974) (lf 1022431474689376278) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260675) (lf 8117288046444081840142) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798358) (lf 125353251864672) (lf 8560172052492199690288) (lf 86441664369572614550798358)) (node (lf 1126003273486385306) (lf 9371783759039157452854) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139652943790238) (lf 1022438072832983078) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244337) (lf 8191093040436098662420) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187975) (lf 3441003) (lf 846759197478977558) (lf 1187975)) (node (lf 3825541157) (lf 9372080983420424912926) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 8486529206778466173004) (lf 5436416069) (lf 5436416069)) (node (lf 892973) (lf 5682263784414951669772) (lf 892973) (lf 892973))) (node (node (lf 11879456911) (lf 1035922479140667397) (lf 8117504225823265783834) (lf 11879456911)) (node (lf 91277957943850287122169894) (lf 9298185928430976794668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 1044959917515800588) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523800663) (lf 882782497342472204) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983952621714) (lf 1144016568389681157) (lf 8191246171619522560036) (lf 981886983952621714)) (node (lf 1499191) (lf 6863008549512073887796) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1022424877887946778) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 828740400922951694) (lf 3244301) (lf 3244301))) (node (node (lf 999887088878010510) (lf 1135032459483644004) (lf 8191237175415384080440) (lf 999887088878010510)) (node (lf 16980091067) (lf 100062001283126) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1130525564072607792) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 8117396136133673811988) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 8560280123490093989908) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 6715398556030482104350) (lf 8191345264005464424508) (lf 88253503491431971867082756)) (node (lf 11732696719070564040734) (lf 8412634134196832010298) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407277777063) (lf 1044959920737026108) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3391869) (lf 8560226081394077073430) (lf 1155085)) (node (lf 11611234467) (lf 9297969755648862617644) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 1135026961187029078) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 5903651734897633214476) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 918833285130780677) (lf 828750296527601696) (lf 12013756563)) (node (lf 11879702697) (lf 8486322024702932336686) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 1130525561790906382) (lf 5436448841) (lf 5436448841)) (node (lf 2072827) (lf 7674512145478718750734) (lf 2072827) (lf 2072827))) (node (node (lf 6241296397) (lf 1035941173053407310) (lf 8191201136722760400934) (lf 6241296397)) (node (lf 11511025036863824265240) (lf 8486421107193269551156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138553297944780) (lf 1022424878290599968) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490077) (lf 6493929535256949604372) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3490135) (lf 720658407912374294) (lf 303109)) (node (lf 8412526040113757855876) (lf 9297978755151535980574) (lf 8117504250012521594950) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 8412697184591615311930) (lf 14161600707) (lf 14161600707)) (node (lf 128108541542568) (lf 1022439174357893188) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370651179753903570950) (lf 86870478995486) (lf 747682204699901978) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651620) (lf 837764095133827116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 9371981937213971415130) (lf 114912724033677) (lf 114912724033677)) (node (lf 663601) (lf 6493992581253686394892) (lf 663601) (lf 663601))) (node (node (lf 100615985488019) (lf 927841587856785462) (lf 8117459193125526880288) (lf 100615985488019)) (node (lf 12550824099) (lf 8412634127599762243630) (lf 12550824099) (lf 12550824099)) (node (lf 1810643) (lf 1022401787874983958) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 6493947546356924235790) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52229017165839) (lf 119853210615813) (lf 846773491130138672) (lf 52229017165839)) (node (lf 34638576115739) (lf 1135006070466150452) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909873183) (lf 1022431475628900388) (lf 52232909873183) (lf 52232909873183)) (node (lf 3375405) (lf 6493974571253223391252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 139271) (lf 3457381) (lf 6789194535126662774806) (lf 139271)) (node (lf 127005875364007) (lf 1026907583170658334) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 9298086866831360507980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 1044959922884509788) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 837764097616855084) (lf 8117414153830718210074) (lf 1140973581)) (node (lf 130304812884109) (lf 94564443144236) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784527) (lf 1022408384273760268) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056419) (lf 8117360102938608271372) (lf 2056419) (lf 2056419))) (node (node (lf 6107389979) (lf 102263641784378) (lf 6936804524210208047140) (lf 6107389979)) (node (lf 103915996995749) (lf 981880382721572910) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608357357961290) (lf 1022439171270885398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 8191093037137563779086) (lf 3482023) (lf 3482023))) (node (node (lf 88521357615247) (lf 126452897726560) (lf 8191291214212866113584) (lf 88521357615247)) (node (lf 33539064504365) (lf 918834385984782390) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 1022420481317765168) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 7674593213570546450452) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3285391) (lf 8117414151631694954518) (lf 1384593)) (node (lf 11342766245) (lf 7527055302971760164908) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 9371981929517390020684) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 6789068428839538032652) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 1144008872278605868) (lf 8560280126788628873242) (lf 14026940557)) (node (lf 97318524477583) (lf 6715425586424339398702) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1130488178395004942) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986667575) (lf 1044912086343729164) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813709) (lf 981896874993221637) (lf 6789194543922755797030) (lf 2214813709)) (node (lf 34638307581975) (lf 8043600170231632674868) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 1022438072027676698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 7674692289463813898254) (lf 3244303) (lf 3244303))) (node (node (lf 2214846481) (lf 1135033558861054054) (lf 8191291218610912624696) (lf 2214846481)) (node (lf 12685058221) (lf 981884780768084022) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280612) (lf 1022424879901212728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 8117414150532183326740) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 6493947550754970746902) (lf 1204359)) (node (lf 99517145063587) (lf 6715425577628246376478) (lf 990899676335603774) (lf 99517145063587)) (node (lf 12416589985) (lf 8043708259921224646714) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 124808529051710) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112709673787531) (lf 3506557) (lf 6051252716781923729434) (lf 112709673787531)) (node (lf 12550791339) (lf 7600878308063751618604) (lf 12550791339) (lf 12550791339)) (node (lf 59928551661581) (lf 138546787385430) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 693631312589963276) (lf 7449731119) (lf 7449731119))) (node (node (lf 3556941843) (lf 98964972765236) (lf 7305757417884556427296) (lf 3556941843)) (node (lf 797232803100295312) (lf 7600896323561772761134) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027440332) (lf 1022405086275698708) (lf 14027440332) (lf 14027440332)) (node (lf 2072701) (lf 5903633721598635327502) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239933452) (lf 1144027563976278094) (lf 7674728331454972461094) (lf 10478164998020239933452)) (node (lf 1405154423310975000) (lf 927840485727911988) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701915) (lf 1022438072430329888) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490079) (lf 7674521155976508391444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3473755) (lf 8191075027137100775446) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 8486340030305348829214) (lf 8560280156475442823248) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 1026922976333529146) (lf 55530505183301) (lf 55530505183301)) (node (lf 909355) (lf 1022439174492110918) (lf 909355) (lf 909355))) (node (node (lf 96217938927759) (lf 86870479077406) (lf 6936768489915630878746) (lf 96217938927759)) (node (lf 97318390292645) (lf 9371783753541599313964) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1135033558256894048) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 7674584201973245181964) (lf 958547) (lf 958547))) (node (node (lf 100066162565254) (lf 100064484393014) (lf 8191345248612301635616) (lf 100066162565254)) (node (lf 29140480991253) (lf 927837186521940014) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810629) (lf 1022408384944848918) (lf 1810629) (lf 1810629)) (node (lf 1148555360443678942) (lf 8117261024846317568014) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 52228882915351) (lf 1026940570868416602) (lf 8191201142220318539824) (lf 52228882915351)) (node (lf 94905178115550791936065562) (lf 9371981916323250487348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418591) (lf 1022413883576811558) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506477) (lf 7305631310497920057364) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598021) (lf 3408231) (lf 8117360108436166410262) (lf 598021)) (node (lf 8486322024707362447494) (lf 9298140884738121613342) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 113263053914246) (lf 1144026463994560588) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056395) (lf 6051171644292049518604) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 981879282806915077) (lf 936833390257618970) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 8412697176895033917484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 124803965501452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859763) (lf 828739301411323916) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 102263507648570) (lf 8191183121224739258404) (lf 120407194820755)) (node (lf 103916265447573) (lf 1026916379263762478) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825607806998102042) (lf 1130491477735243802) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 8117315068041846112270) (lf 3178761) (lf 3178761))) (node (node (lf 122606352326799) (lf 139646433230853) (lf 846777889176649784) (lf 122606352326799)) (node (lf 68723570860077) (lf 9371864823832450269238) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321697) (lf 1022424879364341808) (lf 6510321697) (lf 6510321697)) (node (lf 3424567) (lf 7231916391796985692180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1812045835) (lf 3457393) (lf 936831191234363414) (lf 1812045835)) (node (lf 11879653541) (lf 783720899605282860) (lf 11879653541) (lf 11879653541)) (node (lf 5302214667) (lf 1026933971449725006) (lf 5302214667) (lf 5302214667)) (node (lf 15906676941) (lf 7674512144379207122956) (lf 15906676941) (lf 15906676941))) (node (node (lf 7674638256168252850316) (lf 837765192095219717) (lf 8117306070738196004896) (lf 7674638256168252850316)) (node (lf 792729753094504590) (lf 810743596210094126) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125297862) (lf 1022408384407977998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783975) (lf 8117459182130410602508) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093861909) (lf 1035940071326973957) (lf 7674638259462424887334) (lf 4093861909)) (node (lf 101717107957911) (lf 9371765743541136310324) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 1044959918455324698) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 936826793187852302) (lf 3227925) (lf 3227925))) (node (node (lf 10805821584) (lf 1144040758250029158) (lf 8560289150480558047288) (lf 10805821584)) (node (lf 1135011022429913260) (lf 1026920777310273590) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 130307766132901) (lf 1022438074040942648) (lf 130307766132901) (lf 130307766132901)) (node (lf 3350935) (lf 936830091722735636) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286727) (lf 3342661) (lf 8117450179329202356244) (lf 286727)) (node (lf 12013838499) (lf 6641602572536254922782) (lf 1044938474622795836) (lf 12013838499)) (node (lf 69823216705583) (lf 9371972910223507357750) (lf 69823216705583) (lf 69823216705583)) (node (lf 1044961022799544484) (lf 1022424880169648188) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13624254603) (lf 3473779) (lf 7674728322658879438870) (lf 13624254603)) (node (lf 15637881001) (lf 6862999537914772619308) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 9298140911126400680014) (lf 13893198019) (lf 13893198019)) (node (lf 1135037413527748780) (lf 6051207673089068548108) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 95666437881902) (lf 8560036935707285307424) (lf 10134659219)) (node (lf 1071952929991475342) (lf 6863008546213539004462) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 1022425976594284558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023609) (lf 8560280119092047478796) (lf 2023609) (lf 2023609))) (node (node (lf 2214764557) (lf 113258623844430) (lf 828753595062485030) (lf 2214764557)) (node (lf 828762948696850582) (lf 837768493180338228) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389402717) (lf 1130500274231050272) (lf 8389402717) (lf 8389402717)) (node (lf 3227927) (lf 8560181040999756775438) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3178833) (lf 8117261029244364079126) (lf 1597579)) (node (lf 125905692598437) (lf 6863008537417445982238) (lf 990906273405468734) (lf 125905692598437)) (node (lf 12349472928) (lf 9371873833230728282170) (lf 12349472928) (lf 12349472928)) (node (lf 9076870067985174806694) (lf 122052435230782) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 7674566195271317061658) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 8486322023603420708908) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 1026940568519573594) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 6493974566855176880140) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 1135006071070359604) (lf 882793492458749984) (lf 1237015)) (node (lf 12282405043) (lf 8486340039101441851438) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 1022424877485293588) (lf 6107619411) (lf 6107619411)) (node (lf 139105000063196) (lf 675618013592076302) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 18144022454287) (lf 9060483158) (lf 8560226090190170095654) (lf 18144022454287)) (node (lf 12416639145) (lf 98962489655348) (lf 12416639145) (lf 12416639145)) (node (lf 69825498701903) (lf 1022408385884373028) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 6789095454835348815892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3408225) (lf 8117306065240637866006) (lf 319495)) (node (lf 127004935774371) (lf 927828390428917790) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758931139) (lf 9371972912422530613306) (lf 13758931139) (lf 13758931139)) (node (lf 1958125) (lf 1130524466708447312) (lf 1958125) (lf 1958125))) (node (node (lf 113811198828687) (lf 1144001175697211422) (lf 8560081968405024210970) (lf 113811198828687)) (node (lf 103915728511141) (lf 8486421102795223040044) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 9372081023002843512934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 747674508118507532) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 1144014369970962486) (lf 8191102056431446442020) (lf 2214797333)) (node (lf 64324987297813) (lf 9298086850338686091310) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232641372183) (lf 124804636590102) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 6936696425724523053070) (lf 3162371) (lf 3162371))) (node (node (lf 52228882882575) (lf 1135026961925505114) (lf 999895880608235568) (lf 52228882882575)) (node (lf 102816351084699) (lf 837769592691966006) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699514015) (lf 1022425978204897318) (lf 140202699514015) (lf 140202699514015)) (node (lf 3522863) (lf 6936714443421567451156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598041) (lf 3309929) (lf 7674674279463350894614) (lf 598041)) (node (lf 3825541159) (lf 9298185920734395400222) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1035940071327137868) (lf 4899528773) (lf 4899528773)) (node (lf 893029) (lf 7674485122781442850828) (lf 893029) (lf 893029))) (node (node (lf 5436219409) (lf 1026915279751708677) (lf 8191237158922709663770) (lf 5436219409)) (node (lf 26941189316623) (lf 1135001672419639340) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 1130524462145044492) (lf 122609573945543) (lf 122609573945543)) (node (lf 7852564533) (lf 8117414146134136815628) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073868939) (lf 1135009369000722437) (lf 936838887815757860) (lf 120409073868939)) (node (lf 828761849185206420) (lf 9298194936729743179822) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733373595) (lf 1130506870898262042) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 7674638246268285353998) (lf 3326217) (lf 3326217))) (node (node (lf 720663361889681550) (lf 1035953267681312868) (lf 999900278654746680) (lf 720663361889681550)) (node (lf 8389107757) (lf 9298086854736732602422) (lf 8389107757) (lf 8389107757)) (node (lf 1876195) (lf 1022438073504071728) (lf 1876195) (lf 1876195)) (node (lf 3227961) (lf 6936804515414115024916) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 8191291198819703324692) (lf 286739)) (node (lf 8338730055520019054755) (lf 9297933719155262193694) (lf 8117504244514963456060) (lf 8338730055520019054755)) (node (lf 69823216672799) (lf 918836584336949306) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118798918) (lf 1022438074309378108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3187075) (lf 8191246163922941165590) (lf 11476885643)) (node (lf 3959791659) (lf 8043591158634331406380) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 9372081009808703979598) (lf 14698504331) (lf 14698504331)) (node (lf 909391) (lf 7674521151578461880332) (lf 909391) (lf 909391))) (node (node (lf 10403111059) (lf 1144009971790233646) (lf 8117360113933724549152) (lf 10403111059)) (node (lf 97318524526761) (lf 8043600166933097791534) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465225) (lf 1130517865209397262) (lf 5436465225) (lf 5436465225)) (node (lf 1040507) (lf 6493920524759159963662) (lf 1040507) (lf 1040507))) (node (node (lf 6241394701) (lf 113258758144078) (lf 846767993571999782) (lf 6241394701)) (node (lf 1107986675685179542) (lf 918833285802065972) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16980353243) (lf 1130506871300915232) (lf 16980353243) (lf 16980353243)) (node (lf 3375389) (lf 8191345238716696985614) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 6493974572352735019030) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 8043600158137004769310) (lf 1044956066809086014) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1035930175722405946) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 1022425980218163268) (lf 15638257893) (lf 15638257893))) (node (node (lf 43433863553039) (lf 927828393583034398) (lf 8117306067439661121562) (lf 43433863553039)) (node (lf 33538393350157) (lf 7600896322462261133356) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 8486529214475047567450) (lf 121509793849485) (lf 121509793849485)) (node (lf 860241) (lf 7674566187574735667212) (lf 860241) (lf 860241))) (node (node (lf 84022336846697872777953286) (lf 837769590141796357) (lf 999887084515213344) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 918829987267182638) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 1130524462681915412) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 8191029986742780477454) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121431) (lf 138547391594582) (lf 7674674293757002055728) (lf 34636831121431)) (node (lf 1515689) (lf 9371927873127721943092) (lf 1515689) (lf 1515689)) (node (lf 69825364451415) (lf 124805576114212) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 8117261028144852451348) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3375461) (lf 7674593214670058078230) (lf 1368199)) (node (lf 100617059360931) (lf 9371873817837565493278) (lf 100617059360931) (lf 100617059360931)) (node (lf 1026932878448541828) (lf 8043708269816829296716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941675) (lf 1044959922079203408) (lf 1941675) (lf 1941675))) (node (node (lf 7600842271574581174406) (lf 810742499852582956) (lf 8191183115727181119514) (lf 7600842271574581174406)) (node (lf 130304812916909) (lf 8486430109994477797420) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 1022401787203895308) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 792710504392294412) (lf 2023651) (lf 2023651))) (node (node (lf 3959676955) (lf 927843786880041018) (lf 7674638258362913259556) (lf 3959676955)) (node (lf 93091568025198314593222676) (lf 1035923578652639278) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 1130517865746268182) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 8191075022739054264334) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798350) (lf 125353386082400) (lf 7674737344151785357360) (lf 86441664369572614550798350)) (node (lf 9224218816401005428890) (lf 7600977392753112088630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943691934) (lf 1022439172344627238) (lf 139652943691934) (lf 139652943691934)) (node (lf 3260721) (lf 6494001592850987663380) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3457387) (lf 7231970436092025864214) (lf 1384583)) (node (lf 7046766629) (lf 6641611587432091074604) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 9298185946023162839116) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 5903624713299868942348) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 1035922481221517356) (lf 8191291202118238208026) (lf 14026940559)) (node (lf 91277957943850287122169870) (lf 9371972904725949218860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 1022398488803180558) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800631) (lf 936825693676224524) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983952621706) (lf 1144016568860000314) (lf 8117504231320823922724) (lf 981886983952621706)) (node (lf 34638441930791) (lf 7527091336166825705524) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675162) (lf 1022425977399590938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 7674674275065304383502) (lf 3293453) (lf 3293453))) (node (node (lf 999886538786652302) (lf 1144039658604183652) (lf 7674737348549831868472) (lf 999886538786652302)) (node (lf 103916399665325) (lf 1026920777310191670) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 1044959919931719728) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8191183112428646236180) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 8560289130689348747284) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 6862972508620426952734) (lf 8560280145480326545468) (lf 88255274378863047984037892)) (node (lf 12685090993) (lf 8486421110491804434490) (lf 12685090993) (lf 12685090993)) (node (lf 135805324288199) (lf 124807723647038) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5167521805) (lf 3416479) (lf 8191345243114743496726) (lf 5167521805)) (node (lf 12550774955) (lf 9371756731943835041836) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1144034160575987798) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 6493947545257412608012) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 981883680853491717) (lf 8117396142730743578656) (lf 14161240211)) (node (lf 11879702673) (lf 9297978763947629002798) (lf 11879702673) (lf 11879702673)) (node (lf 6510223437) (lf 1044959917650018318) (lf 6510223437) (lf 6510223437)) (node (lf 2089211) (lf 8117234003248553295886) (lf 2089211) (lf 2089211))) (node (node (lf 6241624085) (lf 1135020364117164037) (lf 936839987327385638) (lf 6241624085)) (node (lf 1405154423445291032) (lf 9371864822732938641460) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1826911) (lf 1022425977802244128) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 6789077440436839301140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3359067) (lf 7305631311597431685142) (lf 565253)) (node (lf 1368103) (lf 9371765731446508404766) (lf 8560226107782356140102) (lf 1368103)) (node (lf 8338874188302428700867) (lf 8486484160886587736122) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 1044959921273897028) (lf 893003) (lf 893003))) (node (node (lf 81605370723237347941498886) (lf 981871589111578654) (lf 7674593216869081333786) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651596) (lf 8412553061706957799468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960662733) (lf 9372081016405773746266) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577299093589848621104) (lf 6789140486433576091660) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 819742003734659206) (lf 100064484311094) (lf 8117504229121800667168) (lf 819742003734659206)) (node (lf 12550824083) (lf 8486421103894734667822) (lf 12550824083) (lf 12550824083)) (node (lf 1728709) (lf 1022405086409916438) (lf 1728709) (lf 1728709)) (node (lf 140204511772910) (lf 6936669404126758780942) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 52231030448159) (lf 119855693693018) (lf 7305757426680649449520) (lf 52231030448159)) (node (lf 94905178124558541550665770) (lf 1144013269855109172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451359) (lf 1022438072698765348) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391789) (lf 6789122476433113088020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 204807) (lf 3506533) (lf 6936768487716607623190) (lf 204807)) (node (lf 6715398561535624495238) (lf 1144001175227121694) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 9371873843126332932172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 1044959923018727518) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 918828890909671468) (lf 8191201130125690634266) (lf 2214731791)) (node (lf 6936768500368374268044) (lf 1026915279752052780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 1022413881831981068) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056403) (lf 8191147079233580695564) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 981886979388424197) (lf 828752495550857252) (lf 50031738740763)) (node (lf 103915996995733) (lf 8486484154289517969454) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357961242) (lf 1130525562327777302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 6494001589552452780046) (lf 3514795) (lf 3514795))) (node (node (lf 122606352326811) (lf 138546787385349) (lf 8191345257408394657840) (lf 122606352326811)) (node (lf 4094124085) (lf 8412634131997808754742) (lf 4094124085) (lf 4094124085)) (node (lf 53332689952801) (lf 1130506872374657072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 6789194534027151147028) (lf 3473717) (lf 3473717)))) (node (node (node (lf 92368641507460) (lf 3375473) (lf 8191201127926667378710) (lf 92368641507460)) (node (lf 11879653543) (lf 7600842279266732589100) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 9372081008709192351820) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 6936642381429482881036) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 1144008871808172039) (lf 8560289133987883630618) (lf 11879587985)) (node (lf 131403519221903) (lf 6862999539014284247086) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 1022405085873045518) (lf 122609439662223) (lf 122609439662223)) (node (lf 2089207) (lf 7674728317161321299980) (lf 2089207) (lf 2089207))) (node (node (lf 4093911067) (lf 112156629106693) (lf 6936768496512700645414) (lf 4093911067)) (node (lf 93696104730989123407855654) (lf 819754094670823476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1130524463084568602) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 8191201123528620867598) (lf 3260687) (lf 3260687))) (node (node (lf 6509830175) (lf 1135033558995271782) (lf 8560226100085774745656) (lf 6509830175)) (node (lf 16980091061) (lf 8486484158687564480566) (lf 16980091061) (lf 16980091061)) (node (lf 107598382910851810972958756) (lf 1022425979412856888) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522875) (lf 8191201126827155750932) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 6789095455934860443670) (lf 1335431)) (node (lf 99517413499043) (lf 6862999530218191224862) (lf 999906875724562494) (lf 99517413499043)) (node (lf 103366442483872) (lf 927843784262795322) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805189808295) (lf 114357464334398) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835723) (lf 3539325) (lf 6493974574551758274586) (lf 112711552835723)) (node (lf 11745452171) (lf 819749695953223724) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 139646433230934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 7674539165976971395084) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556974613) (lf 98965106982964) (lf 7674692299359418548256) (lf 3556974613)) (node (lf 1466419) (lf 837765193974366254) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 1022408384810631188) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389566525) (lf 6124994650483552600078) (lf 8389566525) (lf 8389566525))) (node (node (lf 10478164998019837231116) (lf 1144027564110495822) (lf 7674737338654227218470) (lf 10478164998019837231116)) (node (lf 12416639157) (lf 8486430114392524308532) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034719) (lf 1130524463487221792) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178785) (lf 8117243013746342936596) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3490139) (lf 8560009908611962896406) (lf 1613957)) (node (lf 88859811120682653817520134) (lf 9297996769550045495326) (lf 8560289163674697580624) (lf 88859811120682653817520134)) (node (lf 11953832472922519257092) (lf 1035930175722487866) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 1130525565549002822) (lf 811083) (lf 811083))) (node (node (lf 113810124972175) (lf 1035914782559158277) (lf 792718200973688858) (lf 113810124972175)) (node (lf 103915728511147) (lf 7600977387255553949740) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 1144040757645852768) (lf 130305886822541) (lf 130305886822541)) (node (lf 958515) (lf 8117306059743079727116) (lf 958515) (lf 958515))) (node (node (lf 819742003734659206) (lf 100064618610742) (lf 8560280130087163756576) (lf 819742003734659206)) (node (lf 33538930286629) (lf 8043708253324154880046) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810581) (lf 1022413882503069718) (lf 1810581) (lf 1810581)) (node (lf 1040509) (lf 8191048001141289992206) (lf 1040509) (lf 1040509))) (node (node (lf 34636696870927) (lf 1035947767908483077) (lf 8560136023695180660784) (lf 34636696870927)) (node (lf 94905178124557991190806554) (lf 9372080995515052818484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364353055) (lf 1022418281623388198) (lf 69825364353055) (lf 69825364353055)) (node (lf 3522861) (lf 7674566191972782178324) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204817) (lf 3424615) (lf 8191147084731138834454) (lf 204817)) (node (lf 8486322024707295297670) (lf 9371927861033094037534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 981896875395989580) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056363) (lf 6124958620587021942796) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 981879285692973100) (lf 990876586591371290) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 8486484153190006341676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929432590) (lf 1022424876948422668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1728691) (lf 8117396131735627300876) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776331) (lf 102263641866298) (lf 846766894060372004) (lf 102815008776331)) (node (lf 101716973625493) (lf 1135002771931267118) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350227) (lf 1022407285701640218) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 8191102044336818536462) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 139646903238752) (lf 8117414170323392626744) (lf 87421577519247)) (node (lf 8389107771) (lf 927841584568451126) (lf 8389107771) (lf 8389107771)) (node (lf 6510223393) (lf 1022425978875985968) (lf 6510223393) (lf 6510223393)) (node (lf 3473719) (lf 7674638249566820237332) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1812062219) (lf 3482023) (lf 990874387568115734) (lf 1812062219)) (node (lf 12416524453) (lf 8412499018511429255212) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1035941170838683726) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 8117234002149041668108) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 837765197128482862) (lf 8191093047033168429088) (lf 1204243)) (node (lf 1071953480082866342) (lf 810743596881182766) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8191291231262545068174) (lf 1022413881966198798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783927) (lf 8117504218126684389388) (lf 17114783927) (lf 17114783927))) (node (node (lf 6241345557) (lf 1135019264605519877) (lf 8117360117232259432486) (lf 6241345557)) (node (lf 101717107859607) (lf 7527109350565335220276) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 1022407286104293408) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277077) (lf 990869989521604622) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1144052852273938437) (lf 882808885621538876) (lf 1335331)) (node (lf 34638576148527) (lf 1035927976699232310) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 1130524465097834552) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 990873288056487956) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3211591) (lf 7674737328758622568468) (lf 548871)) (node (lf 11476983971) (lf 6715389548831227346974) (lf 8191237177614407335996) (lf 11476983971)) (node (lf 69823216705567) (lf 9371981917422762115126) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062975421309026468) (lf 936852083230507068) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403045515) (lf 3506547) (lf 8117450180428713984022) (lf 10403045515)) (node (lf 8560118009301034123428) (lf 7527082324569524437036) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698537163) (lf 9371927887421373104206) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 6124994649384040972300) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 95666572099630) (lf 6936768493214165762080) (lf 10403094675)) (node (lf 1450033) (lf 7527091332868290822190) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 936826794463068174) (lf 1712209) (lf 1712209)) (node (lf 1908921) (lf 5534689832924518449166) (lf 1908921) (lf 1908921))) (node (node (lf 4093911061) (lf 113258758062158) (lf 7674674288259443916838) (lf 4093911061)) (node (lf 1107986675685277862) (lf 9297996781644673400884) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389369933) (lf 1022418281220735008) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 8117504219226196017166) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3211601) (lf 8191048005539336503318) (lf 1335443)) (node (lf 125906229469349) (lf 7527091324072197799966) (lf 999913472794427454) (lf 125906229469349)) (node (lf 103366442483872) (lf 981886979388653626) (lf 103366442483872) (lf 103366442483872)) (node (lf 1908841) (lf 124809468690494) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3473791) (lf 8117288053041151606810) (lf 918828891447050372)) (node (lf 33538393350181) (lf 9297978762848117375020) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114897932) (lf 1035947767908532314) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040714415) (lf 6789122472035066576908) (lf 16040714415) (lf 16040714415))) (node (node (lf 30238650343447) (lf 1144013269854748677) (lf 891800691847708704) (lf 30238650343447)) (node (lf 12550840499) (lf 9297996778346138517550) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 1022425976996937748) (lf 5839151123) (lf 5839151123)) (node (lf 139105000063164) (lf 7305586271203111387150) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 34636831121435) (lf 125353251864662) (lf 8191345251910836518950) (lf 34636831121435)) (node (lf 12416622761) (lf 1144013269855027252) (lf 12416622761) (lf 12416622761)) (node (lf 53332689936415) (lf 1022413883442593828) (lf 53332689936415) (lf 53332689936415)) (node (lf 3227941) (lf 6936669407425293664276) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3473761) (lf 8191093041535610290198) (lf 581639)) (node (lf 100617059377319) (lf 8043708244528061857822) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311491) (lf 9298194943326812946490) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 999913473130086480) (lf 1941731) (lf 1941731))) (node (node (lf 6420178585566483398790) (lf 1144001175831429150) (lf 828746997992718362) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 9371864818334892130348) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1022395190134030348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 7674593209172499939340) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 918836583665713157) (lf 6936768495413189017636) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 9371873826633658515502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 1022424877619511318) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 720654009865863182) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431767) (lf 1144034161046044762) (lf 7674728336952530599984) (lf 52231030431767)) (node (lf 1126003273486450858) (lf 8412553067204515938358) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139652943790286) (lf 1022431475763118118) (lf 139652943790286) (lf 139652943790286)) (node (lf 3178801) (lf 7231862348601457147924) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598057) (lf 3359083) (lf 8117396137233185439766) (lf 598057)) (node (lf 7046766631) (lf 9371972897029367824414) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1135019264605683788) (lf 5436416071) (lf 5436416071)) (node (lf 1024109) (lf 8117206980551277395980) (lf 1024109) (lf 1024109))) (node (node (lf 9731956877) (lf 1026915281966759980) (lf 7674737332057157451802) (lf 9731956877)) (node (lf 34637904994319) (lf 1144008871808598060) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 1022439170599796748) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 8191201122429109239820) (lf 2023543) (lf 2023543))) (node (node (lf 837756402512576650) (lf 1135009369605242938) (lf 990882084149510180) (lf 837756402512576650)) (node (lf 846776247694688404) (lf 9371981913024715604014) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610245066907) (lf 124804905025562) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 8117360104038119899150) (lf 3178765) (lf 3178765))) (node (node (lf 999887088878043286) (lf 1135032458745249797) (lf 7674728341350577111096) (lf 999887088878043286)) (node (lf 12685107381) (lf 9371873831031705026614) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 1130524464560963632) (lf 1892579) (lf 1892579)) (node (lf 3277113) (lf 828743699457835028) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 8560226080294565445652) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9371720695450234617886) (lf 8191291220809935880252) (lf 1351717)) (node (lf 69823216607263) (lf 8043699252721969889338) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798886) (lf 1130524465366270012) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3219847) (lf 8117504223624242528278) (lf 13624369291)) (node (lf 3959808043) (lf 810742497369554988) (lf 3959808043) (lf 3959808043)) (node (lf 8043708269824413548682) (lf 119853210615894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909359) (lf 8117243009348296425484) (lf 909359) (lf 909359))) (node (node (lf 12013723795) (lf 1144009971924451374) (lf 8191147090228696973344) (lf 12013723795)) (node (lf 11879702701) (lf 819750796135940142) (lf 11879702701) (lf 11879702701)) (node (lf 6510223439) (lf 1022438071222370318) (lf 6510223439) (lf 6510223439)) (node (lf 1007707) (lf 6936642382528994508814) (lf 1007707) (lf 1007707))) (node (node (lf 6241624097) (lf 1026933973798649934) (lf 7674692302657953431590) (lf 6241624097)) (node (lf 1107986125593821334) (lf 8043699249423435006004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766861) (lf 124805307678752) (lf 139103053766861) (lf 139103053766861)) (node (lf 3440925) (lf 5903633724897170210836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106501) (lf 3424599) (lf 6789122477532624715798) (lf 106501)) (node (lf 8412526037914533249156) (lf 819742000042917918) (lf 1044957166320730174) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 1144016568389910586) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 1022431477776384068) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 927828393717252126) (lf 8191093043734633545754) (lf 43433863667727)) (node (lf 33538124849165) (lf 837764094462738476) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 9298185953719744233562) (lf 121510062301381) (lf 121510062301381)) (node (lf 860209) (lf 8117288045344570212364) (lf 860209) (lf 860209))) (node (node (lf 84023517438318590189256710) (lf 837769595174993974) (lf 1044923081460006944) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 8043699246124900122670) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1022439171136667668) (lf 14698569923) (lf 14698569923)) (node (lf 8523735103) (lf 5903651735997144842254) (lf 8523735103) (lf 8523735103))) (node (node (lf 52229017165847) (lf 139646903238742) (lf 8117396151526836600880) (lf 52229017165847)) (node (lf 1531963) (lf 1026919677798645812) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 1022424878559035428) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260711) (lf 8191048004439824875540) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3391845) (lf 8117315072439892623382) (lf 1630343)) (node (lf 127005338427555) (lf 981871586225864734) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 927853679867445324) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 1022439175968505948) (lf 1958115) (lf 1958115))) (node (node (lf 7600842271574514024582) (lf 819749699107340332) (lf 846761396502233114) (lf 7600842271574514024582)) (node (lf 103915460010125) (lf 9371873825534146887724) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 1022405085738827788) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023635) (lf 7231916387398939181068) (lf 2023635) (lf 2023635))) (node (node (lf 6107160603) (lf 102260353220613) (lf 8117360116132747804708) (lf 6107160603)) (node (lf 101716973740197) (lf 1135002771931185198) (lf 101716973740197) (lf 101716973740197)) (node (lf 52233044189259) (lf 1022438071759241238) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 6936714440123032567822) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550765582) (lf 126450683084805) (lf 8191246178216592326704) (lf 86441664369572614550765582)) (node (lf 1126002723126591642) (lf 918834385313693750) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690051153) (lf 1044959919260631078) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309873) (lf 6789149498030877360148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3506539) (lf 7305757412386998288406) (lf 1187973)) (node (lf 3825606697) (lf 6715398563727063498796) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 9371972922318135263308) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 1135001672419213317) (lf 8560226083593100328986) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 9371981911925203976236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 1022399588314824718) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798679) (lf 990868890009976844) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983751221386) (lf 1144016568994218042) (lf 8191291207615796346916) (lf 981886983751221386)) (node (lf 34638441930775) (lf 7600878312461798129716) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029609626) (lf 1022431474957811738) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 8191183109130111352846) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 1144039658738401380) (lf 8191246182614638837816) (lf 1318945)) (node (lf 139100906021045) (lf 1035927976699150390) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 1022420481854636088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 846758097967349780) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 5903651740395191353366) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 9297942726354516951070) (lf 8560289152679581302844) (lf 88255274414891845003001860)) (node (lf 12685090977) (lf 9371864826031473524794) (lf 12685090977) (lf 12685090977)) (node (lf 135805324288167) (lf 124807857881150) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5167751181) (lf 3441021) (lf 8560280124589605617686) (lf 5167751181)) (node (lf 11611234443) (lf 6863008545114027376684) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 125351037239382) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 6789095450437302304780) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 981883683739484212) (lf 8191183119025716002848) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 9371765740242601426990) (lf 11879686313) (lf 11879686313)) (node (lf 101553310987325458780586000) (lf 1022399588717477908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 8191020979543525720078) (lf 2056411) (lf 2056411))) (node (node (lf 6241624077) (lf 1135020364721520718) (lf 990883183661137958) (lf 6241624077)) (node (lf 11511025036863824265240) (lf 927840485056823348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 1022431475360464928) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408159) (lf 6936651393026784149524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155205) (lf 3391835) (lf 7674566193072293806102) (lf 1155205)) (node (lf 56628540203047) (lf 837756398552432670) (lf 8191345269503022563398) (lf 56628540203047)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 1022431477910601798) (lf 892971) (lf 892971))) (node (node (lf 81605370723245044590043142) (lf 86867861291013) (lf 8117315074638915878938) (lf 81605370723245044590043142)) (node (lf 90673421238057828838834188) (lf 8486340038001930223660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1135032458745249888) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 6936714439023520940044) (lf 974965) (lf 974965))) (node (node (lf 86871553228934) (lf 981884783251111990) (lf 8191291205416773091360) (lf 86871553228934)) (node (lf 6863008549520194945170) (lf 9298077843139431333934) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728661) (lf 1130491477466808342) (lf 1728661) (lf 1728661)) (node (lf 140204511772894) (lf 693632412101591054) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 17044242358287) (lf 119855827910746) (lf 7674692308155511570480) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 9371972909123995729972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418639) (lf 1022439172210409508) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440941) (lf 6936696429023057936404) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335879) (lf 3539301) (lf 792716001950433302) (lf 335879)) (node (lf 8486285992611741450374) (lf 981871586628550686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 112156629188684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 5460875833932270125068) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 918828887084204039) (lf 8560136011600552755226) (lf 3288473615)) (node (lf 8707709976289488486564) (lf 1144008871808516140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 1022418279878557708) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056371) (lf 8560081960708442816524) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707979) (lf 981886982408585274) (lf 7674674287159932289060) (lf 50031738707979)) (node (lf 99517816152213) (lf 9298140893534214635566) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357895706) (lf 1044959918186889238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 747675607630135310) (lf 3547567) (lf 3547567))) (node (node (lf 88521357582479) (lf 138547391594592) (lf 8560280138883256778800) (lf 88521357582479)) (node (lf 68723570860085) (lf 8486421108292781178934) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 124806381420592) (lf 6510338081) (lf 6510338081)) (node (lf 3522869) (lf 6936768486617095995412) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3408241) (lf 8560136009401529499670) (lf 1138699)) (node (lf 12416524455) (lf 783720898934194220) (lf 12416524455) (lf 12416524455)) (node (lf 5302214723) (lf 981897974504931406) (lf 5302214723) (lf 5302214723)) (node (lf 7315497005) (lf 666609714825691148) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 1144008872412823596) (lf 6936714450018637217824) (lf 14027071633)) (node (lf 96218744414351) (lf 7527082325669036064814) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 1130491476929937422) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023655) (lf 8117450174931155845132) (lf 2023655) (lf 2023655))) (node (node (lf 6241394715) (lf 112159112298572) (lf 792724798043455526) (lf 6241394715)) (node (lf 93696104730989123407855638) (lf 8486322028001467220020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 1022439171539320858) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326223) (lf 8560136005003482988558) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884619280) (lf 1144040757645852677) (lf 8191345261806441168952) (lf 10625756950164884619280)) (node (lf 16980091053) (lf 9298140897932261146678) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076771388835266596) (lf 1022431476971077688) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162431) (lf 8560136008302017871892) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 6936669408524805292054) (lf 1597575)) (node (lf 125905692565667) (lf 8486313008707584557086) (lf 936857579513495614) (lf 125905692565667)) (node (lf 12617973936) (lf 8412643141396086767674) (lf 12617973936) (lf 12617973936)) (node (lf 9076870068535266394310) (lf 138002668585022) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552868493) (lf 3359103) (lf 6789122479731647971354) (lf 112711552868493)) (node (lf 12550758563) (lf 8043600165833586163756) (lf 12550758563) (lf 12550758563)) (node (lf 100344237589254090412032012) (lf 1144039658134208598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911055) (lf 8117261023746805940236) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 1026919677798285317) (lf 8117414157129253093408) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 8043618181331607306286) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199888) (lf 1022413882368851988) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389369917) (lf 6493929531958414721038) (lf 8389369917) (lf 8389369917))) (node (node (lf 10478164998020239884300) (lf 119855693643862) (lf 8560181054193896308774) (lf 10478164998020239884300)) (node (lf 12416639157) (lf 9298086853637220974644) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001999) (lf 1022439171941974048) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 8191029990041315360788) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3539291) (lf 6936714444521079078934) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 9371783745845017919518) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 1135009369001033786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 1044959921408114758) (lf 811051) (lf 811051))) (node (node (lf 113811198713999) (lf 1134993975837704197) (lf 7674638252865355120666) (lf 113811198713999)) (node (lf 103915460059301) (lf 918828887755554860) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 1144052852273938528) (lf 130306960629901) (lf 130306960629901)) (node (lf 974931) (lf 8191093036038052151308) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1135007169977434117) (lf 6494001601647080685604) (lf 1677910037)) (node (lf 33538930286613) (lf 927837187193028654) (lf 33538930286613) (lf 33538930286613)) (node (lf 1613973) (lf 1022418280549646358) (lf 1613973) (lf 1613973)) (node (lf 8523849825) (lf 6051252710184853962766) (lf 8523849825) (lf 8523849825))) (node (node (lf 52228882915343) (lf 1035947770123173978) (lf 891809487940730928) (lf 52228882915343)) (node (lf 103916399648939) (lf 7527109351664846848054) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699612367) (lf 1022420480646676518) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408175) (lf 8117288049742616723476) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335889) (lf 3457383) (lf 8560081966206000955414) (lf 335889)) (node (lf 1384489) (lf 1134993975838244894) (lf 1384489) (lf 1384489)) (node (lf 126457193447558) (lf 9298140910026889052236) (lf 126457193447558) (lf 126457193447558)) (node (lf 1663147) (lf 6493893502061884063756) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 94564442800133) (lf 999883785980330010) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 9371927868729675431980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300615) (lf 1022425976460066828) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126035161941164210) (lf 8191183108030599725068) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 120407194820747) (lf 1026922976333217797) (lf 8117414159328276348964) (lf 120407194820747)) (node (lf 103915996881045) (lf 1144009971320225838) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350219) (lf 1022408385213284378) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 6936768483318561112078) (lf 3227913) (lf 3227913))) (node (node (lf 122606218076311) (lf 139647037456480) (lf 8191201146618365050936) (lf 122606218076311)) (node (lf 4094074925) (lf 8043708257722201391158) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600452128) (lf 936845486160740400) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 8117360107336654782484) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597722763) (lf 3539313) (lf 999881586957074454) (lf 9597722763)) (node (lf 15637749925) (lf 8486285994806401679404) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1135020364117229646) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 8191020978444014092300) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 918829990421299246) (lf 6789149504627947126816) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 8486313017503677579310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 1022418280012775438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577781943) (lf 8191291194421656813580) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093861901) (lf 1135019265209892940) (lf 8191147093527231856678) (lf 4093861901)) (node (lf 135802102669463) (lf 7600896326860307644468) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869901) (lf 1022408385615937568) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 999877188910563342) (lf 3293461) (lf 3293461))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 936852081955291196) (lf 2617548835)) (node (lf 34638576148511) (lf 1135007169977778230) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307497435301) (lf 1022439173552586808) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 999880487445446676) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 8117459186528457113620) (lf 155659)) (node (lf 12013854883) (lf 7527046288075924013086) (lf 7674737350748855124028) (lf 12013854883)) (node (lf 34638307647519) (lf 9372080996614564446262) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892455) (lf 1022431477239513148) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3252619) (lf 8191237156723686408214) (lf 11476787339)) (node (lf 1400875) (lf 7600869300864496861228) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 1135020364117311566) (lf 13893197963) (lf 13893197963)) (node (lf 909415) (lf 6936651388628737638412) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 1135002771930857477) (lf 792721499508572192) (lf 12013707411)) (node (lf 3288719405) (lf 7600878309163263246382) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412365) (lf 1022431474152505358) (lf 53331750412365) (lf 53331750412365)) (node (lf 16510681272) (lf 5903624714399380570126) (lf 16510681272) (lf 16510681272))) (node (node (lf 6241394709) (lf 113256140750853) (lf 8117396146029278461990) (lf 6241394709)) (node (lf 1107986675685277846) (lf 9371783757939645825076) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492374438441861196) (lf 1130504672277626912) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3293463) (lf 8191291195521168441358) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3244369) (lf 6051252714582900473878) (lf 1597587)) (node (lf 125906229502117) (lf 7600878300367170224158) (lf 1044949469739221054) (lf 125906229502117)) (node (lf 1597507) (lf 102261024538682) (lf 1597507) (lf 1597507)) (node (lf 7047274597) (lf 138003608223806) (lf 7047274597) (lf 7047274597))) (node (node (lf 918828891648401540) (lf 3506559) (lf 8191075029336124031002) (lf 918828891648401540)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 1135026961187078234) (lf 121510062301387) (lf 121510062301387)) (node (lf 1144045712428351662) (lf 6936696424625011425292) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 47830836387863) (lf 1144013270325116980) (lf 936836688792502304) (lf 47830836387863)) (node (lf 12148170915) (lf 9371783754641110941742) (lf 12148170915) (lf 12148170915)) (node (lf 1794259) (lf 1022431474555158548) (lf 1794259) (lf 1794259)) (node (lf 139104999932092) (lf 7674521152677973508110) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 52229017165851) (lf 126450683002885) (lf 6936804530807277813808) (lf 52229017165851)) (node (lf 1515701) (lf 981883681256456244) (lf 1515701) (lf 1515701)) (node (lf 69825498701855) (lf 1022418281489170468) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 693635710636474388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3514795) (lf 6494001593950499291158) (lf 1171591)) (node (lf 127005338443943) (lf 927828391100006430) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369543875) (lf 9371981919621785370682) (lf 15369543875) (lf 15369543875)) (node (lf 2056429) (lf 1022439175163199568) (lf 2056429) (lf 2056429))) (node (node (lf 7600770206283894702214) (lf 783720902088310828) (lf 7674674281662374150170) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 927836087681400876) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1022398488668962828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 8117315066942334484492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 918836587491065914) (lf 792723698531827748) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 981880382318886958) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1022425977131155478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 7674566188674247294990) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431759) (lf 125351037239301) (lf 8117450194722365145136) (lf 52231030431759)) (node (lf 1126003273486450842) (lf 9297996782744185028662) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610177917086) (lf 1130517866820010022) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211569) (lf 8117306064141126238228) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 8191183113528157863958) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 9371981904228622581790) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1144026463994642508) (lf 7047028807) (lf 7047028807)) (node (lf 893005) (lf 8190993956846249820172) (lf 893005) (lf 893005))) (node (node (lf 10805715087) (lf 1026915279751708679) (lf 8117459189826991996954) (lf 10805715087)) (node (lf 34637770711055) (lf 8486529189186280128556) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1130525561656688652) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 8560136003903971360780) (lf 8523800679) (lf 8523800679))) (node (node (lf 981871590588432522) (lf 1135009369739460666) (lf 999889283538468900) (lf 981871590588432522)) (node (lf 846777897163456660) (lf 9372080992216517935150) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610245001371) (lf 137999044558874) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 8191147080333092323342) (lf 3195149) (lf 3195149))) (node (node (lf 999887088878043278) (lf 1135032459349426276) (lf 8117450199120411656248) (lf 999887088878043278)) (node (lf 12685107373) (lf 981884780365398070) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 1022439173015715888) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 7674674278363839266836) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 8191345242015231868948) (lf 1138821)) (node (lf 55528894341157) (lf 6641611579735509680158) (lf 8560226102284798001212) (lf 55528894341157)) (node (lf 11732412989545260630046) (lf 918836585008037946) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563297027211302) (lf 1022439173821022268) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 8191291199919214952470) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 8486313016404165951532) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1026940568519524438) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 8191029985643268849676) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 837768490630152197) (lf 8560081971703559094304) (lf 14161207443)) (node (lf 97318524526737) (lf 8412535048407959912494) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465169) (lf 1022439170734014478) (lf 5436465169) (lf 5436465169)) (node (lf 1007675) (lf 666610814337318926) (lf 1007675) (lf 1007675))) (node (node (lf 4093812749) (lf 1035941170838618117) (lf 8117414160427787976742) (lf 4093812749)) (node (lf 1515577) (lf 918833286473154612) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 137999447212064) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 6124994653782087483412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 172037) (lf 3473751) (lf 6936696430122569564182) (lf 172037)) (node (lf 8412526040113556504708) (lf 8486322015906839314462) (lf 8560226106682844512324) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 981886979791339578) (lf 13624729795) (lf 13624729795)) (node (lf 15638241449) (lf 1022438074846249028) (lf 15638241449) (lf 15638241449))) (node (node (lf 81604190059559036492267526) (lf 86870344777758) (lf 6494001596149522546714) (lf 81604190059559036492267526)) (node (lf 90671650296583557193433100) (lf 8043618180232095678508) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 9371972930014716657754) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 8191075021639542636556) (lf 7047094321) (lf 7047094321))) (node (node (lf 84023517546408279848181766) (lf 918834388467810358) (lf 8117450185926272122912) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 918829987938271278) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1044959918052671508) (lf 14698569875) (lf 14698569875)) (node (lf 8523604031) (lf 6125012664882062114830) (lf 8523604031) (lf 8523604031))) (node (node (lf 34636831121423) (lf 139647037456470) (lf 8191183127821809025072) (lf 34636831121423)) (node (lf 34638710399003) (lf 1035926877187604532) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451407) (lf 1022425978070679588) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 8559982885914686996500) (lf 3309863) (lf 3309863)))) (node (node (node (lf 57349) (lf 3424613) (lf 8191102048734865047574) (lf 57349)) (node (lf 127005875298467) (lf 86867861749790) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 8412643151291691417676) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 1130525567025397852) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 837764092583575557) (lf 7674692296060883664922) (lf 1187857)) (node (lf 130304812884133) (lf 981879282807259180) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 1022407284762116108) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023603) (lf 7674638245168773726220) (lf 2023603) (lf 2023603))) (node (node (lf 6107127827) (lf 102263507566650) (lf 8191147092427720228900) (lf 6107127827)) (node (lf 101716973740181) (lf 1144009971320143918) (lf 101716973740181) (lf 101716973740181)) (node (lf 52233044189211) (lf 1130524462816133142) (lf 52233044189211) (lf 52233044189211)) (node (lf 3416479) (lf 7674584203072756809742) (lf 3416479) (lf 3416479))) (node (node (lf 88521357615255) (lf 126452763508832) (lf 8117504237917893689392) (lf 88521357615255)) (node (lf 1548349) (lf 8043699250522946633782) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 1022418282294476848) (lf 6510338141) (lf 6510338141)) (node (lf 3375413) (lf 747678906165018644) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384581) (lf 3539307) (lf 7674692293861860409366) (lf 1384581)) (node (lf 7046897705) (lf 6862972516317008347180) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 9298194953222417596492) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 1135001673023848492) (lf 8191345245313766752282) (lf 11879456909)) (node (lf 97318524510351) (lf 9372080991117006307372) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1022401787338113038) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798647) (lf 999876089398935564) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813717) (lf 927853682484691020) (lf 8560226089090658467876) (lf 2214813717)) (node (lf 31339772698647) (lf 819754093999734836) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224362949183415074970) (lf 1130517866014703642) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 846754799432466446) (lf 3211535) (lf 3211535))) (node (node (lf 2214846489) (lf 1135033558256893957) (lf 8117504242315940200504) (lf 2214846489)) (node (lf 139100906021037) (lf 1144014369366655030) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 124806918291512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 7674692292762348781588) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 6125012669280108625942) (lf 1138823)) (node (lf 88255274414894044227608580) (lf 9371729702649489375262) (lf 936856480001851454) (lf 88255274414894044227608580)) (node (lf 12685025441) (lf 927843783591706682) (lf 12685025441) (lf 12685025441)) (node (lf 128108608413863) (lf 114355853721662) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 8560289131788860375062) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 7527091331768779194412) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 126450683084886) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 6936669403027247153164) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 98962489376773) (lf 846764695037116448) (lf 1220629)) (node (lf 11879686289) (lf 7527109347266800336942) (lf 11879686289) (lf 11879686289)) (node (lf 114912858316945) (lf 1022401787740766228) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056379) (lf 5682272792713718054926) (lf 2056379) (lf 2056379))) (node (node (lf 10478164998020239933460) (lf 1135020364855738446) (lf 999890383050096678) (lf 10478164998020239933460)) (node (lf 1405154423445192728) (lf 8043708256622689763380) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332690034767) (lf 1130517866417356832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440927) (lf 675621312126959636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1220741) (lf 3440987) (lf 8117288050842128351254) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 8412553054010376405022) (lf 8191345275000580702288) (lf 88858040197222780681601030)) (node (lf 55530236715075) (lf 9371927876426256826426) (lf 55530236715075) (lf 55530236715075)) (node (lf 909387) (lf 1022438074980466758) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 86870344859678) (lf 6789194537325686030362) (lf 96216999387275)) (node (lf 90673421238059478307602444) (lf 9297996777246626889772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 1144039658134208608) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 7231862344203410636812) (lf 958563) (lf 958563))) (node (node (lf 100065692762246) (lf 100062001020933) (lf 8560226086891635212320) (lf 100065692762246)) (node (lf 1482805) (lf 9371864819434403758126) (lf 1482805) (lf 1482805)) (node (lf 14832787653) (lf 1022407285433204758) (lf 14832787653) (lf 14832787653)) (node (lf 140204511707358) (lf 7674539167076483022862) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 34636696870935) (lf 1026940570734198874) (lf 8117414165925346115632) (lf 34636696870935)) (node (lf 94905178124558541550600218) (lf 9298194940028278063156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232641437727) (lf 1044959919126413348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3457325) (lf 720657308400746516) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598023) (lf 3359079) (lf 7674638250666331865110) (lf 598023)) (node (lf 8486322021408760414342) (lf 8412697169198452523038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486173379) (lf 1135019264605601868) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 5903597691702104670220) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 94566926172204) (lf 882790193923866650) (lf 5435957263)) (node (lf 8707655931444491223180) (lf 981879283209945132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 1022420478901846028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859795) (lf 6936804511016068513804) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 102261024309253) (lf 8117396144929766834212) (lf 102815008776339)) (node (lf 103916265447589) (lf 9371927869829187059758) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584816600607743361050) (lf 1022405086678351898) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 7674593210272011567118) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326807) (lf 138547525812320) (lf 8560289146082511536176) (lf 122606352326807)) (node (lf 4094124077) (lf 9298077847537477845046) (lf 4094124077) (lf 4094124077)) (node (lf 6510321745) (lf 138000520953904) (lf 6510321745) (lf 6510321745)) (node (lf 3408183) (lf 792714902438805524) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006739467) (lf 3441009) (lf 882787994900611094) (lf 1006739467)) (node (lf 15637749927) (lf 8043564137036567134252) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 113256140816462) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 7305577262904345001996) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202705) (lf 810743593928343557) (lf 738678303980027936) (lf 14027202705)) (node (lf 131403384938639) (lf 7600869301964008489006) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 1022407284896333838) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023607) (lf 7674737324360576057356) (lf 2023607) (lf 2023607))) (node (node (lf 1812111373) (lf 112159246516300) (lf 7305703377987562766374) (lf 1812111373)) (node (lf 93696104730988573316399126) (lf 9297978767246163886132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057755) (lf 1130525562596212762) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195157) (lf 882783596854099982) (lf 3195157) (lf 3195157))) (node (node (lf 10805829777) (lf 1144040758115811430) (lf 8560280143281303289912) (lf 10805829777)) (node (lf 139100905971885) (lf 9371927874227233570870) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132933) (lf 1130517868027969592) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 882786895388983316) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 693636810148102166) (lf 1204363)) (node (lf 125906229436579) (lf 9297969747952281223198) (lf 999907975236206654) (lf 125906229436579)) (node (lf 12617973920) (lf 8486430117691059191866) (lf 12617973920) (lf 12617973920)) (node (lf 9076870068535266394278) (lf 124809334456382) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 774698310208405636) (lf 3383707) (lf 6936696432321592819738) (lf 774698310208405636)) (node (lf 12550758539) (lf 819749696624312364) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 1144040757645852758) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 8191048000041778364428) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 1035926877187244037) (lf 8191201133424225517600) (lf 12147925139)) (node (lf 3959857203) (lf 837765194645454894) (lf 3959857203) (lf 3959857203)) (node (lf 14027440272) (lf 1022420479438716948) (lf 14027440272) (lf 14027440272)) (node (lf 114852565098911132447113276) (lf 6789077437138304417806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 119855827861590) (lf 8117504232420335550502) (lf 1302559)) (node (lf 12416639145) (lf 9371873829932193398836) (lf 12416639145) (lf 12416639145)) (node (lf 69825498701911) (lf 1130525562998865952) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 5903651739295679725588) (lf 3277089) (lf 3277089)))) (node (node (node (lf 122887) (lf 3195229) (lf 738672806421889046) (lf 122887)) (node (lf 96218610196643) (lf 7600977379558972555294) (lf 96218610196643) (lf 96218610196643)) (node (lf 11953940559313576148996) (lf 1144016568389992506) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 990906273875329104) (lf 614443) (lf 614443))) (node (node (lf 96217938911371) (lf 1134993976442454046) (lf 8117360110635189665818) (lf 96217938911371)) (node (lf 95119232770189) (lf 8043699245025388494892) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9371981942711529554020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 6494001588452941152268) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1135007170581987382) (lf 6936723459416915230756) (lf 2214797335)) (node (lf 31339638464533) (lf 8412643134799017001006) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 1022420479572934678) (lf 14832672917) (lf 14832672917)) (node (lf 1040481) (lf 6493974567954688507918) (lf 1040481) (lf 1040481))) (node (node (lf 52231030431771) (lf 1135026961187028997) (lf 936845484885524528) (lf 52231030431771)) (node (lf 103916399648923) (lf 7600896327959819272246) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245034143) (lf 124805710331942) (lf 122610245034143) (lf 122610245034143)) (node (lf 3440943) (lf 8191075026037589147668) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598033) (lf 3506535) (lf 6936804516513626652694) (lf 598033)) (node (lf 2751782949) (lf 1144001175227203614) (lf 2751782949) (lf 2751782949)) (node (lf 126457663250566) (lf 9371927886321861476428) (lf 126457663250566) (lf 126457663250566)) (node (lf 9224444023323630321834) (lf 6936615359831718608908) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 94566926254124) (lf 7674728324857902694426) (lf 3288604689)) (node (lf 1433647) (lf 1026915279752134700) (lf 1433647) (lf 1433647)) (node (lf 122609573945547) (lf 1022431474018287628) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389566565) (lf 846753699920838668) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073901723) (lf 1026922978548154426) (lf 8191201135623248773156) (lf 120409073901723)) (node (lf 846777897163571364) (lf 8486529190285791756334) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610379350171) (lf 1022413882771505178) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 792711603903922190) (lf 3260681) (lf 3260681))) (node (node (lf 122606218076303) (lf 1035953265466703877) (lf 936849882932035640) (lf 122606218076303)) (node (lf 68723570810925) (lf 927841585239539766) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1022431476434206768) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 8191147083631627206676) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10403029131) (lf 3359091) (lf 1044917583901868054) (lf 10403029131)) (node (lf 12416589993) (lf 9371729710346070769708) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 1144027563506188366) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 8559955859918876213260) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 981880385338818606) (lf 747685503234785312) (lf 1812111379)) (node (lf 1071953480082866318) (lf 9297969756748374245422) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297806) (lf 124804099719182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023657) (lf 8560226075896518934540) (lf 2023657) (lf 2023657))) (node (node (lf 6241345549) (lf 1135019265344110668) (lf 8560081975002093977638) (lf 6241345549)) (node (lf 100617327796375) (lf 837768492509249588) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369947) (lf 1130494776672829472) (lf 8389369947) (lf 8389369947)) (node (lf 3162391) (lf 7674728318260832927758) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 1144052852273938439) (lf 990895278289043516) (lf 11208532131)) (node (lf 69823216705591) (lf 1144014369366736950) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062977070778040516) (lf 1044959920468590648) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195205) (lf 1044916484390240276) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p35376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe849cbc6f70e0d216e42d888910394e561d38362a72721ec428539187420d8a3aec8870eba019a9b4c06726d208423bfc88b0efd4e3e42e88388eef22343bb449f88e2127a9c6ca9307aa2ae29c5c0fd02594e16389938527134e242ca85970b3231fa9c4d389191216a464d53898b5616bc63b53858e2a1c4c9c28ca9270f32042da8c8ca70b1c5438993812707324c2ce8c84a703167c2d18c74a6ff329c2d58c98a6fb1024592536f978e4dbc60347d991121f629bdc6e31103222444086c68edb222c3b6460b8dce1a3c27f84fd0b26113439893170c154de642e87eea6ef0fec603482f8dda1514417860a8ecf22343b3537586de4bc29b9c0f300e54dc61ff936f88062c4a9b6c3d907aa232a647c0f5084526e62cc8c8e936f26e44db8072a6d727244e58072a6d31e8c3ad47d7a4b21f5a9b3c04706054a6e3b887a5910e1e924f6c9eb13da01ca41dc0eb00e520b60eb842282d71ba42d585230aa620ec42387f1114e0edc31c873082d305ac00f81688fe70edc26d85588f2f099c10845498e264a6a26dc7f30ff620f20e6d36709b6176c2a481cd105a22243cb5367903a22244168548a6cb1c4c37c869b0e654d3e378934ea6031c549805341a6821cca9b1c889105948fe293923ea6c31a2c284864110ce135a410c84710414d7e07b8072a5331c3c0a8857d25314d763fd87f2a6b70c3417d53598fb6217643d885ca60b190498287eea6af0e7c44753558a4616542a84819913e2062983c5e1260d4d4e07480c6a6a3195436b856ea69f04a41bb534d889e182a9a5c5810cea025493f53158e2e4c529a4cffb030a44a29a3c47b097d4d1623f85270b1215ba3afc75f00cd491e38b865d053a0a7c92347e3910e1f8a433c8671126206a3f3c8410fcd4d0e29185468eaf1d5c3d853418d9e0f12435c86b0c814c7e38b86db06620ccc98f857091231c5c2b586db07991d3e3a7889087931c5c14c83c8a67f030c27f533d889212fa419c89f10654bbe03392ef073104ee085813aa6771c5c19583c4a6731c5c19583c6a66f14a4295802aa66b1c5c39c53338e2e0f32998c487090600aa307c5e10c1d4cbe23d92cca65b09dc1388600a65717942f48254a653128497f880d0d8221963ab88650c814c9e38f8641111e227c4325325902a211c3dc53238e2e0f223a9c753107520d64498834a643122c98fc48900554c76240847d00554c6e28484a0a5034a0441a5319804e059a98bd30d11454c5619583cca627179c2f4802a902721ec40953118cd21424238809509414b3634092cca61f178c33b86008fd7030c3e1c29905fd1d462f1867b2599134e2f087eb0fde1d3c3a887bd10b221ac176860f09a619023aac7550f854c36444885aa6170a34174530985120c1c174524fa49e1902983c44f0c1d20be42e887b105d4be639892f905d14c1643d886aa4f349e43985303851a0c841dd53018b161c8a97fc55125fb1284419889f1019475e35886ab23ad4bee419889f111d1f0643d87c0a5f31f0443d88a4a5ef039c0748422a5eb094c34f8256a5e7012c129869f25514bc61cb806725df1f943afc8710ebd4bb6215845aa5d700e413881ff0459027e01a82c9013d4ba608481070db94b9e19283c4a5cb0c8c1c352e3806e0c8c1978120a4871bf49214fd99fb612c47ec52e1806e01ca95dc61725754b7e2f286190cbd4b760ff822aa5b70134217847b08b14b6626f851aa5af012c147829104a94b562f185e708954b4e892846722594b4633c8630a59f364c2328d94a59b1c5c149865ea5971a7423d865ea577012c95d52c9809609d403952c784da0e42962c5670cbd4b0e0828120a5831c5495680a1257f0a3c340847f0cbd4af603880692577095c014845ca573138c28f52b7809a01ca95ac6ad0d6244da959c2cd25594ac6082835b02414abe95680a10d020b52956c035013d1e8e44687a2a54f012c95352a984e24aa2955c419082a46c2762c0ed01ea3b12954c04b03fe095a953c257002601ca952c04b04e60962951c7130de64a6a950c7eb11261e5294fc709253a15541da88330d761d5c447871ea53b1c243f487f10eae1d4c447883b0aa6155435c86330e3d4a6e35187328397100405681caa5330ee43628556a52f1c4433b8724a52b0eac03952938e161bac2058730a523057c93d528f8f6a204492b863f094549762c5925ca51b2054320875310d9497638a87230c924972945c0951df94a162c59284a5131a94281528782b20574015439f913e1fa2120c32d073e09041c252858b7e4a0e38a85270ad14a063a788a0a4ff141c23884a0a48b49142b8527da3f63b7c24991fca4f71c5c14983e70791495e33a9256a4f3496c1db52538bbe1b8c3379252a4ef1c5c1f487250c960f1293ac53b06c149ce388867f07ea1c92938c32506c917fe2f185fea4df1e0c4438770a4db149c935c71508fe15ba934c70b080a052c1eb828b076d499e1d38360a4cb054c1dd5263888a00aa930c22724bf178c2248604a4bb149c2b7525b9142496644987eaa4af025415a5255863e0eca929c20f0be949463b6888b1045493e44988668e6f1c4c39b524d86420ee2925c32b0662095a44ec89f1139492604a8198a48f15bc922c52d0a5e00aa921c5e50d3e09443114461885e1182920c6fb0e7148fe2c58568a47b1674238844f09ad) (ReplayFast.packedGroup 6 0x3dc211458f8cfa163c39153b38a4615ec2398550a64f1c2414683db264d4e7613692f0a7170a0431853618c861cca9aac4770aa10c5618b831500e54d36335871ea6830a341dd53298de64c263508738903b20749b18544a60703a406544fb8ca213ea97fc42b08b94be63508732a5831b8c9de48eba78623aa0e6c5a50399182e385860a89a71a6426952af8e1a4ca23f9c70f0fe54a662389360a4cb1c2c97c52558e1a4bfa926c04727f520be2f0882ea48b11cc94c416b8e1e05aa91ec715248947ee01a92c0913f00d495748938dda4d32446c7132681222e387926491131a4491e44a7894e4b62443c71527b122160c393da879b1c5c1e64883830a4eca43fc70f24a921ee020938a90f30cac9ce48718e1647ea437c70d26a91e5e018879690d71a34984486987f64c0a1dbc70f076d17be2ef85ee842700c4109421580620852108c031042110f6019843c887700cc21d443f806610fa04bc02d012d04b6020812c825f0104097412b808204aa08ec02f023902be01f80ae816700fc05940b1807e02c205ac03f016908e602182388477010c11d4237808608da220c0330881085e0188216847b010c11e48578e1e4932229c04508a51156022845488a30114228460d8bc218323d9c8930f65203e449880e909b224c4264847913e21a2403c89f10ad1d2643887488f5b21c43d647cb90e21f2a3b9c8710ee51fee43888068e8f221c3a347ab910e1eaa3c1c8870f051de644387788fbb1fec3ee47d58ff61f523ddc7fb0f751e4e3fd87929063211c4184815908e20523ccc8470f311e46423879090c721ec435484f90f621e23e8c8890fa1200e444884e8ff31fe440148298ff220a2405c7f91015210642088628fef21043fb47cd90821f323d7c8410f5d1d164468744907f223441f47ff911a1ffa3a1c88b0e851fd644587f48f4f222c3d346c7910a1b1a436c8830d8d21a643f86c68c8321bc320476390da19023b0c8690c81019e3b180668eb71d8403347598eb6019a3a6c75900cd00363a6800c8e931d24006474b8e9600323a3c74700191d163a2800ca4f3100c34b870b02a20a3493c43b38e1e0eca1ddc70f07750ed638783b487731c3c1dc471f8e121c7a398c70b0e61155638685548ab31c342ac45518e1a15422a9c70d0aa5155e38685568be3177c2f845f38bbe17ca2fac5df0be94fb602693eca7d7011c9f55353808e4d4a979c27125e54bd602592f4813f03bc04f532d8bc64cb2976c04d25d91fae35287ea8277012409d52e78e2e4b9a96ec27125b94aee13b92baa58700dc961540380fe4aca129c04b04a50956025825484af012c12b425b8096096a22ec04d08b9116e026845a88b3013422c445f809a117a230c04d08c11cd638987348e671c4c39947398e261ce2920c713248109660258258845700e4115524b8096492a2b6c7150ad915ae38a856a8ae31c542b845698e2a15a22b7c7150add48fe38a923e8e4f1c4439340a5806a0292050c0350141082e2f4820a8867179c2194121806e0482064c0470191033602380cc8c4717943114135809204d209bc049026d04e602481388197011c06540c5808e0312063c047018d028e01a80a2814f00d40534133809204ca300c5e30c01180e2f186028c431794310461f8bca187a30ec5e50c3908a601c8228846300e4118422d807208b2117c039045d112e01d844a878b1c5c1e243c78e2e0f1a1e5c717079518162f186048e531c4439447258e221c92391c7110e45138602384e0a7d31c249f453e58e124f929a2c71526894f4601c93d0a6a31c549a8532b80964caa96ac03b25a9219e4338640a7ff191c32193fea8031c4c9ffc6f30e651d0e3a1800ca7fb4e9c17653fb818a021c9fcc0890cbd4fde2af8168a7eb11742f384310db94fce7408f8d02ee40529f8c6dd022a195c32a808f26254fbe8b991a706de414a270c0eb09c24faa9f6c4dd08c14fae04480c6a7d31c343878c34a7cf19bc10782b0a7cb1c343858cb2a7c711c428384d8a7c34f842d1859f18f94f8664385b519314f7e9ef85a30b32320a9efcc870b5e329a9eeceed1ff6060c89453db82de060c74e45378a6e1b729ecc5270db94f5e1d18072a7ab4f540c3818b1cf94f5680781831e014f4e87d8fbf067e44527dccfbb1e0e133c7dc53d180d6006c11653cf9d523edc0c89128a79b0124025838ca7973cec78a81771ccd4f2600b801902cd4f1e1d38366a77f00dc01d93bea78b100c1fd8940a787233446383fb11a14ea62f093a8a77f15cc2a053a98d261bbc9df48eb91d6233446388d10bc21a4c3778235051a4ea29e0c6f727394efe11a860c8fd3051497847578eae1fa29dec5df10961f3c2f883450c4a0e3c38353bba2a240f41b7913e8f6f21ec3db53b982ee355a9dbd09b1f6205dc7515255851a4952246c4a709190aee15d865ea3f7148c2d585529fff3ffc901481f90f6207a7ffc5ed23f53bc67ff8ef1030644b27fbc037006a00ec7fb912303063ba29dad3b31d4e05dc84f53b382de060c74b5395806e00e49ca53b1866a1b729d7c70f051a0fec1d953ad874e108a428c3450fa7214443d87d2a757213c44487b4a75318349bc83b2a74f1f043f753a59e820cfc78353a3806e00e49c8c32327214e861078da8879b0bbc1e6539f85320c0a9cec3a107094e6e1d08422a733)) (q (ReplayFast.packedGroup 6 0x11ac15e42178232024410b912508c60af6a9c9122842f1bfc15e8119012236346c7821702323edc03c90f706a2063c88b42bd80f243dc13e8d8d1b1e0af489185330bf61b74246c20304590af603c90f704fa00e402681191f6e02446c68d8f08d2449c0bb90a10e8608b411485f9279e063c88b82bd0e8e197c04693310ac610bc246474789ca546a3a1c11900f243dc0488d8d1b1e080c10bc6dd0a624f3a08cc119042d084e29d8212886f0d54090411980f243dc01c830525624b0c1ae841a80f3017c6c68d8f054e54cc08c8fb71fee448c2318469224a449c03c84370a7614d48948497032a025c88b807706a63d1436e84e70c26117a21bd2c3042f14ec850821382fe44a203ccff7224654cc153821702323edc3a3827721fe07f403287690eca1e943cb8213066e10dc02c805702424b0c07d874300f242827fbc1190a7a3eda3a3c037256e4494231853d224504660488117279e046429c9122823354cc2318469224a449c08c8f4509ce546a08cc2172a663fdc87f81fd054e017c02c805700ca01dc17195490f2e084c08c843708721d1c3b480969fef012c13b8073002a3fdc23191250c2e1172a9dd53b2245085e10b9533a25a11ac1bed53d2245085e03882a72a7a448c2318469224a449c0758f452a863edca9982172a920b7c17190ff0c2e0954014845c842f01941be8216aa6754f48918469224e03ac7a28463224a0a9c2f584392a8e181c30b90ff03fa54caaa4c469224e017c3d0876d2a3e132ca8d554780e218c2aa2c6170c61550e6c68d8f0a7614d4894819502fe445c85092c306a6550637f86dc86fb0cfc382911086f30df41bc86dcaa7f0dfc36e553d812254ee29e95398a724f3aa9bc4e701d61472a9ad525012d54ce02f806505c601dc11c80970ece1ea2a98c4e308b154be9e784b12a5b01fc050552b8116059aa94c5430b9e549e64c873b193554963b3876eaa47028c15fc67b0cbe0afc300552189624f3aa8fc0770165547623d84cb1b1a363c25a84ad09663aa48918463224a139c272865f1e8a01dc8958d8d1b1e1bfc38285890a7614c436e91111f6e5474818810d026e04d419581e7011605b2a8ec06300be070c07e80b10ee21e0c095836906de4aec87f551b8a3e03dca8cc7050845545e03e80e5018d545624285bf0ae1544e13c822caa234cc4a76550f8dee0e12a86c03b00e5542e7ea8fc3054e39caa84c599168d541e2cf85ab1945541606a80d32211540e03d80b0aa03038406b8f3ea9ff00bc01980311f8953f608a802aa9f707f410854f9858a08aa4dccc9d13723252950c401051a072c95083b6a9ef0a4c99154f5812a0672a79c6f7110d53c614c9314a9df03b405354ed8d3a197aa75c07f02cd53a60428166a9cf039405354e58d2e1cc2a71c1b51e890d1e3e88346a9c34ccca6fc33302652226283934b1112537640c880ca99b0caca6694cea9b70f1c99186cf0ca61ccaa6cc2992665535e23984a2a9ab20cc3c554d38cfe0fbe1f78724a9a3042c09a437582520dd2a67c6fb0e6553363299332a9970cac36e54c9841a10d430252658d2e4992a63c3e906560f143258724a98b083c37185f0a98718fc1dd54bd873652f2a60c6bf0e6152fe1ea887ea97b0c8c1b054bb8736526aa5cc3e728d922361f4888d0e4952de37d8548a96b0fcc39254b3865a0952a58c6350e3d52be191839d06bd52b614782fea9570a3c32f54a98e9e1c7aa53c3bf0db94d3e11a934ea94b1f8c1cc54a38c761542a48c6e10ce65242a50c07d0055527ea3f9438a93b1bd4311416b87fe0f6c0a8816aa9370f9420f549987ca0e9c20f5497861a1082a1bc6e1286d525633892faa927194ca2c547fa8fe1722113c2270c014d669ac8372a9230f7c38f548f853e4c8aa46c6250c3d522e14c945885d702b434c82eaa913211c447548786424d3aa42c65d05b1520e07684c2a90301c40fc547f8de61ccca3ec6a10b8d2236321864b111951ee104802aa8f3052c1da5477864a0d82a3ac22728e719ec302547185160edaa37c6a50cbd51b614983c4a8d70c9436e54698bc61b72a33c28b077151961499458a8c70a7414f9336a8c30204956545f84360b52a2ec57d0aa9510637a9440a8b722643c88198a8b30f9497354578c565022a2ad23f0c924c02a29c6f90d361ce2a28c44d0a89513e0108334a49315d40a69248a89b19dc315944b8e46512629c85fea88318aca2054478ea6154aa20c61d0c42190c34f932d2882094aa22c2030451510e37a862b0e0e0eac2a2844d0c3a188432192f5288307fc300543f8856116205bc29b016e0bfa21ec7ff087950f613b8252a877081c12954398de61cd2a1bc3e10e3d50d621d87f900cd50ce33b8722a863162c393542f8ea61b1aa16c08501894c9e2389326a8570a0c318542985fe0c0414b8256a84f15149b188368f9b1f343ad542585320f12a11c31f076950863509400a83f083c960541d810a0332a0dd2e902414bee97d871ea8334a8c2e5533d8cf24cf2a0bc085018d50560858164a8270c4c1888072a82315d4239886ea81f1624941540d8d461cdaa05c6a30e7149260f99248a81319e422485fe8cfb4e2c20e458d8cfa163439154078a0e22229fdc28d27f550161f49296a7f70f6c38f9357076d4f6e07580caa7b3207c41c53c38cfa1c929dec52101ea) (ReplayFast.packedGroup 6 0x3b4039566188c610a4228843b0ffe20122b1c3f70ac5597e2df856889eb13bc27a865e85df0bbc179865eacbb0a9c04b56258052115c12a42b784c65892157c2af0c6a0ada230c61708c1596e021965986fa1d6ab2bc10f02695956134836d0721594e2798458aca3095401080c4ac9f021c17780c8ac9b0bc412a80210191592e03d80ae9107220c73481731ce558ceb19818902e6332ab24c2d505b603bc050484d8be2213442c5647810a4c4aae8d61f2ba159161ce8df4ac870bc4a875641828e4dd2b1fc0d31a0d58f63578d94ac7704f407e812aac4b0dac1c84e4bac4a38cc2348e4aac73002c1085637868253eab1ac0e500fa0312b19cd6102e2335ab18c039006a0b6ab15c6570db2178c2f482d905aa574cb15562f8bc617a4a89562d81c60354683562b86c208b2b14c36d06de36fab13c4b501415896236846b1c594da60fe9368ac47588c0c281731a2d588e68f816f1ac1588606c80e119bd5866b0c8cd70306347ab0cc1852c31587e00b8069014158761ad8df4ac3701f406456198312331ab0bcd9102de35a2b0acd9502de35b2b09c8630fde0ee2b08ce4d02ea35d2b07c7910fe1575e08181209beb178c2f495d699ab37d46f8849319a958362f68d90ac1704fc0965609803e0482b03c0bb09fd58161dc863f0aad580e2f185e904fa08b2b00c27d05ad57fe2759516abfb1654afdc5230aa557e62c792d4abef176c72555f58bca179c22e55f3895a112aaf8c36f1a65574e01b95d2abdf1b2c36c83868ff336dc697833f1bfd110603387f9088157b627e85c4abd703c42588520abd3178c2f2806b0c61579eaf38ce1030634a2af3c1870316331aaf2d5e51b3233840c181711a524b0c6b855e5abca33340ba818719964b0c66355e5831605fc0c88d5725863462a97c0f12a5d578e3e68308abc3392c3588deaabbf01cc13f95dea5d74bac17d55df84f60b5a98dc471263557762da8a46abb705740ac9312abb316ec63b55d784f608b29c3c72b27124e1aaeacd851af60cfc68c55d3820a574603f9312ab9f20f49ae83b4ab9b11dc2aa55cb81ee147aae4c6a10b864902ae3c5ab0b32309aae2cc250b3e30baae1c6430c960bfaae0c207066956fe33d85feab7b121427f55bb84ea095aadcc1ff045156de07792acab6b0cac37e83869d833b041b88e86ab6708b4975827d0c3d56c6198829d078950f6311943d0c3956be302827d0bfd56b6289850d1651569ead39344ab5742a475a81771f85569e2c495a6ab531a0416d513fa2b644fc1b8903ca91f058ca4755a7864a1b6c22192c30a81569607a80f70841457e772915f054e46e2ad1c0ef01ee130aa41c0f52905568607684c4ab3f012402381eaab3b057c98f815f2b364cca98fc6db263d566e32e829d053e48f2accc3ed0e49565e37b8386a92b4ecc2bd94949127178444955958db6156c2b292472665564e0949038a63f15c4245931eab231bdca65558f8cf60b62ac6c07f2645562e0af83c6ab130fa499d52cb8bca4b2aa65c7172995561e3b387c6ab0b21943d8486d90c621b2ac1d3931071560640a8852aaff09f4118557d8b7a1462abdc44f105d55e619186dcaaef0a2c1d9557583fe094a930c68124c155ce23f8489089555c62218432aadf1b3c1af556d889219e4302835d0a8155ae33c84bf098e17fc078862f00e555a637b9567873a4b92ab2c15f2689558e2248540844f19ec11347dda75208d41bbc8610fba0ddaa1dc62d2876188aab0c5190a4203ac281555f821a043caa0555d81ea07e23bec06300ca0e543be811caab70b9c11b54ed867e084296dc45d08b24b6ca765559826e555e087810d0db9555603e80e5255a0284a8b80c525a711ec35292d2849b0934aa9c69f05f5554607e811ca93b190c32884c28993527431844c189921924260554f86620a741e5477d8fce1df2aa6c2f725a5552e3048238aa9319ec30055438efe1e9c0958237033e54f616f80c4aa7700b406e874c8c27184c22e47898c961974262450190161e2227dc4fb0a0154e60228041211554d629886dcaa6703dc290552f896a1482a90c0f10a3d5476095800b046d546e03d95352a05503e23f940ea957190c32884c4a5a71a04a554b39967216542ce8b3a96732d1c2cb8b38a56301c428f512588ce1d727fbc3232a1d1da637d87348ecb1bf434f82510c3d1d1e324865d05a9158e33f8728895312a425b865e871709a4018804102821d7a1c1c38b0d9e0e0a1bec7e707290afe37a86dc857b14cc36e407980f2441c15e80f701de449c234953a857b01e488382bd224611ac2318469225a44948938281256e00d415f851f2572139427384dd2a3a131c32592d10d02185c1818318857f0af489184690a42449a15ec079220e00ec15e912708ca11b4892912d05024ada15ec5390a7a3edc894952f02f6428210bc11100fe0efc0b6407980f23aa410b8705060a108a10bcd8d1b1e44b4969846d08d6449c89180f1096210ac225943f09ca137415f80a68233070c8184079823201e487b8039060a085c00c82bd04fa01cc2b18f4501d6449c234837c8ac7006401c827d00e6009c04880a901f2158c8928463224614e42fd95210895158e2958d8d1b1e158a3a1c1110db9158e13e8025004e1174309862b0dba0ca411642bd8232024415e42178232024410b82bda25a))) (q (q (ReplayFast.packedGroup 6 0x139c8398f210e9240bc2ea81b103ea1e6c3b680b100ea01dc743877b01e200d426e84e5009a028495684a9259a0a440b68165005610c4b2f477b81e212d4a964749841241ac234906f08c641b4271907308d641d4994870520be1d247ca877b0b9e41c4834841d0e5e54ccb3484b3207a0d9c3928741067e2eea3bdc20920d611a483780f508c641b4271907308d641d49948705009a41a420e872f0502276c039474981ea1c1401b92b70502107202cc20920d6118c836846b20ea11a4837814900b23e5401b8749256e09dc1409053257241cc316851f27da14ec27390710ada153c17c95fe8e930824835846b20ea11a483780f701ea0196382842480b301640a4820920d611a483780f501e24ed202cc05902de40ba02cc0592ce23c8202cc20920d6118c836804d00b2598c0bb8e8680b303fc104906b08c641b4235907500c609f41418277050240f482f904920a60cfc0fe877b00f6016402b87ad0ee61d242138064ace30824835846320da11a4837952389ce147a3e5c6430ca60b52104c53d1f2a14e4838820920da119483795eb2a451e7e3e5879e8c2703d4a864209841257ac7438613203a05dcb38569185024d7a309c6132ce314f47ca5649811a022c32f46138c2614e483846138c26548e0c88e86a8f703dc1408318a5b703d42904613841201fc25dc0f12d210826a91842b009a00ec6a08d3f20de11b483a86130976112c15e85f725b60444b388e8700fe00ac104964901494b6e29c90710a7a51ec7ca44bb885641bc23690750c2600ec6a08d3f2d6614e425d90710a7a0af47ca92db0e8651ee0bd901c80cb017c03282e300f608e405986070996116a96dc04d25b60204a3d56cf864e00aaa91d5232d673a1cb38c53d0a723e540c89070aa4710ac6a08d3f2d6641bc07884b1089659c42fe943f09ca1374b399522ad6710ac026803b1a8234fc23690750a7a59c42fd827d0c265acc15e82030456026c0155669807212b407a906b08d6118c83a968d20d9522691e8161005551ae38b946a893711c424d526fa86e0c74a444301acd2040493742f98602194c17c56cd8bc21a1c43256cb8c561d92b58c6f72d615b2638a84b700fe4d44b3956adad5a12fab63c32b2971087610e820aad8b0cacb5856c386565092b60c0e7282d5afe01180270a5a05942b756bd87a60ed2b5cc0ed2d6b01fc95656b187420e1a9f0d3e119795ab634092ad098120be2278627105d5a562b781d30ad1589e2e08734abff3c8482482e30b9e2d42137c26f08390e561ca93efad3a04aa137c26f00e200640089294a4bf19e492f512585ce44923bdc77b023946ce0fe8236a34f12a40505105806611a43af4dd38852118c21d426f84de10823cec07b2cd909be13780192cc63b2408290b902fe14ec8db474d83ae07e216ec1e12bfd09beb5682dd23763f54017826f01f600940138dd11ba6469c882879d2366589c8da80e108da5ae40c190531d920104b4a874d0eda1dfc095836908b21174265869d27de094c16f80b51eba030caaa53efa7de1c0c30f56279faa469c882801f2c4d1e768d391051faa007c3ce91b52c4f060c0c38ec9236e54ee0789626a55713ac07580c6a24b182411e479d9faa1e74b5c90528f3b3f54b5691a7220a0b748dd80e1005e09bc892879d234e441407096ad1faa176cb5851a7ad5a0b748dd8fd5005e09bc00c8011004a5ad48da846d2d7a414c02096bf2366598c0398ec9019e039ca9d875b1eba1db43f384cf00ee547c05882df03824aac8d3839706d2094c9f756bf9faa00640138dd11ba6598c76481772172044c08896b6ad7b5ae47ea56ad9faa04f40a29053234e37446e996acad771c0c15e42dd9faa0b74882816f2172044c0888dd11ba6550216ecfd51ba2374cb5d90b902260444aa042d385a6192c16e56bb80325aeab5cc019021642e40b781772d724412b5dc1772d73598c76456b7857e11723a1c1130e855ad607a9688ad67007c00c8011004a17ec99b822d06520d848a2c7010db91856280845484df5acc8d3826f2376098c8b9825d004a37446e9914525d2185437b8256a4df49bc0955145ad6645141948360a28b00640088025003e4cdcb5991a704de46ec134914504c645cc12e8dd11ba608b4b5a8257065e5502b5ad6b3234e09bc31591baad67009438291bb04d6451412e96b3045a08a433d83a104ca45cc129828f05b20064b318420ad6709741d080250e0a46ec132917304ae0064008801f266e37446e98329057d5ac60fa81832d2a3b22b57c0ed01415ab63819556ad57075409c56a981da4ab2b53c28300e55a96293856ea833039c275941901955a8e0a0826f2d4304acb4fc3972d3b1f9c3c3569b8c92140ab4cc1cf29a15a5e0ef9554ad2b37446e9819f035255547ae569380fa0394050569189620282b47c4290a861142b46c27d256d5a2e293856a918b23144618072a24b0114892568980220064039568784060cd2b42c00f002e01cab41c465099a1452b40c1dd29a159feaab8134acfb03d428d442d885a112ab3dc6f508b959e6022842928690d361a6822cacef1a7430f4997932e26549b9567586b24b0ab39c0810106197ab38c5fb089559be17380aeab7309c4adc566d899e02c2b35c1b505c602bab34c1b52a05599e0ea955488a710a43048452accb03949565663806a) (ReplayFast.packedGroup 6 0x4d5c38f54e983be53a20b0c33302c20f1abdac049008e078a1a3c34711295ece1eb9670af6308d43f687d906e55ebe0128164af5b01c405c9428a947225444788811066528aa58d2590e9e52c41d9486990d24de49d457ab851a5e22bd4d2a905f559a6387828b2b3311c4b3452e78d42170c39b43ed87da4b9c3259598af4f19bc3b15649ac9205b2b8fc3d7051619a4b8f57a58cc60c1ca6297a3a7564f9abd0c07f2d5d5e7e18f8348af3b083ca6287d38fa60d22bcdc4052aed3f0e10783dd1f855e66b07819aaf2f59240b257958cd2199c560579381861a9492297918cba0bfabc7c39f10955e36191839b07095e2e0d88f6eaf131a642388864af0f1beca3ec73328fa1cd2bc2c0c303d15e0e32982d8af0316e45a456e3adc25b8c2b4577f8b56293ab61d6c32b620952bbec28d07715dee147830d2df55de63318862ac9b09ccb265777aeae01cab6dc5e12db5031e07380c6aeeb09cc18c577398ca14246435771aee22e3ab99c32d2e650fde33f83f70e495dc62848b9881070294b7680830add15b624285bf0ad95dbe1a886dcaedb22743d8576ba20e41540d48f5eaed3030c17c57678b723232297d3510a5e15baaeec27104a95766aec85b92bb95766aec8a4e8b5f16bcbb385bb0b663202bb3cca90b623222bb2c1e903ca021406445af94be29542d78a46aec701dc0688096ae6f178423b9736a61316f4984573f8df6589a297c52d0a5e5cfc32f57619ef641ec0d49128aebf11ec261572fac925cbabaec18f1d215d6e0918546aeb34a3424d5757807600e430247d58faa226abaac6cb06564c540ad93cd02ae4c4aba9c6550db95c7eb8f83b8a6430c9c9905751abfe1b72ba7c1771d590dd637883748ed71f9c3b5574d95d6189c576461d8dea1872ba5c47110c54c9e3388699264d5d26025804d0c455d1e32e82d68f5b08dc3d68784ae8b08d4435574383fe0952ba0c19b06921f443c657298bc25ca23a5c7af0e954ec6013802927615cfe14d829700555cf6242924481f302e407c573b84661832b9cc5e10d22218ab9bc69110c95cd60a88cae888b00a4222933eae670cbc01557318c7e0edab02c833073e5812b97c74302d95cb6a6a819a8fef1fdc3c3572b82a2296ab94c6ed11015b7619396dcae4f1a6c37c861eadbb0a44b6e5725807200d416952418d464902b91c023004e0592b90c1b11ebd31ae333866318d55c7e3618862ae3b025433a82b2ae3711c425157199fae42ec0bb8ecaae2f3fc47718183223959a633a88629e83063c0c8911c9e3f3c7c88a902d03863d0278fd66920ce06c478f57159f1a3efc0e18f06ae270684830571188ee1562b87c6cd0ae13f767ee90bf02ee3b42b86d0c9222605c476d552588e6155aa8fd5252a3d5c2eb3980a0ae0b03bc05353dd8c86194425f4fb1ae0a3ec40c393dcae1318ac37a861ea4c719e42ff92630c014c660119318ae0f019c4148514a7bb3ec40bd909aa79f4f749e78187031639d27d8cfa102ea3ec2b82d10b1fba05bc85f57039fd243240bb8edaae0303c4b5a56ff8c4e330a403c80710e55bf617d82f90d4a505ab7dc2512aa55be6046807f09895bde024804703d12246448865d0ad95bd636d83bf0add5bce19896d726655bc633482b2ab37566c98f9332a4c7087c931533f8c0a56bc11452458d4a4cfa320c4730c82218c9ae883924895bbe3a98554addb01fc052545f8522517ab75c0bb09f55ba60818134adcf11fc2b653218db60ca49908570adcb15ac2b6852f2dc7122c01556e18a5a12242b456df8d02131ab6ec21b04155b6e14686932c271c3cb0956d985124f9aad4c66d0bbe083c14483dd10ca1ec492b524388b2490aa89c6812b52544c16c56d7804200940b35585860e0a24ac282b2ab1b02541ee8eb481030294040958c909b198c313884d2da94d66377823526b25b5631393a8ada70c7c1e99478aaef0c7c1e89576857f179415f55118bca5442305c5e10c154abe23992ae86fb09a41be56b7abea5adab3cc4632cf159ae0a08394ac571914b15543b8d9e50ea9fac04d27e94a663339298a4ab11cc92a4301836a0c02b2ac13f2ca944961329124ab8f01ecb3555c5ab8e5712a8dc0d12a351f7637787dcace30c84b3856c9896a5b223cec0d70f39597606d965cacdb035cb36445388d6114ab68c5e32af15afe24496bead9f074c0fc563784be58daae8c0352ba15936074964caa970994aa554ed84d253b2a4bc3e7292d41be275906e869b09ec1a6565f890a597aa7dc25f29f53fde1ce8ff691271a44449551f81a2547aa7cc27929f1541606b9504aa03038ca80487b827a21ea43cc6f710f121a63878868a0eb039483a566580fa5992abac2712ae9593e074964eac370394b0d52f383fe4bca96ec03925b95ace35280c3060559c614583ff076559a60d481ad1ed957fe19496cea7db05442aa47f38a461fca9edc4db07714a069408730a59b09fc039525181e2029a83ac07d2a2e1a94062506f83c24f6a836c0e90192593c9fc506b85360bdc9fc503d89a2070c05a4d4181d613ac0ef94168f37192427f47498d4a13f226ec0ef2d690826074942c8163494428a40638ca619742814059841241ac235907500b21c14234906f2b96107202cc20920d611ac83a8d411a7e016480e86ff0e86118c836846920de018c02f84cb09c6)) (q (ReplayFast.packedGroup 6 0x1794abdc2770c61512e3658706a62b344c71482e71b99457619e833f22b93e2e14497a492cf0a7c0ad93148f7b1ecc3de424f8052093c22d479b8c861e6a1a3c3470e3d2556a03885b112503e60fb80f892a3190cb4d494ba46e3e2c26792348df3256c4a886f92871156624285588df31be44a5895b0e7e50844b646f992b61be44a8c73f12d91be64a8895b0e82259ca1985930df228e4a25862512a9512e4a8895b0e82259c4b0c6772895254626580690a3e25844ad804d00d65b944b686f9147218c428686272466113c4a849558d22162c4a889550a4655eab72c73f12b51be634d86f92e915a3622e97e690bf5b8494396e49063504439f8c368a8b148c42f88310a89085601c968c801705141cc87e10eee1e8c08e800b0429614e18682d6a49b0bbc9265851820604ca622c32518895cc618f94c2a8e30f5ca38538f88ee21bc9c79306a53f5cc494f545d88e651721bbc3770c1d4e9e34993a6b09f19cc1f1871ea90f0ff4a43584d841e44fac25c1831dbd18de0d18f7c8ab31a8428143bb8b56148c31b855907762284c24c6390e615c462919710a6f34de4b6a5799af320ee2bd3c68b102a5e9ac23c5270ae161160ea8422b0871ba42dc8730a60f1bb498357518e2a19542459750aea71c54ba98570b0831b9c39857b18dde5ec2bbcd57724b65f12243c4870182140aa0ac5df2ef112961469414893b1294319849caf8f1c54be342e98d1a4ea411a86ad05d160fe1ec867305161fc444c857f02a21c7c35d83b8af4f177c387828b2f4d4e9e1fd93af046a4e9c1745821851e6082c1ed57504a609d41af583b84fa08aac1cc11f022960de198829d266560d6b39809eb0673b640b89110b06320e42a8545ba8b65242c17c2a7207d60b62238540b057083c6d5582984a25aca983c691260d609e2448432b04b09dc1c158238b0a19c4a1b58218d464d6ac0fc07f005560760f2808503d1606e01c803706c5581e28b9606a7074e249c158198b2a16745ee421184ce0c243e487a50eba000c10858178d8a154a433c5df0cda219c9f1581587e20d9ac09c3db0e3d5eae38797aaad83052c1dc530b8f824c2aabec1d12d8153062d28c84942b100c50a541588020eda277c65d09de0c0a7ffcfff22b5218e385869508e2218c3f788a529820eca993c8130f1d4abe3138892a5031614993525588ae50f2623c4850ae131161f283c690e316ac940887098771a2c3468b4498671a8427c4c1f810a5052609c45d09f128e661d8a3918892ad60428164947328e4619858b0a4e30ec2c793011826192433f85810ade15a455a96ed0a261cfc04a8c472afa3bea591c4e90cbd28e651c8c470e7e30ea51ccc3b24aa304c289866725462c8c3468c45187649546098575183e28e42cd9273156a025414492aea4ab30ec2c78c458e823112615c57d24a9307e61d98131856307c9808c32a4ab19d404a92549857190c39f9401188d307ec098c1f0b1e304a60fd8131856504441c88130e7e311c9739273183e4d2c55a5285890a4a12c09cc450e8230eac08c20d261d603ea55853929395476010802502d94da627c84fd018617223d5c25f26d11e0e3c187ab2a39603603b80aeb0171b743a1856102d9602616195b8b00f0b2426e528f812a19d4947542f8e1a5044291942e90a30f74428546f853251ba9aac5230b524d52c02c47302a21604c02880d102e20cc3c985550baa0662c02c47302a21604c028555107a1e4c9ae819910ae176c31a8b4cb00b05442c085d50ba206645a6878b0c6a0e7c42b58038fde1fc440987530f22174ac00c5272cbd174e2c0815108e62d342aa85d3033157360a885790b2e5732a6bc57d29ad5ffe21a81170a815ff62398862aff74c3cadc861eae6f1c34b9b4f4183063d02222c67908895bce14e96f2a07b035c81e541983b25062ae3c0d52b8d5f1637497c4aeab195cbaa4c6b8cca31aab9ec5bf2e79531633794c4869b080c1a657cda56e01cc02384faa4df1b84937565b8062596a5b1c30d2f992d3623985750941214633794c5041e21425a1cb4d16c6113c5a15765aeca03a40f457f58b825fd2bfcc3d307ae2a4a9ead3d522723efc0c88eaeaf630c84bd893aeafef0ff450b57f58e6e190c39257f387fa5fca0e5c5a503955fce1fd8a168c7b20dc41e888126ba18f41dc57f187a22bbabf7c20504b55fb605685a51e955fae33b9756afd31d5c92b57e781864a22bf2c3f30e515d6623897588937141c24d547986420ff4a3c57e387f62c02433c47110cd1d563aa82ecafc30e9497053af86424ebabefc28d07655f76215844a8ab3496441a8558ad7b149ca8a5587ab0e0c2295fc7150bca1a7c95f54c382a25af22acd4c30ab15d2e338974aafab177c33697d4afb708cc17c57d988961502bebc651098d5f563878697051a218aa64d4c924ad5f4e387828b0cd2218abe8d7d1032a063475457d1a252062477657cf8a262e22be6c28f05a95f2e061830d2f931a94a564637a6ba22a43f887530a4616ac39886370ab154960a8857d2a495f1eb3991faaf8b1a542da873095ff0eb41fc42c787a62bfa15cc2b9058e197abe1c75705655f0642e93a8af7f3edc0c68fecab1f0a4cac757bd87ba0a24183971cade30a341eb8095060e0ecc3ab96f0af77054452a570f8b7a1214b879308af730d6c21257b78766) (q (ReplayFast.packedGroup 6 0xfa439258978c8a1c94939981b10b20f7cbf385e30bd2310c55c83f3045e2e1c1078da91b6d61961b88d3c9ba32ae42f18c4307be17a41178dd1170d613e6ff836b1b9936de6d38db706d658f46d1581bb0ca5f9c1ef86cb083a0f3cc0d8b150e0e1894c27972bae56301ac27d7e70bc6300c3229273296a2a9c7c58b78b0370f7cbf386cb0c9a195c17d93a1ac7a1c1a42cd7e70bc6216460183df0d96619438386252742606c93983f307d22a9c5bc978f1791606e42c97e7180e5f9c42c972b8e822ffa9d0c6cb07be1c1cbf385e31806195c36c86450bca1c94603863104fa0b541af8aa727422de242cd86510b1530e365974ca96317942f4827304ad4d9ea58804b26cd37ae6f58d84a6cf193432b936729631b64c4b4e01b036249a6bccd33036a33ca50bc0370bd2179c04281050055216642c97e71b52285a658c14b2e55285e326865705f658f4714485999622d746588d79309e0fc4580831d07ce2c9c7008b670bc62d8433586df0bca2d941e786d70b061c7ca58888f10b20e7cb6994c3076a285c5ab81492a2a2d149578b4eb09f32c47008b670bc62d8433586df1af20f3c53f8b5d0b06613c58083e5164e0c8414597b6b09f32c453f8e0116ce178c5b086df16ba160cc278897272657dca6258a7873e4b02700cd7907e63802c52cb61041e29fa700c3df1bde32c47008b0131470f7cbf386cb3143193432b85e30bca1c1cc49d63d27160bea700c5e924e6178c11783df2fce3484aeb8d4306de36fc700963d8bca17a4af8c27704ad38061ef944a9af33804af88cb10db235e4b1e94252fe35fc45dd83db170d5fc61f083d3189158f65b383e116010f661ec8c492fe22eeaaf8ccb107be1b641af95f12c571914b15963d07b60f5c3928aeeac7b17a42f183df0db20d7c1158071307661f4c0d8657312629fc59383e30796623c5b38a1727862d740fc852103e658f2c49c6d90c8a509455c87253109623669c8d550c12351ac45c64d311558aebf385e507be1b641af92a906c2606c32686570c8a17a42f392730442621c16c962b0796622417e807d023e00aac44cb6707b62c9ac43d273061a6242af8d7e70bca4aa432686570bc617a40358047121a08ac18682fc9bd757c46be4dd1841e369a658ccb105be374411a8dea9ba317942f497e71ba132c665885e50bd25f9c16f825b0e3236fac15d5d300d25ad26f5c5e50bc632fc32b86d90bd25164a5c8bb915da08bcc154cb19b520c842f285e92fce0b7c12d9887079e5f7c3f7885d275237ac6618cb11b7d37ae3229273296a37aa658c5e50bc632fc1ef828d0642195436b86df0cd65edc2b98cb10ad24d44b408d4306de37ba658c5e51961621e1ef841d30cb1b2c1ef974d8e0e38462f285e3271537ae2f185e5197e2bb4bc78bb89ba3096c6df4da98d960f7c31287069a5f0fec38cca39046a2c9a1efd7e73136622432b86d90bc6191438c87251a5e37347088da9078a38a41d3962f311a36dc1b883df1aaa58c402483149b530e9cc448d2f1bd61c6470897e73136373432287250cae1b642f185e51bea36dc16a82a507be2bb45539425046a29fa697c6450e321c94bf3989b0cae178c2f4989307560e9c1168d2f2bee628c6d482d507b21ab46e84da9b0ca17a42f1822d0c8a1c94c49830d06265d341ec8da9041e27b2697c6450e321c94c4982df0bd20e9c2f183ab045a5f9cc4d8741310d1c66bf3989b3142104cc4487191a5e37346f58e2905c262465b398738e822d72697c7192fce626cc5085e30bd20eac1d3822d310e1d04c494719afce626cc5084130d961b6436886450bca1c6493994b50e4637d429c988727ea34bcafb9873060e5d32c39c5e30bca61cc6dc98911bb557de2f185e516ca189c5b04d2fafce626cc508415082662246e68deb1b4238a4afb82e11a5e2c02c50c64d0cae6282c51c64d0cae1b64a1298a188260beac4fc627196d6276c4e8d92abe7178c2f395f2b13b35f43048da0b13717942f495bab13338ac2f68daeb12f623ca6c5895928627e411a890cb127178c2f296feb123182465f560dac1a3682c47c15702b64c4abf1d7e3170d62366038b7907aa2f22c45c65705f562262f185e52855621ebf386d90bc6179465d8cb716ba2ffc5d982351b7e368c1fd820f187e52e4572588587ae0f8c624578fa98a5e3cabb588381de6206b4292aca7734ee4c3fc18302e2345ac3ec5e30bd2615ac35cdb1199e124c6d6538d99b6125471643df87b261ac5dd43d9a71a0f7c1ec8b86b0f734c467781a91aad61e613b8254a7734ee468c587784e64caa9fdc6df27f53696134826d1b4934866d58def067e3482c3ac0390cae191416c822101e201cac39cda50bda3762c38c4b1089561be6d185ed1b814e861ef93a0ac1b58346bd56ffadfe3302c36cf8b15c96156c2a81f89af319143924d2f882a36846fa8db70bc61914c3587230a7634bc0b781831af21dec674586b9982083c57758658bc61794c32586981b6596a658ccbb0aee32c2c33c1e1026961965da86271771618e6648d4909263512c30c5e30bca551ac2fc51315c961762f285e708b55d362f185e52e99616e2ca8caeb0b3178c2f482c330af09e411558558c9a195caf781d505fd58f66d0963d1b01591e0859646afcf1b2c36c83a1070a5e96b4d8706adcb039c17f569b8bc6) (ReplayFast.packedGroup 6 0x3d4365864d1c2607e40e98a66847702d40308183030e336c3bd8e2e816b35a4b0b81790169018603084f31bb102d620a8e0280c3369c030818319b5018620985e90bc653e46d680b51b8201843d18e032c6e0a84adb807f02f235a205ac23b1c5a09d499580b501c6035c6ec82f11a0102d605a989b06f6351409e8da9005e1d7c3c28db90d62376205ac27526560b7cc4d8e1306f6351413287850ee61d646ec82f11a02070405a84cb099e61747154759b136099cb228dac84cb626c709837b1a8a09d499583690c9a195c6dc963b1bb20bfc0d582671b2236b407380392591018632686570f020184c4d827506f636e41b4932b1a8a384cb1d82ff038a06ac0db8e311b2235a407396ce80c300bc6e0804300c2351409e82651bda1d643b788591c591dbe6e080611a8a04f4132802f008637b43ac876f19b6036c06c884c90b3038c070884d9b4e37623b7c1170dae54bc2a0406180c2384a11dc7051c9501860308dc10cae1b6411d884d05c234046ec846707b21024206840308260f143978a2303c238c2233c6cb0c9a1cca11dc23b1bb2119c279c6b11c59119e6e0823b1bb2193432b82fb00c21b2c2f185e50e660f643978e311af21ea43b785e72a6241bc7158d012a9603540048859033e04e211dc419082636440c28e0280c33704365864d1b9a384c5338e1306d21ea436b86d90da2179c11d806102863644b5b81d7026a38ac00f8dd1224a1824680823d01ce54f211dce1306d21ea401785e30bd237fc132935b1c66119c6db823b03fa36b401c8df504f608ac1ab94651c0613cc68080d501a238f2279c0490bca179cb238d69075e28e43048e2b09e6116a11dd55b047608dc680860905be078406584f31c554d6e6ff8e1306d21ea414196451b5a07f4aad82371a020b7c0f09685018938f666d94f91bb109961328dd09bff178c2f28dff04ca35e26ffc0cf00861d646f6c4671ba31c147194dcd8d961b641c64dbd8bca179c2a1845d1c5536e613f85e50bd2095c995837b05e20da47098d451a020704b1d4db7808609943ac4da9808601046e0837b1a89369e20c8d909af350ac7194d3f871e530a233c4671a5f57d47154d1b8f4e1f7c1cb4b9f80fa027a5b0c26306de08da57fc30329620bfa533ce310e72299639783d8909b17942f482df05ce213242cc5e50bd202bcb3782df109b096c6e047f981a6037c67d47198d965e921efcd790342068c67643d98bca17a4bf387f914ce0f641ef8b6104ae58f4037936714c90f7e1ec8a670e321fe4426981b10b20f7c32686570db208cc1b8836b0606374469e81db26650f66533981b10b20f7cbf383d90466624c6d4984e87b31fe44268dff0e320eb41ef885930360f64bf38b6129621934533865705fe2bfc20d8ded03aa0db469f4aff8e3237fc4268afe96c3299cbf398931b523732533c5e9109a178c38c822f30362164bf385e504b62d846d18a67075a0fecc5297e296c317a442685e30e3208bcc0d885907be0dac6d398450bca5f9cc4a87f93036216432b86d91a5e08d499989f7311d299e2f285e92fce096c42685e30e3208bc3fc981b10b20f7c32b86d91b76368c1b68d390092299c99995d7311e346c19f892694cf5f8c5b0820f15711c66c0d885907be5f9c36c85e50bd252e4533825b173e2c9c38c8dbb06da34e4a618db8973f2164c0d8a6707f637fcc484b6198860fec5b04a6790b21fe4426981b07be5f9c32686570bca179c6de830d2f960becb1e845b30fa21342f28bb9173e36a471e844f17492996bf38859109a36f4c0d83df30fa2e1a3fcd81b10b25f9c9d087f914ca0ff42039893164d2996bf383df10b2606c42687f92c0618946db963d0bc64e84532864d0cae288451e820f2fe64d6c50647f9afce2164426981b2742621c51e97f31b7a17945338a210bc629941ef87f8b10f178c42c981b2742299442683df2fce17941fe8407164e2e1c51c8dbd0ff3189c3fc4a6598860ff4532587d9b521fe2c22d8a516014e8642c981b07be5f9c365984506da0dc49d08dbab08b2164c0d9845080e21341ef97e70d9661f4c508b00b0fb2164c0d9845080e17a442685e30db2195c1e283e7045e4ccc1ef97e71b5236dcc52989302763552c22c5e9109a178c36c88590cae0f141f3822f2666606c1ef97e714422994506820f1b4e0db409d8d36ac57193432b95f7808e012c1814dbd8c9a195c2f292a92c5e0bea426c5e50bd25f9cc51825b07be606c42c86570bc65164c4b988906da0dac69c884d1b7236f41f8983b2bed36f6c5185e50bd25f9c12d865710b25164c0d988906d60db469c9897009221346dc962b1b7936e66dc981b10b20f7c1fd840705ca28f4c228cf8909b08346ff981b10b2178c2f2987d310e0fec6248a3918861b7c4265889b146179432b885928b2606c2f497e704b60f7c6dd8d2f311257deafb984eb1131794bf398a30bd2096c1ef8dbb0cae2164a2c981b1a5e625c6ff85e330760fc4c448decb12f21642f285e92fce628c12d83df0db2606c1b198971b760dc4a5a8d3cb12f5f9c1ef885930361b641b185e50bd2628c12d836d06d634e4a5ac103026d37fe32294b510b2606cc54989707f649cc1ef97e70bc617942f4822f3146096cbf198a51b4e0dac6d147f99bfe1fe41b695d71aa9624e32686570bc61794c4958a98c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x19142f3844b16c213122e6c6550c9a02a42e684fd0a0603d43a687748f3b15e43fa47758cae1b6499986d70caa15bc01d86cb0da2178c2f2853d27e201ac02595e92c561be43ba815111fe26dc4de862726291dd66658d710322345a2e6c5e525fd019e03085e525fe15a403380610a7219543ae864d015213f436b856f097102c60588c810afe321a25cc6cb0c9a1ccc2e240b18b0615e4641406780c214f40308a670eba12e4076803f0bc6179c6b4844b091e02c46b58d6d1a2e35c406b85cd08ca064c28a8d61104e208c41487a50eda019cb3681c71ac9019e017807500124ab404f82a1059a357c6ad82670f2e046c03340b1837a02c471b8e4101ae1e743ba88290ba25a0a058c1bd02f6349c69280d70b9a1194058879c94cf35d429e8d2d02f614e472644b98bc6179c533844b0eba35b425c8e4102f614f46934a678bca132c97684cf1ad64b5425c8e3702f614f4692477386da5a8a3aec5e30bce61c22b4c0a900c2193432a85e519221d745338d7900fe12ec27f92ed13861b2c6bc8d3f0dae1794030864d0caa02a403f84bb09fe4bb46a285692d7249cc01d8773182e2d0c63a8a1696875ae49398d2d1c72064c70798071bce02a432686570bca389417f82e5168615fc59d4c758e561b5c32a85691b4d305e7268e370a8635323b9c64d0caa02a427f86d70ad21b2c4c28c7518fa15fc6948e4d1c8235340e1887b14861e14c4787730e72387c60b903d1b53100c1ec4d7981520184365864d0caa1b5c2f28d690ad21ce46bc8da725fe140a6d3c3d9271236469c093869af334b4726819119c9270e4e18e47099e38e26b4c53900c1299e3ae8c910152018432686551a32348c27f853914cd35162f185e70972112a533cd191a4636546ce86550dae15a46cc85cd14cd34fe024810b04c9348e2f185e72be6112c6cc84b11a451d7664880610bc6179c3ae95f3089612c462e8d2f9a323664691c19119991d76030875d1a37074c2f185e7089619543228539098a340607681f899b703cc0fc475d992200fc03086550bc619142f38d191b2a035c29c95f52d02112c6cc92cf1b2634cc24784c52df2064c267813d01fa362404f8d810eba209c2eb85148ebb00bc2f185e90ef21d7408e825d04ce0cdc1168d7a992314f40304c5d83a655725b0c0f50a3d299e2c986cb0c9a4e1c50bc73907b1270e26884d51c690e164de89d10aee27ca0a7c047294101860a786550dae270c1c28e2f0ade01846c880f52d2a07e2030c0611a4606340c58e0319b660ac1f892c293870e140308d231c5a053c32686550dae1914717856f097e041420892c32ba257d468084fd2fca4e3471584cf189a160c628499f82064c4a3acc57f0af215f4632414f80c2348c0a78e330a9e1d640308d23133e14ec717499f8bc617942bc857f1972189c65a454f8c8a14ec391414f8eb2153c0308d230bc61794af498610e0a18c49c58df10e32097413e8dd91b8236b40fe814f1a020b8c42c8d452d021d3429d8d691b2205d4717485982820dbc68d8b60829f01846918a171ad2053c0a688591a8a05041b796a090b3040cc3347598eb20e14717476f896a49423acc7590ede26d42b9854f00c2348c32686550cae1914653858518b612fc26380f12ba635a40ba81811b22380c0fc841703b2384c6ec82ff1a020b945a8476f8ae6195432287590ede0244263884d8b02160c62e476f80c2348c2b987590a9e193432a86570c8a336c2c0858313863174ae984bf1ad203c40ba81811b22380c0fc841703b2384c6ec82ff1a020b945aa47598c8a15cc391454f870a38bc3ac8d690a9e05fc66d454f9c620e1471787591ad2153c32a86d70ad2018469180370bd2179c3b7804700fa59940159273020635146de87f5991a160c648476f8c9a19543b78781abea140a3b7cd011c620184691876f2bae1e0426a8d2e8f0338c41c28e2f0eb235a42a786550dae15a43228c810b065f94641476f8eb235a47188d01037a0e14717854f0caa1b5c2b48d451b7a29340f587598caa1b5c1c285691c62018469186cb0c9a0414208875919b6574c03f8049009a05b46a28503266a36f49c4899e8eb30184691841101221d6432a8645070a131c6808e2f1c62193471684ff271a17342688c4c8eb30e14717875901ea062c6c847598caa19141c2809109e7131c2904411808e285a1c2c0610a76348a19ec0e703f1018619e806109e6108a19ec76f19b603b40fc8e130ede336c19e84f31bb201846f881450d961b640cf841106d20e141c392c70eb207543ef8d691a021db406a82e52c9510463b78cdb006a13cc03081170c9a1b5c32b86d90bca17a42f3841100961d6412d82ff00fa0754a7e4411833e13cc6ec80611be2384c3b78cdb067a051408b86d91b82622c170836b056e2c3457887df06c20fcc3fa8b130e7a10423b7c06109e605dc6b481831b221d646e081911c5e063c7018dd91be21b2c32686570db2384c17d838505c20dac586873307b21cbc39e8e311626074c1f493f68eb31b2c32686570db217942f48759290207440e782ff070e096a3acc64d0cae17942f4825726565b94c2a44f380c234fc6f8433d80c237c42f185e9066e0cfc19e8dad1c060b3411742658bd2179c01a981e847709cc178932a816b178c2f4983b07e2580a030c06104763642030c0b500c2) (ReplayFast.packedGroup 6 0x5540338c75173e381c0b98d6c8c5303840aa85e900ce178ca7c8db118ea08ec6e281fd008e00d403e931301f62e7c3d086291a9210fc70c4629806a34fc4cf9622887f016c02e80cf06e2550a0aac0d302aa57d4681806100ce384468985e90bc653e467b85ed006a033c2f2843f19da1d7467c860913c64b34af78cfd06de300221fc06101a60554afa8d030852019c7088d130bd2178ca7c8cf70bda00d402f80cf009201cc1398cf90c1218a4400843e8c53017c02e88410c511d7602594b1259a57ba228c05b00be11421e6c4e730b905560aa877b00c210d402395d305bb1b5c2a0423d8dd60c841dd4155808e00d403e931300ce08ec70885e90bc653e402880cf0db21d7411e80c905be0f3416e985d0f5a03ec03086550dae17946988d371a72351cc46953b03fa10a4aa58a390ade05543d447ad80fa019c01a899f013e588a16ec06700fa033c11e80c90eba38443658d551c520b74a058a651ca508f6023803500fa4c4c07d80671c2217a42f194f90d96193426584eb09ce1eb411e873914ca38a211ec5e900ce178ca7c8e1100fa011c01a931301f6132c27584e70f5a1fe40d3823c8ff308ec03086cb0c9a195c36c85e51aba356c6b5845303fa182440487392666359451c87af07b2100caa5423d8bd2019c2f194f91c2201f40238035262603ec26584eb09ce1eb436c86cb0dae5d4c11d805d019e018421a864d0cae179439c93330ff20f6406282df14a261bc2f6989908a636ac304880914721ebc1ff823c94a3178c52b85ab14a11fe606185e900ce178ca7c8e1100fa011c01a931301f6132c27584e70f5a1b6436586d72ea607b432686570e72079499983d902621fe4402c72f1c291fe6023803500fa4c4c07d8067047617a42f194f900a21fe43978dbe8ff3018421485e50c12114c51c880502aa36ac20183ff1621055603080330bc617940fe85ed0e8a055465547ad8db21b2c36b975300ce08ec02880610066195c2f185e51b9636d46ba8e391ca607f421485ed0c12114c65588050e8a4ccc0aa8c408ebb1d740cf81a1035a545c2758d748ebb019c03e8047006a4c4c2f485e329f203eca9d875d0476016c02f80cf00c21eb406484cb09d6139c3fc8dcb1b8610a42a1845188a204b23fcc0fb00ce016c06787f92c1604ac1b7968904fe37f42a18df28ff3017c3c287fb02ea01846ba968f1ad51eb62f480670bc653e403e8047006a4c4c07d953b0eba08ec02e82df0ff21e1c0ba87af1aba356c3d691b28ff303ec033823b008e016c067812b0ff20dc41b78def04fe20ea3fccdbf06da36ec13f96888f5b00d4067837106de4b346f7475d80ce08ec02d805d019e36cc6e48d7103fa06843ae80c905be387c1b887ab8f5a04aa3aec12300b6017c03084cb09d6139c60b8e37025a10a4228c7850ff61142033c0df01c21fe46488ddf00fa019ca9d8de280cf037c64887f9008e061c0ba8d1d2ba6357a030c06700c214e429e875d00c214e429e80671a0e345c47f87051a3e1914030853925aa195426280671a36050c01785e30bca6184318871904fa4bfc6418d231a2a061cb5a8df91b66372471b82a1067e11943d54d2380c214e429e8d0700cd347e68b806701c2037c6ef4d1b80c214f468d8d271a2e018429e86b11a39346e03380610a7a14e43aec75d2bcd345e03085390a7a019caf38d15300e345c694818d1a3d345e030853900ce061c0c28e0a9a2b018429c853d1a2a019a059c4cb0165345668a8d7102de34a268ac175030e345a683ce41030e349a677ccef02ea05cc705499f8092267a677cd71031a3582675c6e32f391e7e3cf83089923037c06c8cd2990701140218dc298eb0384b1f4b619b7661946f7438984b60a121b2cd8d1af608ec6be81fd01f601f40728d190d961b5c32b86d91a6604541c68371300e550c6c48365078a1e841a0963707ae2da2033c06700c20e246798c7516c131f614192e098eb14f46918d1896c336545b086ab1b412d866ca86550bc619142f285e7089614f429c87051a32366426292ff1b0a00bc0bd819301ca59946c992cf028a355c6c482a1008a500cc03969b1af657546c08d7d01c61eaa1c4c38900c12d0e39985c891ff1aacaf04389871214e496a81f90caa191407a95a08713179497f95f90a7214f496a803b0c9a195436b86452d2a0e2426286131a0e33ac6868d0309fa05ec0588cef099a346c68746138bd2179c023807d16850e2636b86550a725a542f292ff2bf214f401d80f50eba23fc5b0941903aa011c70887050eba179497f95f90a7214f4309969b04ba09f41c44b6199d634340c88cc491ff1b2c38388ff25292d0e01586d70db207540e881148713195c32282d70db20d8c1c48d511a7a34dc69d8d151a9a3324153833f0b9e2a321c4c6cb0db20e243268739137a2d0c6f98df92a5237f25a1c6cb0c9a1ce41ec836f16c22d0c39f8c1717d12d861b781411a5a33946f38db5067e03f43be98689687173c533c73b17f926f6365864d0e72370c6e495291b9523fe2f280470096340c6898d0d19f218241c248298996168c2d748278996168c9c3482399ba1354672471d837633622e6c37b313515a638e8d8880cf01842b480671aae14e46cc817b0a7a3462033c56900ce17323bac77502f205dc66b4775998e05f468f45cd80c214e42e686550bc6)) (q (ReplayFast.packedGroup 6 0xf3621f814f0d960f34383443f9bb6035468143cd829e57bcb1e819f00c210a40a7809300b6017c0678061083a0fc4090801f0142123c21d87fd0efe04acb148b6085bb02acafa800d019e07e411d814f01261b2c36c85e50bd25a4ca0c848f070e147c26580c304b60b721e5c36f2d450b76365864d0e720f6409680fb00fa49cc20e89bd059a0b744028e3885bb017c03084292cc210ec2a187fd1c4a36d40fe843e847749cc055800d0126033c36b82dc829f02ac0068093019e1b5c0a7927304760b763bd84b504cb07e42c895152cf908ee0a7800d0473018421a86d70cae191420a841905aa58742a0414f8156024c0678061086a1b5c9569251002e007c25a85412fc20482055c00d0126033c055814f047200d430981f882ab0b74030414f815600340498035019e07e430994c302a902ae0068093029e191432a8061086a033c11d801f0156028211dc6d90bc617a4096812102aa53e420b835e829f0034049814f025a08e620c8155ac5a33ec06b8dde829f58740068093019e195c00f84150832227a006c09300ce018421a86550dae1b643228155001a365406b8cf3025a5a4c08a80ab8a7612fa006c06702aa355c080814f0126033c36b86d9001a006400f8115255a08ec11c8c7d00ce024c0a781551aae040400686d70db20454067801f255a02ac6c080d519e608ec6bd8019047209946be81fd00c20f346c984290142123c02d805f00ba37acaa187fd087508e60338061086a583411c426584ee4b8211dc01f2a76366416685688473019c04986d70caa007ca9d856f1b32178c2c1857f194502ae00f953b1b32355c04f823a801b019c6ab80930bc617a40968cf301aa01ec6c094f91c2235ec05595f5001902ae2f485e329f2018421a8e112c1a355c09683df006a19342f3804b296261dc01594f103c628dc1ed81511b12295c16496c924a1003603080671b2610a46d0805100ba00cc6be989d03fa00343a2880b0f52114c055823882ab024c0338061086a178c2f285e902aa0994096804b009a33cc06a8d8129f23844b06989d13c505560308067012605546ca877b020a0b721b2c0610ef60b7621a82dc82ab024c033805b00ba178c2f48364829f024c033805b00ba178c2f4814f02aa36541b2c0d701c633cc6c0812d082253e41b241558126033c0a796b524e6018421a86d70ef60554082854082ab019c2f28265025a012c02689f319e6627406a8e111b01053e049806700c210d42f186450bd205541e5812d19e603546c094f91c2258340a7927324a212d439143cb8dae19540498155003e54ec2b780671b32033c95692731aae5a2428083cb059a08ea1e5c0cf0126028424792ad0202019c02d805f00ba018421a8d7b07960b246c080d519e60f346c9842908761ff4b06870504ee37ac6be81fd2a8514062f18cad0af232d21e5c067047706046c4415580ce355c04986cb0cae1b646ca80d701c633cc6c0823b2cca2e7c6be92731b120f2c6c6838d06e20ebc5e3414f9aae0f7c2f181e314c504b601a85e90bce053a049c12d01b6037403380931b2a377c20c86cb025a037404980db2e9a377a049c0cf0a3e01840aa812d01b6034467d83cd1bb634ec26584eb1bce150c049966082ab11440aa445588321c1a228c4192985055609680db01a2019c0678061086a178c2f28cf31b02011c1e68e1104766274a2592cd007258344f0412d8c5233240308429025a331c07e81550a8611542808615198a070c26a84508c2b150c0308429019e505c2658451038a3362280c4550a86164c03084290d961b5c36c8ccb2ea606e42288a4f0b2e293222ac5430b260184214844d00ce3334365864d0dae1b640cf8451104633140e8861482ab33940338ccd08aa055466244f388ce172a22acce5025a019c66680d519a6033cb6784170eea332a096ccc9019e018421a86550c8a04b42a18ce508aa331406b8cdf0a7613ca096c061085233240968cdf01ae33142088ccb0202140467284cd03721142280c0d7198a11560338ccd02ab033c280412d80ce333403084291992016c02f8155198a03546698e1119d21d746728c5d1996040438e812d0f0a1fec22a860919a252c420c95ee8ebb38446748cc5089a193432a85e30bca164c26a850318f2189c63d415580ce333403084291992033c365864d0dae1b642088ccb02020554228850119ca1856ba98827142d14060ec81f882ab104466581b719b1019e02f80cf00c20364069806702aa58846628e11047633a466883cd19ba10a4304875d19921854665810103421e8422a85012c151e861e68cdd0a863394275851e8c2b01841e68cdd085210446a08cc719ca06b42a1861510f51d7606c815500ce58847088ce901a6331411d8cd1079a337430487a1008e591c3ae47a180c2178c2f280390f4227823aec15501b2019c0698cc504763344b108e1119d20f3466e86090cae1b642f28ccb0eba335c1e58a39075e33623d0c5ed199d1d763ae8037133e055406c806701a6331411d8cd12c42384467483cd19ba18240309859199e17b466586cb0c9a195c36c85e30bca336499981a5147229840f080bf0e7236a45af475d81b20554665815501b205bc6634629abea33720aac06701c2055463a8b9f008e08ec7038dc50c521d742f485e329f236c4ae98d272c6e0a8426e475d81c2) (q (ReplayFast.packedGroup 6 0x3e9201ec31b009d000e01e8073000607d402f85930422164c92089ad138a16544ed405f807a01cc00181f50472030c00a859300be094422e968d09f611ec29040a38bbe21943d893e680bf030c00a859324825acc17c82870cba0a3c14c83052d1a57143b2862527465b2c051823b00ae017c46b423baa0e269211cc59304235cf4a07852083eb07d401e80730422260c2cf89888423168c2da89a0840b149c2a041f5807a01cc2c99241133226b42ce89da8147249c48c85991229025e33c975681271d9412887050705021e31389f680bf23c42cf88de80af53141e897a2800700f403985932482000c02b88c500be12142c9923f116e1cf445f405f9156168c45b4057807a01cc2c9924100ae276c2d089ac80af00f403985b90b4e2682001c593248200f40398057000616cc2d689ac80af164c92089c5116616e44ce405587ea0a3c33f9630809f0c7c700403d8b264904023804d009e00f44cd8053251100f62c99241009e012c0238049007a015446240538096011c32e86510605013e02580470092164c027805300ab0be41c1841903d1014e02988b10b6a22b2029c5b90b762612027c04d0096011c2c986a500c60c0a01ec5b7135d000e46288b30b5622ba000c043007e54e48278f2b010e00040018e8f009e00f433c92dd000a411484b805120b60a9c47380930bda423c257908680a303a4bba403d807e3caca9c805104ca00f402780031d1e0004043803f1e56010c82782770bee17e4843904509262354153905b01d20c6201ec043209e00f4a9c404f810e1a0401f8f2b2a72013c028d537211d013ea9c8043209e013c04340038002021c01f8f2b0086413ca9c961b09ce423c001804f8cf600f6132800584ee5512001c03f2cca3caa000c03f1e5600041028e8e80030004150805f009e0da401f8f2b0086413c178905b010e00140298057054e4114adc92dd066e0d5c2f585fd20ce421c96387e1012a10f2000c05f010e00fc79580011d1e039403e82d103ea028a000c05f009e0da401f8f2b0086413c178905b05be021c001800100a2014c02a83090f921f1c3f187a50ece025c01e8f9d030640e420a9067258e53b419b9045059e56e201ec043209e013c122803f1e5600f401b82111076423a108c4950926424c29f908680bf010c827804f048a094401f8f2b20e65b0c02f903904223a3c0c7817d1f3a4094082808503a20592108c03f1e560816b4981f58086413c01f8f2b05e2416c043864b0c86354c6a884a90d62423a02fc087007e3cac0c4818d1d1e424c25e9692809f00fc7958043209e0bc4043864b040a4aa411c804f05a6039403e889e809f08e401f8f2b20fa021c1688e8f009e093c0fa9039033e0694812808500be0f9c0b2404f8472021c1688e8f0cfe1a041508043209e08149549045007e3cac178905b05be1924027800100a2014c02b805505ba40e41f884150612084483387c7067e1d9c7ce965d0b020484961852b04750b7611c808705a23a3c1508043209e08149549045007e3cac178905b05be013c028805300ae084419b8171030640949618f9c83eb08e4150803f1e56010c82782f120b60b7c028805300aa093c81c879f03e9093e11c808705a23a3c33f86810542010c82782052552411401f8f2b05e2416c16f8649009e0144029805707e210541089067067e3e749618121204a14ac0bf823b8ae2164484942398086413c10292a9208a00fc79582f120b608e415396651d1d08e6043864304721cdc47942398e7e2382102d5390086413c30b9097007e3cac17880ab8d5a416a043c03f1e56010c82795391aa6354404380eb211e02ac17a82f7017a197c2308264815700fc795808701d6423c0388043209e54e405582dd04b102ae102803f1e56021c0388043209e54e46a98d5109ea093c12a80ab25bd081601f8f2b010e03ac84780710086413ca9c820505ba0952043c03f1e56010c82795391aa608e404384e7211e08ec16ec61704cb425c049c0930d5e416a11dd5390086413c11c8d53007e3cac0438d5109ea081412a825b04ee4e62043c0c90046021c04492df08b508e601f8f2b0086413ca9c8d531aa20bd417b84f50cbe02aca9c414f82ae0ccca6c40ab885e1162049c03f1e56010c82795391aa63544074827305e20c64055809325ae010c827803f1e560bc46a88d532a7202ac30c906d09ce1aac84740ab8086413c01f8f2b05e209cc07483192a721a04355908f09ce1472049c2f109ea593430c906c80cf0b8c184405f830605c47ce81052049017603896092559016e29a86dc801b019c0068d33019e1b2c326805d00be33b40fc81d900b5017e00680d51c2234ea02ec067001a34cc02e8d4901c634ec365845480bb019c0068d330126033c36b805d0ef612d4a77927304c90176365870700ce0034699809304721064b328d3b01aa33b202dcd510e720f643978d42801b053c055809300b6017c02e80cf00c210d436b800d255a5994928801f091e12d411d854102420cdcafa843f085210ea11dc14f298500360a78093006a018421a86d70db2178c2f4823b0a820034a7c82c9062a0d7c00c8120801b018421a823b0dae1504067800d03f2053c055809300b6017c02e86d92bea0b7421f8429079a03ec090833707e20d7cc3a961f091e10ee21d88010fce0e646e780d519f9) (ReplayFast.packedGroup 6 0xe41e782d307ae23ba30ad3a3001d0056007803b002a000c036806f0631126614483d72e3a1d5c9d74015a8ea005222dc097002b00440018909001e0054182830711de10fe1f89724802b003c001806d006e00e40378015063201561d39814802b004400793a3087a27f44f3806f055a004449f806f0006004c1298909087a27f4b9389f10c4e08d48bf400f80aa000c007801511f9003e0078741002a01544ba4015893210fa007c629002a10fc9b2845b002601bc001825500aa003c03680c9002226544be89f1012e279c31886271356113c8ce8f8305ce48822dac3d5297e17e43f786ad2f811266314806d006a00eca00851f2939015602a8629002226543a0898880ab01541a1c003002224243a08902855b4d943184055887e0154a1c40a389aa472a02ac5090b2601b4001806f00aa0c6434c84710c52123c28e803900761c7439c874f05121d746f0914b1bba566444b91c5055a00e40368629091e14748a58615006e3f6c1a18ddd1bc2004401d8499092e028c92788750e3e16d23aec03905ca0a9c8b1474f802223bc3a088de8e7300d476782e51dd51c76036800300de015418c869908e218a4247851d001e032430a8011006e00d401c803b1efe398c7a78f110e3a3d8c26c8499054e0d041a1881b295223ba02ac69908e201b4314848f0a3a003c00180c90c2a004401b8035007200ec28480551a123dfc7318f4f1e22341438e849906820d0c7b887390b26136440d874f249e1c7c14683e712c91ce6a1c843e80ab14240368629091e147421f80110006004c00a806f015a1d74a29825508b61da402a89f10e7224fa3aec0110eba22fc3a088b68ebb01b4314848f0a3a10fc00885c100aa27544d589c1282220e440f9365280e27c202ac0150c52116421f806d00de1d044d0805526ca4dac4e78631089e189c9194739846a466c26a91a08e3b00d401d8f7f092e398a21fc011087a10fa33fc65d0985190618396d88c5310f4a108011087d18660d781c12055185600889230e822462309d577041e629a11dc6f30c25004611d86f30022184e9b0872480230fcc00845fd830605bc74945f9851a4e9a008c23b0de62234bf587110022004c03793650e6618c4321864d27321c8c19a953488a7000c146828b118d08ee21e823b08a6249a11dc43d047627142c7898113b626b4a0888390f6e5fac4f58003121649cc4788289041e0f7492b45f78e1a19022bbc3d7041e5fa4abb443d80061cfc4818577087917c67eb8ecb0306441a2dac6b313ce189430145778b6a114c2bb45bb86425bc22dac00300da01bc93983188aef1cfc2da85770e7e237a2dad7eb00da00d401c803b060e272448c820f1d6245242c7852112ea124c8a5457787ea5c922b4c495238914fe1a0833f1dad140601b8039079e4f1c9b644f5806e00e41f29270868b0c7421d4087874e1c1a02ac039007651ca001c0870e76021c001805508a61cfc48c4055887a021a001c087000608ec21e400380aa021c21e8087000600d401c858f09ea177c371820f068a24cc4978939126a1ba4ac6942f07d20c7c4964345810e0d1428085230e7e26ca280c73f13410d1618e80870dd613d4337820f0dc6177c2c783dd0022000c09b872b0e1601b401c806f0876211c3f688370f9e4b04bd983450dea0e3c95393bb07d225644a38831129d13d6bf580870e7e272202ac0550006021c47788df119a235cbf5858f0476114c37588e511a6236c46585df0dc60c74a174055810e015421ec73b08791186371942e88ab0db47414453806e00e42294003810e000c39d845480074e8c037806d0006021cbf5858f04761cfc4e489a1123225d44d9852308e601549cc88df0c4a15f4a6295830aa11156043843d8e7e275219cc76504a21c14a8742f785fe4bd417c423b8a4e00dc01d82f6810f4a8c043803b006e149c2a0858b087d021e951806d00de276c04389ed2fd61d044fe4087a54611544c089c513b6144c333806d0a4226b4a088839272620dc21e93a3124e08ec291870d002a17ac37180870be25314478828f067260a49214339806e01bc4fb86312e520ce48064455a546163c21fc9fd0e82276a21ed2a3138a250421e843f1301017e02f84c6887f4a8c01c925f13d6177c4d686f113b61654291870d0b1e27f42bb86df0cd649bc493939529160c6c4b594a3302510f695189c5007600dc4d689db28221d4c44c8837091e250437885230e1a00e421e8927087e15042c8845387e64f1a21fd2a3138a1c344d6852312821bc44ed9411106e1d4c44c843d124e1b6c9ca443d863a608c4fe97eb13d610ee2ef937a879b083cac6423b802204d495188c3135a0f64009801500de08ec36486cf0d9a59ec37a86f72a8227dc12b89410252276c461806d03f207cc81d90290c1240ca11dd2a3079a17244ed88c300da07e40f9823a879b4a8c4ed8011007600dc09a88c3135a0f6403680350072149c2a081f903e608ec2af93f302522504ab383a12996249c4b5814b213a3e7c19f909884774a8c01b89ad1186276c2d08011026a00e411d89412ace0e849e9892685ef162c2a042f5837a06d481c42dd9e9606e478c42cf8db61502132c6cd0a81093e85094e3206108ee2d095928473573c2a942119f7a5d3c85241f58d020b5a043c6250eca021a02fc47b0a3d013e7398fb502e2)))) (q (q (ReplayFast.packedGroup 6 0x17d61e7802d006200bc93983f307d2163c45d87232866192433085f511920a2c15a87b50f72200c3c88815033606740a4815111b2233cb52897091b300cc48b9253138d233e019802d11c523264a289570be6257245dc3cf006600b42c588bb12a62514467895708e619d4a6b880d106621bc4a648bb805a00cc01788bb1226244446481510cea066c99394d691770c7c0168031005e25e445d88d892f300b40188033005e25e43c6928f033605444b8497985160c7c018802f0fa20d244d689b112e2495c3dc88150aad247e14582b491d3583c1dc45f38be656042abc02d0066155a471c5db093919ae01880330cd6266246dc07f02c922ee0a889ad2e8117ce33185f28fa703bc18c46338812236a2bdc02d006611cc2bd84a287ab00c401783d52f3d17d6018802f1192238c46786e3063e1f4c1fb45f3806200cc31385f287df27341f7873f13e90fbe1f789bb133e27bc0168033005e27342fa83cf0b1a1bcc4bc93090b02263c283849d102e1e4c0ce81f32c4e22ea2fac3ef1376267ca1889ee8aaf144c24e43ef933e27bc1f7857d0b1e25e21fbc03100661b8c2fa43ef933e27bc1f783f7147222344fa873f13990fde4cf89ef07ae0f4c47483f7123d0fbe016802f134e18d431983ef147205440cd878b10660e7c2ab89af8d8a0ee21f7c9a707de23a44cf89ef0cde50144ef43ef934e19844cf83ef13dd26b635d86b9005a00bc0a8819b2c0a1e2a4d3c02d006626b44bc84730946203441989cd2822269a4d6c99f0b1e27ba4d5c02d006600bc224925f1dea400c166835d267e2696012812093435db4398499f8e8227324cec02d00665c6a4ccc6df0be926560db814106da2334b4e92c6907704140ef8164903b1bb422786910b5211dc291881d09ad1d663ac884d194d000e001883a9313000c9b349838006623a4c0c0032ea125f6001959a90bf000c42f497580065f324b5c0032b392596001973292bf000c943495980065b8a297c0030a5d253e0019754928f000c931494180064c8249fc0032bfd24e60019488926b000c966493380065a42497c0032bb524b600195de924f000caca49238006518a48cc0032ad52456001931e9217000ca8849098006504a18ac0030629240e00193d691ff000c9b948fd8006491a47dc003266123ce001931c91e3000c99b48ef80064c4a475c0032479239e00192c891cb000c95b402b800600aa039c00300e5238638b871502d1237e34b88708ad3237c2b491cf0926471a2b4c4970ad1237e7688ecf09223b3246dc23511a50a9615582a51cb1235e15582a51d711dae3b5839891ab1b7c9a648d3a60e4c5cbe248d180064d7a466c1410255232e1f0945a90f71a3443d48c7880e4d3a033c0d500cd15de145857690b3098c42c43bb8dd20eea438c6e910e121463718850918b19bc67545018a121402461c71728dd015e1458056917f141447f484d8af22132414c72b105103e618980f8916f11ecb0344ef8d4a13ba459c3fb2f610ab619282ac80a30bc4028425f84be46ca458c6fb2acd15662de8558915f1a2461d48ad81a26032000c04100010916188824505f122ae387971e90f719a4ac248658e1249ba42dc2672cb5211e384974a908300ccb3c482780060a049b9482386ba6022405c2c509b9202613c841c900b052c25248018e76275a3fed2e300b51fee3a08a008ff3190c32484fc8fef06bc0e090348f9b09843e680668fc711fc99e47cfa116133c84747cb835e06ac79547bd8bb2175c89a47ada8224f64a0347a9acae0de409c47a180c233642498e188f3f17142e581df26891e1600192948ef7132c41485af0b2e296a3bac0032d4d0dee1bd82750b9a1dd412b86f52ab11dd61bd8025026d1d960a2833f07211d7613382e123651d6e01680dd0eb50e8e1d1950e881f04ac3fb840e8e9f0a24183886b0f7a5c7239cc07f0abe059a38ec85b09ad18a61c194b3070d185606186a5273d17ae017802d1cd51406238868b09ad13d6b4e812e88b70b94171919488a73d947ac82e11ef510fe2c28581197910f618694ad05f24bcc3e542b18cd20a2418382b085b7008c013816c855b0fac1af4097a9f64a6cae3406f8d020a5404d82d680db297c51683ff146901562898509183500f60018073259a0a04383403b800603dcb4892cd0e0d00e609b802708b900de1b6963a806b488c77684932431005614597c3275d004ea77970508410046019849308d250d2007c6430ca60b6a001c015001e4e8c00880130dbe19ac21e8003006e00e41d3939506ce0c6c36d83cf07e2114c01d8035121500ee00783a7272a1b3c00985eb00de0d0a01ad3c5277e5eda00ac00f002a10f44b586f3074e1c1c00a843d12d6004c2f5806f0559004e00a800f000601b401a8013007200ec037803d11f6257c9d180970c0651d4129892d128e234418c83070c5628e404a82351d7d00f6007803700720154007843d00da00e401d806f007a18144f686f3074e0d0e1568706807b00f4472800f2746233419080390076180c312801500221c2400185010c5623aa01ec343001e10f49d183a727fe00f44f593c5012e5bc44c0401589ea003a008c00f09ea0054008845b12fa000c4848965051a185449f8629275e1fbc3db843f11de5c740088015087e23bc0018307121110fe21f800e8c5300444b28015006a) (ReplayFast.packedGroup 6 0x2b9a446c28d08060eda425c48913011f26395808115d21d0456f47618b7e25aa2baccb70c4a02049398c3f15ca0a2c18f83d10cde083ca6288c510960ad642a839f0f760ee40bb82b48697020461f83d1063e0a2c34385e10cd20d2c40185f71952162ca198cb707db189ca62434b8e1e1fb43b083b908de11cc0a48ca90a4e162c2b7408187da15d4446808116f224a41ec83e9069515d61f4888d01020fb42ba93c3172515d644683ed01022ecc3e48bab0aea0fa494b8bb50cda11cc386892906d2144c9398a930e4a190c93b95b10d9e21f404a830309422c0444a88a7101a0a24b668bb8921f2ecc2898bab0aea2ed433684731442166c0a6809525fa1552483c33302ae0f1a040c3e9252e020247ccbd90a262ffa47ad20d20160d048b648bdb0be2b123c7cfb7031239d2040c8f9111a49cc1f487250c9656243c78aa7041e4f0c5ec83372b6208bc040958c8f1f23e41f487250c96562432193c324e61f24446831d0f1e23d45628ae50a2656c41e283030d9e29fc44a887d117a1e140fb95a50842229c576938b046a189c8d148bd871e1b3c506840726b2229c576478f87d21c9432595892b620f1436787c906061e3c44ac90704a51e3e19b83e90e4a192c1e2833324e656c411788f92b121e3a43ec87d08391e3e107813707ba44fa181c3e90e4a192c1e283330d9e4c8c321890f0f1e0bec181804711291e3e1f487250c960f14367804b0f1e241c925478f87d21c9432583c50d9e22f444a878f0f09243e392864b0c864f240b38085112a0bfa47fc6f527265314a4688ff120f09d4480c2770e0d23fead8825291f30fa49e1888d18da49cc57587c9195e1c943308cb70a2602545a6880d1066504464e47c987d250c21a1c6f306851e963188706850709f414183628f2f0ffc61e43578b3e16ac653421d86ae08a2057c2910439002606a87c90f8a1e943b68797001202ba47bd7e307fe102457948ed84fe09ec16948e38f060d7c193825291bb59cc8d3475f805a036c3af48d98af24fb2455c5e1089e4a623d5c6490ca212acb3996ae8a3b125428e92248b1b1a1435186a115fa2e6c3d58ba90de6589c5d78a1d0e8216940568bb70b1a49cc5c88a8f269653749f147ab8d422e6c23b8685175e1d045db9273151e57340a88839107a4d74455478386460d7a003c2610f061dc4057800700121eaa467c40329c9232620e827906bd22f637a8707083e18b447f841c91771bd43158706916b0544a3848a78e0a187a40bd29724e61c441d387070a6214ec40b86dc912b0c4c3c2887d8e0e209c20f481786ce0c9cc1d474b82a2229c3f883b50d8a1d2a3eac1f708451e3e0fb84208f1b1a3cc20474b84720edc35f98488d8f02ec0fb81e88cd709c4ba1460d8e8249cc6504609aac213e212fc0430e96097a24ec09510261edca64849c8beb50440a893da8be7025433a8c9b192630b42898151063e0a2c5a683b9073e20322bdc1f700e5155e9398ad50516163c9808c591936324c33a809502a2600c1dc4537a5fe13f2251c70d2ff90fde23e843287df23c421943d5a92650021a5d59112464cea0cdc3ef0bea0f3c1a583e707ca066c4e983f707aa24f21fbc71700660184018802f07421bdc19588792b720e1caeb8fc70a6e3f121eac8ed00621cfc4fd92a32802241c35082b1046a264c3da930d260e26a20cdc6650e8200b4018802f122e23743709491112e225444c87b70fa21e4415a834903360a1c18d814926650d2e1f785f5079e00c401784a30aae1a041f883f707aa243c3708665286e225c44a939310ba1f4433583490696257418d86bf063a0e3ca04892b0c4a543c343973a87ab0fbc2fa84a30aae1a041f883f7079e15ec0a481510be60f543e888950bf71994a1b45f3a68a244a2bdc02d005e066c3c687930fa2226c1ea89170af617cc35d86650e3d15ee14688f70e7a4a8c49243f7879e00b4018802f12c6248418f857b033617cc3c7878d0c6a4e4c3e883f7069227944d689bf0b1226aa2bdc14913520c7c2f086ed0af64d144df45f3805a00bcbcc457b8e1e00b40178151135a148c0cd87910d8d155e2fa83cf07f20e9c2ab89d312c623b4145802d006200bc34386690e7e0ad44fd87b90f764a8c379879110fa241c383819d060e18942ed86b28aaf17ec2ab828b0512255c47c92a30e7a25a22abc673074e00b401882b50f6a1ec43db930d073e225c38f86b50d7615ec1d9855725461bcc39987070d0a189430682331fee1d0448083fb126d155e39d874113b1128e1f785f5079e17cc1f888bb0aae128c2fdc74111b9128e2bd8671005a00c4251891e8af71d044ab44a38ce200b401987b10f721edc1cf8815112e15ec4ce84a30e3e18fc35d85fb12ae26c44c396c1077222d40a496bc8bf700cc0168815093a1e4401785db29e9155e016803113a6258c476828b0cce155c99282b48be70fbc2fa83cf117617ec2f985910e82155c016802f101a205c40c8793033a066c0f98149117a26a4b5e940713250f5637083d48bf7274c48b87d512ad17ce1f785f511760fe42fd85f3119117ee1f7802d0cf617ec2ff860127324aa41668ec71e06182497f8ef88bf719ec018862f0bf6587c16686052bd645ac2ed966321f117ee016803100663aec2fd8ef4919325744f2891d0fab1b84c1187d507a922ee4b9874112f5)) (q (ReplayFast.packedGroup 6 0x245a4e0c033006200b475b49b3936630fc5ff83fb16b926ce4d98b1f08122f0a4d9c40307fe2c324d6c9ad241a175488d49ad8ba2176c88f4961913a25824d4c81d179210345114961929223145788a6d041e2c3a4a4cb271426102c58148ff91fe2314593840b142523fe5788a6d07a22c0a462c3ff2fed227640e886b0812101c51e486b97921cfc5e1481d88060fec2008a328f331bd4ba4878487db0fb41b9c1cb07fe0dcc0e5833705d649cc37b83a1273218943e0866912c20ad614583d1041e4b04a6282b511890fb619b81cb05d649cc1f684090f320f3c1f48bbd0dee0e849cc86251f1626ca3ccc81d12922ef437b8798903b531c1b943ed87da1cfc5974799874221f21f6c30311390bae93982eb155221ac04083e9081610245038a710792057c18142eba4e62b041758ac524e61cfc56042eb85d62a5c9519365280229c456186a108022aec503850d2e7e2afc40e8abc85d70ffc1fd89a8839749cc0e588a124b20bacabb8ac1063e0fb493992592aee5b4cb988a07157e5fd43cc43ed879e5f7c53892a30f310bae0e588a527260cdc93982eb06360c7443583ed177a1bdc1d089c127310fb69c983e9298e509439292970c862f4c47f83ed17a921ae9398aa9298e2a5a175d27305d626b456042eb839622949c9833724e621ac17583a12732531c4e0c625298a26ce60887c18bc626f2175c2eb0f82318c4d58a388f83072c452939307da1f0404083e9252e258639f8c608f83072c45287c1181e2ef4ba2873f05d121ae379886b182a227639f8c0e90d71b3c93b42eba89a0bac63089ab18210bae37a81cb11461f6445287c1272622744d794c5079e189439293990e0e190c1c7861f046621ac17482eb06e71cfc5e842eb8dd60dca174c081182a4a8c58b41cb83960ba41758081136625849b28c1492c349cc19b869d12c21bd418f83d12aee0e7c4d7936518d926ce17582e913820c7c4d949c18102508460a49b385d60ba44d9942118e126ce0e589b305d60ba4a1089c507a231b44e08c58938b189cbc749c18cee50cc2b9930118be05444dfc5950473148c11c49bda86619dc38887070a6214e4aa0933f040618124d9c2eb05d2508463342eb85d2072c93982eb063e0f44abb87ef073e1cfc33486891366318c2f0878d2fa611bc2c9923f1377316c2d58c5493670cdc37a869d283e258463049af8cde507a4b0c6f512c10bae39f81cb066e49cc60783e9252e31841079277066208bc1ee915a85d3072c1748c4d05d65f1462a42eb8cd202046338c0f25461bcc18f83d1051655dc59787ef0fe20e7c18387c10ea6507c1758c61148250ccb13857318aa4d5462d42e98a32072c4d7831f07a255dc3f7839f0f6e0ba4334873f18a64a8c3798b29283e0ac4627820d136319dca1985390c090ba60e58519135e1cfc286868b0cd255dc3f7884f10ba0e7c1e8831f05d21bdc9cc941f0c4a1acc18389b125462cac9b28893166526c63128c5918da224c3158c7085d319a4abb87ef0f6e0e7c14583d1063e1c3c93982e918b226cc63886f51362507c59b8c6d056218acc0849b390ba4abcb9c8c6d08ee19dc9808c5e93630cdc34f86f5283e31b44b0c62b2ff50ba6286868b2aee1fbc42e92a305d22cac4b09365166525869578893166218944b042e98cd255dc3f7884f10ba1f043db828b07a20c1c43582b10c821acc119820d0c4a5c9c9878c6905d22f4a4d7c9af0e7e020460a850d18164d9422f8a39089e48724d7c9ab1811072e9398ac1039626b655489ab8e7e02020e5c31f07a6072a4d4cac5254629c20e5d27313522aec0e587998e7e2b120e5d27325461bcc53897df0fe21d4c3cc95cd157e589c503814b03e6072a4d4c73f28422b123f9cb99172e2e542ca815108e61fca2e9c7530f22174a4d3cabb1586224c55e499f84d21fa24cec0ff01fa407a4ccc5a50b4231fa4c9c98f1496297c2ce8a52931f57642d385a30b3e290a4aed38912b9261e89685ed2245260688890f7067e3eda4bdc02700520cd2414c8290b32169c52247cd88c61f324bcc6eb24f125ce8ac81451f9125c60a990a712d340940d48f3a92c7486c91685ed22cd25766c893831951255e895895383063bba2e9c0950cea174a4a6c28b0cea17da4a2c4730aa2148c5568c2916fe56a458d493d977a0c745bd492b97920c745c34925a2ce465c8f1907d10b307f442c4921863a2a5248fcaab16fa531460e491d95e6103450d4917954e0fec53f491388060ffc5364911863e17d246cc7850845229ea6293ab24ad222e3259322906b15e441a88d9105a11cc1e98a84905b496441a815111b2154c31f89ae8faf0e0c049957a8f93612c7f647bf9fee4b749c845458c7e1542176c489091600aa0e6c1cd15d61cfc56f41cd839a4a8c53d41cd85da2a84a1c8545039a229a38ec23327f907361768aa11412101ca1c86ef046a2b4c09481cd159216f456c87c915660a34190888b0fae521a0e6c693015a113c0e68ade8a8b164c2e085c315a62b6456488a70de208d42278545260d0e761ce870685db0bb43e48ab285db1bec399864d28721c4c1d082ed04660e0c9cc83432cfe0a0441642ed8df61ccc3508ac90d0a4d9457394b714f650e42c982ed1412589c56f8ad315b21434227930708ee1c72176c28d080202b417687bf261a4c1c56948a7a6ca) (q (ReplayFast.packedGroup 6 0x204c3db94c509421abc157488b84060c0c00987250cc21c9c2b983d12aee1fbc40987b7051611cc04a971d0d62128211dc7270ae6004c101830308e608ec44588b50e9705441e996ef0e9522d62d5859924e62b42445c23b24e627da11dd2730e4a190c11d9401157108ee93980810e5a004c11d97f902a24332101c72d0e4a190c939820311165004549488b8e5a49cc39f8a8c84071cb410183030e5a004c39286610c861c9c2b99297111626ac50e851308e60254250880d073e22d4a008b86943b11cc3868bad17662e0c2ef92a3012a0f5c43d8afa93571a2439f8bad141e2e0a445c08111161c92181c0810e5a004c9e1830303962e3c52b8a1d13562dea50ec15107ae43324fec3dd041e3f0c85495ab02de53bc87a43038e5a004c9e181cb1719020604081490e5a004c39385730606290c4fe823b176527f63448871174527d65498817174a0f362918c2a8607020439682038e4a190c5d3873f28022eaa040c7250c8602042c98737148649cc9e196ed002619241018a63271228844fe89f503a2293450e8935083d080e9e18013039502061018a4324e61c9c9e196ed0292004c2b992970396298c2398555107a4d741e69577060630e40408c94879b2b44b988ab10103020434488708607004c9e183cd0395080e396929724e608bc010802504060c0a531cad707ba025476f4a61840608ba521c73f1485184e18f83d10c25290e040801327861c9c29d92732dda1c94324864302d20b6c530873714864e0c4fe8a6294cb513c0b64a6393de27d427c80bb143a59ec01e4a6183a61e3a52dc1cb1711295e39680132786294e93981cb15092946346868b0d0e2d02527c73f15ad29364fa80e9084129160c781891f7d290e7fe9201031e3bba51bc5ab15a128860b489d30b66020250ec1d1084127f63248643008e0134281487d90fa16642cf8ba090fb2e9c2d58ba2902f2ecc5d58595174916ce2d9976714a916ce2d9977e8f932d5c62f8add17ee0c1c24c478f8f1e3aa488b818f1f6d1e3e3e481850f1d1d5e2848b3c8e5b1c943228727074e205c3679274860749dc0b642a58b8a07643fc422b8d1e2532009c7250c8a1c9c1158013074e55bc40b40138e4e0a9443e858b0eae004c39f8b7307fe10245c1830315f5004e3ab872d0e4e162c152887d252e49cc4fe801307fe285e39f8a1397e22fe454f8a0f8bbe2532009c9fd0eae1c9c2c582a510fa08ac9e1927300264a5c50783030e7e30e41e68ab0941f1cfc507958d041e2fe42048b58941f2a7c2048a7893fb1d5c393858b054a21f4392864b27860dcc1f6831b078a24f21b9c31f06e51d5e393858b054a21f418287250c86500494b93c324e602044ef89fd05d6305462f8bd918da05441eb828b27ce1d5c42b49fda4e64f0c392864328020a9443e87270b1602044ef822b00264a5c4fe81cd15ba2ae45728aa70bbe1b8c18f8ad514131bc4a1749fd87ba563404a820f196e310c65798051805277e5d98b93170e2eac5498b792ff20254c0249cf93be14245e849c78a122b1a4e2cee51fe6060c88f406d80da10144e7487da4e61bdc1d09399138e21f41408069063123de435840b0e7e01b247ac6cf0789235e2f681cc913b2c842048bc490a323dc5b442a5a78627bc15247998b162572152c7250c861074210889d03ee0e8446b81d12b86239c3cc81d3039e4b0c152838f0456500494b927311ea02045c38c43157224ac51c862710a123d6397873f13fa23d457d840916e522763928643280208ac210841d07420a9446b889d2b62020409c92c3075607e407395c3138a094c5078a0911eb1cbc47a86b123720d047ef4a0f8e4e28362af85c894131cbc4fecf51229e3f248a1904505ca0dc407e813d0382103a46bc2a5083a0e84210822b278649cc39286432802192c94b9323113a192c99180130c8650044fe88d7170e30541e68c4291af10843259323083a0e8432194010e5e281cae189eb03b201548af88d723a1281e39f89b280ab0154607850d181127f655c89f78e7e2ac244ec1f901ce570c44e89489013202435886ad21d9202685e86ab21850a96393858b27861074210822b24e6004c39286430c92202415289f5008e039c3c249f589fe27bead28520854b0eb420e83a10842190ca0085c903ae07640fb95c3122626cc47389ef054a3d74829917305ce0dc44f842a5854a0b944f8913f054e3b024f8c73f162927be1eb8912854b0a947a682a71cbd27ae06195c290130eb420e83a10842004c321940112ba171440489eb03f127b635691d093d70eac3c296892d0a23fe0b6959e90130eb40fb80e7103a570c48988ff22bd08ae94b9273045608c41d5880884574a5c9398727074e107413c822b040649d24f3c9e517ca314c5668c8506420a2c1eb85f493cb0ffc5f08bcb17ba2a644f1c5df0d1225361eb894c93c327845ed83ff18fd27864f086950d22327a4f0c70f13c60ffc64e8c5913c22b524f1c70f179a2fac54d89e18516219a4efcbdf07fe32224edc73f1829276639f8c2c93ab0fb460a49cf939e2ffa4e9c9d30b4e16842cd8c9293a7274c52d859514a5274e2cf85991499273e1fe8c3e939b46848f8916d10b2423a4e4c64b0c8657da4e3d2970dee0e849cc887d00921f5a4e2c9c515e2103450c49c58812102c507491794de102454a49139226) (ReplayFast.packedGroup 6 0xfa41e78711026e075c0ea80392aae0be427d83d90f4261ac344895d1442279c564889d041e245a152d2730b1e004c52694ef082e1c141f9801d07d21c441b9854f0dfe0a943e08631026e01c4aab8521114d0a962c794ef0e221bfc3e086312afe0944035807104ee520429086e70e461504321864b0db614ac29482fb27ea26cc30982a50a3a082c243802a8a3b257428e8eee8dcf163c37f87c10c6201c4290948104ee0944abf94ef0ae6184c17c80c30f32273c4fa46138dce08ac4d9876910fa5714bca874b0c26541c64a46e78dd61b9c3748bec914f624c453454f80260fcc2a781210a56041c3889540949b1c1400983f324e6108c37f8920943b16cc47b8250937b078c0f280c30b89248614094c3137a18c2453c9b30f4121de6068c2512aa306240acbf317ce22ac5ee47b980260fcc5c68b2d179e0fec0e5449f8a2630aa115c22b0aea2a041908a8284571b0c40a849f0f720c845b88b7504562de23dcc7b9170520561bd831f0f731cfc49547b38bea3272380c15127b654922f7d52515ad15d618f8920893f2dac1908b7a885b2e3c50e8ba686f70c7c1bd42518aea2eca101c6bf079e0c7c1908af116f249e45b84057a1ae43642498e98803b163c00983f307d21c445268533003a0e8438088a6803b004c939858f149a112c01180a5085a14ccbee83f3086a018431283e9079e1c4455f801d0b164c04b5f856f0c86198494296950292108c182938b0dea188c45386dd04a2506c18d80570f66080c04a82892e3a1ed43d887b910060e7c40a83b900aa127c48f4203839a22bc4e386b310ee200c2f786e304062a324e3c513138d1ece56c887710ea200c92c87b315be2b9cb8e925305162c82573ca7f0e7e29e256fcaf328ce29aa56cc62515be2b645804adf8c4a22bc56c86b30a2615d256cc6890e7e1d5c3594057a79e004c1f983e905d62b6402b89db97262dec2018af480af015c4ed8c0e95b3304463684031661276e02b89da803b004c2c78a4d089614cc1f9843500c20fa4388801d12f65502561c04900260fcc5618ad3166e215457a4ad387f6100c5ec4ac380260fa45618b169593244c14589f107fe0c845a785f516ad279e9398ac307f6100c4f385e118092b0e00983f307d20f3c9398851157a2b0c7c58c4295873e2c44e4abd922e2ae24f3c3fb0806244c4a68bf693c30b7c17c80a903b2030c4e6805513c2141c4f349cf93660b7c17c81d90186273451080550aea0ffc4e749f585be0be40ec89248103144c4fa404980260fcc0e5808106e5007655e801307d2163c526844b05b62afc93980490a721c8c29e844b0046029400e97dd07061f5c13b950d25ee214c3fc85c513ed2afe29c93ff0e452af62c994390b26163c526842d2fba257430486430a721c8a2abc73f2602004c1f983e9102e155c5594abb860e17e2559cc2d0b2a30da2abd3010b1e004c1e79273063e1f242ca855695535bac4ba4aa182ee05c47db4a8f97a20fec5974a89953e0fec53c4a85851619d4b3484a319011cb639681e30176171247bc5c914c6437403688f68ed326cc344876894f7163c1b9944d00260fcc9398bb315ca0d2c65d47698ed22b9465d8ca9187e29c62f0894c8ed31cc445287b70ed22e0c55897bd163d1da639888a124b20f3c538876916e529c618f95770e950dce00983f307d22e3c6338373181d29be074807294db0dbc1804a658e862992024c43500c21c440248a4294c7295cbdd8a3494af052c0a68c2e8b67274c2d98a5f193616b46544a43aabe04d2024c43500c2163c388804903ae2934bee8a430dee4e6c29c82bd27161c8c1bf86430c4501262c780491486293629c94329487112c0138136801709a419f800a944314641e789df14422dec02a928b1505288634487690e7e2dca3b4c32107fe1bac39888a124b25ecc1da815115150126024945500260fccaeb843500c2163c1f492730dee0e843b48539137a2574225802305b602944fb49fd9cfa3b7419f8ebc93ef27dc7808e7d02f63a7a4fbc9f721de06447d649f782ee05fc8074049886a01842c7801307e649cc02486f7074214e44de87232fba10b43218608935714cc45340498092163c09b80270216112c33b862f2eee07dc05d81e693430a2c2fa474b949e11cc0a883bb15122b442cc874a914f10d422580612761222e18f82b490ab004c1f983e906e624f41f64853a8f6323a3eac04900960e0a396d59f03d6079407380728e4b007c19a463f80260fcc93982312afe187e1d5870686f70c745e14303809609dc03942af92121f54039423b85f20dec0f142038e7e2a4a009c7270b16004a040c73f1725004e11d929700261c943218081280232ba040d2970476004c39f8ca28027214c101820f060602043968013252e4f0c393927307ba15dc42a82af0c3e18fc4534855aa9e08bc29d89fc90a708ec9398ad724e608ec39286430e7e500456e423b81021c94325932304751eeebde86eb134108ee3928643252e1eec429823b2802310a11dc88b0475214e11d82030606004c2bb830308e608ec101808124e60aba3ddc23b1116080c1818081252e49cc3dd873f18711eee23982af812a0f7410787250cc21c9c2b9861f298a214c42a88150f76128435882ae8c3f1c94321929727861c9c31286270a7628e44fe86f525ba187a45ac20f2726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c92e922303a6176489342a38de6589ca0093650b1a29f456d85750a39080e1bd858f00260fa4939820305d60a8c48986f328024d949738643079a0734152840f0cee29f41fd8aa28cef189c4aa440f94ea0fec54d42a594e60fec54c42a3957a2ab4379962726ca4b9c5578a390f5a2aaa101c01307d2080c151858b28aa17043a594330dea103a151c20306f6163c00983f307d20a8c49e8c0d162e2dec6058bbd13aa15e49b292e71472302411a938e8547080c1bd858f00260fcc1f49273054a1bcca00873526ca4b9c32186850b2628e402a87230ae60a8c1e6c72300260fcc93987c10e0a5122151c2a318520f3461842a38cea189c43b870d08e6251441c93931026213ca0a891f24fe0a8c35942a58406163c00983f307d221441d98a0700260fa493982a5164e310c38684730d1a56a2207ca39140e004c1f48c430c4e103a1d9c6772866513402b944884070dec2c7801307e60fa41e792730516080c973928507662b2420183fb054a2de44888bee8767004c1f983e90dcd080e1bd858f00260fcc1f4820328aa4c042e0925d0b26190c322815907661da45698b0507fe2cda3b4c28b0e1e1da44f883ff16ca2d3c4558b448ed31c3c20183fb180a2fbc4558be48e974c04322858b2866163c00983f307d21c44443897b0896188e293941b0a810ece37a888712f60cd422c82070c45080e145801307d20f3c93983b304061d2c9b282a508062b223a5c70f0e960fec5f3981910291d2e5a38b39167622ac5a942038516004c1e782030e961da419085f516961e862f087998d0e25323b4cb0716221eb4584474b8cea0a2c20183fb0e965004342874f14e22fb23a7d4111072128c36185f48e9730145f787ad17c9080e00983f3079e49cc9b2895d04062b2420183fb0bea2fba1d9c01307e60fa41e787b907664d94373cad313b6215459b43b385160ecc5998af51652178418f847702a219a4343961287670fec5e58bd516d611dc0a88669063e5b6a1bdc58f00260fa41e7927306f626cc379962728021cd497386430d0a164c3918573076616ac36086e70aa22a3a373cbe907f62d22360cb5107f62fc22a8c28b08e6148c2a88839150a1b0c38045ab985e309c607805507990ece5448ab086f7163c00983e924e60dec2a786f32c4e1cd49b292e70b260ecc56b8ae1158e2b0453c8ad115621c3414688aa87674b9c9b286f32c4e004c1f983e9079e0ecc14485ab14722f0c607866f846a1d3a2a7c58f0a9e319a2d5c70f00260fcc37994010e6a4d9432186850b261c8c2b985ab171e2e645d788ab174516ae0e595770fde1fc454287530bc21b0431d855119490ece5ae8b1f15f62cbc379962728024b9c14595770aee1d5c5a886430fde2d642be849c86f7163c00983f307d20f3c939872b0b560dec2ab928524ba1a24b76861307662bec5a497791679184e28c8c0f00aa025477543b38e560dec2ab925d029249cc00983cf07d216ac2c7888d26ba22a439886bf0dd61ba41d98bcc86f749cc00983cf07d216ac395858f07e6164ca2a80490ba621f4ae2837b2de116ae54f8a7915a22ac434486eb275e4d7445487310b2616aca2a8ad68c1328dc56b45d3969216ac5a845578b1e01241b9854f00260fcc1f492730aae2c7c5c18bc315621a343dd45578b1e01241b9854f00260fcc1e7927304060ecc54f8ad712f229e21d9c013079e0a2c1d987ef0f6e0fcc92b820d1362155cb78820f15f5155eb788b588a9f004c1f983e924e629ec65b8bb3187e15dc57243738b1e08ac00983f307d20f3c939804906e61cfc55c8a7f15ba2b54101851d851a17d21b9c73f0092004c1f983e924e60a941b98c2d0a260f321b9c3cf04060a2c1d987ef0fe2204c2e942a58f9230da115c58f00260fcc1f483cf24e6164ca2a804901f61cfc40b8ab32aee1fbc3f888130ba61f2207dc0fb0b32167c56740fb95ba165456a40578e0a004c1f986250b1e49cc02b822b2a8e2b0c939801307e61c14115858f0a4203ea115c6ff0f8103ee939858f00262934a77841707e607e407d87230c86192cae189eb05f607440ec895d2be226944fb40fba4e6004c1f9957f05be163c02b804905d62934a77841707d208ac38283cf0dfe18c413b82f903aa07640618799139a288402a8855051631b462f8c5318e219bcb9b89ae80af0a94939858f0026293420b83e907e6189400e87050e221bfc3e086312afe01c412e8277290214841b98057024203ec28e859312ba155c32186490e4218242a086db27e9147628e819f0a2648948ef91631ff2464c83c81d3067e26741b7966a8a3b004c1e792730e7e103c564868d13cd03ee17c80c312ba27844fa40578b1e189400e801307e6293415286ff24e61c143e0957f0c6209dca4080710a420dcc0cf94ef082e0fa4388852b01f6506c2a0805705be0be40ec80c30f3227844924057802614ac00e83f30dfe1c4438292730b1e2934a7782a50f8218c413b80710a4252040cf86252afe0dcc07d941b0a821c842b9874303da0fa411583cf0aae1cfc207805712260a2c28985dd108a210c4ef939324b25314b9a83b880af015c28984879ff205dc775440f80260fcc1f483cf24e62e1c55c8c431f162c9a07dc0fb0c4a004c1e7927331260f643d08cd530c61a244f38ac906da05042074373a4e6004ca77841707e6) (ReplayFast.packedGroup 6 0x1bdc00983f324e64a8c39a93651242551cc3c939b0e9a0e0a174c01307e6012437b9399003a0a94939858f07421f043ea8711055f1c8c32186450c92533ca0d85410db64f0400282770c6201cc19c92f703ee214c9cd84fd2e0a17144ae93d4854b1c442c593010c8a188a11dc04907421bdc00983f324e61f0411d8a4f054a1cfc56842a58dd249cc0e6870b00260fcc1f485230e7e2a3455885ef063e10ec41b42a38e5603ec304423b80260fcc1e781cb2732189437b820384061cfc14589e3175a325418f85230e01080e33a873f1946222c5d341cb80260fa4ae281cb0e7e30ba0e5c67500260fcc1f483cf08e61cfc5c18c27187202542be8523116a60c2024c58f00260fcc1f483cf24e6072c16f92a300920a8c1d98203054a08ec4ae82af05d20d2c39f85aa86970ffc4f28695142d0ba64ae82e90d7a1afc1a5828b0e02324c3788bf6869701546158c3685d325742e282e900aa16ac61b8b87185a310c4958e4508c10ba617582e9190a32bc654934b08e25e9a175c31f06422de2174c28b05d20bac3458a0e85d731fc2fa8c8885d31ecc65b42af80260fcc1758c5918a62f641748b9318da317c291868b0cd21bc4387828b0642177c371847710d908ee15282a30406072c95183b300920b7c2c7801307e60fa493986a5018608ec1bd86f500ae0f34a1497ad05f20eac05395b908461d34b6782af05d60ba462f815110110bae00983f307d221545bd83ff16d50abe00983f307d249cc175834b055e2f0c5fd868f14250abe1ff8b83055e30e21a5c58f00260fcc1f48cbb069610b2175c58f00260fa4175873f1792301447c8bf706e6054431390ec85d7004c1f482eb0e7e0dce65f8c430f4232ba175c2eb055f083c04a82ae85d7004c1f483f305d6177c39f8b870f322ee2175c095055e083c5c083ff17550abe22a8eb2854b0a8c0e5858f00260fa428c86a504761bd415742a386e6072a101c04900260fcc2c782eb03964a8c1f49273076607342ef82a315ca2a4c5538ad504062b72151c2a30bbe0ffc54f8a9b15022a74374857508c10a8e2ef8ab115062a545568aaf040715d43718a088093072c951858f24e6012415282030a32271c15142038b1e012415281cb2546004c1f983e924e64a1435280c304760ecc37286f5039a015c2ef866d079a0bfcae197ad05f20a1c32e8723046656e4290853906f64da42c9844d040622f43448731114a2174251860f15b5080e91391630bda485a024c1cb0b1e004c1f48203250a1a9411d86f500920abe1e697ad0a4108ee06186a5250a004c1f48711081e1794ba4823b0e0e18b4157423b8826105411d95c32e5d103e06186a5250a4a8c00983e900ae0f3438383ab285101260e5820306f6164c95192850766030c352858f00260fcc1f492730dca1bd41e682ff2f5a0be432e80a72b7201248b18eeb054e46fa024c58f0092004c1f483cf24e6103c2a7849d0d12284c398925b2ce1127651c86ab0c15103e2898048879b105c18883132d122424b42816d2f690dee06186a5002613ec922865d090613bc17f92bb082659ec38342038406072c951858f00260fcc1f483cf24e61464151837300aa1714024895d0516388c3f995770fde144c64486891509080e0e592a30b1e004c1e7927309961464101828b05460dcc2e2804912ba388c283867510c6153a1b9d455260249744e481df1212570a151c58f0456162ca2a925d24465bb40e98eeb0316449a101c58f09961464951801307d249cc02a820314721bd43a5822b8b8a257491242038996015428c8203187e309c30988d329ce5c14bed420393b2181c265844f08be48720e5c58f00260fa41e7927306f6080c207851906e608ac02a8a391c2e386c0e583cd05462c6c4448b18879b2aac556873f0f5a2ae455786f32c4d0a8e1e682a28397004c1f983e903962dea1e6c2890cea5e2426942a3981219bc5df422b86f6080c1b9858f081e146400983f304560a8c1e68a5b093a16ec5b6449d863e5bc21e6c28b079e2ca457b85810aee55dc2899223167e1fbc390849c8547146400983f305460f3428e81cb15e9147634885e105161c3c33a84712cd21d8c3f788212aee501c57c43cd8a320a2c38783cd0cea11c4283934b14a2385c94643738dea4d943a5837285470a8c1e686750a0e385cbd584d3901a4d2a1e6c01307e6072c5c8873f26ca2e4a151c01307e60f3c15181cb15762daa151c5e10d320a2c387867508e259a43b187ef104255dc9d7940716dd08ae387858f081e1464101837b00260fcc1e79273054a0a8c1e6822b08e2134c146887f0fde199cb9c44d38a0e29d42c087ad2446162c53b422b881e49cc1158a72881f080c1bd92e7250a0dca115c58f04060a94151837b00260f3c9398693051a08ac54d8a990cce1d3c9428a9c8457004c1e7820324e60fcc2c782a505460f3443f935d11521fbc42e837b11661bbc9d4838f0c4a1c1c379822b06e6233c9428acc879b17843878a6b15021a349d7828d046a199c37785f709a62a2c9428a86854b004c1f98a528547163c15284cb0a321c3c101837b00260f3c93984710a0e0a8c70b8a7515361a349d7828d0cce4c12152c20306f649cc152837326ca4b9c56542a5a4e64a143a586f515950a8e101837b0b1e004c1f983e9079e49cc265859d0a0e146491282a30aae)) (q (ReplayFast.packedGroup 6 0x181e358900c80d701ac303460f86da2fda1c6c87d102d01ae1c685d10c1e03cc1c687130d9219643278711007a01ac023804d09fe344471d84cf13361cf44cb460f871a1ac46f4459988320d7ca7c82c500425aa22cbc3a511910e362cb86d50d921964327859909fe039c30781d5070e239c1c646118b3653022ccd3851c91165e72487150e261c5c307863f03aa074470e8d4b1ade166431185970b4630dc5fb83af0c251666307863f03a235bc0ea8d4b1c3a392438a87130cb249142cc866d075e3824308815117ed18461b686108cdb39242cc87150e261c5c55945998e2a1c5c2cc866d1782102458e466d87fe100c585463f9c92196432784ff2709188e72487150e22188c39e93de8c471c4c5f2871718461c446458d4b1c3a0f6c309c36d1c12184620a8df68c1f392438a871313a5181e30785db0c0d183e72485d51b2d182e38987150b91182632286550985181e2e88d9e8bef0d4c02d45f586aa1b722f9c26904da45322f7d10104c6444a2ddc2f104e6094a2d5c26906da59543ef87e10efe1e8cb1c812a806f04f41b680370b1b5a741c8458b809e0624441457d9e86427c0da902e8aef05e40be8e6a809f4ed40274575a03e42840d48f348aaf155c0dd81a5036e3c622abc24f03460684791454f886601a4bb7893f0c0a023caa38653053650ea003c2e3000d0abe16e82af0342069c79542dd8a9e0abc16e454f9e5a40540e190a68a3b397478581771e61141eb5285c689a70104067802d09a63f9c80290011fa23f6c0a087cc89a700b4020813d09a613be0bb90bc89a703b406784d309de05dc7628ef30f9a3bda277d00520021f347e844d3a1be42cc3e690e489473e6474581772041127637992e70e661a6c22f44618502239222ac443005510e62238602885b1b3c383862f00e5103e09b81e287db16243f143e982da609c01543cd8a46509c9aa43b39312230a1bdc5e50dfa55e21b9c5230b5a154a1a5c28f0bc619ec32f4003808e000a179d3030b960bcc3994229840208a219cc6550c9a13f2180c01f0262031217ac08501160bfa174c0eb008e1dd215ad6b9020a4b0ca3288da855f068c17a42a59e62426c0d4901884ef45948f0833f1ff508ee1fd96f084073e9c85081831d31072e01087248093244c55e400b8b1e004c1f983e90092002c2c5852724ba50ccb5f92c32fb102de54f812915a102065fc81291929015e9fa897b08b9002e00586f30e6a0124a3f400b809216cc00585c900260fa40b490dd003b298c00e873f1962053461b401d94c61cfc055400b8092004c005801d08261c1409c85b30b92004c1f4816900ae020405b90f30d5a430205bc1b7015732c451e40818b6605a439f88f680af16cc2e480ab212d007600583b3009216cc2e4801307d205a4005858f24e6007402b80b7010243ca05bc86b0d5201b439f8bd917ee300c5078aa6810321ac531873f1961015e09c801307e60fa493980570102419c1b5904f009656e48228961121202aa040c36d06e2462402595b922b2258448486ad235d015e84b836d23f1007602485b30b92004c1f481690016163c1f983cf24e61c44312801d00ae55fc50e85e50dea18b409c941b29fe072c04080b720ce411419f873f13bd02de09c80012afe0db41b8813d22b247a48c4896100964aec3088073121247b406780b7084646bc2148463014a03d413394351dba124c8f8408190d61cfc1758bd901020ad455341cb9fd63eb47ce81b706da1cfc519400b8092163c00983f307d249cc38883690dee0e849cc801d054a1f040b4863f04ee14eca7f97870b9216cc0e5841703f2033cc3080e701ea290c00083830fae0014101823b0016402c3588fde847725cc8b691691ea242b482284cf0601002e00591f10d6246ba005c001067e002c4cf89db08721df4843810121c5080ea7f916723c6486c7fe922508d2267a0e5c04900260fcc37b9399003a0a94bc385b30b9209dc29d92730b1e0e840e584231ffa5c144ab41cb855e012400983f30dee4e6400e82a52f0e16cc2e483e902d249cc2c783a10f8218941e787110faa108ca618909007a290c4ed80e90476243c10181ca855f012400983f30dee4e6400e82a52f0e09dc29d92730b1e0e843e0863f07d205a42e485b327a60abc531833905d249440b889fc867305a42e485b302de0aba174c5db20150abe8658fad067e42b213bc6f700260fcc1d09399003a012438887230c8a506c52185410db60e1a128c17502de403a11dca03151625c454140498b1e004c1f992730e22012437b83a127321f5400e82a50f820abc11d927300260fcc2c780490dee0e849cc801d054a1f0431287d507d21c44390853104a20c6c196833904ee0e0c17489092736075417c42e980260fcc1f483cf24e60ba41f68af516f62e2c5c686e910fa49e2174cb37158a2e4c7c58c6c84ef0cbc36c827706fe18c4039861103ee5924396425187421bdc128423b80920e8437b871105d214c411d8251a7821c6436e423b80260fcc02486f727320074152823b24e6163c1d087c10c4a0fa41e7831b065a0ce41288081056a03ec1a5408181022eaa1a5c6f7056a073455c8ad5117a2b742ef866d0dc620d42fa942f10ea0a1c31c828d0dda1acc53f8aed060a5bea15ac5f3056a310c4d08cae856b19d44d78833056a20c219cd3990742) (q (ReplayFast.packedGroup 6 0x764b0d80e9149a14643a7800b147101a608d892d0e0a618403480710de61c4c39983430ca619440fb81e32aae04dca66800b08460fe4c4196d12722087c39648bfabc222fc3568dde925b1bcc38987330c9a07dc0f193992ab1046e2e086f30a924b9c08d804703b2586c39986430ca62904039803d125a0b5c13e870694834b9c37985492c3603a45208a4d8e0a4bda520c5190e9e0fd451cc5910eb215da08dca39147e1c1408d84232f6a0c5213bd0bd1fb605bc884411b9472170451f83030e0a0a8497385190de615240cf83cf0e66075c005869b07e2105c1f383830b221d64520807304fa09dc8b5919f1f0a402484691cf10d643a406a80970236001a13bc70d1106116c22989db04ed290628c961f0df22904521d0091df605dc8744a418e1a25c4462845b0bf128fe3798707082a5ed43c2474fa56a1d3a51cc1f714721c1418b8422947307dc51bc5c125ce1bcc3899399097255640f14a338a4e311a492d0ef0342424a304c9250a6214e430486dc924b05544924a21830e06340ba8fa486a30d44a224a1da8d6506a43ad6d72792059c47d88748efb0ef414f829d0ef9285e899900903063bea509d03703823d22508ceeb03063fe2507d08d23de467c7c2858b8282162a33fc64b0cfd1206240808e935f3dd42679208934b26944d78ee302e24342504c181032a3a424d2c173031a26924e5c5fd102e1abc4e549cfadea0fe24e5c9cb14123eba2fec9cf0bfa05c47374a0983063a82051c0a31ec5281650283071421205e40b8a071cf205c47d44a0782de060c74d4817a1463aac0bb881693fb244c78949f588d650d24f8c6450caa12fa4f3c6450caa131a4f2c53929551156479845507dd278e14f802a9097212cb5249e18eb243a4905817d1df5277e32b8afe93b70b9c8bd49d98abe16423acc84d0eb216142bf8c5a908b1b6436b884493ab05e485249d382f6428a446c93f06c11eb63d6888d0a12291a2c5c36f000d0116020804485770b2c15d4577910a3eac0b88e7a809f162c02785772eba3e7a4e7c5fd1f41272e0b781711cfd272632186530c9a5dbc16b49b1a7723334c3f8cc702de332a4d7c18b02ea3a5a4d2c1891d392686756817d2149267674681831f35266e81b9129036e42924cbd633132b36646c481811aad116e22d8452867357d419c498988f65b7a277c4ef1fb5261e0c181871df125ee2e088db2d4925e60a392ee92e7008411649718fae27424b7c5272dc2503cbec45f78bee506a4b0c5e30a7a10dc30249578c8a195c16c4437a5d210dc02d46fb8e2604d409c86fb2aad2536b5680a0928b25144a68185031a40424a6d213030e3fd24a2d1211f82064c89d493d8c925212498c6432f051eee49e87bb126239ac0ca8fbc927b24f40c48185031a39ea49ed717030e062c739493183263d0475647bb9d4e3d047da47018e021eea492c2bd098124860bb8eaa923f514c35192412f51245e34084c49227060c0c38e649223177c2f08cbe921f080411748f9870e259422182ce91ef489c8f9836d212123be58285131619239e199802a91a72ff42868be29193417c8ec83712301231649d850d1261230e324974689df13bc76743ef87de00aa45ed1f322de0cfc80648b59fb646ac19f914a916726049e981c7274a3cf2453d62f04f20b0ca2286dc8d7b06ac0d48f78808b011435e489d88ca11a484047bb8f763e340a08fb2911b1eb4520488b938e2a5a441d7710a1a5f3a43fc45d186521f60218041205121de0178031005a39b243ac08509fd21b633d8f8890d721ac8ef907906de464a435c86b20c60dac825486b86da0dc48c24863a10a42542f6904290ab0db41b8918690a70db41b890fc8aeb58d42e1961a849f15d412748518df618a2422c11511dd210e2f393b08d2b490437d86952b9258d241ac1b7213d1a56072807d0d2920060208800906306c478b47f79e4e1fdc83c475789fe120e27d848308b9155e06f8756849f093c2ab8f2d03824052410c36b2051038e07187568ed306840d581ad21b91c060a1876881c7038c38048179f7614ec899481594c208bc2f486dc879704041e54441806217b423584409003010c01f8f1a8fe7261c87b47f1809609cc03947e38fc642ec0e090188fc706ec0da90548faf144c286896e8f9b24fc08a47c98e7e20023e0ce9b1dd606ec73147bb828a050c09e902c8f73011c53745758aae15d40d781ab1e2d1ece4628b1486cf08841d283668f471aac82e47a19daa1aac767474b8e963cfc0688ea28f331e643d187a08f5b144c2868a3e8eeb1dd47a347a381ba035c72b47a19d5603447a3479981b203840698e62843308641b1477d91e2150408a8454873b1bdc1ce47758fee449a3b4c147027e3e4a3b1c04701ca01ca3abd5052a023d8a3a7d1090d56443a347cfe10d563f6a337c68f0cde3c1213fc27904fe0d8a3a5c0d901a63972396c08f11e1017e02f85208e4b3eec7cc81a91e211c8637f8283057e51a4318471185364fe417e470dab5a1d5c597470181aa3d1a373cf370352408235fd095035648aa35ec03f1e491aa606a80db1cad1a66a1f8459086310c42a04695a8160322348c1b103523e72347c1a9035e3e5a33dc1a9035e41fa33bc9cb0c4e274233ac10b026d19be0d58f0e8cdb0b841728f088c7f03c429046238d623bfa309c1011329) (ReplayFast.packedGroup 6 0x262c45589a28df71bcc1528a2e8c3f170430f86a98016164234dca11224d187e37987330c861c8c3838557145e104c3dd45578de6001c0e98d010aae1826a3e87330abe52aa056cbdf015a2c322abc00703a61bcca3e855f0e0e106423397a1082a188c0c881950aae3fd22fec193144205ec84f45578d563fba285c6810582197a24ec5fd276d118e23d874887bf0f7cc3d445babd2211212fc885042205d40c58e6881bf037c354419b808e555403e884482571a0448b85390985004e0bb817b02f23b8a003c013268a001ca4f40e38d020b6203dc29105ad011632197d68037155c07140078036001c37980450e0a1cb2022c6f32f6a187c039401b800e01c437980130e2601143829861003655649b2873306864b4432884492b464e6a00dc0130036078a022ca37003701c4379800301ca603c39940078de615242e180130b261c4c24e873303ae076432986510c9a1a6c00394db006e147c00d83030e0a0e0c20e828127160c64930933d0a62116a00dd4090e0e0d3c3c29399074e106400d801700324f4419a889f0c1100de328864301ea03b437d40078de61ccc34d86850ca2190c022819f268a163c17984150e0e1c9c28f8303082e001c26184bf0ae6066c285825d0c5e09f4417886b10b2118c01b812b23be3dac8f290c723d64554172807b020210a40fe825e825705041cb87df0efe58ec09581011f5100de7ed88b5235600dc8df44639eae466c8bc9141233246142318fd090b3011482b908321123e648318f272082118e23180d5133d20be1c1819f0d62227442c892d11a61d045f88bdf17f62fa45fc8523105d24b61b783712351216689e91751f9621648b8489d808a22748238f1d20aa41447c880d706d61fa242cc33f006d142ec408343059a51ca003d3450b1e10d429c8449098a18c412e827d0a1621ac003850fa39e283c06a8f84800f143c42c892d02f604f485e8f3701aa001a496cfd91fce3c4406a8141000d2166810817b1f31143e859817b1fa1142e1c186b10a1641648d6845322f621648a6450b8d6201142eb80b10a1e142c4968997126e42dc0bd8fd2926f05041b7893725e1265e80c817b1f2124b67a984cf22ed1c9eaa3844929051bee4f2948284ef0e9c1af406980d2408479b81c121b101a60348a271e4d01a60dd81b520f10196210841f01de24d2009c0650a7601a437980130b2217042de85190df6013c15284250e0a09da37dc1f901e603b4951851929b6107449687051012188c0be81771fdd1be6b0f83152e09019637980690e261be403289970f760d3c20f40658c7e0a940328a388df31bcc03487270df2170437d46f980d251fc3ac92a30de64b9c0fb851926ca536c5268305054a106401e89e10df225c43ea87d713ae1c341ed85f91275293620e870508cd28a67d886b10f831f045144a398e9e20240ba8466934326944d0911c941f283c8e742778e9e202413b8a3894830ce4283434fa8360d3c02d4a3f81de00f23d1c6b10f4528e60b9816f1fe909de3558276945f4b9c2e085190f431d6423346238f421ab43114a2d8d5a42424e9d4b710a113c6278924c8df71ccca3e868f8ca25a92303c68f0d5a181a251c0a105a259ca034c0690a76128c37987130bee104ca6144a380d21bcc38984a30df61c8c32285f68df71bcc28c970f0e261bea4e5c6e129291bee29085f70eb261846f186ad1ca11b9e1ac8706894701a4379871309465c3c37344a380d21bec37987130b8e4d442fb44678946119a37dc06925ce14642e086f30e2614ec373c5f70c8a1c8c3ac8de30d623902179c6f30e261ccc32685f6854b03bcb0f803c819b033437d82a505e61b9a3e0c7c113a63eea4e3c31507f122fe14184c889471ac425148a78bca178c31888be8f831f0451446fb8d6203322a7c6510add128e35591d488cf473c356923885e7068c0d086b11e4d0a963588a38819b0a9406681a303423c72066cf3f036a40aa065c0e9007901a6379806901965c3ca3e40cb894601a406586f305e6171c29387132e0a1524209873326ca1c1ca6186430ca2117c9c582812a821bec283831910a214e42a788a681971bcc03484672a2e152406580cd01ce022428385730a32108c38289cb0e9d269e4e389a688cf119c0348a2d0df628ba51cd0351e8e06d48514a2f8a32108c12787050f5a09da516c0690946171c29386f30e2653bca4081f908ce152420a88870df61ccc9b283430e0e190c328845f10a2141c29c86050a9e51122bbc8bb2551128e03484a2842315dc1084a29a1d240240b79132902f585469347c1830e05d47d444d38d623ec2251c6f30e6651f432686a10d46221c1f883e70946032c06692f70742072a251c6f328fa1ccc32686fb0ca25a942b985390d4214649b2845f0946093c3d684d30592205a269c4230e0a09de404874f04ee05bc356900c89470f9c37987330d4214643519365054252040fc841501e603b438388510c4a0964496886b0946276c3e084d31e6e289e0db8f7893b728945138a2f145a2554514492d8f5a1c3402a814b08021ac485d48a7914e181222dc0732d1218c400d833528d1046e316807280d301a42e0811b147e0c0c38280a70de61524973800b0b221d6439681d908b51cb6bda803d0845116e28c841714861c34229c45b08a6276c8e040698b821bcc2a492e700d2)))) (q (q (ReplayFast.packedGroup 6 0x6447c648c18e2e0efc4c186dc9173395c0c88f06916b3a041539026913b0db41b5904c91170b8c76148858a164ab2441c47b2d5921b697193990606543a42cc6d510a31b642fb4845997215fc652482f87061fee18193988ff32b941838b5c8f931f243fd89dc8efb1df499947e9a3ae27b491d474b8e96119a3ebc5c90b961214b5247998d4a5e443a4452faf2214ba3bfd67b085609923a5c6070322188a151c2a301f62b9212fc98704bd1d1e4dc950730b632da396d2732cc91c9e2f385e50caa193460947259376319a351c5830af22d52187c6a3061e05d40c58e9e861f429c0bf8eae86170c3c18580728e1b1c3439290a7031a43ba392c173030244e2386d11f21a605d490845fd8e1a17f43928fbd02e63eaa392ca2103023e7a2fec70d0bfa06144ea470d8e1a3ed45108ff08e1b17f488e816f21a11bee7ef90130d5e402a004c0090611094637d8251214e05ec7df425184a2061c7d646fba1de403c0b791388d8358446ce44bf93e217dc3238659097d1a8e78090ef02e244e233ed27b28c24cca33bc67702e606346b946779c1a05d46b1461f88f61fe425f460989ba1eea19dcff11fd20cec7e342ed85da5a92302c5c5268a146212fce770316401a108c21104be181474881911f3d18160bf817b1cd51706025820708a915d649f83f9306e239a111c2232a9100be01787e8870f4b8c1c345519bca378c02d45499e2639940bb8f388a6f11eca55853709810d3e24b834e89ab135449281a7035a408a26ad0a5206e06e489c44b981d650b2252c14b029a30d224ec10529d51236a07816c855b0ab49184437874e10921eacc3d07a62ec21a7d1c90d6248ba1a1c2830752089414240df81be1d2a156c4d51f09019600786b10939003e0078fa9140e428a007c00f140e05c473c400f92423eea003d439000e0194082853b055a003c29e807f0de60d0ca9092e70b7a059a1a1d3dd0e650ab600380650a76041438986f3001e01fc090961f2ba25bb451f85f7069e10dc156874712f605b2007c3430e0a003c03285350a7a1bcc38993650e66190c32686dd0bee19f4317860506aa51121a1c6f30e0e0e9c03292c3000d003e0328007001e1c14379871326ca1ccc321865312c20d0c9c59600801f14d429e86f30e2656fc38396750e6623b4326800f0dba0d6c24642298452197a1a6ca2d20ad02b635586b1237501963798065015a4be4a9040ad80ca1bcc00380ad0e0a0d349b2947d0e6616f42af85190a3e01142249546815b0f543798707074e002c056800700ca1c4ca3e87330aca16f42af85670c9a147c36e89cf2b490f563798707074e4e6400380650e26170c0e985c10a32572c25c873308420f541df8a6487ab1934b5d86dd0a620112056c065000e02b41ea94212b950f563828c5d08450d362e181d32b96108a056c0650de6001c38383a7075602b438985c30b82146428f95cb09721ccca0486812b4a1d0c32983e705ae25cc0b640ad8e2651f439985650b7a157c32186530c9a1b742a085192b960b5c224834c80cb019400380ad07aa3404382821687ab02b40328705000e074c10bc217083d02b61ea80650e0a189437980072d021c4c9b2947d0e6618242b285bd0abe19343519541283a1544252861f08464a942a4886b13b61dd439281f3015a244a252c0650e0a0f54379947d000e182439986430d461c4c32685652a82157c39187432d0215442de93650b2615d40f6831b283a18940a481f9290205940798259039610744e483cf094a21ac4ed86770e822f8c58992a1178d19de5e18bdf25422c32252c7ad0e1a0154252840108a64a843f7885d134e5bc42eb8c4c8aeb159c2af96f503f203cc20e4551a6ca60944e945498efe1eb21eac6f3000e1ccc005980f13b2001c37981d30e66603c00585c107aa1d6450b43d5800e4d9403287052d021bcc2a481d308460a04428841f079e1cccc07800b0b82170c2c983d527d201542a887270629154602a870d14a21d649e783fb11a6222c3a086c117a215445f443d5800e4d9403287052d021bcc2a481d308460a044288259083e0f3c399980f001619342e1845f03be1e6438085c10b261c4c1ea83bf11061d6415e93cf0aea26742ed885511a62f445f889cb17d115d675685ef225e44c424988408aaf056c152c3310055085ec03842280cb1bec00592a3042e155c37982a5281215d400396810e264d94a3e87330aca16f42af864d0dba1d0c1c280650e5a1f5c3ba886d03e619da3ebc8b90e822302396c72d12890a9637d8007042e155c379871328fa1ccc32688870e860e1415284208eff01543868401279d1bee10b86f3000e182437980070e26155c10b949f0abe05543a185650a820af438383a727321ccc321861f2d0e18044d5461f8ace157cb7a87ba870b01fc1df8164842f001c2ab86f30e66187cc07800b0c9a170c9b2845f03be15242e096810e2650243839399074e0eac12c83850a621b7410b80650df61dfc8069137030a483a3bfc6770e8227a431389f28df7231437d872d0bb6262c48d89d707c226ba396c6770a1a263431389908df71aac896903b06e2440a1c2d36528121ccc32680070e264f7415e82170842019407789450d560e14899920b030a40221c2c3850c4e26dc2bf89e88c3f001c00589d900161bec30f47278e1a1f5c4b8828d12ee) (ReplayFast.packedGroup 6 0xd0e1fa83430a7a001c20b81d30b2614dc2e2871526a217dc29a86cf0ade1924237865d26661c8c37284c108621bdc37f85ff14f626cc3448731114a1cec4a34387870e17dc38b89b31c4110c637f8466885b117497f84308687001c20b81d303ae14dc2e281f724ba5a9429386490cba20bc2a09573117618a4039842d265a088c1a1933307f118a64e889a3127627744c58633120915b633697188a6f074c2b683f5000e105c0ec81d703ee18a442286f50dfe002c29b87a0908b2114005875912e6240618187068c53105c32186530d3a52ac31486cf0e464ccc557462980161d644b989010c510fd6003841703a607640768aab0b8a0fd455ed7cb0d4a518417f43f583a62aac076800707ea1b3c33e800b155f105c37b86ff1366119c489c23d14710fd600381d3155617140ec83f500160ce40768417108a53bc050875905a2244cb39484588f613f447287070c5a117497f802311050fd600381d3155617140ec81d70d3a03b420b83f50e0e20bc181897314722114556c9711322102443582350d6245d2555c0ed15474d44b528a8d8e2a1924328847f2e1529be5378a8d22552a7654790a1038a405254dd5910656248c999429f853e023a4abc9270add17d64ab85f505a514fe739853f1d690b7616e8f7b20f606d486d42dd85ba3ce40db8f288c5318a412c49e780c210d44f34a9995322a540db8f2a86970d2c14792ea953306ec54a4a9785361202537ca8d14dd2a567be90dd036a41f24d4c407135118de54a81a50c6d2a5686e81af1e752a365468769204a06cc80f487d90fa3aa403c90312222449c87f8a95005a03749ba4a95a1fe098c8884a8f837206fc8184a8d834a068483e4a8b8346068479048cd86da2332544c6911e29295652e857f14a92a1e7be907d035244aa2e9c5d316b90eee19083ba950b1cec9bf4a83931e326c52f85b7191129e653c83e107c62a3253fca7f07c60f6c5584a7f95c60f5c61e4a1393d2284cbb043d594fe0f52540c6f72af129fe1ed83e1170508f639d8ca7193230f45fe8151047928e651c8cbc94fb3a9c0bf909e946b1a74b848cb4928f30f46328b5b2faa32d210dc39b04361e0a1ddc3ff077501b60368c3f14fa28d2262c9470cf224cc2624a7d88162f0a257c4af164529ee21f8c6694f32b8c1ee8bb094ef1bdcb6243bb994e0eec64c4a7597621cec5d94a73858a106a15cc9091365080613c82b930ae4b7418c82012d6529c6078925128c212a2537d0a7036e40e23b9c1010ee529aeae28ab294cf0e8433a4a659ea241140d490fa94c3100c9a040838a4e4d140414a5b87a63082529c0f12a5924b637b8628899324b42644949a1260dc48d247b38f662522528c3e31505285650a8a3b081a2c9250ac4051429278614b89e0858f0b1c5924a4fa3fe062c88b4a4daa8e1482525c291005528e62bf8ca8946f571461f4a2f9ffa478c19f9166945b3d2c0e090389307195c36c89832665289e5b393771891288686e8ffd02ee3bba037c06f08a9285e6cd817119c51f363e6845484330c9c10c499d933a40da508c9e50a760c3a04dc09b08a927f64fe8f48941f3fec86d81771dd9281e633809515c927964f28fbf1d5e05dc85349f3a3a246841709224933f17544cf488b9dfa402c0bb90ea8cdb19b444582e105ca396a445c88b1cc119b6336817713db27b417082e51e5d27b679a82e3216119b63368fcf05c63c3a4f2c9e51f5a05c473e49e5830605bc74f49e38cf24cfa24bc115306e278c999449180c2125c2488cde8693494cbff834885bb06ec0e0902280f70cd416e807a933727944cd49e993d206ac0d48f7a93d341ec0d78f2893cb27940d581a121b5279681181a520f5278611f82fc93bf39042ed8d98816b0d8c05a870693b7011c02684fa93b302e4a5643a9875201ca4eac0212f5d02ee05d878493a709e41a842efa7d60bba065c0470195273e23d812a906320c44d5850d18a527264e487410e7e322a4e4cc890e76321a4cfc5d1226525a60de8f449063144c4d540fd9fae46a48a3917520aa0dbc13480fc890f121c86c47e38fc6267a16ed76f2d0d03f607e966a855f0abc16e8969035a20c24ddc9b91aee06c467849b98346069c688499982ee20223d1d6652d6a07aa1a6c7a30699265ea4e84fe9237265c6cf8d59037e363a414c9af07f11dee27588e68cdf246c39f874118e516d60c3866e8b5f1dec2d7882914950fee1fd85b48aaf055c2ab42af82920aba495c5a713310bae175892a9077021441d476584d21d923dec5cf0f79019e1308066936f04f4aa8438582220e123d5c64d13bd14a6294982c86cf0fc41b3427b8cb21eaa10ec27b0439088e3178222935f0a3cc29401181ba00421a3c6e1068d26ae644850918cd269e654873b194d267e7af8f1d036e3cc24cbc997034e06cc6b349979c4e06946bb4991ae561cfc5334619aed6186478e81ab1e7d2636c178e88930f234c0b4497b82ea05c467046118b5e20a4308458f8b1e470a442d6731109163eb90910687eb163c1fa80a692e7114c4b8c92116b61cec5ae48bd847e0bea313c6271179244e4898e4292c3193c32c8502928b191c32c84c6926f18bc383492d84fa082a490c73f124124961de865e92431d045b3491b98ca1cec63349138d623792476c3070091239e075851e91a71c5ca5348c59d02)) (q (ReplayFast.packedGroup 6 0xe1e1e5803b070e118620b87e8870f0e1c09543cb811200ec4ed812b0ec21c5c39381f70796105c1f383e52f26029c151846103a20efcb5a84fb0c46025415f872509064bfc4cb446183ee60dc54d870700e61b3c37a867d2666096c297864b050a14f42ff890e879704ac01d808913b6241cad888fb070e07441e2c4ff0ca623d4383438788620f1a095c03b0256105c3f4803b011204ac20b9793014e002c1c3814903a25a6427d870727321bd4b3d848325fe00a416d96e109fe096ca0785730c8617fc4d98c6b07ea25c465e8c3f27f632da1c3d515146e20240a889a68687002c18a8909273229fc4d9920082571074005803b0112276c1a1408987960e1c0af895d02b60224ad889072d3207dc01d800b14ee107438386cf0dea50941e2946d08be1a9c314865d063204ac22a85970a721d6453c9210870f022400587c9070d0d861b084318d9e1c1a1e5c089007610741e59339120e4c8c09b964f03d50f2e01d959f01120e1e005841d06870c54484939914fe26cc90186ab23f902260058089082e00ec1a1815f012d0d0e01d8417011207440fb8707014e4e6437a845f0fd24f841c3834312b90e1e02582f90c510d0ea07807304020d0c29d84670e7629ea1a1c23f04320ae64b8873b132230fc65d83fb176508fe11f82f8840305740ac885f0a720fa2044c4170076567c005808912fa025a044c03b082e07dc04481d50e0e029c9cc81370dea52d4012801f012e4d142b880a10cba194417f825b0d1d022601d959f011207aa053c6cd0e0d022638380730d9e1b34044809792ba1fa2044c56b0ae214ec32e86510112122408a80c9117a00aa01dc0a7001603d404b851f0b86080437f841d0f9200ea100c1d3012e029c07a92db0a3e170c27481d70a3e11eca04800b033e107441787070fe2530c36486cf04020f1cab783d50f920ae41a1427b8a4e1c5429d884b283508f647d83ee82d7627c65d412b8c3a18a41f740a7814e170c2df8097083a07dc0e981d903ae067c0959323078e194c32e86cf0e0e118427e412b801610740958827105e26d44eb89a3127627744ad857f02d504ae13d841d047a11ec005841d0e0e50243f8882f0d9e26cc1a183d514fe16640954343a19a476483492030796462a13dc41d047a002c2c887590fe220bc4d9922b232a436c83d83cb23c108f6005830d062229fc47284630b221d6490991ff21a2476c3b990708473435477381771fe9029e04b81f703a6075c00385c5001610749a286f90fe220bc11c80a70d9e1bd437f823d2b1618a429e89b300e60c5413c8a7f0c063ffc93e8c60814f1fc4053803c847b002c367958b06c226cc1ea8fed219a05dc76f42399212029e4bb893b13161424435409783a607640eb8417012e03d4005882f014e001c11c83430b7e137c2718387047a240429087c904f61a3cc1b877d06660a7c22a427b93ce14f44a285f6847b20bc00586cf0dea14843e4827b0a7a017c3259333136608f451c845b21b509ee36586cf0d92137c132877d04f612ba1c3c09703a6001c11c834309be13a42df8417014e03d40eb882f001610c496d84b1096e128c42c867d13660e1c11e83d8870f26cc48983868947055444286d30a8110c636486cb14e2142c29043438b8a49b4b3e4239812e03d4253952f0a6214ec29c8417014e075c417800b03a6076411c951509d2138c2c8843309661f241a189010d1e1c5c24b898312490d0e36486cf0d961bd432f849704f75fbc34742398b8a1624b3e40a7801603d40e981d905f2012c48080730d9e4ac411f827125724b6ca6c8abd2f962a5c1fc8455023e0d8a04bc1d3000e076420b81f7012e08e455e85c524ba0244ae182f9068615cc0eb85930e325f1c342869f0a7214ec4808589105e0c0c36786e5014e4aa42ff94d907e231ac13d8cbb196e26ac3138bb284f709ec39d8797132109ee39888a51026272498d866e8473025c1a181f7082e076417c95c303a6075c005853b120220bc36786f5255253641b18828812f076400380970b8a0ce41a1841703a6075c0fb843104f6171419c83cf0b26002c2c885390a6212f4417853712021c1c31282390e2e49ec62298370cfa0ef44f192cb059908e64d98573079e153c25186dd0d3a0c6c4d983f5193632a461f845b0471153e70e86b11bad14de00586cf0dfe19f44d98809047a116e6548151187d10c60fb8007012e17142188343082e0f3c0e981d903ae002c2c88539139e11eca4e867f098620bc27e867911ca14dc48087070c4a18b43479459059b0fd44b88bb330da32da04bc1d303ee16fc1a1855b0aba1c542188007082e07640eb845b0a9e1c1c181882f0b12029c05082a125220fc416689b3039655046d58d4319fe37546b28dbf1a42025a2a7c6cb0dea1a9c251c54f0946029a2a7c4bd1109116e2a7925d0e2a1e64c1b829f0e0e116caa0853906661f2403983ef0c5a117a3ccd25d082e1c1c181882f0d1f26cc237c46f2e31153e20b85378dfe14be30389990c4511be3368970886314ec1a143f58e762ab465c4343800e0fd41a18431082e076417c804b2b86074c23785c50e2a1a3c297446f882e076417c87990efe07dc480443183b2074c00384170a6a10c417c804b2b861c542a7852e886314f426095c308de171435282ff0cb61c8c3ac84310bed11be9a883390b89) (q (ReplayFast.packedGroup 6 0x5ac03d806f10fa254c7fe407b84022ffa037c97108122642021c04d2732000c00b96f70016010c0f281e7026e52d407480c100c7043418a8073255a09fc4e3804e80874e640268003002e5bdc33a981d2f0a1b1c4d9800b062a1fc40398a7f04ba09e402189c70e0e1b3c13f853b020a60040b64043a3fa445c8c5906922b6480c8ec846d01c2010c0189640809b005c001804d00ab015c38180ca809b000c00b96f7272e01340f281e7026e03a400f89090191013600b8003272e19d40f4976506221ee200cd1e3003241f2001c0172a32005cb7b804d0756015c00180bb00a9015e0f38a6703d1015602683a10e06005c02a81e5026e043c0869753012d015604b8017009a299c0f484212cea0524b7b896b02b224bca07801708420e9c1d0870300161e14b4983f90e2a0f3c00b80b90a4e221c4d9831b00f61a6c9e7866100aa5dccbb88573076a4d5ca1b404d802e108a01dc6d9125e5d4a00bc00703ee005c00587c90f0900661b79196802f015c005803b287203d496d851f091e503c031841729861fc400b8717022a241cad8861503a25a640ad88010032013427288e512660c5401e802b14e2097413c94090dea109c221956f138229e40b591dd1ee648548398ee5240a050406889f480331f2422a4017a81e01bc00b801911fd01bea07800b287224cc0398315121200f41a1940904f229fc37a956f02d5018e02b80f50a3e4b6c23d803b00de1c5c3f5811503a2092403184e511ca10741f283c12586197c259877f059a10b2031d69914ee03d428f92db08f6092438b940f001650e4031895128b24b2c20e83cf07ce0efcb8081310dca1bfca04816b12e22644100873b08122b8c18391c28403269c64d8cbd1472148c1e5416b8ba60a8c1c687471f162a140b541318dba0af429884c6822b1c5c07a851f2b3e260c54d811503d6556409b86cf0dea009c999845d00c50456c1b927b01ea147c96d81d50182139cb32845511e20ccc08a93330a7614f4325805e80df015c07a851f25b611ec01d940f001650e4282819f02620744b4c82db0492080420e882f079e01bc472845d2cf60b36316870680df26cca07951d08f6140c4b086850d3a096c03782b99efa478c8e1907d232e090606a858a80df26cc0a493e5146e174c14683b70fde2174427806f0dfe50243a38991134e5054b6a854d1976237c64b406faa3a1c1c3a1862502da005cb42893704fa1d1c03786630d66174c18382a284035da4944968d048e2392098c05701ea147c96d847b001600eca1c959f00e60ae40f58249040204c41668707120218b4120803910da10b4a9793cb144225c4193c2e505ce45f2120c96104810b36a0786f7296a26cc48992292a5e2882098c51f08f6567c03981eb04020924a079439146e174c16683270dee04c2193c00b0e0e2404316803910da10b4a97866d08de269c28e815105ce42ba166c41d001650e4031895112c24b2c12086f70dfe52d409b89b3004a007c12d8285256611ba120c41d00161c1c48095592aae09f47fb824100de0fe215cc057083a0f3c07a803b2b3e01cc12e92db281e123c28f800b287202a40ea80c309ce13b441789b30572389c8f191c320fa487c7128141059a3bbc06d8841243614e44899228859b599416084a8857326cc51b85d3051a1a344c882b90e3a4eba15cc991134e054480f90c506de42c2124c64d0f010916124967684035da49448247048a00e2098c6f5007104ae8608ed302ee3f7a07ed339120e04da044c37f2ab1015e0fb803b0256022431286ff0606002c02b871710f203f439389db12ea1854aac88270c5e18b420e83cf07ce0f9416640fd80ae04ac044800b03ee0c0c37f80fd03a2056c3e4882700e6107417c862f0c5a0f041df88c10d4e117c26488f081fb04ac04481f70606015c43c871700161bfc312803b2b3e49ec622882700e625f44c1941b0c5e18b44ae955908be1e8c0f58a792b3e25f4c1b82cd029e02fc4fb84550b21015e0958089001607dc18186ff0076067c09889db12ea209c13e862d2f26107410081d12d3213ec241882f08ba13fc4d982db2dc2193c29d8057066e0fc407e83f50ff108060958089007604c44ed88272f2607dc4ba827d06065af4100800b03ee08ac4d98ff710da25c44f986b108c246bc7ef914f067e2e0a115c2b924490806095808902625af401d89db104e10741e7979303ee25d4316827d0c5e002c18181ed146e1d1c10081eb09f6120c01c92ff09fe3fdca87886d059e190c32983f9063615cc16b80910ba60a344d3815111d20662100c00b03ee075441789b30cc60fd44b88cbd1472116c9fd41318256022400581f706061bfc01d813103a25a6441787c9104e01cc20e82f904fa18b44d9820112ba08ac15cc6b12385080622f82f913661f2438a892f0a4e503c44385f704020c9c15c9225145e5dc215cc2b927c104c6095808903ee0c0c37f803b2b3e209c039827d0c5a117c0fb800b2b3e10741c38073094e075417c846304823fdc09883f900de16443ac897288c725744d984a308c64892253c95d0016128c23189f31399128e61e873b187d118e4ae8461934e1ac40a890c08797199439d8911078b21945d943878a4e15c4ba986550916122454688c30ae904ae01d943881130f2c044803b02560e1c23081d113b6055cad888fb0789) (ReplayFast.packedGroup 6 0x116cb9693b281730f6438a85bf2d4a09ec41886490ca21bfc905983508cd024e2fe87c10592134a03dc0430a76005c03d804f009a024c57285390a6215cc65e83d91936000c2c980b9268a32a429180d10e2e03f4a04925f0cf256bc1a8954081fb326c1ec959117fe1bc42918ae50ce632dc2ef886507ca2eca03dc0932cca02440268cbd15ca19cc1f1853b0a6215cc1ec8c9b0086000c2c9801700f64d1425e84ab0b8a32a429180d12b220ecc5ff8b5d0ff21bc414482b30f6a4d8c9a1812303c503466548c3f08b6511cc1f4093808649ec29d8573009a32f40218003002e024c05c8c3f07b6326c4ee8593268a171422d8ca9139e148c28b855300e61d4c111889911aa32da05cc5910b7e1814418800e8127013465e8c3f07b614ec29885731936010c0018593012201ec044cc3f07b627749a2809d08b632a403985230446154c65b87531132235203dc04d197a19942b98c9b0006164c63385910e2a16fc644883108e21284408880d10264d8c40c88970a02235438f9437089e32dc35c86b5176632ec03d944280df1c5c50e4063ac463622026c0430006164c00b800b00c649ec62297b513062a6c02685c50262043c344870b0dd21cec6538bfd16b62ec4571852308120c74144830701fa49944518233046a10ec51a8cb8809b5ed44c18a9b188a60dc93d800b0b2616fc9a2804d05322424044814f03c60bb405c80bf0aba14e403983ef08be091caa9404d8d1225c404980fd00de10240264093914a1edc39d8c6517625ef4571406f8d1201bc3984063800603442e2800b0086164c00b97b500c6024c098d7b5137a1a94484976901860bfc070865b0cae0a5c14d955911e254fa07ec7310dd62642068c0430016005cbda806301fa002c0878043002e5ed400185bf268a002c2c9813112e2242404480d103c502260f0808882631ba40058403119e228c450936324b25f7c362831b0262151c1d081232b2d018e0058a7f062a018a098c6bb0d860c845ef8bd125022ff2068c0b911b1022648482f901c2022432b864d05fd022638a8089110d024e08786e901a203f2021c00b0006010c0a48593002e024c0988c9b187e32f46548a390cca148c2a98753113250dca4c8bb2826304c418280030b260524021810f0dd21a2400b968101261f2448483150e76269c4b884dd15c630f41448a7713062ff4037887124ca15cc11a93cf19724b0c29a86f528d504c600185930292010c08780170b8a024c34481490e76269c9cd8421084630f41f396750fd62b8c4b8806f060e21c47eb8187220d045622489188127024c4ee8c9b197a32a451c86650a46154c3a98899307e50dc5728bb3062a4eb2049c093075a045453f83db13ae0c5208ac10f0dd21f2448480d0821f1cec64c40d1934e49e44b840938e764e6c1dd8bfc8087002ca93815f0946024c00181490b26043c0218cbd13ae2d6c37480d1125e0c6c19094f317f9043e3e4890880870f6c00185bf0126572c0af88af12e20a343e48315021e1bdc021410f925e0f6c33283050006159c2df855f03be052400b8a3f021e221c18d83b90fde1edc39d8c8915ca29ec15984c10316064429e943f1f71043e1ed866502ba05640a4892f147e221c18d83b90fde4d7444d871f286e235439d89c90d6e2ecc65b8847098a319a049c15f0126128a07ec73b1879024e00b800301c205640af81df0292164c0498cbd13ae1ba44978887063603445ad82f9040e4e6c08740d1919e496c5304093802e000c070815d02b2057c2df855f2d02077c06882f9009624bc443820701fa1614049845f08aa19ba07ec00303be0be400b80e1009624bc443820702b2057cb4080fd0127024c087d3ad066903f600b800301c2012c4978887040e05740ac85bf0abe117c22a8519273657c423340d181c2057c4b880d12736108421189b30e0a59d49e795210e9e061c30340d188a6012c49780d081c31c0c21140d1910e081c9cd8894800750e400140c99b3a34b40c18ce4814f080c5508ea902de39d201dc6d70d9600ea04fcefd2016060c89a405580aa271204bc70d04a21b042fb407b873a0c8c3904063879e10dc1ea4055948a3abc0c28e7c809b1ba45f440438dea25c44c88043187a32e455d8ae2808725c44c8873b187e32ec3fc85f8807320243a781710c45000e01c87050006530c01c80170e0a107c00182810dfe5bdc0058933062a242406581e703d219d40218aa9009a21e47fb83f8809b185cb12845c8087005c01c86ff0006032c0f381e90cea5bdc51f8909062a24cc382841f00861c5c4b588c10ffa257429893d480871c1437f800b07f25e3419194f312ba5474c3c88bb0f7e14ec29e85f7097e1d6472740398072000ca9980f72732013400b96f70016234418a89090fe209e4a04940f008601540f2981d03d2055c2738455053a0cc41054055802e5bdc4c187170006002c33a813701fa555c622801f079e027c37a816b1421010eb7b8909062a26cc02181e5303a1e8c0b68111020a09fc4e3878e808719d409b94b5003e018a01cc003002e015402187172732013400b807b03ca04dc087810d26660afc329865d007213e203dc0172dee010c4b59399009a000c33a815702b65e1436387f100e609e420f831509ba19d438b800b079e0f941e083bf014e1c1c961820b057e1b94380802b0872))))) (q (q (q (ReplayFast.packedGroup 6 0x764007408980061cfc00180570112005c0018203042a330c64586ed089e02541a883cd19650256948815f15de4d144448c728113000c02b8017042a322c001820307b21a2c286808927ca0d44659852308ee4d5441c8837103e135c22680b9180e51040ab40899916000c2868a010dea0f6438b92910112057c05d8aef306e221c3029345066603f463982ed0b020254119855d1dc224841de869f01f2197c3c288bb0d0508563a080028407164c0449382802f4b9c00b420187b6294205cca77074202e4ac895d72d320774298821727a9078e16383e107b62bca07ed6ed29de091a057c08304062e12041c3dd07a60f8455b4017802e00f639f8002802f005c0058003007a020c057805700160d4407e837b04022e1c5dd81e315250806005837b01760d443a0815a83c760fc0a887532bf9056e6248aef063e0a2c0a883b909b657f207ec00b062e002c1bd890706a24f940f18a0101fa0f243f58615284a056c18885572496115c2e041e384f61d4cafe8149079203f2057c00b0006015c00583f9015e1fac30a804b121102be001800b062e000c00593e506a20fe405780fd81fa148c00580bb0e822d9c12887b50f6220ccafe8149017260dc60380d102af1bc414b40fd8a46002c5778a930cca09ec3a9886f2bfa18ec0a480fd01722a9a057c00b06f6000a041c017001602ec001803d06a216440ab80af0106317c0f185131dc6494490541e385462b72057c003002e00f400580af02af0d446508ba519262b5462c866505120254289889710262d3205dc27907c60f8454940af807a000c0058017079e0dec041c66f0b2a148c18b849f15de272c562403d802e00f202bc741194100f601e85bf001602241fc973d281e27ba01ec03d0742002c2df808907f24e6420e8281015d00f62df940f0b7e0224175800b00061d0433789211322312411d8aee802f002c001860d000600f4bf880172f96015c05d8057074202bc111805707421bdc057807112020e8c18d874106a25fc46248bbb1986330465986ed0dc6054429180832bf902be3ea80ae81770e843ea81e3015f15ec0ab4057afe20bac3a08351189232cc0a88c49144e26fc65940178b7e00f4b5e8017281e0e843ea86f70b7e1c1c18a8157277a07dc10a4017807a6004be58017057a5af41ec800300ae1d0449089911892330c6609379275d015e2b0815d02b21c54be5822304b2015c36780af12be111caa095be80af602cb43853928e5005eb5e815d0b7e121438a83d90d3a1bd4ba4829d0a4e015c1d093bd002d015e1ec86f52d7a1a74ba4829d110e05642df80032d0e0cd4100857b00ae26b4a998a5305a5015e37a869d2e925af40ac83d9110e0cd4100857b0e2a12142df82bb0dea1a74ba484230176015a15ec96d140224a4486894307f627e214ec68102ba05642df84850e2a1a74965829110be257c2b0845707d212b427c403da9a6000c948803d06560d4415e927b029257f441b936305260f3c99d97cb297256c41a1829d0db60c6c48385950a464f9416687c90aae23ec223945108650b3648888810e360b345dd43178e822eea01ed2912f9649eca5c96c707ce56c41a186cf112a056c0a4890700060d441bd860d0b2a0dfc8c79211312a074c210831700790dfea5c86cf2d8e0f9cad8889506a20a4c1ec8591265e1a042ca95fd107a1e4c1bf951308925d7c27484e52322625411e437f812212d40cc81ed0bb610848c6989506290dee3a08cb286a3160c2bc8cb286871b3c34e9749287a115c2ab432b99420f845d242cd87c21b8c66042bd99660f845d542b39fd63b740c891f482eb0acc15e818b02ea3a4a15ed0bf02e23b42159d09b221605fc75142b1ae1a0ac40c581751d290ac684e817f1d490a8e04a8c5e853b1bb43788c04852f0d146604289a922608c562427b913217ea13ccbbb07ba2bba128c2b10c82083492f8cc0848f0294b32801f12ce103a122c69f05fd090ebad956884675ef49929310844f4dc4513421583a254b4ade879b09f6194c10a82d684070f4c1eb8a9084031bd431682432ced078e37a862d0489077e141863080f7113c37685230b52509c03d416b8dee1ff4a5e407b8b5201ea0abc41f138e108a0a7c69f13b104c61f083db16f9034633c80d082475164491946a821f4b0c3c740fd8de22192068c449267d02e6195894f15361bdc9e6405389161224029802a8113057cacf896a81071c3c31e407b82a25c42026c7150a4e0dea021c1e309d6079200bc6fd0d3a1b7427c845712c9000e003800b00f6013465e83d91936010c0018593002e19940448ae507c6020c2e28ca91472034429180b9042214d403795910dca1c0c37a8bff19761784a4d83c4817303f42918ae50cca277404880b908f6045465b88d5112e223c3db88330a8a0aca07ec3050fd61fe205cc09115ca1c246339705292a11cc3f586b710f62d72041c5bf268a020c53d80b881a332f46548a390a460342044c04324f601ec0268c9b0086000c00b8089042214f407e93451312171207ec04300f6005c001804d193602241088cbd187e0f6c1ec859314f6319c4d080b90b7e32a422d94951ae61b8436f85f7176632dc37f8226817320c43028093a26643a40b88efa811332f42c98093268a28e40444093812232f461f83db13ba164c53d8c670c7e024c08b80b91952) (ReplayFast.packedGroup 6 0x1b6436b83390d965d4c393816f0c9a1cdc29d895d0d81066e0308435020a14ec0cd433981421b2c383833906f70e9c00b43398d960284383816f06720e9c223433982de1b2c0508707074e10ea0cdc9f12ba105be0b7801701421b2c043416f83361934393816f0192263c39b83d882df066c326816e83371b2c326837b0d960284383819b02aa157c2e385c9254658d419c419b80c6104c0cd833909e5066e32686570da258d40cd85cd05f5028603084350c9a195432280a10e6e0f641e6853b25061c8c204800313e21d644ef44098a761954941872700c210d43228409131e130c3ac8e4c88131b2c32a86d10e4e263c29d9283093a025a1e6c6d90bc61794213864d01421cdc1ec83cd01921c9c4c743cd8c9a02840b7c73707b217942f3845d0e4e545c4c78d0f1b3a34b472389c302de176c6ba8a471a7e1022050c061086a1b2c32686550c8a02842208003089e14ec26183cd0e46104419c87330b8a24bc4ef84910b0625fa227c0a10e0a018421a86cb0a7627c4b0f8a3f0845110605084410d96193429d83cd08220ce439985ca888f14ecaf2444386be09f431844418876018421a86550a76047c4f8812d2ba2290221dc061086a1954961853b0a0e27c4b49833881431b642f185e50142109e0ef801681431b2c32680a106f70dec4d8855f16850286365864d02aa02842c48b4281435a4c19c98612a5a028440b801f0f5a04d41ef426784ce109a21cd36f044e4df2213cda51b9d103e32a85e90bce058c49c440983523542031c0632c46355c0bc8d1884cf099c1308da2879b0f346668d9902fe355a201c10b11b5060633b8d9b1ab206046c543fba5ca1e0c1c186fd2bb90fd6783818f1cad0f364bd8d710316332a1e5c3cb1b0a050469943cb827e051c69e43c5880e10045e143c18d9e0c8caac40d382e23b1a004c0d305ca00221dec4692cb10eee38a92c487670f7450f43a38d9e21621c6c38d06da0dac742901702e240a21c6c38d06de3b0c87f817121610e7649882d3127a1d4411641a5834a06dc0d5909c834b40b40d2901a871b40c47448171203d0e1ec1990c486ff58646668d89031e34620b3c08d0ace059a1bdd5e71a5d0d161f083e3140509561c195b504a90c5e12893cf035e07044628a1284a327f412888b885d70bac18b8835205d0d0e888836f21fd0cd629d8aa304050cae027855f0f7502a60548f42863740740d48f32862f06ac0d2901c85d7445c83481a121990b1ebf882c703c50b5e1f083db14350b360da8e60858f100c50a83e112390af6136826722a10aee08288da80d31f8c3588068855b0d2cadc42a394aa15e42c18a58815b02b490786ad23690a767fe818322550a4614888c920d20dbc8c540afab8602ba14bd16523820a9c776423b8476360a148c8c906da0dac82442898c2e61e2135c26b088109ee9a491fe84f3215444e906484bf3f8c76b819123b509460c581871ca9093607888dc8447088c864424ba3b643240be8eda848f3e4c7e683711fc903e607c8fea847f0dac8274229828a08a211dcd3519ea361c1208d7e8467060c7cb422982823e52098c655151902560988a5b01290226771808921a1088e8118f39217e090485a4217ae06085c0bf817b1ce1085e74a81911f4502be14780af05ad080e4d089a5141229f2100c2ad099a13447c041fb81d6548a057d4ad25e60be2041c0af010608020abc157205d077626884cd1ec1072e020803f1e41057e88b90cd02de3fb20adc8212059055e7ca81831d0d053e8678fef02ee3b8207ec27525e903e688a81831db902a6786816f1e6502560988b9c811305dc7f8407b9faa3b240bb90b880cf55fc13e86790451005e0058007002e085401e8bba80af15e44164017807a000c02b80892fe2005c001806712ba0d4410a8c49191632cc18f815b02a211dcae6882d107a206c9ae977d07722d9c1438639061a025403d8cc2812b322c12280a90a1a1362033c017042a322c0448c492fe2000c28680671986113c04a8c73281e4d142c4879f02b205740ee81d308be03e41fc920722324b0cb80825e81f3280422a847f0e2a0f6434082910cbe1a9c18682f9047e092c95485c1180e497c4d788872dfe18c4a90870311ed0256661859d0e1e1604a0389550cce22ac40d86252dfe0a2c4078aef093610d4adf4067802e000c04482151916149c2ce8a010e2a5fc41ec86f5110e0254a07934528ae1e7c0ac81dd1982053c6039687066a03f4103862500ce0fe4c268aee80cf0f6437a8887268a0564500814f066a081c0fd8c070de2515c66086630bbe1624a0781d30292322c286868b18920c7c38789ff13f60a8495f8b67051a5df4b0987ef0fda11e423a884f01f2089c1a285250d661d142ec87c721fe019c7a2414fa81e4d140ee815d0b121c541d0941b11f103f6421833508b2081c31040f981f2271cae5920a81f34e6cae08452812b322c001850d0d16312438797f118e614642c084710cce02541fc8aef1c0a0a2c9469310812b0f6437a88870a4e322c001850d1402312438a97f101f22d9c34f977b061a053c14782ff1086072c8fd824d12be025401540f98cce322c23885810dea1434345831f0e1e0a3407c8cc10bbe505443397ab2eb21fbc43992c10bda5f7c17286b281f318acadf84352eb214e471f40b9a586182204ad2e91116)) (q (ReplayFast.packedGroup 6 0x5c09a443da9160c3421e83a9069513169a281632b4e0a9208ac58908fe0452152c4c505490a562628294853b131414e4249898a0922008c4c50021046e262811a8a1713142bd4123898a048a11ec4c5047904562628114816b131405a4507898a1f3204dc4c50135125e26284968617131418542ed898a0bb2281c4c5138d0fbe26283ee87d313141f44501898a234227cc4c5104d13d6262897c89e7131442f44f1898a2562276c4c5128113a6262893e89cb1314b3144e3898a24ca26fc4c5124d136e262891489b3131448544d7898a242218ac4c50629134e262890289a3131447e44cf898a23ca266c4c511e1132626292e0805713140154073898a01ca1a1c4c50f09056e0ad88530685056e0ad9030847f05bc07c836d047d11ceafe855508e61242262c00b000e1f221dcc15107710936274824c8987409479d81c1152912f60d68f44896f000c257447588ea4732152c111054a0592100c201129511d67b384cf23a10dde3498376852b0a5425b847486ef1bbc11a8376896f0c64446449f8b2a127a25ac697308512ce3ba86bd0fed12c635287c2853f058c14f44af800e297c005873b14b912b61a982c2895313d41c844a7ad3e23321a5c2d3126224f41a5442f804610bc4a644a38f9e3caa250c6110b5d127e0a885792bf507fe95481ff25ea187224dc6510aba1cda23bc741164910ee13984768767157c21d86f30b9104ce1d9813287730f6c94e828b307e0ee43a998168923002c62b874118a9120e18f828b2d810e4e0a093ef072511e6289850d18950fee1cd83fa88ef55d44714475852a292a055ccb1015630da238d5bd09f61a7422e427584ea5bf204bc7b3103a025c51e446f8dee066e1e69568814329bc0cd80a0853b5c8c1244157853a26e46cf40558f1e055c02a446d87ca10821ddc14d02a228ea004c00907750936004824c878300241e040678012019a231c0090ff901be004806e82470024091416b801205aa230c009228911560048a8088a30024257444f801255e2223c0092f2d110e00485f688830024442443b8012261a21bc0092e1510d600484f088530024bb7442780121c421bcc00906f1016e004805a88230024a79440f80124b4a204c00920d50fd6004946a87d70024b4b43df8012506a1ecc0092ccd0f36004967e879700243a143b38012555a1d4c0092aa90dfe004954c86cb0024ac843458012557a19cc0092a810cd600488868633002497442ef801247ea161c0090db90a8e2cb8318853b26ec6ac42778306399a133c2670766282a133c017068909260118029091223aa0abc1c502ad069e0d3878e84830f94a3b42279ed23d541b78f22814b5bb4b4980a5055e007c09a421b8242041c1e341df86d204a409d90388157053405541bb95125c520d5d303001203a417741a7834e0152050ca6f01422a743b4901e834f06cc0e383f51e85066e0d98a9c831306240cd81bf0366071c796419b831218dc85381bb1e9506260c4819b12d242820cdc1a703623cd20c4c637225505be14e8eee82ab00242b088d2825b00243d440eb875a089a064c149153102d64ab8890807704fc01d40a1834e2a3a04bc19f1351018e2e7899e80c30fc410d404b8586274a023c3a1105d00f61df8168807706ac2d5401181ee24d2006c73b1429002600480112aba003400b401180121144008800d874e003436586d90bc6179422187068023002400b9481114d00360048061086a19140068047002203d429d805e8023018421a800d0caa191426180470bca179c22e80090d961b5c36c85e3007a00ec38c8707002e000c641863104ba14ec08f800b27825a5409b884d1a9a38dc6708e411bf205042148010808f1b2c36c85e30bca00ec00b803d03be1c1a01ec37b0077002436585e30bca520420a87a4801b0024365864d01da07e4399803c801300ec00684470d9600247088086801300ec004800d086e111a006c03b001214ec02386d9001a012c40582768097002421b404799de2652006c03b014217942f3845d0a7603c400486cb0c9a1b449618335008e025a004c03b0012111c2f28061014214ec21a86550c8a131c36585e3149a1b9a004c03b014217942f3845d00c203c403192c30822574cc158d3f2cea601ca969403066e012c15083eb001a0f2c2478267057621040cf8d931a0636bc6ed80091c29018e01d853b0bca179c22e86cb0c9a1b449a88063012f025c39b864d0caa25742d98503002e047c09640638076028429d80f10d961914391804706b21b9c08f89011c2204b4031952125ce00f601e83d880c74d4436586d92dd20f7c1518d4d1a1a37e46e482410aa1011e01d853b26a2005ca3f403b814200ec1bf836500c500ee0aa800b02de062406489b10bca179c22e80a10d96193432a8737007625742c885b30a0622dc00b804701960ea4211403b8c9a1cdc1ec8655016a000c01d859f0b46011c1248984816b193439b83d90bca179c22e86cb0caa1b644c78503008e12e4075840f03360ea405a419b8d9619141fc8785135e580c383418982de26c405085e52d02157c365864d0e66172400b95690bd235043d5825b0bce1174043864d0db2178c45f416faa5e02860b78061086a195432283390336130c050853b25061ca43ac8e0b1b32062467040a182de066c22380a10d961b9a0cdc16f0336) (q (ReplayFast.packedGroup 6 0xc3bd80930bb6048c81b405b84060d4c18781e5296a000c2ea86f71b36016a04cc33d03aa005c00980e701320e942644099802e02dc04c8edb1bf6092c8d6835d06a60fc48ab82a70a7a03c48f391f70c06235a078c535067102de00b8337033e03c420b80b7024704041b68392816f02dc74640f1802e0cdc0cf8075083a0d741a983f10be603bc6a7905920860a9c29a853d0672180c43181cc81df04041b681410b1a233205bc17d20e1026620b8419049502261dd8a58810305340a5840b1781004e10880e70102004c20b84151fba085c5078089013207540fc408984da04040a0836d036e129a009c089002605f473d40999f3605dc746408589d20d8a040cfab1d3a063c04480810422039c20b84151fba085c5078073013242ac3b287df0f4e1d7485a86ad0109026613e86ad21e1020608b809102ee063c044808104220da404c96ab2045026650780ef06da085a040c117012215240408211141e03c410b80b7028a045c048818f011208440fc8017082e0cdc04c8fdc81e3024408b818f011203be20a8210816f03cc07a8fdd0d62290a04cc26d05ca22b4a528770810b0c0c87840818102067c08b8091067a0842040c369033e04e416e40759d1a3b4474e8eed0c263b6a033d4090102112403387130c9e1c5c03a85890cf256bc92f847b09961c1404c80732ebe033c07680ef01ca13f427f845d0b92009c16d819f00064e6c95481370e0208ec2ed8d4b1bee371c6858a6d1add019e03a85890cf21124ad7940924be0264baf9665010a1114033845d09f6005c2e44085889219e4ad78099010a1c14a0440998a2e01ca042c679089256bcbaf84e5089219e4baf925f043e56bca0480733106026426686ff08521092040c53b00e9019e23d87130d42019a03ac679089256bc23d84c7268e03c4c40405d83aa5ba2019c1cf027500c6bdf81870326445a00dc17f11c212bc082985100ea048c0b38031206201e475483eb0e720aec24e91290a961594961946507ea5bb426e9701016e1bcc247801b0966172c2658515104a20fc2c383e30102445a018c17f30a201d409184af006206a401988e102ce51fc2af805d07525f4476f83e52585017608289e9031a3dbc1f281208067041415d8165010a3982018c4af03e223840b381051d120fac39c82bb093a01fc4f484df031a41a4c0383852cea1864830826d031600cc0189077207e0f941f384bb2dda01741f6823083173c8c01f92c30a7a0ce419b90770cf611ac4bc416782ce062c0d681b11d120ea4791418b950e0ea47774167a25640c475481c307523d12091c53b0245049e17882088247049cc288075024612bc0b3818b035a48a20b3c17f00ea0494c28812311c20204257412782fe614403a81230082041447084af02ce14ec0928127010314d4961853d07460ce41ae87f30c060202093c125012204140f881ef0316284c6a094e910761594b7a92c30a7a0ce41ae9219006a1afc1359164824b0244be88a4e824740c40c5853b20f501d6c28817f095e4b0c68081f919b60cdc1d380cf01ea039c09180752872049483e8a830b6656f427d86530d3a1174a2c829c824b049c0a0819504da049491281c31ef106567af81c32385049e8f181c31ed1049602083990fca441429e921b03863dda091ce891d963b647758041028209b41cc87e5220a14f4774407582fe614403a86f30b96132c2e4855f0b2607e407380f519b6340496181ed029212bc091905520f23c8c0e4907b0f2a065424a925920d20fc41ae83e5131a2ac454f93af05a9048e0bf985100ea1bcc2e4855f0dea1b3c0fc80f525860e9c66d84af0372048c0d08125024e2fa2091c123238246a40ca826923620d748a34123824609b413091532552460a0dcd223237e065409191fd06ba458a0d0c041005a05fcc2880750de6172c26585c90abe07e40678cdb258612bc0d091c1032a12548d8970707ca1194b91967b2379068602086cf074e048c0d091e122a606541ae91d883430e9c19b83990fca44140d0835d0839068629e916082470834153835f07e202da03ac1f901ea4b0c1d383370016336c680810511c2048c0b493f702ca0cd42b28075059a0d542fa8a7f1dbe47f483491b1057a47648ff915b028212543b5965c82ff12bc0de817f034204e410981b903f2039c6808e990a760b740ca90cd0fae1bcc22142138342520427281a1067a05fc09c81a11f4e3a640c790cd082e12bcaae8068834305fc09c84af214206f412783a91d32029c0c5853b21b505fe257817f0a6e029cc2881a104263aa20d0c1a102e23a22166c6cf10a105fe29b8139067a12bc166817f02ee0b742a3853b1f2d151e25781b50a763c3a166c2cd1d1114de68084af037a0ea428ec139049d06f638b87150a6d06e6c2880a103f2039c54a8185830a06f40dc8f22830b3cd40e1901e82e714740b981851f4d15162a2840b080e2d722a2cb0d081a2ffa29bca571acd120633f84808617058c15242d5aa3e5d8a071c30b051e1a0407182d5013a08840394237846e1ebc3ad42c38a560ccc161452f802e16ca292c14d28b911de58f800b08ed094612881c727a9147e39c878e87a70f4ca11451da14205e47db45138d3a4952112c62f044a18021a2ca770dee1c5c1a2851303ee0f32289c7fb10f10d161d086f70e0e52ec53b8717068a) (ReplayFast.packedGroup 6 0x2c32010c02101e60262010c41701e6008419181f90b2e000c079956902d614043a6806a8043008420c800b01862642062ca31178e1004589405b880a103423b4021862a0404079805b03f2005c1b484170832037400580c506be040c01094b50521008653f873f0041040e2bb92dc820303cc0fc8017082e522ca328325054503c607d83d714d5034e39f80d281bb1064061405b99b6037400b40338066016a077c0ef19761cec65c40ef8e7e1d0466140e387aa1cfcbf840dd882e106427c836081871bcc06140d9880e0ff423b40d38e8229a2062c6cf018713e438340ab8e7e12ba04dc00b14d1024e3a0873f0113002c6244081aaea0c34adc4061848e01847e7836f1f2d01861b6836b1f1d017613c809280b7537c1e340439dde39840e18e88801b003404b4021b10a2ae41ed8aee8027004c01083a900771c4c38a8d731c42172438b87150e260174055402180265994010802787e2005a010c0132cca5a4c340807d01ca00ec010801700c2030c02181e5004e436c8ff81791ff6142c18a83a50442517c44f956f01360a540fd8080804f004cb3296930d0200ec010801700c2030c0218089018a067ca7b805b204643bc07189b30ec60e9401390c90b2a167c307405b8042004c01d801700c2030c02181e5018a0cdc0cf805b20e2142c12e83a501de476a044d45325ce0224b0d92a916c50316b4996e700870764021405b802600ec010801700c2030cb32856329ee5a4c02d80e30e5610e439e89b28087005cb3296930d0201f4072804281870f64a5a85fc80b7008400b80132cca5a4c340807d01ca016c021c5fd0186586c021853d1105030e18697b916c5016e1d7817900c2008400b803b00265994a7b96930d0201f407281d90006031402d85bb01a607ec04092bb09d200acc1e80c3051e2d8c22f891f0c362acc18c86fa80b7517c02d84190875034eb3294f703b20314b4980d301360d9c807825328162aca04dc3190135034e36786cd307a0dfcc1c84ce818b02245e48ab31291022697398212c350206215842e80c30084009966529ee1c4c38a8d731c42060470683af03b2393c02e8ab308b501763978e4e804300ec009966529ee5a4c34083a92c6a1cb438987151ae63884706830d16c602ac01081791bca02041f08d2b05ae61441ad8d4f0c2637ea02dd45f05e25b7201dc0132cca016c0f68677075200ec00b405b80265994b49805b1ae642941d481d907b2005c87796e70d2a01844ae80c307f5016e009966529ee5a4c02d805d002e0cdca5780610736559c45882c507f61b3420d80c324d607644ae91f52452474c309909280bb0ea439686c90e2a38846a78e0d2ace00840db82d680b7004c072805b075207e40c0405bacca005c0ea803ba95e0e6c5394021894a0222009c05b007642940098021002e080c1ac90c9028e0d74855826906a63a7406c83371ae601741c887e5018a43bc0f09023071614d429e833921c211ac87840c59ae6164c0f2810308861bdc09b405d8076080c010801700b6004c1ac90c900ba436a05bcae50e762b8a02ec36906da52d4811403b8042005c02d801300ba436c811803b06da02da01dc021002e004c07381d92d16016c877805d016e408c02083371d3a00b40a0803b0a86439c0fd88e50a7a43a412e90e101ba0ef201dd02302820e3c86d8337033e00ec09783832ace22c437e878712ba1f9c06183910cd609a485540b7874e432201dc337071e050409787870fce4b1c1c882b7217e02dc85a82f10875009e19b825d074a43240a0836d0951008619e80d300b6004c101802706b243241ae90ab066e42946b996e920463a74221803b217e03a413982f1018a594401086fd0b7500ee153803b21b5034e02d80130406009c1ac90c906ba42ac19b8e9d214a5ba4811813f008242d41b780d301e243a427584e721de13548738543025e0df43c340f181e211a429e90e081e309a406c802d2cb1034e0fe902306de09a485280d9027e010447390e901a6119423490e7287e4382069c23710b60b7c98190be804f004cb048026816f098c134826d216a42ac41190be804f004c090805b016e4aac87480271d3a429406c80130a7a438423484932ca6439c6e987ff104a176c3588515217e132c9a940b78026016c85296e921de13542ea84ae8127465413c907b06de478202dc05b1dda05c489480e70126026600b81f88127016c0098eed02e244a402e907b02fa47fc1ac91e101260dbc8ca80e7082e470435683032455024e02d80131dda05c4894805d20f605f48ff835923c205041ae916504d20cdc0808093033e0e52049ceed02e20cf4894405b8026026402d95d7016e03c41588121004a285c049836906e2034cadd86f507bd034e069910081270264009820300b6005c07882b1082605d409081070212024c08b8017079e048c00583a11432288c5188151076228ac1a393450ce22892091c36526660a4c14c8a0481e30264009805b2bae02dc08080170126080c1c7836d028223343c387e701e20e5c131826d02ea208c06985ee81e30264009805b2bae02dc0808017012623343c387e702820db40788269072d016e04c820300260cdc1ae83590562016c04980f104d203bcb7480b681e343e40b88eba816f3a340b8903681275ba44cd405b8026026402d81e1033e080c1ac82b1066e)))) (q (q (ReplayFast.packedGroup 6 0x9cc1188339051a0ffc4b14075800616042c1827b0e2a4a0c278965f036d00d6100819280470bcc0e181f9003e0e8c15581eb2b2e164c00b83e507e2000c29e802106ba0cdc08f82550b8a00d40118741052d008e0e183cf03da045c0ce80750f264ab442480230bba141425f967b0c3d0a5e23d848f0996067c04884c713d605cc7bd90db052e546a01ac4cb0042005c19b801f033e53bc03a87410a4200d40b997690606119a01acf7b21b60a5c01a951a84ab0e8c0f585350e2a49ac2b7833925b2119a08fc1c303f2007c1d182ab2b2e005c00180210a6a160c2c0811f00e6095438a926b2d4a121417681b7857e19444f081b6855707e429a81d903a214ec00180130ad650e412ac73f0579070e1ac802481df070c25e4043ab62095412980ef2402470c00c80430556086a077c0ef059e41cc82d904f20ce0aac1b5821a859f07047b38f6d1ee60aac1b6821a81df3a3c0e08e668017002c07741b7801606da163c00b058d0036005800c816f002c05b40c38016030a162c00b14e9020e005808283c7002c0f1409580160252161c00b2fe10af600583508177002c05d40eb801603aa15bc00b2dfd05ce0058172856b002cbb942b180162722153c00b12e10a8e005866e853b002c490429b80161a8a14ac00b13210a4e00585028523002c1ea428f80161d62146c00b06ad0a0e005843e8163002c058427d80161fd213dc00b109909e60058cb484eb002c660427380162fd2137c00b149109ae0058c3484d3002c65e4267801630f2132c00b1931098e0058b5a84c3002c5b3425d8016328212bc00b1915092e0058c72848f002c5774245801632ca11dc00b07f108de0058b76846b002c5dd423380162b8a118c00b195902d62689837016a4ccc244848b066600aa110c18911b6069a0fdc1fb067500ee470803a843f55f4009421b953e002c3a08aa4842f002c3ce42158016085465e85a11941085600585a70b723262109c6f70a62113a106c4d30e0d046608c8f44824b049425693ce825f24ac5414071825e01c2105c6f502d5066e37b87150335061e4c48187122d07fe18f8405076907f610788030fa20d220eec1390dee0f32051c47503ba028a0c6c4070d0e0c84463818d046a1f6c356930a829b15fc0a692fb06e507860d6823283b7418488881ad23c5064e229838303b5063e0c7819283b7017458340c98192130a0d2c1a5218a5c4c88841d78b1e075c0e381b31e7d075e7b381af2219075601280c4839f503497384852e1e0a740f081bf88ba1562097c9ed215e0b9c798401f803e04bc7fb8016803f005c09b810d296a499c1f981d5004204bc17c801f039e31140eb9439042a05ca097c1c9082a06fc00b83f1296a04bc0818362837f005c0fb81c9082a06fa029c0530ae107261bd80c4803f005c1d3801f018904c61249847091600aa00fc017003e072423f848503ee04c4245865d03ae073c27682490a4e5d4c28c81db023e0d74015820b070252d20edca21090e174400141c983ae073cc23801f83ae50e4097800307e210540ea81cf03ae00840fb81bf296a04dc1b1801f02065aa417c856d030a28820dfc6f712023fda0c7c3271eb60b847b341858392167ca8441098b361494a6a924881ab0354136810881a7002c069417d8536109c20482fe82f304ac358888a82130b94af14107830a07140e381bf1e2d02b68db8ec903223f52012c02507561392012c0172aba00949618021082a1c143038623031e02b2071c55f28fd0266ad8839c804b005c680802480e327b485d403385f241d417d4025804a002c20a802103b600cc04189312802038a019c415004204841378109020e026407a80ad0d6238242304025813203d407383ab07421054012800b0042084c00b807129ee00cc034817880e3005c04181e305a624c4aba9401058e15b2012c01700e20f24010820d042e002c17c955d0106084c090802504ae1bd4122865b07bd01c600b802102fa0a64038821703fe0be2038c07104e905f600b89d511c200840fc948101ce07f417c825725ea1bd41e5817c842f005c19e421380f61ac40a741fd804207f4ae1420d851e0b64323834a840b094c97a87c283ff0084ad8825304ae0a6412281fd81ce01ca0fdd15d22ae0d048ed41f1a12646941b791f483df0c741bb41e1a83a12e443f41bbae2a1a4478281ad0375076e961821a839b079c0c484ae83932d5c2ca8b4e80ff4b0c08282b52d725e8403f81d328ca12320dec0db05ca561cbb141b984ca0b3c19a81bd037251fa0dec2650e6a06e4aae948109ca13040fc80e70042002c1028759037a13ec3cd85b30a8210b44fb8e4f0a565b5ca9584d8837b13043ac84a1246e1ac48e941b9859e099400b81f7010e0a0c03941b7892231446398bd7166a18cc6374067a8ae019a0dad565098a0cd20d0c6f7034106a6036817e8343118c3df4195874203120c9d19723860b8c7be418d86420a343498235275221a43ee8861036a1d520c5c52d086505ce21c8a2682bf05cc0af4031806209ea0c3c47b08a105f6470844681bb13dc06e4179802e099a0bbc57f077105d61e8848282d700a4289416584e207fa037c53500dd051e23e957082831c5c161413f83b6307a097c6d507810316062841c824713342834101888210da06ec0e908690316010841e818703143a084af078a) (ReplayFast.packedGroup 6 0xd4017829d052a0084038806101fe1d040b982270ada54bc43580d72a061dc43bc89b7023a051483040358af20a6c2c1807104e605ec030402f80ba088c2298b0b02a211da015c02f0002008c00b81f70056008400f956900525da4001819f0402148401a96bd04f6004c022403583ee148401180170042007cab480292ed2067c10081d303a21e6c0398045044a25bc147402f800200ac00185310d5254542df81d10046005c0fb8021003e55a4014976925ce0804290829d031e17444358294805700040fb801f002e008cab4802900e6000400b802304020864015800703ee146c00f8003004200bc29886a9006a07640e8803b026100d6100802100460004001801f03ee146c003802b002e086401786a90a7214c4120803503d605640ae83e90236117a01ac0230002005c1b38007056200040fb81d329de00ac003851b0006008c010850d09de19b414e402f802e1a64017803503a61714293803b05d900d6279827b006900be0ec821f09e60a3a015c007000207dc00f801700460084100956900520be40ec969303a202fc0398219099a00ec029895d006d00a610083030052059413888e4805310c41b14001800200a400385ca8053000430581dd03f203b407380cf2aba008c0108201005200bc293802b06d21bdc22a803d27ee017c2478115139e205411d808310ee072c056825f045209b49ce839700b21f843b3877700d201ec0c8853f136d01ee7868e732a165d8a034cff103f626da02fc03d005200ac01780230a4e00049fb85412e46182c0ee81f901ce5204aae82010896017c45d842c80bf121410084fd0e921a74496403d805600bc208832f065a149c000860b08aa16f4242802903ba07e407680e72aba008c3eb8539007a13f41f78653011d00f619682010079010e148873f058500f6010803d07060a249cc403daf92570c1c1823b01064cfc03d814f000a1abc11c402b83f2039c01e802f000216f4014860b03ba03b4aae80230402008417c802b27ee003414a806110d601740c886b11d9500f6017852700021214014860b03f2039ca40955d0046008410080c5007a094c12c8207057d00f605795c30e921a9411d810302fa4af422b8084805f51fc0004029800251fc000860b03ba29dc0fc80bd01ce03b401480232aba16f4293802f02c6157c01e80210e9500f619c95470a520a92017c60b03ba00ae010806900e900a637a816b0d3a0504a0085c9090a0cd4198829f005500060fc80ed01ce557401181792872000401485b3005e1bd434e814109fe21d423d80378d5227da017d55d03f2039c27d80230eae10b401b86a88053039c27d844d0f36008405e871703ba29dc1008023048250e40768a3308e200a4b70820b085601d401e8021005e1fa201ec6ff2a8e0554ac7933e805f085401798730b4e5e02017c2150e7608543a08c9b19762ffc5d98545025207ba000c001287201d2000c023000214c40dc4001804655740fc80e701da05e438b81dd287204bc0db84590146062c0008a77019e52040108201011a5b5c1028099056609b401e828f00be48dc807923508ca00ba01ec71703ba29dcb6b82050482603cab1878905fa08b40fa81df007a010a04cc02102f21c5c0ee8a7703f2039ca40818b004655740769439025e06dc22c808d2dae081410082410a721aa4c07867f05fa070401e8099008507060108717287204bc0ef408d93ee14e43548481092e0cc404641b7831607e4076955d0046008498c8216831705e4a1c812f0e2e077453b8201004609040fc80ed01ce52040108527038200a424496e1049214e40c5845f057e1bd41df83c3036e0bdc02141c18a4e05e4a1c812f0e2e557401081c103bf0ce43f441c18616136a0bcd43903f2039caae81792e4605a4238822b025f04bc4c940a38042416c7b380a303be07048e1422b82f25c8c0fc80e72aba05a42388459281e5a64010807504560a8c1588509094607047c3417983f203b4aae8023004208c4b4598471466126c03a812f02f108c60fc80ed2aba008c0108217800e16cc0bc41b98a6606e2100c3a7004907c69a281d3281d026e003809a832f065c162411f874e047a05ec313017a12c2057c30d084607e4a4084e525ee02ba0e7c5bd039d077e257874104dd07262be8a8b0635070e29883b2836f0b4c498958f2b6506763de91390bb648da0cbc7410e7e08d20c9c413006105b61d080c5048608ea08dc6f502361c1a08fc3e50189045ea07849081eb056c2ec805c81e704eca70408d8db60ccc1fb802a80ff16840f981de80770ca4c1c4023811a008c29d80ed01ea14f4260803b00fe110c38280c480771c5414781f70075023603f8707010e009203fc0230dfe1bdca5a853b0a7a07dc07980f50dee1bcc07684c1052a01d403f84910ad2119c31186ad069d01fe094834c80eb034c257405f851e16cc0f84023804607e2022c50f00ba114c4774023839214ec0fc801707ca007c001853d00420aac1ae83a303860f3c29a81ed022e008c0a4807f020a074ca1c959700e601d40cb878b1066011402f8339011a597c28c8466811b052400182db02da5474046811e80bf191c02f806a823f0ce415f828504b65a34290895d246e11cc23c4045a81e01144a2816d2a3a0ce415f82f5071101d600180170b0615e403a940f2ada251410b82bd04d6)) (q (ReplayFast.packedGroup 6 0x1260a98048804f1c5c013404b838a03ba024d29d076e18d494f403d802e0b1a01ac017074e011a013d6c707ce10f2012d48b002d008e01280231ee606bc9004025a22e3d0c0e3911e804706ccbc54015802a009a00fc0290189006e08f80168023002c01e80070032004400d87411935006e2d9947f023e065c370829500ea04a4839800307ce5bcc82d801b0846028410e807f208a32a457282a90299004600382950032047c0cb800b007a01d420380230e82326c09480110b9602f41a18046802313d40a4940f18ce0a0cc1188990f220044a4b80a515ca281c00f88ca802307b40128199018a0f9c503400b800e00f4024809b052a00642038023013609a400882450b36047cb7981f30036525c123810905460344005822f28fe43ea00dc11f0042004e0128004802300041348011053203cc2e580348023026c13481f3023e02f40259497048e004c00d83c9018a5ad4961832b0021004e24286a50532047c38b82fb096203cc15683a9002622d4815404b817a07e2024c3a1008f03140018004808b0364061403d81561014205872b052a0d1400a4011802226b201dc5b32f0e04e201bcd9f1aee05c467340298006108a005c275048e083c11a40058002108a001c029000e000c0cf80050036182c013800b08020064011830d08de08ea011c29d16b9002e00d80210052000c0cf860b0016008c0ee802f833e093c9fb8a128047001c01180210052000c0cf85730fae601c9e796e9005d008e0018007000a006c0108027029600a40cf81f32142601c9fb93cf22525ba4011903101ee011c0094027812630fa011c5d90bae449a005c01b0006067c01480230c16002c165823b00a23fda011c0070042104c014801b0006067c00c829500460c341658209001606a40f98d8e804759940288023014e0e1cc28838c80474fdc41d93ce8037000c0cf80070052104c010871707ce0d1400d8051052a03a41d4800b0c96008c104831100e5008e38b819f26661b3c099838d0349006e1f28003033e00a401083450a3a067c00d81c3300e4b0c18b401b833e04ea002c0050006067c0038029004200541a2829508161cfc0bf801b300e038c9e740158e7e008a005c0dd0355001639d8003033e001c014859308260c141e780050016065c2e4926903364d7414a88a90d124a4a005c28b080a5e6c3f7935d0f6e22a49f3878d0e7e002c45d8278800b1cec00a83f10009005639f8232800b001c0cb8003080a0eb411d96d3061a4d74454873f080a098c25a82648007000c39f84b6800700ac001802b000e00f401b86f5082622ec014859300420c141e78741004e091c00b83e5010e022412e82810516135c039826128f61f4c0748005052a03ac24c86f1002a092c02282450e2a149c2c48124800b06847fb804d0c9e196400295ec806f001c01e8741004e091c00586870052164c18283cf002e0f94044825d0e1e0a2c3768045048a16fc12b850d1156092c01b82b70d66201c01d40458a46015c24f8151105620f40b6935d10ae0a5201ec6650cd2009c123403b8b7e09744498256806f045403385c48057001c03a4029a87200ac0108029006e01d4a6886f712360f3201bc02b027200a601580290826008403a80a1006a0e0cacb956900964b0c0cb81271e3e06ec459833f0baa299201ac075002607cc81c8741042900ae01484130042009c01581e903ca601c0288383052a03d40ad85d50a7608fa015c029004200ac33a803700d600d41098016806f03dc27186f7041900d6031819c805700840f3802b026e52d408687b904fe005a015c0210056079a014c003005100ae37b80ca8053104c0108029026a04e4a68810d039a03a4b218300805312bc01080a1300e2384015802f0052059c0b781e12062049c0774029804212bc050802f0056238401a819700520d141494029895e104c010808100da15141f382f1037622cc0d98028806b0f94237806c805f238420982cd2586565c1f2806d003500ae01084af0142601c20983830056006c96183e500d900ae1c1829502b600ac030816f01f2060c1b68e8e805702844708383052a01840ad81b30306059a014c2f12b723c7c19f8a6480471cec133401f83663a3a00cc06d00ea0a541fe80928027034c14a81290e7e1d0412e400180560004009801903e2001c2e240198032004c000801f002e008c0fb95690056000c100943903d600a44ae802f017e50e44ae80170236031422f83f10f4627dc2988073028e0864091402fa8720804120961b14421d040b94029805607c400040198026008c000801703ee007cab4802900560804001819f03a607440f8802105f250e4ab4824112ba063c15c847702e603141f8873d009205dc5ab40138046000400b81f7003e55a4014802b04020904001802125ce5da400981d303a201cc1b381f10032061407880fb14d60c1c08d82950bf2002a00cc021031e0a72009c0010046005c0fb801f2ad200a4010976925ce08041208003005e076401b8035002615e413e8583057a0a340b9801904e500deb5e8000806b00040118003004200bc06081d9002e07dc00f956900525da49738201048201cc298853904320d9c01d823d0f46139c14e8035004203ec18385d109dd00d609588ed144100be00b81f7003e55a401480212ed24b9c265820104820cdc0cf81eb0b7e) (q (ReplayFast.packedGroup 6 0x283496193cf2dda03840da802280270034008846d2586067c38b83a9001a0044236800b000e17c49e78a0d02ce05bc01680db03c201e48188fb7008200c400981db04da4e743af815b0fca56e44c0839880271ac4356801905d23bc2008c00d068a067c003801129165194104813b003a008a008c003001a0d140cf800b0022004ca5c8333003e04ec96181930a3e0052009c4dd021d0046001800d033e002c0148209284a1b3c26e806f0f1d00360cf8007001a004405a85c88023311400587170022008400183c702be1b3c1ef4011833e49ec00580132aba0042009c00b068a067c0bf81f3188a004c00f87050e9d00460cf800d0ede029cb74877b049d002e005801b0055002e0058007054e101c1a2829480170d14012829901e6009c186800b004a522c003873b01760042013c027079e009414c80f30021009ea4581d50841002e0038345004a00ac013802f291600cc1ee800a806708d42058236805f086c2058246803b000ca4781612b6e0074195811f024100760cf80152dd2069a00cd079035a449a00ac01500310036006801d005e1b341e6402f801a00740178379008d00be09c800c803b00bcaae801c805f1c4c38b803300d6298c2d98d76801b0034015833d005d00cec238037090a122c0638033005e00aa01bc00d006704e409a810d082100c60a1813d2061005600a804b1e4606c4818402f820e0322014c30d0411008e01585b30b92006600c8a86801f0fc400740198f9628b2007c3e70011003605081e5005500260008009002e003cb9181690056003400c80830052514c14881f300460c3410481e3037e5fb404a40298012108400b800f0012003400c82c3010600ac1868209007a00a4aeb8a870b4e0a42014c8e1005608840d3810b0122059a006c009002e003c0b4855f0046001c96180b900620c340ca800c80470024210401991c200ac0118ab5027e0ea40828054801300e400180370012005c007816911c200ac0198561003217c40178ab5022200a435684611de100be0048003006e006401c816f002e00ac007803f007600ba01fc1b11e1e060c7304019807200dc004823b0542003c00b802b0032010c01f81af04ee3c5201fc00303ae037c2f5802f1d5e3d2c7df803f14ce03e201fc2e5007e01dc0a2826d01aa06f4184848f0a221f1404f876d01661462021c0170032003c0158015000600ee53384228033005c007813f156a044400396b1003100e601b8009079e005c00781690abe011400593ce80674f3c9ea8033038a06cc09f88c5133900de961800e806709449e7402f805e0054516402f823205ba004c017001e23841d484030576024401580090b6a00bc0b380150f95002600b800f11c20ea40158403300e108c30c88db022608ec1c289d502d20024356846122590026015980708460b441608385002a28b4004803300b6001c1d08096806700ccb5880fc802b012c0d981c71e31003e0008015001e005c015804d0002005400b801d923600aa00ac00f0002005c00a95d70056182c1d4824e802b001c00b800f002a08ec16082d1003a182c12685ca803b005411d800f0592000400b802b1452007438a83a9019a04b4211401d85a21aa4255809d0c16171c2e486a10201003e01b800f0002005c0c4802a801f00e40008017003a164c007803a8073000400b802b0072000400b802b055e00de2c98036807300742c980a0806f000400e80170056093c01b801703b900de00e8001002e00ac3058156803b000400b801d0c1600da00ec001002e00ac00e804913c9007600a8001003a0844001877b00721bfc221401d800214ec3bd800300c900560008051002a14ec0274015802e00ac0008043002a362c00e8057039100560008043002e00ac0f98053009e005400e80a90346358c02bc12d0189007607283a92c6a01f483a82ef0e2600746b140158002010c00b802b03920ea400a814b1ac5014e00b802b0002010caeb82ea80a3000402180170056080c2fe81812bae0ea40e44043800e010a00ac01504cd003e38a80170056003c026c3a90311003e00b802b0312611c00b802b09c2003c024d5d70141003e519934513ca003c02680490569013600b802b0b4a16842d385931466001c63f40458e8200560038045009a005400b8291032e1cec18f802b02961c5402886f70dea326c0368bff19760f4c0c687ed26ba0a9c3ec889b06ea608c1c78c67018a503c11d840f0b950146332831f0e2a1b840158527066a01443f6935d1136608c38f8c670ae611fc08a940f268a5afc65b83cb054a172c0fe88db0116061c5724051900a51e40ba82a717fe2b941d0830d000901262c98045002e00ac02485730b0a0144a079283092212142db8c4c80a3164c00b802b191a14bc2db93290161013639d8ca88093164c0228017005601246178c270b7216dc61f8c1b28a6073a024c291008a005c01580490b72001c5d9812f0dc20c7c332871f111e0e7c402947902ea5b045ae8bff016e0a1c352830d07421bdcbe482fb0846039c48040498b2600ac6468ba300924d7444d9823022d01260a581ff100a51e464d8b4924822fa2022c017005601343a080450b2616c42d6932918ed01163a08291009a15fc2a5801700565e1c33292a3008a01245c18c270dc20532026c73b002e00ac161874117661994370814d1935) (ReplayFast.packedGroup 1 0x1a8007000600ac0008009074e0012003c0c5074e005c004802b000300040088421001e00341a2819f02760034008846d033e002c0038013002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35376 : (runProg 6 (evenMask 217) (s35376,get4 s35376 0) p35376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h56 h64 h78 h95 h96 h106 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2284 106) 108) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35376 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z7146,(R u1 Z8 1)⟩,⟨(R u65 Z843 65),Z4732,(R Z7738 u95 95),(R u65 Z843 65)⟩,⟨Z1567,Z5494,Z1567,Z1567⟩,⟨(R Z2608 u122 122),(R Z6534 u95 95),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,Z7265,(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),Z5073,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R Z5725 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z6749,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4225 u112 112),Z7419,(R u1 Z398 1)⟩,⟨(R Z1180 u95 95),Z5207,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2028,Z6070,Z2028,Z2028⟩,⟨(R u124 Z3087 124),Z6878,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u14 Z662 14),Z4510,Z7578,(R u14 Z662 14)⟩,⟨Z1387,Z5332,Z1387,Z1387⟩,⟨(R u14 Z2363 14),Z6302,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3424,Z7018,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z7182,(R u65 Z29 65)⟩,⟨Z901,Z4951,(R Z7780 u95 95),Z901⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5540,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2663,(R Z6588 u95 95),Z2663,Z2663⟩⟩,⟨⟨(R Z276 u78 78),Z3882,(R Z7298 u95 95),(R Z276 u78 78)⟩,⟨Z1076,Z5096,Z1076,Z1076⟩,⟨Z1948,(R Z5816 u107 107),Z1948,Z1948⟩,⟨(R u117 Z2846 117),Z6777,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4305,Z7451,(R (R Z487 u76 76) u78 78)⟩,⟨(R u57 Z1248 57),Z5229,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6134 u95 95),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3204,Z6907,Z3204,Z3204⟩⟩,⟨⟨Z706,(R (R Z4594 u107 107) u112 112),Z7620,Z706⟩,⟨(R u124 (R u96 Z1427 96) 124),(R Z5382 u107 107),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2408,Z6342,Z2408,Z2408⟩,⟨Z3488,Z7056,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,Z7209,(R u4 (R u1 Z90 1) 4)⟩,⟨Z945,(R Z4995 u112 112),Z945,Z945⟩,⟨(R Z1738 u42 42),Z5572,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2736 53),Z6658,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z322,Z4116,Z7340,Z322⟩,⟨Z1110,(R Z5131 u112 112),Z1110,Z1110⟩,⟨Z1972,Z5862,Z1972,Z1972⟩,⟨(R u57 Z2926 57),Z6808,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4366,Z7495,(R u4 Z554 4)⟩,⟨Z1305,Z5263,Z1305,Z1305⟩,⟨(R (R u106 Z2187 106) u122 122),Z6196,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6935,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z722,Z4642,(R Z7656 u95 95),Z722⟩,⟨Z1481,Z5423,Z1481,Z1481⟩,⟨Z2443,Z6418,Z2443,Z2443⟩,⟨Z3540,Z7080,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3792,(R Z7239 u95 95),(R u4 Z155 4)⟩,⟨(R u4 Z976 4),Z5042,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u107 107),(R Z5687 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2753,(R Z6722 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),(R Z4163 u112 112),Z7373,(R u4 Z352 4)⟩,⟨Z1134,(R Z5173 u112 112),Z1134,Z1134⟩,⟨Z2007,Z6014,Z2007,Z2007⟩,⟨(R u57 Z2953 57),Z6842,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,Z4400,(R Z7531 u95 95),Z644⟩,⟨(R Z1337 u122 122),Z5302,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2328,Z6254,Z2328,Z2328⟩,⟨Z3357,Z6975,Z3357,Z3357⟩⟩,⟨⟨Z749,Z4674,(R Z7701 u95 95),Z749⟩,⟨(R u14 Z1519 14),Z5458,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6471,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3582,Z7116,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7159,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4915,Z7752,(R u65 Z854 65)⟩,⟨Z1571,Z5521,Z1571,Z1571⟩,⟨Z2623,Z6548,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3861,Z7272,(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),(R Z5079 u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),(R Z5737 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6755 u95 95),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,Z7428,(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),(R Z5213 u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u56 Z2033 56),Z6079,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6888,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4526 u112 112),Z7585,(R u14 Z666 14)⟩,⟨Z1391,Z5352,Z1391,Z1391⟩,⟨(R u106 Z2379 106),Z6310,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3430,Z7025,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7189,(R u65 Z33 65)⟩,⟨Z911,(R Z4957 u107 107),(R Z7791 u95 95),Z911⟩,⟨(R u1 Z1663 1),(R Z5553 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R Z6594 u95 95),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z281,Z3886,Z7310,Z281⟩,⟨Z1089,Z5103,Z1089,Z1089⟩,⟨Z1954,(R Z5822 u112 112),Z1954,Z1954⟩,⟨(R u64 (R u56 Z2864 56) 64),(R Z6784 u95 95),(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩⟩,⟨⟨Z512,Z4312,(R Z7457 u95 95),Z512⟩,⟨(R u121 Z1271 121),Z5247,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6154,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3208 u128 128),Z6913,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z710,(R Z4613 u107 107),(R Z7634 u95 95),Z710⟩,⟨(R u124 Z1435 124),Z5392,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2412,Z6362,Z2412,Z2412⟩,⟨Z3500,Z7062,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3764,Z7217,(R u68 (R u65 Z116 65) 68)⟩,⟨Z952,Z5010,Z952,Z952⟩,⟨(R u106 Z1755 106),Z5586,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2740 117),Z6664,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z4125,Z7349,Z330⟩,⟨Z1116,Z5142,Z1116,Z1116⟩,⟨Z1976,Z5962,Z1976,Z1976⟩,⟨(R u121 Z2935 121),Z6819,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z599,Z4376,Z7504,Z599⟩,⟨Z1313,(R (R Z5278 u107 107) u112 112),Z1313,Z1313⟩,⟨(R Z2214 u44 44),Z6210,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3323,Z6942,Z3323,Z3323⟩⟩,⟨⟨Z728,(R Z4650 u112 112),Z7665,Z728⟩,⟨(R Z1497 u95 95),Z5430,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6434,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3547,Z7092,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R Z7248 u95 95),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z5056,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5693,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6732,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z366 68),Z4169,Z7384,(R u68 Z366 68)⟩,⟨Z1151,Z5181,Z1151,Z1151⟩,⟨Z2011,Z6022,Z2011,Z2011⟩,⟨(R u57 Z3011 57),(R Z6848 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z648 u78 78),Z4417,Z7549,(R Z648 u78 78)⟩,⟨Z1341,Z5313,Z1341,Z1341⟩,⟨Z2342,Z6262,Z2342,Z2342⟩,⟨Z3375,(R Z6983 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R Z756 u95 95),Z4688,Z7709,(R Z756 u95 95)⟩,⟨(R u96 Z1530 96),(R (R Z5474 u107 107) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6484,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,Z7124,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7168,(R u65 Z21 65)⟩,⟨Z885,Z4922,Z7763,Z885⟩,⟨(R Z1578 u32 32),Z5526,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2646,Z6562,Z2646,Z2646⟩⟩,⟨⟨Z228,Z3874,Z7281,Z228⟩,⟨(R u117 Z1056 117),Z5086,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,(R Z5794 u107 107),Z1935,Z1935⟩,⟨(R u53 Z2818 53),Z6764,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4265,(R Z7435 u95 95),(R u65 Z430 65)⟩,⟨(R u96 Z1213 96),Z5217,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u56 Z2042 56),Z6092,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6895,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z670 14),Z4536,Z7594,(R u14 Z670 14)⟩,⟨(R Z1415 u32 32),Z5358,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6318,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3456,Z7041,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,(R Z7193 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z916,Z4964,Z7819,Z916⟩,⟨(R u65 Z1700 65),Z5560,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6618,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z303,(R Z4088 u107 107),(R Z7323 u95 95),Z303⟩,⟨Z1098,(R Z5108 u112 112),Z1098,Z1098⟩,⟨Z1963,Z5831,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6794,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨Z531,Z4328,Z7470,Z531⟩,⟨(R u121 Z1279 121),Z5252,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6170,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3237,Z6920,Z3237,Z3237⟩⟩,⟨⟨Z714,(R Z4621 u112 112),(R Z7643 u95 95),Z714⟩,⟨Z1459,(R Z5401 u112 112),Z1459,Z1459⟩,⟨Z2416,Z6378,Z2416,Z2416⟩,⟨Z3527,Z7070,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,Z7227,(R u4 Z144 4)⟩,⟨Z961,(R Z5023 u107 107),Z961,Z961⟩,⟨Z1787,Z5661,Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z6694,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4134,Z7358,(R u4 Z335 4)⟩,⟨Z1122,(R (R Z5158 u107 107) u112 112),Z1122,Z1122⟩,⟨Z1986,Z5978,Z1986,Z1986⟩,⟨(R u121 Z2939 121),Z6825,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4388 u107 107),Z7512,(R u14 Z609 14)⟩,⟨Z1319,(R Z5285 u112 112),Z1319,Z1319⟩,⟨Z2316,Z6222,Z2316,Z2316⟩,⟨Z3335,Z6956,Z3335,Z3335⟩⟩,⟨⟨Z733,(R Z4656 u112 112),Z7675,Z733⟩,⟨Z1505,(R Z5447 u112 112),Z1505,Z1505⟩,⟨(R u64 Z2462 64),Z6454,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3566,Z7101,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,Z7253,(R u68 Z169 68)⟩,⟨(R u68 Z999 68),Z5061,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5701,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),Z6737,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4186,Z7393,(R u68 Z373 68)⟩,⟨Z1161,Z5193,Z1161,Z1161⟩,⟨Z2018,Z6040,Z2018,Z2018⟩,⟨(R u57 Z3015 57),(R Z6854 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4481,Z7567,(R u14 Z654 14)⟩,⟨Z1358,Z5319,Z1358,Z1358⟩,⟨Z2347,Z6278,Z2347,Z2347⟩,⟨Z3385,Z6995,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z760 14),Z4702,Z7720,(R u14 Z760 14)⟩,⟨(R u96 Z1537 96),(R Z5481 u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,⟨Z3595,Z7133,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7176,(R u65 Z25 65)⟩,⟨Z892,Z4937,(R Z7772 u95 95),Z892⟩,⟨(R u96 Z1649 96),Z5534,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,(R Z6578 u95 95),Z2658,Z2658⟩⟩,⟨⟨Z258,Z3878,Z7293,Z258⟩,⟨(R u117 Z1064 117),Z5091,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1943,(R (R Z5800 u107 107) u112 112),Z1943,Z1943⟩,⟨(R u53 Z2822 53),(R Z6770 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4286 u112 112),Z7446,(R u14 Z446 14)⟩,⟨(R Z1231 u120 120),Z5224,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6110,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3158,Z6902,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z676 14),Z4550,Z7606,(R u14 Z676 14)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5366 u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2404,Z6334,Z2404,Z2404⟩,⟨Z3465,Z7047,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,Z7199,(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,Z4974,Z7838,Z940⟩,⟨Z1724,(R Z5566 u112 112),Z1724,Z1724⟩,⟨(R u53 Z2729 53),Z6642,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z315,(R Z4096 u112 112),Z7333,Z315⟩,⟨Z1103,Z5114,Z1103,Z1103⟩,⟨Z1968,(R Z5845 u112 112),Z1968,Z1968⟩,⟨(R u57 Z2917 57),Z6800,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4342 u112 112),Z7483,(R (R Z544 u76 76) u107 107)⟩,⟨Z1296,(R Z5259 u107 107),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6182,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z3263 u95 95),Z6928,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z718,Z4628,Z7649,Z718⟩,⟨Z1472,Z5411,Z1472,Z1472⟩,⟨Z2420,Z6402,Z2420,Z2420⟩,⟨Z3533,Z7075,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3786,Z7234,(R u4 Z151 4)⟩,⟨Z968,Z5034,Z968,Z968⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5679 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2749 117),Z6717,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4157,(R Z7364 u95 95),(R u4 Z345 4)⟩,⟨Z1126,Z5166,Z1126,Z1126⟩,⟨Z2001,(R Z5994 u95 95),Z2001,Z2001⟩,⟨(R u121 Z2943 121),(R Z6830 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z638,(R Z4394 u112 112),Z7519,Z638⟩,⟨Z1326,(R Z5292 u112 112),Z1326,Z1326⟩,⟨Z2321,Z6236,Z2321,Z2321⟩,⟨Z3351,Z6967,Z3351,Z3351⟩⟩,⟨⟨Z740,(R Z4669 u112 112),(R Z7688 u95 95),Z740⟩,⟨Z1509,Z5453,Z1509,Z1509⟩,⟨(R u64 Z2470 64),Z6462,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3575,Z7110,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3829,(R Z7259 u95 95),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),(R Z5066 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1887 53),(R Z5719 u107 107),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2785 117),Z6742,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z384,Z4197,Z7407,Z384⟩,⟨(R Z1176 u95 95),(R Z5199 u107 107),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2024,Z6050,Z2024,Z2024⟩,⟨(R u121 Z3036 121),Z6865,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4493,Z7572,(R u14 Z658 14)⟩,⟨Z1370,Z5326,Z1370,Z1370⟩,⟨(R u14 Z2352 14),Z6286,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3415,(R Z7003 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z4708,Z7730,(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R Z1551 u78 78),(R Z5488 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2599,Z6518,Z2599,Z2599⟩,⟨Z3613,(R Z7139 u95 95),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3641,Z7148,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z4905,(R Z7739 u95 95),(R u65 Z845 65)⟩,⟨Z1568,Z5498,Z1568,Z1568⟩,⟨(R Z2610 u122 122),Z6538,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,Z7266,(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),Z5074,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5730,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2805 u120 120),Z6750,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4226 u112 112),Z7421,(R u65 Z415 65)⟩,⟨(R Z1181 u95 95),Z5208,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2029,Z6074,Z2029,Z2029⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6879,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4518 u107 107),(R Z7579 u95 95),(R u14 Z663 14)⟩,⟨(R Z1388 u95 95),(R Z5333 u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u14 Z2364 14),Z6304,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3425,Z7020,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,Z7184,(R u65 Z30 65)⟩,⟨Z903,Z4952,(R Z7783 u95 95),Z903⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5541,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2665,(R Z6589 u95 95),Z2665,Z2665⟩⟩,⟨⟨Z277,Z3883,Z7301,Z277⟩,⟨Z1079,Z5097,Z1079,Z1079⟩,⟨Z1949,(R Z5817 u112 112),Z1949,Z1949⟩,⟨(R u117 Z2847 117),Z6781,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,Z4306,(R Z7453 u95 95),Z493⟩,⟨(R u121 Z1265 121),Z5230,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z6138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z6908 u95 95),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z707,(R (R Z4596 u107 107) u112 112),Z7621,Z707⟩,⟨(R u124 Z1429 124),(R (R Z5383 u107 107) u112 112),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2409,Z6350,Z2409,Z2409⟩,⟨Z3489,Z7057,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3759,Z7211,(R u4 (R u1 Z91 1) 4)⟩,⟨Z947,(R Z5003 u107 107),Z947,Z947⟩,⟨(R u106 Z1743 106),Z5576,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2737 117),Z6660,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z327,Z4118,Z7341,Z327⟩,⟨Z1113,Z5133,Z1113,Z1113⟩,⟨Z1973,Z5868,Z1973,Z1973⟩,⟨(R u57 Z2927 57),(R Z6809 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4368,Z7498,(R u4 Z557 4)⟩,⟨Z1308,Z5266,Z1308,Z1308⟩,⟨Z2207,(R Z6198 u95 95),Z2207,Z2207⟩,⟨Z3317,Z6936,Z3317,Z3317⟩⟩,⟨⟨Z723,Z4644,(R Z7657 u95 95),Z723⟩,⟨Z1490,(R Z5424 u112 112),Z1490,Z1490⟩,⟨Z2447,Z6422,Z2447,Z2447⟩,⟨Z3543,Z7085,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,Z7242,(R u4 Z156 4)⟩,⟨(R u4 Z978 4),Z5045,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5688 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6725,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u4 Z353 4),Z4165,Z7374,(R u4 Z353 4)⟩,⟨Z1135,(R Z5176 u112 112),Z1135,Z1135⟩,⟨Z2008,Z6016,Z2008,Z2008⟩,⟨(R u57 Z2955 57),Z6844,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z645,Z4413,(R Z7533 u95 95),Z645⟩,⟨(R Z1338 u122 122),Z5305,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2330,Z6256,Z2330,Z2330⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨(R Z752 u95 95),Z4676,(R Z7702 u95 95),(R Z752 u95 95)⟩,⟨(R u14 Z1520 14),Z5462,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6478,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3583,Z7118,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7160,(R u1 Z15 1)⟩,⟨Z859,Z4919,Z7755,Z859⟩,⟨Z1572,(R Z5523 u107 107),Z1572,Z1572⟩,⟨Z2634,Z6554,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3866,Z7275,(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),Z5080,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z5752,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6758,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4250,Z7430,(R u65 Z424 65)⟩,⟨Z1209,Z5214,Z1209,Z1209⟩,⟨(R u56 Z2036 56),Z6080,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6889,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4528 u112 112),(R Z7588 u95 95),(R u14 Z667 14)⟩,⟨(R Z1392 u95 95),(R Z5354 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2380 106),Z6312,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3451,Z7031,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7190,(R u65 Z34 65)⟩,⟨Z913,Z4958,(R Z7792 u95 95),Z913⟩,⟨(R u65 Z1689 65),(R Z5554 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2694 124),Z6602,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z291,Z4078,Z7316,Z291⟩,⟨Z1090,Z5104,Z1090,Z1090⟩,⟨Z1959,Z5823,Z1959,Z1959⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6787,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨Z514,Z4313,(R Z7458 u95 95),Z514⟩,⟨(R u121 Z1274 121),(R Z5249 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6156,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3211,Z6914,Z3211,Z3211⟩⟩,⟨⟨Z711,(R Z4614 u107 107),Z7637,Z711⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5396,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2413,(R Z6366 u95 95),Z2413,Z2413⟩,⟨Z3501,Z7064,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,Z7221,(R u68 (R u65 Z117 65) 68)⟩,⟨Z954,Z5011,Z954,Z954⟩,⟨(R Z1761 u100 100),Z5655,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2741 117),Z6666,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z332,Z4126,Z7350,Z332⟩,⟨Z1117,Z5143,Z1117,Z1117⟩,⟨Z1977,Z5966,Z1977,Z1977⟩,⟨(R u121 Z2936 121),(R Z6820 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4380,Z7506,(R u14 Z602 14)⟩,⟨Z1314,(R Z5280 u107 107),Z1314,Z1314⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3325,Z6943,Z3325,Z3325⟩⟩,⟨⟨Z729,(R Z4652 u112 112),Z7667,Z729⟩,⟨Z1498,Z5443,Z1498,Z1498⟩,⟨(R (R Z2452 u107 107) u112 112),Z6438,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3548,Z7095,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,Z7249,(R u68 Z162 68)⟩,⟨(R u4 Z986 4),Z5057,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z5696,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),Z6733,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4170,Z7385,(R u68 Z367 68)⟩,⟨Z1153,Z5182,Z1153,Z1153⟩,⟨Z2012,Z6030,Z2012,Z2012⟩,⟨(R u57 Z3012 57),(R Z6850 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4418,Z7553,(R Z649 u78 78)⟩,⟨Z1346,Z5315,Z1346,Z1346⟩,⟨Z2344,Z6266,Z2344,Z2344⟩,⟨Z3378,Z6986,Z3378,Z3378⟩⟩,⟨⟨(R Z757 u95 95),Z4690,Z7712,(R Z757 u95 95)⟩,⟨Z1531,(R Z5475 u107 107),Z1531,Z1531⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,⟨Z3591,Z7125,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7170,(R u65 Z22 65)⟩,⟨Z887,Z4923,Z7764,Z887⟩,⟨(R u96 Z1643 96),Z5527,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R Z6570 u95 95),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z243 14),Z3875,Z7287,(R u14 Z243 14)⟩,⟨(R u117 Z1058 117),Z5087,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z5795 u107 107),Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z6767,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4281,Z7440,(R u65 Z431 65)⟩,⟨(R u96 Z1216 96),Z5220,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u56 Z2044 56),Z6094,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6897,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4545,(R Z7599 u95 95),(R u14 Z671 14)⟩,⟨(R (R Z1417 u32 32) u60 60),Z5362,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2401,Z6322,Z2401,Z2401⟩,⟨Z3458,Z7042,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,Z7195,(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,Z4965,Z7821,Z917⟩,⟨Z1706,Z5561,Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z6622,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z304,Z4090,Z7326,Z304⟩,⟨Z1100,Z5109,Z1100,Z1100⟩,⟨Z1964,Z5837,Z1964,Z1964⟩,⟨(R u56 Z2882 56),Z6795,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4334 u107 107),Z7475,(R Z540 u76 76)⟩,⟨(R u121 Z1280 121),Z5253,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6174,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6922,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z715,(R Z4622 u112 112),Z7645,Z715⟩,⟨Z1469,(R Z5402 u112 112),Z1469,Z1469⟩,⟨Z2417,Z6386,Z2417,Z2417⟩,⟨Z3528,Z7071,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3782,Z7228,(R u4 Z145 4)⟩,⟨Z964,(R Z5028 u107 107),Z964,Z964⟩,⟨Z1788,Z5662,Z1788,Z1788⟩,⟨(R u117 Z2745 117),Z6702,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4142,Z7359,(R u4 Z339 4)⟩,⟨Z1123,(R Z5159 u107 107),Z1123,Z1123⟩,⟨Z1990,Z5982,Z1990,Z1990⟩,⟨(R u121 Z2940 121),Z6826,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z615,Z4389,(R Z7513 u95 95),Z615⟩,⟨Z1320,Z5287,Z1320,Z1320⟩,⟨Z2318,Z6224,Z2318,Z2318⟩,⟨Z3337,Z6959,Z3337,Z3337⟩⟩,⟨⟨Z735,(R Z4665 u112 112),Z7682,Z735⟩,⟨(R u14 Z1506 14),Z5448,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2463,Z6456,Z2463,Z2463⟩,⟨Z3568,Z7107,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z3826,Z7254,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u68 Z1002 68),Z5062,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5707,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z6738,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4187,Z7395,(R u68 Z377 68)⟩,⟨Z1165,Z5194,Z1165,Z1165⟩,⟨Z2021,Z6042,Z2021,Z2021⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6857,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4485 u112 112),Z7568,(R u14 Z655 14)⟩,⟨Z1363,(R Z5320 u112 112),Z1363,Z1363⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3386,Z6998,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z762 14),Z4704,Z7721,(R u14 Z762 14)⟩,⟨(R u96 Z1539 96),Z5483,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2583,Z6506,Z2583,Z2583⟩,⟨Z3596,Z7134,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,Z7177,(R u65 Z26 65)⟩,⟨Z895,Z4938,(R Z7773 u95 95),Z895⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5535 u112 112),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2659,(R Z6579 u95 95),Z2659,Z2659⟩⟩,⟨⟨Z264,Z3879,Z7295,Z264⟩,⟨(R u117 Z1065 117),(R Z5093 u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,(R (R Z5801 u107 107) u112 112),Z1945,Z1945⟩,⟨(R u117 Z2843 117),Z6773,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4288 u112 112),Z7447,(R u14 Z452 14)⟩,⟨Z1235,(R Z5226 u107 107),Z1235,Z1235⟩,⟨(R (R Z2078 u100 100) u112 112),Z6118,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u64 Z3171 64),Z6904,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u14 Z677 14),Z4552,Z7612,(R u14 Z677 14)⟩,⟨(R u96 Z1421 96),Z5368,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2405,Z6336,Z2405,Z2405⟩,⟨Z3469,Z7049,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,Z7200,(R u68 (R u65 Z65 65) 68)⟩,⟨Z941,Z4977,Z7840,Z941⟩,⟨(R Z1734 u42 42),(R Z5567 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),Z6644,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z316,Z4101,(R Z7334 u95 95),Z316⟩,⟨Z1104,Z5127,Z1104,Z1104⟩,⟨Z1969,(R Z5846 u112 112),Z1969,Z1969⟩,⟨(R u57 Z2918 57),Z6802,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4344 u112 112),Z7484,(R Z545 u107 107)⟩,⟨Z1299,Z5260,Z1299,Z1299⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6186,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6929,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z719,Z4629,Z7650,Z719⟩,⟨Z1473,Z5417,Z1473,Z1473⟩,⟨Z2421,Z6406,Z2421,Z2421⟩,⟨Z3534,Z7076,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,Z7235,(R u4 Z152 4)⟩,⟨Z969,Z5035,Z969,Z969⟩,⟨(R Z1814 u100 100),(R Z5680 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2750 117),Z6718,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4158,(R Z7366 u95 95),(R u4 Z346 4)⟩,⟨Z1127,Z5167,Z1127,Z1127⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨(R u121 Z2944 121),Z6835,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z639,(R Z4396 u112 112),(R Z7522 u95 95),Z639⟩,⟨Z1328,(R Z5296 u112 112),Z1328,Z1328⟩,⟨Z2322,Z6238,Z2322,Z2322⟩,⟨Z3352,Z6968,Z3352,Z3352⟩⟩,⟨⟨Z742,(R Z4670 u112 112),Z7693,Z742⟩,⟨(R u14 Z1510 14),(R Z5455 u107 107),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u64 Z2474 64),Z6466,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3577,Z7112,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3830,(R Z7261 u95 95),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),Z5067,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5720 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2786 117),Z6744,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z387,Z4198,Z7408,Z387⟩,⟨(R Z1177 u95 95),(R Z5201 u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2025,Z6054,Z2025,Z2025⟩,⟨(R u121 Z3038 121),Z6870,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4505,Z7574,(R u14 Z659 14)⟩,⟨Z1375,Z5328,Z1375,Z1375⟩,⟨Z2356,Z6294,Z2356,Z2356⟩,⟨Z3417,(R Z7005 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z811,Z4729,(R Z7733 u95 95),Z811⟩,⟨Z1564,(R Z5489 u112 112),Z1564,Z1564⟩,⟨Z2602,Z6520,Z2602,Z2602⟩,⟨Z3620,(R Z7141 u95 95),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3644,Z7152,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4906,Z7745,(R u65 Z849 65)⟩,⟨Z1569,Z5502,Z1569,Z1569⟩,⟨(R Z2611 u122 122),Z6545,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,Z7268,(R u65 Z212 65)⟩,⟨Z1018,Z5076,Z1018,Z1018⟩,⟨(R u117 Z1911 117),Z5731,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2806,Z6751,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),(R Z4228 u112 112),Z7424,(R u65 Z418 65)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨Z2030,Z6077,Z2030,Z2030⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6884,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4520 u107 107),Z7582,(R u14 Z664 14)⟩,⟨(R Z1389 u95 95),Z5338,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u14 Z2368 14),Z6306,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3427,Z7023,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7185,(R u65 Z31 65)⟩,⟨Z905,Z4954,(R Z7784 u95 95),Z905⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5551 u107 107),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2666,(R Z6590 u95 95),Z2666,Z2666⟩⟩,⟨⟨(R Z279 u78 78),Z3884,Z7303,(R Z279 u78 78)⟩,⟨Z1087,Z5100,Z1087,Z1087⟩,⟨Z1950,(R Z5818 u112 112),Z1950,Z1950⟩,⟨(R u117 Z2848 117),Z6782,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z499,Z4309,(R Z7454 u95 95),Z499⟩,⟨(R u121 Z1268 121),Z5233,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),Z6142,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6910,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z708,(R Z4598 u107 107),Z7627,Z708⟩,⟨(R u96 Z1431 96),(R Z5389 u107 107),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2410,Z6354,Z2410,Z2410⟩,⟨Z3491,Z7058,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3761,Z7212,(R u4 (R u1 Z92 1) 4)⟩,⟨Z948,Z5004,Z948,Z948⟩,⟨Z1744,Z5579,Z1744,Z1744⟩,⟨(R u117 Z2738 117),Z6661,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z328,Z4120,(R Z7344 u95 95),Z328⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨Z1974,Z5954,Z1974,Z1974⟩,⟨(R u57 Z2928 57),Z6812,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4373,Z7502,(R u4 Z560 4)⟩,⟨Z1310,Z5267,Z1310,Z1310⟩,⟨(R Z2210 u44 44),Z6202,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R Z6937 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z724,Z4646,Z7661,Z724⟩,⟨(R Z1495 u95 95),Z5425,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6426,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3545,Z7087,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,Z7244,(R u4 Z157 4)⟩,⟨(R u4 Z980 4),Z5046,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5691 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6727,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z361 68),Z4166,Z7377,(R u68 Z361 68)⟩,⟨Z1137,(R Z5177 u112 112),Z1137,Z1137⟩,⟨Z2009,Z6018,Z2009,Z2009⟩,⟨Z2999,Z6845,Z2999,Z2999⟩⟩,⟨⟨(R Z646 u78 78),Z4414,(R Z7535 u95 95),(R Z646 u78 78)⟩,⟨(R Z1339 u122 122),Z5306,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2334,(R Z6258 u95 95),Z2334,Z2334⟩,⟨Z3372,Z6978,Z3372,Z3372⟩⟩,⟨⟨(R Z754 u95 95),Z4685,Z7706,(R Z754 u95 95)⟩,⟨(R u96 Z1527 96),Z5463,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6480,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3585,(R Z7119 u95 95),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7161,(R u1 Z18 1)⟩,⟨Z864,Z4920,Z7756,Z864⟩,⟨Z1573,Z5524,Z1573,Z1573⟩,⟨Z2635,Z6556,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3868,Z7279,(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),(R Z5081 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1919,(R (R Z5789 u107 107) u112 112),Z1919,Z1919⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6760,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4252,Z7431,(R u65 Z427 65)⟩,⟨(R u96 Z1210 96),(R Z5215 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u56 Z2038 56),Z6086,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6891,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4532,Z7591,(R u14 Z668 14)⟩,⟨(R Z1393 u95 95),Z5355,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2382,(R Z6314 u95 95),Z2382,Z2382⟩,⟨Z3454,Z7038,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7191,(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R Z4959 u112 112),(R Z7794 u95 95),Z914⟩,⟨(R u65 Z1692 65),(R Z5558 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2701 124),Z6606,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z301,Z4080,Z7317,Z301⟩,⟨Z1093,(R Z5106 u107 107),Z1093,Z1093⟩,⟨Z1961,Z5826,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6789,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨Z515,Z4314,(R Z7459 u95 95),Z515⟩,⟨(R u121 Z1276 121),Z5250,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6158,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3220 64),Z6917,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z712,(R Z4618 u107 107),Z7639,Z712⟩,⟨Z1447,(R Z5397 u112 112),Z1447,Z1447⟩,⟨Z2414,Z6370,Z2414,Z2414⟩,⟨Z3503,Z7065,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,Z7223,(R u68 (R u65 Z118 65) 68)⟩,⟨Z956,(R Z5021 u107 107),Z956,Z956⟩,⟨Z1765,(R Z5656 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z6690,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z333,Z4130,(R Z7353 u95 95),Z333⟩,⟨Z1119,Z5147,Z1119,Z1119⟩,⟨Z1982,Z5970,Z1982,Z1982⟩,⟨(R u121 Z2937 121),Z6821,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4385 u107 107),Z7508,(R u14 Z603 14)⟩,⟨Z1316,(R Z5283 u107 107),Z1316,Z1316⟩,⟨Z2297,Z6218,Z2297,Z2297⟩,⟨Z3327,Z6949,Z3327,Z3327⟩⟩,⟨⟨Z730,(R Z4653 u112 112),Z7670,Z730⟩,⟨(R Z1499 u95 95),(R Z5445 u107 107),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2456,Z6442,Z2456,Z2456⟩,⟨Z3550,Z7096,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3808,Z7250,(R u68 Z164 68)⟩,⟨(R u4 Z987 4),Z5058,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z5697,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z6734,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4181,Z7386,(R u68 Z371 68)⟩,⟨Z1155,Z5186,Z1155,Z1155⟩,⟨Z2013,Z6034,Z2013,Z2013⟩,⟨(R u57 Z3013 57),(R Z6852 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4420,Z7554,(R Z650 u78 78)⟩,⟨Z1347,Z5316,Z1347,Z1347⟩,⟨Z2345,Z6270,Z2345,Z2345⟩,⟨Z3382,Z6989,Z3382,Z3382⟩⟩,⟨⟨Z758,Z4692,Z7715,Z758⟩,⟨Z1533,(R Z5476 u107 107),Z1533,Z1533⟩,⟨Z2576,Z6494,Z2576,Z2576⟩,⟨Z3593,(R Z7128 u95 95),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7173,(R u65 Z23 65)⟩,⟨Z888,Z4935,Z7766,Z888⟩,⟨(R u96 Z1644 96),Z5531,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,(R Z6574 u95 95),Z2648,Z2648⟩⟩,⟨⟨(R u14 Z248 14),Z3876,Z7288,(R u14 Z248 14)⟩,⟨(R u117 Z1059 117),Z5088,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,(R (R Z5796 u107 107) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2820 53),Z6768,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,Z4282,Z7441,Z436⟩,⟨(R u96 Z1219 96),Z5221,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2052,Z6102,Z2052,Z2052⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6898,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4546,(R Z7601 u95 95),(R u14 Z672 14)⟩,⟨(R Z1418 u60 60),(R Z5364 u107 107),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2402,Z6326,Z2402,Z2402⟩,⟨Z3462,Z7043,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,Z7196,(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,(R Z4972 u112 112),Z7827,Z935⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u53 Z2725 53),Z6630,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z306,(R Z4093 u112 112),Z7328,Z306⟩,⟨Z1101,Z5110,Z1101,Z1101⟩,⟨Z1965,(R Z5841 u112 112),Z1965,Z1965⟩,⟨(R u57 Z2914 57),Z6796,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4338,Z7476,(R (R Z541 u76 76) u107 107)⟩,⟨Z1282,Z5256,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6176,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6923 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z716,(R Z4624 u112 112),Z7646,Z716⟩,⟨Z1470,Z5407,Z1470,Z1470⟩,⟨Z2418,Z6390,Z2418,Z2418⟩,⟨Z3530,Z7072,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3783,(R Z7229 u95 95),(R u4 Z146 4)⟩,⟨Z966,(R Z5029 u112 112),Z966,Z966⟩,⟨Z1789,(R (R Z5673 u107 107) u112 112),Z1789,Z1789⟩,⟨(R u117 Z2747 117),Z6713,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4143,Z7360,(R u4 Z340 4)⟩,⟨Z1124,(R Z5164 u107 107),Z1124,Z1124⟩,⟨Z1995,Z5986,Z1995,Z1995⟩,⟨(R u121 Z2941 121),Z6827,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,Z4392,Z7516,Z619⟩,⟨Z1322,Z5290,Z1322,Z1322⟩,⟨Z2319,Z6226,Z2319,Z2319⟩,⟨Z3339,(R Z6962 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z736,(R Z4666 u112 112),Z7683,Z736⟩,⟨Z1507,Z5449,Z1507,Z1507⟩,⟨(R u64 Z2464 64),(R Z6458 u95 95),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3570,Z7108,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z175,Z3827,Z7255,Z175⟩,⟨(R u68 Z1004 68),(R Z5064 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1883 53),(R Z5717 u107 107),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2763 53),(R Z6739 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4188,Z7401,(R u68 Z378 68)⟩,⟨Z1167,Z5196,Z1167,Z1167⟩,⟨Z2022,Z6044,Z2022,Z2022⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6859,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4486 u112 112),(R Z7569 u95 95),(R u14 Z656 14)⟩,⟨Z1364,Z5322,Z1364,Z1364⟩,⟨Z2350,Z6282,Z2350,Z2350⟩,⟨Z3390,Z6999,Z3390,Z3390⟩⟩,⟨⟨(R Z783 u32 32),Z4705,Z7727,(R Z783 u32 32)⟩,⟨(R u96 Z1541 96),Z5486,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2585,Z6510,Z2585,Z2585⟩,⟨Z3606,Z7135,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,Z7178,(R u65 Z27 65)⟩,⟨Z897,Z4947,(R Z7776 u95 95),Z897⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5536,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2660,(R Z6580 u95 95),Z2660,Z2660⟩⟩,⟨⟨Z270,Z3880,Z7296,Z270⟩,⟨(R u117 Z1067 117),Z5094,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1946,(R Z5806 u107 107),Z1946,Z1946⟩,⟨(R u117 Z2844 117),Z6775,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4289,Z7449,(R Z464 u42 42)⟩,⟨(R u57 Z1239 57),Z5227,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6122,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u64 Z3174 64),Z6905,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4590 u107 107),Z7616,(R u14 Z678 14)⟩,⟨(R u124 Z1424 124),Z5371,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2406,Z6338,Z2406,Z2406⟩,⟨Z3471,Z7050,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7205,Z88⟩,⟨Z942,Z4978,Z942,Z942⟩,⟨Z1735,(R Z5570 u112 112),Z1735,Z1735⟩,⟨(R u53 Z2732 53),Z6646,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z317,Z4113,Z7337,Z317⟩,⟨Z1107,(R Z5129 u107 107),Z1107,Z1107⟩,⟨Z1970,(R Z5852 u112 112),Z1970,Z1970⟩,⟨(R u57 Z2921 57),Z6803,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4361,Z7489,(R u4 Z548 4)⟩,⟨Z1300,(R Z5261 u112 112),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6190,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u64 Z3267 64),Z6932,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z720,Z4632,(R Z7653 u95 95),Z720⟩,⟨Z1478,Z5419,Z1478,Z1478⟩,⟨Z2441,Z6410,Z2441,Z2441⟩,⟨Z3538,Z7078,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,Z7236,(R u4 Z153 4)⟩,⟨Z970,(R Z5040 u112 112),Z970,Z970⟩,⟨(R (R Z1815 u100 100) u107 107),Z5685,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2751 117),Z6719,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4161 u112 112),(R Z7367 u95 95),(R u4 Z347 4)⟩,⟨Z1128,Z5171,Z1128,Z1128⟩,⟨Z2004,Z6002,Z2004,Z2004⟩,⟨(R (R u121 Z2945 121) u122 122),Z6836,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z640,Z4397,Z7527,Z640⟩,⟨Z1331,(R Z5297 u112 112),Z1331,Z1331⟩,⟨Z2323,Z6242,Z2323,Z2323⟩,⟨Z3353,Z6972,Z3353,Z3353⟩⟩,⟨⟨Z744,(R Z4672 u112 112),Z7694,Z744⟩,⟨(R u14 Z1517 14),Z5456,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2476 u44 44),Z6469,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3579,Z7114,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3832,(R Z7262 u95 95),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),Z5068,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5723 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),Z6745,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,Z7412,(R u1 Z389 1)⟩,⟨Z1178,Z5203,Z1178,Z1178⟩,⟨Z2026,Z6058,Z2026,Z2026⟩,⟨(R u121 Z3040 121),Z6871,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4506,Z7575,(R u14 Z660 14)⟩,⟨Z1377,Z5329,Z1377,Z1377⟩,⟨(R u14 Z2357 14),Z6298,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3418,(R Z7006 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R Z7735 u95 95),(R u1 Z814 1)⟩,⟨Z1565,(R Z5492 u112 112),Z1565,Z1565⟩,⟨Z2605,Z6522,Z2605,Z2605⟩,⟨Z3632,(R Z7142 u95 95),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7154,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4909,Z7748,(R u65 Z851 65)⟩,⟨Z1570,Z5508,Z1570,Z1570⟩,⟨Z2613,Z6546,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3854,Z7269,(R u65 Z213 65)⟩,⟨Z1023,Z5077,Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R Z5736 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6754,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4245,(R Z7425 u95 95),(R u65 Z421 65)⟩,⟨(R u56 Z1186 56),Z5211,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2032,Z6078,Z2032,Z2032⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z6886,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4525 u112 112),Z7584,(R u14 Z665 14)⟩,⟨(R Z1390 u95 95),Z5339,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2369 u42 42),Z6308,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3428,Z7024,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7188,(R u65 Z32 65)⟩,⟨Z908,Z4955,(R Z7785 u95 95),Z908⟩,⟨Z1659,(R (R Z5552 u107 107) u112 112),Z1659,Z1659⟩,⟨(R u56 Z2667 56),(R Z6592 u95 95),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z280 u78 78),Z3885,Z7304,(R Z280 u78 78)⟩,⟨Z1088,Z5101,Z1088,Z1088⟩,⟨Z1952,(R Z5821 u112 112),Z1952,Z1952⟩,⟨(R Z2857 u120 120),Z6783,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z500,Z4310,(R Z7455 u95 95),Z500⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6146,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3207 u122 122) u128 128),Z6911,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z709,(R Z4601 u107 107),Z7633,Z709⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5390 u112 112),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2411,Z6358,Z2411,Z2411⟩,⟨Z3498,(R Z7059 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,Z7215,(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,(R Z5005 u112 112),Z950,Z950⟩,⟨(R u106 Z1746 106),Z5580,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2739 117),Z6662,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z329,Z4122,Z7347,Z329⟩,⟨Z1115,(R Z5141 u112 112),Z1115,Z1115⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u57 Z2929 57),Z6814,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4374,(R Z7503 u95 95),(R u4 Z563 4)⟩,⟨Z1311,(R Z5277 u107 107),Z1311,Z1311⟩,⟨(R Z2212 u44 44),Z6206,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩,⟨⟨Z725,(R Z4649 u112 112),Z7663,Z725⟩,⟨(R Z1496 u95 95),Z5429,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6428,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3546,Z7091,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,Z7245,(R u4 Z158 4)⟩,⟨(R u4 Z982 4),Z5050,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z5692 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6728,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z365 68),Z4167,Z7379,(R u68 Z365 68)⟩,⟨Z1146,Z5178,Z1146,Z1146⟩,⟨Z2010,Z6020,Z2010,Z2010⟩,⟨(R u57 Z3010 57),Z6846,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4416,(R Z7536 u95 95),(R Z647 u78 78)⟩,⟨(R Z1340 u122 122),Z5312,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2336,(R Z6260 u95 95),Z2336,Z2336⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩,⟨⟨(R Z755 u95 95),Z4686,Z7708,(R Z755 u95 95)⟩,⟨(R u96 Z1528 96),(R Z5473 u107 107),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6482,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,Z7122,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7167,(R u65 Z20 65)⟩,⟨Z882,Z4921,Z7757,Z882⟩,⟨(R Z1574 u32 32),(R Z5525 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2639,Z6558,Z2639,Z2639⟩⟩,⟨⟨Z225,Z3873,Z7280,Z225⟩,⟨(R u117 Z1053 117),Z5083,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R Z5790 u107 107),Z1924,Z1924⟩,⟨(R u53 Z2817 53),Z6761,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4257,Z7432,(R u65 Z428 65)⟩,⟨Z1211,Z5216,Z1211,Z1211⟩,⟨(R u56 Z2040 56),Z6090,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6892 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4533,Z7593,(R u14 Z669 14)⟩,⟨Z1394,(R Z5356 u112 112),Z1394,Z1394⟩,⟨(R u106 Z2391 106),(R Z6316 u95 95),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3455,Z7040,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,Z7192,(R u4 (R u1 Z37 1) 4)⟩,⟨Z915,Z4961,Z7806,Z915⟩,⟨(R u65 Z1698 65),(R Z5559 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2707 124),Z6614,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z302,(R Z4086 u107 107),Z7320,Z302⟩,⟨Z1097,Z5107,Z1097,Z1097⟩,⟨Z1962,Z5827,Z1962,Z1962⟩,⟨(R u56 Z2878 56),Z6790,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z518,Z4322,Z7464,Z518⟩,⟨(R u121 Z1277 121),(R Z5251 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6162,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3221 64),Z6919,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z713,(R Z4620 u107 107),Z7640,Z713⟩,⟨Z1450,(R Z5398 u112 112),Z1450,Z1450⟩,⟨Z2415,Z6374,Z2415,Z2415⟩,⟨Z3505,Z7066,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3778,Z7224,(R u4 Z143 4)⟩,⟨Z958,(R (R Z5022 u107 107) u112 112),Z958,Z958⟩,⟨Z1782,Z5657,Z1782,Z1782⟩,⟨(R u117 Z2743 117),Z6692,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z4133,Z7356,Z334⟩,⟨Z1120,(R Z5157 u107 107),Z1120,Z1120⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨(R u121 Z2938 121),Z6823,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z606 14),(R Z4386 u107 107),Z7509,(R u14 Z606 14)⟩,⟨Z1317,(R Z5284 u107 107),Z1317,Z1317⟩,⟨Z2299,Z6220,Z2299,Z2299⟩,⟨Z3331,Z6953,Z3331,Z3331⟩⟩,⟨⟨Z732,(R Z4654 u112 112),Z7674,Z732⟩,⟨Z1500,Z5446,Z1500,Z1500⟩,⟨(R u64 Z2457 64),Z6450,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3563,(R Z7098 u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,Z7251,(R u68 Z166 68)⟩,⟨(R u4 Z990 4),Z5059,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u53 Z2760 53),Z6736,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4182,Z7392,(R u68 Z372 68)⟩,⟨Z1158,Z5192,Z1158,Z1158⟩,⟨Z2016,Z6038,Z2016,Z2016⟩,⟨(R u57 Z3014 57),(R Z6853 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4472,Z7555,(R u14 Z653 14)⟩,⟨Z1349,(R Z5318 u107 107),Z1349,Z1349⟩,⟨Z2346,Z6272,Z2346,Z2346⟩,⟨Z3384,(R Z6992 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z759 14),Z4701,Z7719,(R u14 Z759 14)⟩,⟨Z1535,(R Z5480 u107 107),Z1535,Z1535⟩,⟨Z2581,(R Z6498 u95 95),Z2581,Z2581⟩,⟨Z3594,Z7131,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z7175,(R u65 Z24 65)⟩,⟨Z890,Z4936,(R Z7770 u95 95),Z890⟩,⟨(R u96 Z1646 96),(R Z5533 u107 107),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2649,(R Z6577 u95 95),Z2649,Z2649⟩⟩,⟨⟨Z251,Z3877,Z7290,Z251⟩,⟨(R u117 Z1062 117),Z5090,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,(R (R Z5797 u107 107) u112 112),Z1942,Z1942⟩,⟨(R u53 Z2821 53),Z6769,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,(R Z4285 u112 112),(R Z7444 u95 95),Z440⟩,⟨(R u96 Z1222 96),Z5223,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2060,Z6106,Z2060,Z2060⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6901,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4548,(R Z7602 u95 95),(R u14 Z675 14)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5365,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2403,Z6328,Z2403,Z2403⟩,⟨Z3463,(R Z7044 u95 95),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,Z7198,(R u68 (R u65 Z63 65) 68)⟩,⟨Z938,Z4973,Z7837,Z938⟩,⟨Z1715,Z5565,Z1715,Z1715⟩,⟨(R u53 Z2728 53),Z6638,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,(R Z4094 u112 112),Z7332,Z310⟩,⟨Z1102,Z5113,Z1102,Z1102⟩,⟨Z1966,(R Z5842 u112 112),Z1966,Z1966⟩,⟨(R u57 Z2916 57),Z6798,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4341 u112 112),Z7477,(R (R Z543 u76 76) u107 107)⟩,⟨Z1288,Z5257,Z1288,Z1288⟩,⟨(R u106 Z2167 106),Z6178,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6926,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z717,Z4626,Z7648,Z717⟩,⟨Z1471,Z5410,Z1471,Z1471⟩,⟨Z2419,Z6394,Z2419,Z2419⟩,⟨Z3531,(R Z7073 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3784,Z7232,(R u4 Z147 4)⟩,⟨Z967,Z5030,Z967,Z967⟩,⟨Z1803,(R Z5678 u107 107),Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z6716,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4154 u107 107),(R Z7362 u95 95),(R u4 Z341 4)⟩,⟨Z1125,(R Z5165 u112 112),Z1125,Z1125⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u121 Z2942 121),Z6829,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z637,(R Z4393 u112 112),Z7518,Z637⟩,⟨Z1325,Z5291,Z1325,Z1325⟩,⟨Z2320,Z6234,Z2320,Z2320⟩,⟨Z3341,Z6965,Z3341,Z3341⟩⟩,⟨⟨Z738,(R Z4668 u112 112),Z7685,Z738⟩,⟨(R u14 Z1508 14),Z5452,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u64 Z2468 64),(R Z6460 u95 95),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3574,(R Z7109 u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3828,(R Z7257 u95 95),(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),Z5065,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R (R Z5718 u107 107) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),Z6741,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4189,(R Z7402 u95 95),(R u68 Z379 68)⟩,⟨Z1174,Z5197,Z1174,Z1174⟩,⟨Z2023,Z6046,Z2023,Z2023⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6863,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4488 u112 112),Z7571,(R u14 Z657 14)⟩,⟨Z1367,Z5325,Z1367,Z1367⟩,⟨Z2351,Z6284,Z2351,Z2351⟩,⟨Z3413,(R Z7001 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u96 Z792 96),Z4706,Z7728,(R u96 Z792 96)⟩,⟨Z1544,Z5487,Z1544,Z1544⟩,⟨Z2598,Z6512,Z2598,Z2598⟩,⟨Z3611,(R Z7137 u95 95),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7179 u95 95),(R u65 Z28 65)⟩,⟨Z899,Z4950,(R Z7779 u95 95),Z899⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5537,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2661,(R Z6586 u95 95),Z2661,Z2661⟩⟩,⟨⟨(R Z275 u78 78),Z3881,Z7297,(R Z275 u78 78)⟩,⟨(R u117 Z1069 117),(R Z5095 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1947,(R Z5810 u107 107),Z1947,Z1947⟩,⟨(R u117 Z2845 117),Z6776,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4293,Z7450,(R u106 Z476 106)⟩,⟨(R u57 Z1242 57),(R Z5228 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6130,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3183,Z6906,Z3183,Z3183⟩⟩,⟨⟨Z705,(R Z4592 u107 107),Z7619,Z705⟩,⟨(R u96 Z1425 96),Z5372,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2407,Z6340,Z2407,Z2407⟩,⟨Z3472,Z7053,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3743,(R Z7206 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨Z944,Z4991,Z944,Z944⟩,⟨(R Z1736 u42 42),(R Z5571 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),Z6657,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z321,Z4114,Z7339,Z321⟩,⟨Z1108,Z5130,Z1108,Z1108⟩,⟨Z1971,Z5856,Z1971,Z1971⟩,⟨(R u57 Z2922 57),Z6806,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4362,Z7491,(R u4 Z551 4)⟩,⟨Z1302,Z5262,Z1302,Z1302⟩,⟨(R u106 Z2180 106),Z6194,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6934,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z721,Z4641,(R Z7654 u95 95),Z721⟩,⟨Z1479,Z5420,Z1479,Z1479⟩,⟨Z2442,(R Z6414 u95 95),Z2442,Z2442⟩,⟨Z3539,Z7079,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3791,Z7238,(R u4 Z154 4)⟩,⟨(R u4 Z973 4),(R Z5041 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5686,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u117 Z2752 117),Z6721,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4162 u112 112),Z7371,(R u4 Z351 4)⟩,⟨Z1129,(R Z5172 u112 112),Z1129,Z1129⟩,⟨Z2005,Z6006,Z2005,Z2005⟩,⟨(R u57 Z2951 57),(R Z6839 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z641,Z4398,Z7528,Z641⟩,⟨(R Z1336 u122 122),Z5298,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2325,Z6246,Z2325,Z2325⟩,⟨Z3355,(R Z6973 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z746,Z4673,(R Z7699 u95 95),Z746⟩,⟨Z1518,(R Z5457 u112 112),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6470,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,Z7115,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3833,(R Z7263 u95 95),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),Z5072,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),(R Z5724 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),Z6746,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4224,(R Z7414 u95 95),(R u1 Z392 1)⟩,⟨(R Z1179 u95 95),Z5206,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2027,(R Z6066 u95 95),Z2027,Z2027⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6872,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u14 Z661 14),Z4508,Z7576,(R u14 Z661 14)⟩,⟨Z1381,(R Z5331 u107 107),Z1381,Z1381⟩,⟨(R u14 Z2358 14),Z6300,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3422,Z7010,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),Z4731,(R Z7737 u95 95),(R u65 Z840 65)⟩,⟨Z1566,(R Z5493 u112 112),Z1566,Z1566⟩,⟨(R Z2607 u122 122),Z6526,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3633,(R Z7143 u95 95),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35376 ok35376)
