import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33841 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178773) (lf 8560136028093227171896) (lf 155653)) (node (lf 52228882882575) (lf 1080981567239487574) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178115550791936065562) (lf 139654083887216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 639588119208902668) (lf 843875) (lf 843875))) (node (node (lf 1646725) (lf 3227973) (lf 1646725) (lf 1646725)) (node (lf 10846928731713944436742) (lf 9298086841542593069086) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172896167501956) (lf 9372026973210245202010) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1007727) (lf 720654011879129102) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 113261777895476) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339946054) (lf 1022424877485293588) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175145137) (lf 7010456384819777716246) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805780631) (lf 13825515598) (lf 10805780631) (lf 10805780631)) (node (lf 99517816152213) (lf 9371864826031473524794) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1022421580158320678) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131097) (lf 855768597904474138) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1138823) (lf 3178785) (lf 7969885255928744820796) (lf 1138823)) (node (lf 855771900802187414) (lf 1144034161180262490) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12685107373) (lf 1035940072535146572) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 8560009903114404757516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 3288670247) (lf 1035914783767707678) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 9372081028500401651824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056363) (lf 855762000834707470) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 11476983951) (lf 8486529193584326639668) (lf 11476983951) (lf 11476983951)) (node (lf 1974477) (lf 1022425977131155478) (lf 1974477) (lf 1974477)) (node (lf 2056439) (lf 738672808569372694) (lf 2056439) (lf 2056439))) (node (node (lf 10671579275) (lf 1106040) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930775) (lf 116561923440716) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270018969750) (lf 1022421581366280248) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566525) (lf 792721501656055840) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1220741) (lf 3260711) (lf 972886377472131142) (lf 1220741)) (node (lf 2617548835) (lf 138547525812344) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 9298140911126400680014) (lf 12819292319) (lf 12819292319)) (node (lf 135805324288167) (lf 8560262104693537964044) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416589993) (lf 8855274919476792344620) (lf 12416589993) (lf 12416589993)) (node (lf 1908937) (lf 1022424876948422668) (lf 1908937) (lf 1908937)) (node (lf 16175177901) (lf 720657310548230164) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 927828393717252126) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 119858981978166) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1044959918455324698) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 846759199626461206) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894363) (lf 1144026463994478597) (lf 12684894363) (lf 12684894363)) (node (lf 105015642841239) (lf 139651802185806) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398278171) (lf 138001326506044) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204511707326) (lf 8560172043696106668064) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 335877) (lf 3178809) (lf 335877) (lf 335877)) (node (lf 95119098552483) (lf 113260301500446) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 1080980466855444564) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751488355205487591464) (lf 675618015605342222) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140973581) (lf 3408231) (lf 1140973581) (lf 1140973581)) (node (lf 1417261) (lf 9371873825534146887724) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 1022424877082640398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 8560117993903508357140) (lf 16175194319) (lf 16175194319))) (node (node (lf 7895918115861830975622) (lf 12080685108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 1144014369366933558) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 1044959918857977888) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 7010483408616565243930) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022454287) (lf 1144027563976278094) (lf 18144022454287) (lf 18144022454287)) (node (lf 11511308765289616048152) (lf 126458467762266) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1567320846287667276) (lf 1044959921273897028) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3227913) (lf 90166262464548) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 882806688208945208) (lf 155655)) (node (lf 88521357615255) (lf 1135024762768031830) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911276699) (lf 927853681478058060) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 666609716973174796) (lf 1892579) (lf 1892579))) (node (node (lf 1384601) (lf 3162439) (lf 1384601) (lf 1384601)) (node (lf 10847144912192639614982) (lf 8412679154799943008286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 9298194966416557129828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 8560027918612425900046) (lf 811051) (lf 811051))) (node (node (lf 5570207763) (lf 3391859) (lf 5570207763) (lf 5570207763)) (node (lf 8707655931444491223180) (lf 125356405981236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197967) (lf 124804502634516) (lf 13893197967) (lf 13893197967)) (node (lf 1007735) (lf 8559982887014198624278) (lf 1007735) (lf 1007735))) (node (node (lf 12416393365) (lf 14362386518) (lf 12416393365) (lf 12416393365)) (node (lf 101716973625493) (lf 8855392020763685584954) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 124805710577702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 84668704325658) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204363) (lf 3293473) (lf 8560262131081817030716) (lf 1204363)) (node (lf 1318945) (lf 125353386246244) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 9372026965513663807564) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041039229092) (lf 8560036924712169029644) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 3473749) (lf 13624369291) (lf 13624369291)) (node (lf 3825541157) (lf 98967589650476) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 78071634558990) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583311) (lf 8855473082258443518004) (lf 16040583311) (lf 16040583311)) (node (lf 1080977173958426768) (lf 1044917583902171158) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2056419) (lf 7305703369191469744150) (lf 2056419) (lf 2056419))) (node (node (lf 14698111123) (lf 16912539772) (lf 14698111123) (lf 14698111123)) (node (lf 65425170161703) (lf 126457528238156) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691760790363645214744) (lf 101163324899384) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139105000128748) (lf 828750298540867616) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 122887) (lf 3440941) (lf 1044953867785830488) (lf 122887)) (node (lf 12013838499) (lf 94568603549726) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298398) (lf 9298185947122674466894) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8781695141208057757862) (lf 6051198666989325418510) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961593089371192508422) (lf 3490139) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1400875) (lf 113261241024556) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 124803965763596) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 6494001592850987663380) (lf 16980484301) (lf 16980484301))) (node (node (lf 84023517546404981246148614) (lf 86870479274014) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833297) (lf 12214796342) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 828750299010629664) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 7969876227838769135638) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805747853) (lf 954876379626373198) (lf 10805747853) (lf 10805747853)) (node (lf 135801968320663) (lf 126458065109076) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 1044959920737026108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523817073) (lf 8560262115688654241824) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 598033) (lf 3309881) (lf 598033) (lf 598033)) (node (lf 125905692565667) (lf 125354929586206) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 1144030862041350228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388489) (lf 6789095451536813932558) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 3178857) (lf 3288473613) (lf 3288473613)) (node (lf 33538393350157) (lf 9298140892434703007788) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124504285601153092) (lf 124804099981326) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958119) (lf 8560136008302017871892) (lf 1958119) (lf 1958119))) (node (node (lf 1253401) (lf 1144013270325116980) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 116560715481146) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771141) (lf 1022420480512458788) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 8560009910810986151962) (lf 8523800631) (lf 8523800631))) (node (node (lf 34636831121431) (lf 981901275925528660) (lf 34636831121431) (lf 34636831121431)) (node (lf 101717040857256) (lf 139652607492186) (lf 101717040857256) (lf 101717040857256)) (node (lf 69825364451407) (lf 1044959921408114758) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178765) (lf 8560081975002093977638) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3227927) (lf 972878680756518968) (lf 548875)) (node (lf 105014166282391) (lf 1026940570734198874) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224218816401005428890) (lf 8486457149184428113996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 59930430971941) (lf 6789077436038792790028) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 127005875314855) (lf 8412697169198452523038) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 1144039658134372452) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 8560081961807954444302) (lf 1941731) (lf 1941731))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 12819243179) (lf 138550545711156) (lf 12819243179) (lf 12819243179)) (node (lf 1071970524325265550) (lf 1022405086409916438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 6936696430122569564182) (lf 811059) (lf 811059))) (node (node (lf 14564139161) (lf 15301910628) (lf 14564139161) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 8412697184591615311930) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1022424879364341808) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 7969732118148251156512) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3178789) (lf 882809986878046270) (lf 1597587)) (node (lf 158331889238032) (lf 1080990363466727526) (lf 158331889238032) (lf 158331889238032)) (node (lf 69823216705591) (lf 8412679181188222074958) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 792710506539778060) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887797105876965343236) (lf 3473751) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7046897705) (lf 8412526040109193527340) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1022405085738827788) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 6493929535256949604372) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645083369476) (lf 3408255) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1071961176731369614) (lf 9372026952319524274228) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6107619411) (lf 1022407285701640218) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 6936804516513626652694) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776339) (lf 17046757502) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730988573316399126) (lf 139651667968076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764505) (lf 855787289937690684) (lf 119311441764505) (lf 119311441764505)) (node (lf 1139548161054703804) (lf 846764697184600096) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1171591) (lf 3309873) (lf 1171591) (lf 1171591)) (node (lf 29140078338083) (lf 9297969747952281223198) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 8412679184486756958292) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 8559955861018387841038) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671497359) (lf 3318163) (lf 10671497359) (lf 10671497359)) (node (lf 11611234467) (lf 125355869110316) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1022401787338113038) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7305703368091958116372) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615985504407) (lf 810742499852582956) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 9371864823832450269238) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076869) (lf 1022421579755667488) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549813) (lf 972859989058846742) (lf 16980549813) (lf 16980549813))) (node (node (lf 846764701211852940) (lf 981897977524863054) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9076626847213796245654) (lf 139652204838996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 137453651968154) (lf 124807321190462) (lf 137453651968154) (lf 137453651968154)) (node (lf 3227907) (lf 6789194542823244169252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 125906229469349) (lf 138549069316126) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182403) (lf 8486529212276024311894) (lf 125908377182403) (lf 125908377182403)) (node (lf 8855486620552901755048) (lf 693632414249074702) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456911) (lf 3309929) (lf 11879456911) (lf 11879456911)) (node (lf 90673421238057828838834188) (lf 1135001672419835948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980237) (lf 1022407285298987028) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 8560181044298291658772) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 100064618807350) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 126456320278586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070630109380) (lf 1022435873675477028) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 8560081968405024210970) (lf 17114783975) (lf 17114783975))) (node (node (lf 52231030448159) (lf 1144030862511161428) (lf 52231030448159) (lf 52231030448159)) (node (lf 101716906541208) (lf 138553766936676) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641437727) (lf 1044959922616074328) (lf 52232641437727) (lf 52232641437727)) (node (lf 3293453) (lf 828759094768107568) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 1044936275599802424) (lf 77978150488493595035746308)) (node (lf 105014032031887) (lf 119855828107354) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 9298122895628379537484) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076771388835266596) (lf 6789122472035066576908) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 15503646887) (lf 8486529181489698734110) (lf 15503646887) (lf 15503646887)) (node (lf 7896134315035445444742) (lf 1135033558257041510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 8560117990604973473806) (lf 1958091) (lf 1958091))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 16040468647) (lf 954862085102796852) (lf 16040468647) (lf 16040468647)) (node (lf 1974479) (lf 828744801452490774) (lf 1974479) (lf 1974479)) (node (lf 2056437) (lf 7969714098252183502870) (lf 2056437) (lf 2056437))) (node (node (lf 50031738707987) (lf 16107217008) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857884217955877012) (lf 9298239979323086733370) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 124806381682736) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056411) (lf 8560036935707285307424) (lf 2056411) (lf 2056411)))) (node (node (node (lf 172037) (lf 3309861) (lf 972885277826285636) (lf 172037)) (node (lf 10805829777) (lf 1135039056419192944) (lf 10805829777) (lf 10805829777)) (node (lf 105015911309471) (lf 9298122896727891165262) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798886) (lf 8560117989505461846028) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11610988683) (lf 3227993) (lf 11610988683) (lf 11610988683)) (node (lf 15637749927) (lf 9297978762848117375020) (lf 15637749927) (lf 15637749927)) (node (lf 1646789) (lf 1022418279878557708) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 8559982885914686996500) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147957909) (lf 3539327) (lf 12147957909) (lf 12147957909)) (node (lf 62125695672337) (lf 112162400469046) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 1022424877887946778) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 828744801116946454) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 981896877879017548) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091735) (lf 125358150811726) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368537) (lf 1022425979681292348) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 855771896439357472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 139271) (lf 3408183) (lf 139271) (lf 139271)) (node (lf 88255274378863047984037892) (lf 102265185058846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1026937271326900308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 6789077437138304417806) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892706443) (lf 3424613) (lf 13892706443) (lf 13892706443)) (node (lf 1532075) (lf 138550008840236) (lf 1532075) (lf 1532075)) (node (lf 14698537163) (lf 1022413881966198798) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 8560081965106489327636) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171532435) (lf 963864887183458348) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 8486529194683838267446) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 124805307924512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 1044917583902113814) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 103364428988556) (lf 113258624122958) (lf 103364428988556) (lf 103364428988556)) (node (lf 66524279136309) (lf 14362280022) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 1022425980218163268) (lf 68725718605909) (lf 68725718605909)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3350935) (lf 1646727) (lf 1646727)) (node (lf 8412526037914533249156) (lf 918821193455861790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 9372081014206750490710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 893027) (lf 6936696425724523053070) (lf 893027) (lf 893027))) (node (node (lf 1187981) (lf 3441003) (lf 1187981) (lf 1187981)) (node (lf 97318390243469) (lf 8043600170231632674868) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 828743701940862996) (lf 15906480269) (lf 15906480269)) (node (lf 13577312605488510992432) (lf 1044916484390502420) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825475609) (lf 1144016568860000314) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740197) (lf 139650460008506) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098995421161226388) (lf 1022413883576811558) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 8560117997202043240474) (lf 16577781943) (lf 16577781943))) (node (node (lf 34636696870927) (lf 1026938371710943318) (lf 34636696870927) (lf 34636696870927)) (node (lf 32439015923739) (lf 138553901154406) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777825) (lf 5460875833932270125068) (lf 1777825) (lf 1777825)) (node (lf 3244303) (lf 1044931877553291312) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 855785090578890808) (lf 286725)) (node (lf 52231030431767) (lf 1080981567373705302) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178124557991190806554) (lf 16912449656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811075) (lf 5534689831825006821388) (lf 811075) (lf 811075))) (node (node (lf 1253521) (lf 3260741) (lf 1253521) (lf 1253521)) (node (lf 10847144904496058220550) (lf 9371873817837565493278) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 1144034160576233562) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 720654012013346830) (lf 909387) (lf 909387))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 130304812884109) (lf 116560312827956) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339945998) (lf 1022425976996937748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1085498367919587504) (lf 7231817313704694988822) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393367) (lf 13825531982) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447589) (lf 8412643141396086767674) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1022424878693253158) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121032793) (lf 8560145018799807512602) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1204359) (lf 3211553) (lf 891816086621175868) (lf 1204359)) (node (lf 855771900802187406) (lf 1035953267547095140) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16980091067) (lf 9371981929517390020684) (lf 16980091067) (lf 16980091067)) (node (lf 130307497435301) (lf 6789140486433576091660) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476787339) (lf 3490127) (lf 11476787339) (lf 11476787339)) (node (lf 3825541159) (lf 9298194927933650157598) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1144052852273938552) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 8560145012202737745934) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819193999) (lf 8855464075059188760628) (lf 12819193999) (lf 12819193999)) (node (lf 1679505) (lf 1022435872735952918) (lf 1679505) (lf 1679505)) (node (lf 2023651) (lf 8560027923010472411158) (lf 2023651) (lf 2023651))) (node (node (lf 12550660251) (lf 16912449541) (lf 12550660251) (lf 12550660251)) (node (lf 65425170178103) (lf 117661435084876) (lf 65425170178103) (lf 65425170178103)) (node (lf 1108003719927611542) (lf 1022424879901212728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389501021) (lf 8560081971703559094304) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1351813) (lf 3309863) (lf 108857960136774) (lf 1351813)) (node (lf 87650737709102135901454371) (lf 139646903238776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325175) (lf 9371927887421373104206) (lf 17114325175) (lf 17114325175)) (node (lf 128108608413863) (lf 5534689832924518449166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 15637815465) (lf 837764096744439852) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1022425976460066828) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 8560009907512451268628) (lf 16980484325) (lf 16980484325))) (node (node (lf 47832447049751) (lf 963857190736281630) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686381) (lf 125356540198966) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 8560136009401529499670) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403094669) (lf 1144026464464650316) (lf 10403094669) (lf 10403094669)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 103360737558588) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555360443678910) (lf 7969885240535582031904) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598021) (lf 3211577) (lf 598021) (lf 598021)) (node (lf 99517145063587) (lf 116558836432926) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042086981) (lf 9298239993616737894484) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751488355205353373736) (lf 675618015739559950) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2214731791) (lf 3424615) (lf 2214731791) (lf 2214731791)) (node (lf 33538124898317) (lf 8855401020266358947884) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 1974511) (lf 7231970434992514236436) (lf 1974511) (lf 1974511))) (node (node (lf 7896026202252887867526) (lf 12080701492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 9372080996614564446262) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 1022408385884373028) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 7231844337501482516506) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636831121435) (lf 1144027564110495822) (lf 34636831121435) (lf 34636831121435)) (node (lf 101717107974313) (lf 131956025983066) (lf 101717107974313) (lf 101717107974313)) (node (lf 52232909938767) (lf 1022435875957178438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 1044925280483508260) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3326229) (lf 882806688343162936) (lf 548871)) (node (lf 88521357615247) (lf 1135024762902249558) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029098) (lf 9371873843126332932172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 8559955859918876213260) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3211591) (lf 1646745) (lf 1646745)) (node (lf 11342766243) (lf 8855401012569777553438) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 9298240002412830916708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 8560036925811680657422) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 126455917625396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 1044959918052671508) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 6051252714582900473878) (lf 974947) (lf 974947))) (node (node (lf 14563877013) (lf 14362402902) (lf 14563877013) (lf 14563877013)) (node (lf 134702591025317) (lf 9371900854828492554298) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 124805710594086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 1044919782925385754) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335435) (lf 3326241) (lf 103360401997884) (lf 1335435)) (node (lf 1297054836638023696) (lf 1135032459483644004) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1135011022429913260) (lf 1135019264605880396) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8707908163813707907236) (lf 6789194529629104635916) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766629) (lf 7527082324569524437036) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 1022398488668962828) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 1044913185855619086) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855780697633505422) (lf 1035926878395613236) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728595) (lf 1044959918186889238) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7969786155846221561878) (lf 2056403) (lf 2056403))) (node (node (lf 12550627467) (lf 17046683653) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855654) (lf 131955086458956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 124806918553656) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054703804) (lf 828750298675085344) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 188423) (lf 3457325) (lf 1044953867785846872) (lf 188423)) (node (lf 11476983971) (lf 8855211861385427648542) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1144027563506466894) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 6493920524759159963662) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593097067841052678) (lf 3539291) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3959791659) (lf 116559775957036) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 1044959917515800588) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 8560036929110215540756) (lf 16980484269) (lf 16980484269))) (node (node (lf 84023517546408279848181766) (lf 1134993976576671774) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961228892078224) (lf 138550679928886) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8043744303020015894674) (lf 1022418281220735008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 882787996645490710) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684894357) (lf 963883578881130574) (lf 12684894357) (lf 12684894357)) (node (lf 7010591510958326464662) (lf 131955623329876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 1022424880303865918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389599345) (lf 87967239208992) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 335897) (lf 3326265) (lf 335897) (lf 335897)) (node (lf 125906229436579) (lf 126454441230366) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 981902374564741206) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789388457) (lf 7010456380421731205134) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288604689) (lf 3211625) (lf 3288604689) (lf 3288604689)) (node (lf 33538124849165) (lf 9298194935630231552044) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285601153036) (lf 1044959917650018318) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114718415) (lf 855765299369590804) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910037) (lf 837769595174993974) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 117660227125306) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307415701) (lf 1022421580024102948) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 8560027925209495666714) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165847) (lf 1026937272333533268) (lf 52229017165847) (lf 52229017165847)) (node (lf 101717040857240) (lf 126459138850916) (lf 101717040857240) (lf 101717040857240)) (node (lf 52232909873183) (lf 124809066020952) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195149) (lf 828753597209968678) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 972878680890736696) (lf 286739)) (node (lf 105014166282383) (lf 1035947769988956250) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 954875279242330188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 675616916227932172) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 12282290339) (lf 981871588239163422) (lf 12282290339) (lf 12282290339)) (node (lf 127007486173379) (lf 9372081021903331885156) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 6936804512115580141582) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 11879669903) (lf 139650057355316) (lf 11879669903) (lf 11879669903)) (node (lf 1695949) (lf 1022407285433204758) (lf 1695949) (lf 1695949)) (node (lf 679987) (lf 7010483406417541988374) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 8855419042361449857082) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1022425978875985968) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 738678306127511584) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3195173) (lf 8560172060188781084734) (lf 1597603)) (node (lf 1297054836638023696) (lf 126452897874022) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705567) (lf 8486466157483194499150) (lf 69823216705567) (lf 69823216705567)) (node (lf 65427989127207) (lf 8560081960708442816524) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 8486313016404165951532) (lf 11342766245) (lf 11342766245)) (node (lf 1646791) (lf 1022407284762116108) (lf 1646791) (lf 1646791)) (node (lf 7315693613) (lf 7969669061156398088212) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981059645284720644) (lf 3441023) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1071961176731336846) (lf 102266795671606) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5839151171) (lf 1022408385213284378) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 7010591492808599076886) (lf 1728691) (lf 1728691))) (node (node (lf 120407194820755) (lf 927853682350473292) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091763) (lf 116562057658446) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384969) (lf 882808887701962812) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 8560136014899087638560) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 100066161770526) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 8412697198885266473044) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 5682272792713718054926) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13892722831) (lf 3514795) (lf 13892722831) (lf 13892722831)) (node (lf 12550774955) (lf 126455380754476) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 1022405085873045518) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 7969786154746709934100) (lf 8523751535) (lf 8523751535))) (node (node (lf 118208171548823) (lf 810742499986800684) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 8855392018564662329398) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076821) (lf 1022424878290599968) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547861) (lf 972859989193064470) (lf 16443547861) (lf 16443547861))) (node (node (lf 87971266199692) (lf 1026933973664432206) (lf 87971266199692) (lf 87971266199692)) (node (lf 9076653869361651826838) (lf 119861129461846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 104460249186366) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260675) (lf 792723700679311396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187975) (lf 3473723) (lf 1187975) (lf 1187975)) (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 8855464093750886432854) (lf 117111747322053) (lf 117111747322053)) (node (lf 1049465172316979368) (lf 6051252710184853962766) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187983) (lf 3342697) (lf 1187983) (lf 1187983)) (node (lf 97318390292645) (lf 1144008871808794668) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1022408384810631188) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 8560262109091584475156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214797333) (lf 12483354682) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 131953878499386) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972894631594852500) (lf 124805576359972) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783959) (lf 6936804518712649908250) (lf 17114783959) (lf 17114783959))) (node (node (lf 17044242358287) (lf 1144030862645379156) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 15234482268) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326221) (lf 8560118009296671146032) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 7969876248729490063420) (lf 1138821)) (node (lf 105014031999119) (lf 1135026961791287386) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860077) (lf 9371927886321861476428) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 7305631306099873546252) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403029131) (lf 3490125) (lf 10403029131) (lf 10403029131)) (node (lf 8486322021408760414342) (lf 8855464062964560855070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 1144040757646000230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 846754801579950094) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 12819243151) (lf 9298113875234985246772) (lf 12819243151) (lf 12819243151)) (node (lf 1695889) (lf 846759199962005526) (lf 1695889) (lf 1695889)) (node (lf 2007267) (lf 720658409925640214) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707979) (lf 16107044871) (lf 50031738707979) (lf 50031738707979)) (node (lf 9002857885867424645268) (lf 9372026955618059157562) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 1044959919931719728) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056379) (lf 6789194540624220913696) (lf 2056379) (lf 2056379)))) (node (node (node (lf 303109) (lf 3162407) (lf 8560262135479863541828) (lf 303109)) (node (lf 1319071) (lf 1144046255673950320) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 9371909873022863589454) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563297027211302) (lf 846753702068322316) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3277145) (lf 13758472331) (lf 13758472331)) (node (lf 11879653541) (lf 9371765739143089799212) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 846753702403866636) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 6051252713483388846100) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295441557) (lf 837756401035460638) (lf 14295441557) (lf 14295441557)) (node (lf 1369121227708629008) (lf 113261912113206) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14698586323) (lf 1022425977399590938) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 8560117995003019984918) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 1035940073541779532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505339063) (lf 131955220676686) (lf 135802505339063) (lf 135802505339063)) (node (lf 977398781112287384) (lf 972880880249536572) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140204511772910) (lf 8560145022098342395936) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 204807) (lf 3424567) (lf 204807) (lf 204807)) (node (lf 88255274414891845003001860) (lf 8855274911780210950174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9298185950421209350228) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 6936651389728249266190) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892837519) (lf 3457381) (lf 13892837519) (lf 13892837519)) (node (lf 1400971) (lf 139649520484396) (lf 1400971) (lf 1400971)) (node (lf 13893197963) (lf 1022418280012775438) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 7231952420594004721684) (lf 8523735119) (lf 8523735119))) (node (node (lf 118209782145171) (lf 963864887317676076) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 1026920778652483638) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 124805307940896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1044917583902130198) (lf 2023543) (lf 2023543))) (node (node (lf 103364831641740) (lf 113258758340686) (lf 103364831641740) (lf 103364831641740)) (node (lf 11511025036863824265240) (lf 138552827412566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 1022435875822960708) (lf 68725718605901) (lf 68725718605901)) (node (lf 3383707) (lf 846766896207855652) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3547567) (lf 1187973) (lf 1187973)) (node (lf 8412526040113556504708) (lf 9298077834343338311710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8486529214475047567450) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 7010483402019495477262) (lf 893003) (lf 893003))) (node (node (lf 11879587985) (lf 3457387) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 102266661453876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 1022418280415428628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194289) (lf 5903651740395191353366) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972959257) (lf 1144016568994218042) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740181) (lf 8855355991966666555450) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070629994644) (lf 1022418281623388198) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577650871) (lf 846761398515499034) (lf 16577650871) (lf 16577650871))) (node (node (lf 52228882915343) (lf 1026938371845161046) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124558541550665770) (lf 139653412798566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1769632) (lf 5534662810227242549260) (lf 1769632) (lf 1769632)) (node (lf 3260687) (lf 7969840217733447778360) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 8560145035292481929272) (lf 548869)) (node (lf 52231030431759) (lf 117655797940229) (lf 52231030431759) (lf 52231030431759)) (node (lf 105016045559963) (lf 17046683768) (lf 105016045559963) (lf 105016045559963)) (node (lf 811043) (lf 5903624713299868942348) (lf 811043) (lf 811043))) (node (node (lf 1384593) (lf 3293509) (lf 1384593) (lf 1384593)) (node (lf 88859811120682653817520134) (lf 7896161313535881281566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 9372081016405773746266) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 8560009904213916385294) (lf 909355) (lf 909355))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 117659824472116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 1022435872601735188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 693636812161368086) (lf 958547) (lf 958547))) (node (node (lf 14563877015) (lf 14228168788) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447573) (lf 8855364999165921312826) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470487) (lf 1022425978204897318) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121032761) (lf 882790195668746266) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335431) (lf 3244321) (lf 972880879779774524) (lf 1335431)) (node (lf 855771900802154638) (lf 1035953267681312868) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685058221) (lf 1080976068808933452) (lf 12685058221) (lf 12685058221)) (node (lf 134705543946405) (lf 738667311011233804) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624270987) (lf 3375445) (lf 13624270987) (lf 13624270987)) (node (lf 7046766631) (lf 9372026940224896368670) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 138001326563388) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 882783598598979598) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 12819161231) (lf 1026919679140855860) (lf 12819161231) (lf 12819161231)) (node (lf 1974473) (lf 124804636835862) (lf 1974473) (lf 1974473)) (node (lf 2023635) (lf 8560036930209727168534) (lf 2023635) (lf 2023635))) (node (node (lf 14698143899) (lf 16912523388) (lf 14698143899) (lf 14698143899)) (node (lf 31339772698647) (lf 119860458373196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 101161714286648) (lf 1777753) (lf 1777753)) (node (lf 8389369917) (lf 6936804522011184791584) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1613957) (lf 3326247) (lf 1044943972181180486) (lf 1613957)) (node (lf 11208532131) (lf 139647037456504) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 8486529207877977800782) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870068535266394310) (lf 5682263785514463297550) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961376916589078724614) (lf 3440987) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15637881001) (lf 9371783753541599313964) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1022435872064864268) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 6493992585651732906004) (lf 15906676941) (lf 15906676941))) (node (node (lf 84022336846697872777953286) (lf 981871589245796382) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686377) (lf 126456051843126) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 1022408385615937568) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 855766398747000854) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684845205) (lf 1144026463994478599) (lf 12684845205) (lf 12684845205)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 124807186989116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523849849) (lf 8560181050895361425440) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 204817) (lf 3227961) (lf 204817) (lf 204817)) (node (lf 125905424130211) (lf 117658348077086) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 9372026969911710318676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404901) (lf 8559964868217642598414) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473615) (lf 3457383) (lf 3288473615) (lf 3288473615)) (node (lf 33538393350181) (lf 9298122878036193493036) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 1022435872199081998) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7969840197942238478356) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026205551489900678) (lf 963869285229969460) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 1022418281489170468) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 720660608948895770) (lf 8523800679) (lf 8523800679))) (node (node (lf 52229017165851) (lf 963886877416013908) (lf 52229017165851) (lf 52229017165851)) (node (lf 101717107974297) (lf 14630715482) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451415) (lf 124807858061382) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 1044925280483524644) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3162391) (lf 8560172056890246201400) (lf 155659)) (node (lf 105014166282395) (lf 1144031962022789206) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 7896161338824648720460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 5903633720499123699724) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3227975) (lf 1646761) (lf 1646761)) (node (lf 100616656707747) (lf 9298122870339612098590) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768226848774) (lf 9372026978707803340900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 7969786151448175050766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5570224147) (lf 3473779) (lf 5570224147) (lf 5570224147)) (node (lf 8707709974640019669132) (lf 131953475846196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893165199) (lf 1130531059751780372) (lf 13893165199) (lf 13893165199)) (node (lf 974899) (lf 6493974572352735019030) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 14630821978) (lf 12416458905) (lf 12416458905)) (node (lf 134702591025301) (lf 8855401027962940342330) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 1044959919260631078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024123) (lf 6125057710773940551712) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3359011) (lf 1044938474623057980) (lf 1597579)) (node (lf 1297054836638023696) (lf 1144039658604183652) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1564735) (lf 1144026463994839116) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 7305703363693911605260) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 3825606697) (lf 7822230229749414133804) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 1022399588180606988) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 5682272796012252938260) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981044251920580612) (lf 3359103) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1071961176731369638) (lf 9298194940028278063156) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5839167571) (lf 1044917585177280534) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 792716004097916950) (lf 2056371) (lf 2056371))) (node (node (lf 14698111115) (lf 17046741118) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407855638) (lf 13691191372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601361141784) (lf 1044959920468590648) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 139105000128700) (lf 8560118000500578123808) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 319495) (lf 3211569) (lf 127550328914012) (lf 319495)) (node (lf 8338730055520019054755) (lf 98966650126366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 9372081009808703979598) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 7969660050658608447502) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067773902854) (lf 3342685) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3959775243) (lf 117659287601196) (lf 3959775243) (lf 3959775243)) (node (lf 6107521035) (lf 1022398488803180558) (lf 6107521035) (lf 6107521035)) (node (lf 15906480301) (lf 6789194534027151147028) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 1144001175697211422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 846764697520144416) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 891795195766030358) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894349) (lf 963883579015348302) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361651925158) (lf 14228062292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 137453652033738) (lf 1022425979815510078) (lf 137453652033738) (lf 137453652033738)) (node (lf 3162371) (lf 1044923081460252704) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598041) (lf 3359035) (lf 598041) (lf 598041)) (node (lf 99517413531813) (lf 131951999451166) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289283) (lf 9298140915524447191126) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080992019110461640) (lf 7231817309306648477710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956877) (lf 3228009) (lf 9731956877) (lf 9731956877)) (node (lf 90673421238059478307651620) (lf 9371981911925203976236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 1022399588717477908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2089199) (lf 8560145015501272629268) (lf 2089199) (lf 2089199))) (node (node (lf 2214797335) (lf 12214902838) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 1022424878559035428) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 8560036932408750424090) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636831121423) (lf 1035944471588290644) (lf 34636831121423) (lf 34636831121423)) (node (lf 833265998702641304) (lf 131956697071716) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364451359) (lf 124809066037336) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3293463) (lf 101161378742328) (lf 548883)) (node (lf 87421577519247) (lf 1080983766262743130) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548349) (lf 9371900864724097204300) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 8559964867118130970636) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812045835) (lf 3375437) (lf 1812045835) (lf 1812045835)) (node (lf 15503515811) (lf 9298140884738121613342) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 9298240003512342544486) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 828740402936217614) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 12819243175) (lf 9371864822732938641460) (lf 12819243175) (lf 12819243175)) (node (lf 16174932173) (lf 1022408384944848918) (lf 16174932173) (lf 16174932173)) (node (lf 111830139851395718072385586) (lf 7231844335302459260950) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50029859659787) (lf 15435874309) (lf 50029859659787) (lf 50029859659787)) (node (lf 9002857885867424759956) (lf 8486529196882861523002) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1022435874480783408) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 8560027928508030550048) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 104459913625662) (lf 7158066364012550996100)) (node (lf 158331889188880) (lf 1135033558995271782) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216672799) (lf 8855401038958056620110) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273252903) (lf 828739303424589836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3178841) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879653543) (lf 9371756731943835041836) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 1022408384273760268) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 675621314274443284) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 3473791) (lf 12147925139) (lf 12147925139)) (node (lf 1071961176328683662) (lf 8043618185729653817398) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6107586627) (lf 1022413882771505178) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 7305739397988488773654) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776331) (lf 963882479369502796) (lf 102815008776331) (lf 102815008776331)) (node (lf 101717107957911) (lf 117661569302606) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 1022424880169648188) (lf 14564384921) (lf 14564384921)) (node (lf 8523604031) (lf 7231979448788838760480) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 8412535039611866890270) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 8486529211176512684116) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 5903633721598635327502) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671480971) (lf 3375461) (lf 10671480971) (lf 10671480971)) (node (lf 11611234443) (lf 131952938975276) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1022407284896333838) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 792714904452071444) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782161559) (lf 11543814188) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 9371900852629469298742) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1022425977802244128) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 8560262110191096102934) (lf 16443547829) (lf 16443547829))) (node (node (lf 103364831690900) (lf 1035941172919189582) (lf 103364831690900) (lf 103364831690900)) (node (lf 9076653868811560468630) (lf 125358687682646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 124807321206846) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293443) (lf 7231952429390097743908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253511) (lf 3506491) (lf 1253511) (lf 1253511)) (node (lf 6641602578041397330052) (lf 7896125284738862252062) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 1026938370838528086) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992019110232232) (lf 6493974567954688507918) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10805715085) (lf 3359083) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059277) (lf 9372080991117006307372) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906480325) (lf 1022413882368851988) (lf 15906480325) (lf 15906480325)) (node (lf 7584210993) (lf 81370169442324) (lf 7584210993) (lf 7584210993))) (node (node (lf 3825410069) (lf 963872583764852794) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 12483231802) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070630109332) (lf 124805576376356) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783927) (lf 828747000005984282) (lf 17114783927) (lf 17114783927))) (node (node (lf 34636696870935) (lf 981902375437156438) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638710399003) (lf 131956831289446) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364353055) (lf 127558583386204) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162383) (lf 846773493277622320) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 882808887232200764) (lf 1204357)) (node (lf 7010483411371519295630) (lf 1135026961925505114) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 9298185946023162839116) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132901) (lf 7969714092754625363980) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 1384489) (lf 1026907584512950302) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 9372081023002843512934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 7231979438893234110478) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 16040583345) (lf 9371900851529957670964) (lf 16040583345) (lf 16040583345)) (node (lf 16174932113) (lf 1022420479572934678) (lf 16174932113) (lf 16174932113)) (node (lf 2007251) (lf 720658410059857942) (lf 2007251) (lf 2007251))) (node (node (lf 10404368998033136959498) (lf 16107233392) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1499191) (lf 1135009369001230394) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 846777891659677752) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 7010555469509138186272) (lf 2072701) (lf 2072701)))) (node (node (node (lf 565253) (lf 3211559) (lf 107758448508996) (lf 565253)) (node (lf 1319065) (lf 1144046255808168048) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 8486484171881704013902) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 8560145011103226118156) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11611021453) (lf 3293529) (lf 11611021453) (lf 11611021453)) (node (lf 12416524453) (lf 102266124582956) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 1022420478901846028) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 6493974571253223391252) (lf 16980517101) (lf 16980517101))) (node (node (lf 14295670933) (lf 10604290078) (lf 14295670933) (lf 14295670933)) (node (lf 1369155862660448272) (lf 116560447045686) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14295916739) (lf 124804905271322) (lf 14295916739) (lf 14295916739)) (node (lf 8121131093) (lf 7305757412386998288406) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805797013) (lf 112159246712908) (lf 10805797013) (lf 10805797013)) (node (lf 101717107859607) (lf 13825409102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1022435875286089788) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678910) (lf 7305793446681575456800) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 139269) (lf 3506487) (lf 139269) (lf 139269)) (node (lf 88255274414894044026257412) (lf 837756400163045406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042021443) (lf 8855473099850629562452) (lf 55531042021443) (lf 55531042021443)) (node (lf 108807456308923179341512744) (lf 7010438366023221690382) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600770206283894702214) (lf 3506533) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550758563) (lf 9371864818334892130348) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 846754801915494414) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 7969822183543728963604) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 94567060668460) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 1035927977907241014) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 137999447474208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 6493974574551758274586) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 1135020364721520718) (lf 1302559) (lf 1302559)) (node (lf 94300641405253634983526424) (lf 139652339056726) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718556749) (lf 124807723843652) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178761) (lf 8560145024297365651492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3178821) (lf 1253509) (lf 1253509)) (node (lf 8412526040113757855876) (lf 9371864810638310735902) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 1035947769116541018) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 892971) (lf 7231844330904412749838) (lf 892971) (lf 892971))) (node (node (lf 1319057) (lf 3506539) (lf 1319057) (lf 1319057)) (node (lf 103915728511117) (lf 8043618184630142189620) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 846758100450377748) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 6493947550754970746902) (lf 16175177961) (lf 16175177961))) (node (node (lf 5973155865) (lf 13691297868) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995749) (lf 918836586618650682) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 846767996055027750) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 846761398649716762) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 52231030431771) (lf 1035945570965700694) (lf 52231030431771) (lf 52231030431771)) (node (lf 94905178124558541550665754) (lf 16107110512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859683) (lf 5903597691702104670220) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 846777891189915704) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 7969876246530466807864) (lf 90119)) (node (lf 86441664369572614550798358) (lf 117656670634070) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103916399648923) (lf 139654889193596) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 6493920523659648335884) (lf 1876195) (lf 1876195))) (node (node (lf 1646737) (lf 3342661) (lf 1646737) (lf 1646737)) (node (lf 10847144912192706764806) (lf 8043735266125826129950) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98530627489893313900199942) (lf 1035953266674679908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 738668410522861582) (lf 811083) (lf 811083))) (node (node (lf 3422724115) (lf 3359091) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 124804502618132) (lf 13893198023) (lf 13893198023)) (node (lf 958515) (lf 693636812295585814) (lf 958515) (lf 958515))) (node (node (lf 10805780629) (lf 14228185172) (lf 10805780629) (lf 10805780629)) (node (lf 134702859493557) (lf 9298086856935755857978) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 1022435873809694758) (lf 52232641372183) (lf 52232641372183)) (node (lf 8120901689) (lf 972862188216320026) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1597575) (lf 3277089) (lf 972880879913992252) (lf 1597575)) (node (lf 855771350710796430) (lf 1080989263955099748) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 9298239989218691383372) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229124) (lf 8560027917512914272268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 3424597) (lf 11476885643) (lf 11476885643)) (node (lf 3288670245) (lf 9372080983420424912926) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 124807724097604) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 972855591146553358) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122323) (lf 3473789) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040386703) (lf 9371972909123995729972) (lf 16040386703) (lf 16040386703)) (node (lf 1974417) (lf 124804636852246) (lf 1974417) (lf 1974417)) (node (lf 2023603) (lf 6789194535126662774806) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 16912449543) (lf 12550627475) (lf 12550627475)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 124806918537272) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852565098911132447113276) (lf 7010591498306157215776) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3375405) (lf 118753564786776) (lf 1105927)) (node (lf 11476967587) (lf 1144052852743716988) (lf 11476967587) (lf 11476967587)) (node (lf 17114325151) (lf 1026933972792016974) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 5903624714399380570126) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370651179753903570950) (lf 3473755) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8560118009301034123428) (lf 112161729380396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 124803965747212) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 8560027921910960783380) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 1080950781048127518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686353) (lf 131953610063926) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 1022413883174158368) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 855766398881218582) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684845197) (lf 1144026464598868044) (lf 12684845197) (lf 12684845197)) (node (lf 135802505322647) (lf 125358553464916) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 1044938474623098940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523849841) (lf 972865486751203360) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 335889) (lf 3277113) (lf 335889) (lf 335889)) (node (lf 99517413499043) (lf 119857371365406) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 1135023662652391508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404841) (lf 5903651735997144842254) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731789) (lf 3506535) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 8855419034664868462636) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 124804099964942) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 846758099980615700) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026205551422750854) (lf 1026919680013271092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 113262180548666) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 846766896543399972) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 720660609083113498) (lf 8523800663) (lf 8523800663))) (node (node (lf 18144022421519) (lf 963886877550231636) (lf 18144022421519) (lf 18144022421519)) (node (lf 833265998702641304) (lf 138553095848026) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232909938719) (lf 124807858077766) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326217) (lf 6789194543922755797030) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3211543) (lf 891813887597920312) (lf 286731)) (node (lf 88521357582479) (lf 1144031962157006934) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150619963546) (lf 8412670172889455689804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767374980) (lf 3260743) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282306727) (lf 9371909846634584522782) (lf 12282306727) (lf 12282306727)) (node (lf 98531217821735768159698950) (lf 1135032458745413732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958125) (lf 792711606051405838) (lf 1958125) (lf 1958125))) (node (node (lf 5570256915) (lf 3506547) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488437388) (lf 12080578612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714383) (lf 1022401787874983958) (lf 16040714383) (lf 16040714383)) (node (lf 811091) (lf 6789122477532624715798) (lf 811091) (lf 811091))) (node (node (lf 14563942553) (lf 14630838362) (lf 14563942553) (lf 14563942553)) (node (lf 103915996881045) (lf 9298122885732774887482) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 846773493613166640) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 6493992592248802672672) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3424547) (lf 7305793463174249873470) (lf 1335443)) (node (lf 158331889238040) (lf 1144039658738401380) (lf 158331889238040) (lf 158331889238040)) (node (lf 34638576148511) (lf 9372081008709192351820) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074083391570215076) (lf 7969786150348663422988) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7046832169) (lf 8043591158634331406380) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1022401787203895308) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 5903633724897170210836) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1071953479747289230) (lf 1080962874669400116) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6107603027) (lf 1022405086678351898) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8560081966206000955414) (lf 1859795) (lf 1859795))) (node (node (lf 14698373275) (lf 17046683655) (lf 14698373275) (lf 14698373275)) (node (lf 93696104703966975552176150) (lf 138552156323916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384981) (lf 1130531062167699512) (lf 14564384981) (lf 14564384981)) (node (lf 139105000063164) (lf 846764697050382368) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 581639) (lf 3260721) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 8855247890182446678046) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8043744303011894837332) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 666610816484802574) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731956875) (lf 3244383) (lf 9731956875) (lf 9731956875)) (node (lf 1417387) (lf 119858310889516) (lf 1417387) (lf 1417387)) (node (lf 13893214411) (lf 1022399588314824718) (lf 13893214411) (lf 13893214411)) (node (lf 9298240007367613317292) (lf 7231916391796985692180) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879251) (lf 1144001175831429150) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 8855355989767643299894) (lf 3691421747) (lf 3691421747)) (node (lf 51132995624981) (lf 1022420480244023328) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 891795195900248086) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684796045) (lf 981897977390645326) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651925142) (lf 138552693194836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453652033690) (lf 1022435875420307518) (lf 137453652033690) (lf 137453652033690)) (node (lf 3195139) (lf 1044923081460269088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3391803) (lf 598057) (lf 598057)) (node (lf 125905692598437) (lf 10604183582) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 9371927891819419615318) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110461608) (lf 693632414114856974) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10805715087) (lf 3260777) (lf 10805715087) (lf 10805715087)) (node (lf 90673421184014633310388236) (lf 9372026947921477763116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980293) (lf 1022405086275698708) (lf 13758980293) (lf 13758980293)) (node (lf 1958095) (lf 882786897133862932) (lf 1958095) (lf 1958095))) (node (node (lf 3825410071) (lf 963870384875814966) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 1022425978070679588) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 792718203121172506) (lf 7986667575) (lf 7986667575))) (node (node (lf 52229017165839) (lf 116557293224020) (lf 52229017165839) (lf 52229017165839)) (node (lf 101717040758936) (lf 15301804132) (lf 101717040758936) (lf 101717040758936)) (node (lf 69825364418639) (lf 1044953867785887832) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 8560262118987189125158) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548899) (lf 3326231) (lf 1044936275599786040) (lf 548899)) (node (lf 105014032031895) (lf 1080983766396960858) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064504365) (lf 8486466156383682871372) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 6493974566855176880140) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812062219) (lf 3440973) (lf 1812062219) (lf 1812062219)) (node (lf 127005875298467) (lf 9371927861033094037534) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 9372026979807314968678) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 828740403070435342) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 11879637135) (lf 8412670159695316156468) (lf 11879637135) (lf 11879637135)) (node (lf 1695945) (lf 1022413882503069718) (lf 1695945) (lf 1695945)) (node (lf 2023669) (lf 7305631311597431685142) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002839869819446395028) (lf 8855464078357723643962) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 124806381666352) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 6494001599448057430048) (lf 2089211) (lf 2089211)))) (node (node (node (lf 106501) (lf 3260709) (lf 8560181070686570725444) (lf 106501)) (node (lf 10805829785) (lf 1144040758115811430) (lf 10805829785) (lf 10805829785)) (node (lf 12819325111) (lf 963883578008715342) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798918) (lf 828739303558807564) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270329483268) (lf 3211609) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416524455) (lf 100067101294636) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1022413881831981068) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 8559964871516177481748) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295408787) (lf 3506559) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 837769594302578742) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 846761398985261082) (lf 6107586579) (lf 6107586579)) (node (lf 2007157) (lf 828744800982728726) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820747) (lf 963882479503720524) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015777091751) (lf 119860592590926) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 891816086956720188) (lf 14564368585) (lf 14564368585)) (node (lf 69826975227999) (lf 855771896305139744) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 819742001653530654) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 8855464092651374805076) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 6493929531958414721038) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124955787) (lf 3391845) (lf 113810124955787) (lf 113810124955787)) (node (lf 1400995) (lf 11543707692) (lf 1400995) (lf 1400995)) (node (lf 13893198019) (lf 1022408384407977998) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 792714904586289172) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985488019) (lf 11543830572) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 8855419040162426601526) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 1022435873407041568) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443416757) (lf 82469681070102) (lf 16443416757) (lf 16443416757))) (node (node (lf 103364831690892) (lf 1080977169192976462) (lf 103364831690892) (lf 103364831690892)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 1044959920871243838) (lf 51133398294605) (lf 51133398294605)) (node (lf 3416479) (lf 828752497564123172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3522875) (lf 1384583) (lf 1384583)) (node (lf 8412490009117514285188) (lf 8043699237328807100446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 1144031961552978006) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080992018976014504) (lf 6789122473134578204686) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11879456909) (lf 3391851) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 100067638165556) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 1130500273425743892) (lf 13758931085) (lf 13758931085)) (node (lf 7584161841) (lf 1044916484390486036) (lf 7584161841) (lf 7584161841))) (node (node (lf 5972893717) (lf 963872583899070522) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447603) (lf 138550948364346) (lf 103916265447603) (lf 103916265447603)) (node (lf 9002984002601856041108) (lf 1044959919126413348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 828747000140202010) (lf 16577781975) (lf 16577781975))) (node (node (lf 52228882915351) (lf 981902375571374166) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576115739) (lf 15436021862) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913288357382309134366) (lf 127558583386206) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211535) (lf 891809489551409200) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 882808887366418492) (lf 1597573)) (node (lf 720663361889681550) (lf 1144034161046044762) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12685107381) (lf 8855473095452583051340) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644005) (lf 720652912501719052) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624254603) (lf 3440975) (lf 13624254603) (lf 13624254603)) (node (lf 2751782949) (lf 9298185920734395400222) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 1135039055815180400) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 855762000700489742) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 16040468623) (lf 8855401024664405458996) (lf 16040468623) (lf 16040468623)) (node (lf 1679561) (lf 1022424877619511318) (lf 1679561) (lf 1679561)) (node (lf 2007219) (lf 8560009908611962896406) (lf 2007219) (lf 2007219))) (node (node (lf 10671579283) (lf 1089656) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930791) (lf 113263388508236) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1022420481854636088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566557) (lf 7305703374689027883040) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1155205) (lf 3227943) (lf 972886377337913414) (lf 1155205)) (node (lf 1319057) (lf 138547391594616) (lf 1319057) (lf 1319057)) (node (lf 140200551866527) (lf 981897976518230094) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777063) (lf 8560181039900245147660) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758734477) (lf 3342681) (lf 13758734477) (lf 13758734477)) (node (lf 15637749925) (lf 8043618180232095678508) (lf 15637749925) (lf 15637749925)) (node (lf 1777865) (lf 1022421578413490188) (lf 1777865) (lf 1777865)) (node (lf 16175177933) (lf 7969714097152671875092) (lf 16175177933) (lf 16175177933))) (node (node (lf 7822230218758660702340) (lf 10604306462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686313) (lf 117659958689846) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 124804905287706) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 7969840199041750106134) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797005) (lf 1135019265209892940) (lf 10805797005) (lf 10805797005)) (node (lf 135802102669463) (lf 138552290541646) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189211) (lf 103360737542204) (lf 52233044189211) (lf 52233044189211)) (node (lf 140204511772862) (lf 882793494203629600) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 204805) (lf 3522871) (lf 204805) (lf 204805)) (node (lf 88255274414894044227608580) (lf 112160789856286) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 1035944470581657684) (lf 55530505183301) (lf 55530505183301)) (node (lf 108807751456828358694338600) (lf 7231799294908138962958) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 12550758539) (lf 8412643133699505373228) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 1022421578547707918) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 828743701471100948) (lf 17114734831) (lf 17114734831))) (node (node (lf 6715326495144419672198) (lf 1144008872278605868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 9372026953419035902006) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726246480931749908) (lf 1044923081460310048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 6789122479731647971354) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022454295) (lf 1135020364855738446) (lf 18144022454295) (lf 18144022454295)) (node (lf 11511308765289750265880) (lf 125358956118106) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1567303803656110156) (lf 124807723860036) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3211529) (lf 882795693226885156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3195205) (lf 1384581) (lf 1384581)) (node (lf 1368103) (lf 8855364983772758523934) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9371981937213971415130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909411) (lf 7969714093854136991758) (lf 909411) (lf 909411))) (node (node (lf 1450129) (lf 3539307) (lf 1450129) (lf 1450129)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 1022420479438716948) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177905) (lf 6789095455934860443670) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268893333) (lf 13691314252) (lf 10268893333) (lf 10268893333)) (node (lf 103915996995733) (lf 9298077849736501100602) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721031) (lf 1022420480646676518) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440295481) (lf 855768597770256410) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 34636696838159) (lf 1035945571099918422) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550600218) (lf 138554572243056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827491) (lf 6493893502061884063756) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 846777891324133432) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p33841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c60c883e6a35f2fe42428bdaa35b01dc0128278a357014c02a83d49ec739f478a81f31ec53d967b28f1b03e63a028d4c7410d5e17fc3c688d510a6247c30c83750aae1e9a8d3c8571097241442551a58996415a450c9051141468e1b888db91b6241442b51a1807e010c1a182cf0611467e46c8919109141fe83f8714a33b09546b4519b8636372a8ccc29f1b19465e189831b082545f6038917d016d1ef636f87bca32b1b7432348e391c6246444f5193920a236a8c8c4351665032602480c8a31f1b5c31b47e192261f84038515980e2456412b518d91b22464492518b8306023a8c4c8b5101b246c4064979831a25e2484c92312121c528c3d187157a106455451878836107457d5185845a45a68b48810a30703ac11a5181916e200e48e8802917322e4489917aa2ff12ac2d6517d8fd61f7a8bdc825046945e60288055065d45de2c384ff139945d60818146a2e706140af5171893a144242dc91910b545be3a4890b9232242c38a516d90421fd648d87f4a2d722e48b4c9131049452e8b4914b18d945a62f285ef188143563b5858921aa18da3f5c91d0fd5459e0c7897981f6023a4afc95f083625e28b2c0fd011d458e05e830aa2c3012c4078146a2bf116c2ac515d8bca17a461848a5914a15728adc851046a2344414515990661f7a42cc86f10b11f8e03887e31175455e1a4808ea2ab014419a4835922620d28a9ca2d145e023a8a8c0f3011d453e293808ea29b0644047514b8bd230e28a4c2cb08360ffa8a3c343228b1b8c19847b18f2a1ec28a1c3ff227a172a2bdc3d5079a04640c181608ae715cc38e857aa2571e642e885cf0d3244aa8a0c455089a15c289fc36506c6134247ac7970dda23d289ec87710f6232a89dc7970ee21b943de51238ede448a866c799219944e63ca90cca21344243de48af923222ba89bc53b0b9944d646988a2a26703fc047513190f621da472c90511c943463c9843121a144be3c98353085e0fea896d07b123d44ae39287c2913b24bc44e463b8c0218ea894c299065d449e07880dca24b1a7439785d2a247050c1d85121890a18da88fc46d00694476211879b0f5d446e16083f0a23312f404751178f360b7c208905306c60d9487048199236206288ac82720a31f8c03842df8f361a8c16e82df20a1444e412886592262192888c2bf0ce9443e45e886991a221a2886c5310b15442e3cd843d0f814426393840a91f723ec34651078dbe1eea875c6c109b243aa882c6e3065917563d6871d0b9913563cd873306c60d9426a85d492431e6c0d785d10b9e1a8c39984128faf1f5c490510385b21a92880c79b05b210f437687c30e4e104a206c1a3081943f636690fca1ff0b4c21090fd817e0c2a460c92f118143ee24b904ea1f31d3c3d650f788461e6c83350f58dbe1f02879c11902cd43c63a78574881b1e6c1ae8439081943be29e853f006943b63bd815d07a9168614583348b371684392859aa1d71b8435244d789b6135c01a50e98ee61eea47ac43d0f79232615c82b30c511f6e3ed88f50d191f663ec88c8a1cf16e404750e5817e0c32871c9231185438626f84d589ba00d2268c4d509a200d283cd0791185437e305860d006922664828898a1bb14bc2eb85c2a1b7181c36390a2a1b31dec0ae83cea1af246447143eb87d61a3231dc4850c75435647289051161434e34688c7120a23ea868c35307f5433e2a0877b02ba168a866c74f0f51432e2e184eb219323044978894a18f15042d150c5918224bc48f50c38dd20a6a860c111027d42fe374908aa17b0f7c03888670fc724043f150bb889a126a1cdc0430566091413c439187221c7c1cd50b99006247441150b78a82173a08ac117022a1cd285ac357081542ce0af877b02c142c61aa83cea09f1de482750af8966142c29450ada15a3e6c1588fa2a15b0ab41578faca15701040c4808ea153091413b82750eaa0e52853c24504ed429615f86729f83181c305847a9f7b3ef47e284a51f813ef625484ad1f79428e3cd82d30d4942860c884c3213d425616790949f1b3e347cc829f1f293e3615282ab1f19427e02a82b7011d42763768448a1370ab41ed5099859e1b3484bc4d30d494256374832ea127015c25b808ea12318243cb87710e69423e0de81c1073142360e481cd073120ce48e8832a1170acc02a824505353f6615982b91fb1222648d8888a113147c047486d847617ea383c78d10da171c1fe88c10e0e1f6c48f87a690db1e3443688750fb61f6448f88c90b8a171c382867b0f4d421e3ca86c30e9a1eaa842c78f0ed210d43dc50838982023a840d0810f4e247c3ed886d120e0fec3448714a10319e433e871507f641fe485891910e141f629d90618f3241820dbc6ef0a2106ce0d981b7006941ee497886ca0f31f5c498507782ba089a82dc5ff0e921acc82d507582ba1672839c2210636087a313c6070c4d41c640889130ff141be3bd8734a0db093c835c33705d941a609e81d4a0cf1b243d75065832e100a831c7990a82418626c85cca0bf181c23b862ea0bb24c4437c92310dd416e12a861891ef12f433a43eb924623da1f4c3eb01120fa282cc3530801415e3c8852f0bb2170a496c92f12591ec63a787b0a0ab1f6449b50538ba61ccc20850518ba6151c2a48034a09f182437482990c9519be0418089069519b6336808d0cdd) (ReplayFast.packedGroup 6 0x4f41ac911f0af1486e231855909d222644545219916623f290bc73b0a62169c88452158dca1dc4325864524270ae433b52118a7215c2907c465110e01c22c4c5a70b1147a636191e8a213118c884520d858a19c2905c2d3082148261628674a40f107c208520585820f9a901c4cb0a62238447390e3226a22cc2e5850503e61632900c7df10860a028ffc7170e4a15d28fec58923f722bc46251f985b2102a8fbd0c50b8d21de2198877239521463ef8851067947d639285cca1971944825c6b1219540663c387832031404e8259012a213175c88488eea3e724c487188eea3e31a642e650c5a18a1e9a8f7c6b70f4d47b623b8570a3d71f3c3fb51e98e9a189a8f3c4770a7216bc3a98570a3cb028489351e3814203728f0c5cd23bf1a4c3d45055859641528eec6ed21d1476e37687c0a3b30d4420151d78c2a156445588dca3ab1b143a984770c4d474e3619138a3a31bac874504b8f0a412a8cbc6c90f51463e29885db22fb13242e151758d321eea8b8c2bb04f94526361874d0f51450e29791218996170a884c55921cb229c46250dd8232057a2a2c59b0b3215140af50d58a821732865c4630c2942a61618674a1031bac3dd489f913e22bc2c45075889a1272832c7cd0fa523be26488eea0b300dc8be50558f26450a829c791219525e63c69080925f00848b849238c0243522bdd1ab0af5247602190a892371dac89045d58f32175248cc7972211245e3cd905292271e4c83249118c024152487c77b20e924363cd9196920f012c8ba49058c02463a480c2c112f123fe3c9914891f71b3487245a185ae1682477c79121b90ffe3c983fe8c2b17fc30a412b807204aa31bc6010c6d097601d825c84b300ec12c425b8076096a12bc03b04ad119e01e846688cb00f42324469807a11a2059c037016502d601b80b4815f00dc05740b1806e02c205bc037016d05260258148828f012c0a3414d809605320a5c04b029505160258144825f00e409740c580920312063c049018d033602480cc819701240654283809a0a0a142c04d05090a060268280851301341444133807204ca235c03d08d5097e01d825e850f01341434131807204c2096c039025923b63c990588913013c244448b809e122a243c04f090d123e027848e891b013c24646398c0218e246bc92311ad20be497882e8fcb24bc3f248df925e237a00cc9010031220e4808882908324044204837920220da3f7c9010fdd234e48088ee909f240442747fb92021fea447c901111d1f4648987d0911b244c47648819226220241fc913107d20464898810900b244c402487b9226223242fc87b10bd207e43d881e9167234c45948ab91a622aa44dc8d3113523ce48288fa8487246412148d99232245a42ac91910a9229e48c88a6919b246446c487990f22332443c879110d23c643c88f2917f21e445f489390f2224a468c8d111e12146468885090872344421483991a220e23e7c91d0f9d21fe48e887e9037247440d47cd92361f3241dc91b10751c56488871491fb243c38a48f9921a1c52417c9070e291a3647f868c905b23f434647e791f21a32121c82f04851f96416824280e31f9c03847df8fca01c23eec7df00e11f4e3ee807080331f4c00c47d58faa00623e8c7d100311f3e3e78018a39f118c358874709da02b4186824f0c3121de43b887b239b24e43dc51cb8bda10cc0cb83fd0e261e3c1ff868b0e1a1a143dc88c39262248c46185ca87f71e4c1fd44038f26100a1fec79307f910063c984008f4f1e343d347b98f1e1ee22e3c7910b8d172e3c885ca8b871e442e145c58f2217122e4c7910b91185e2ff86168c3317fc30c445380ae114a8dec057237946ee02891baa2e7014c8b947bd8f2e1ef2893c051224d46563049194a1ff1b3487f5147859e451a87ac79721e9441e3cb9106a2171bb488550e98f2e43a2859c0532165430e02a90c2a1f31e5487c48c98c0e2322860c041218142ee02b90baa1e7014c87950678f2a419a85bc799216d42d63cd90b4a14f0acc8534fd9856e3f6214dc0550535127602b849c8943015c250449b80ae126a24cc0570931127e02b849e8f7f1e5c3df47c18f2e1f023e1c7970f8509de02182768ba31e642e845cf8f32173a209c79b082517363cc85cc8ba71e642e951378f3244da3d6c7950f590936306824c88b3182c22c464b8c12192a0b0c05302c1058e029816282cf014c0b3416580a6059206ec05101b9030601f80c0827f010409f415f80a6057a314c6070c5118b6303862c8c93182432446478c12191a322c6090c8909d6021827484fb010c13e4279808609e213dc04304f511ee022847a88f3011423c447f808a11fa23ec04508f91206022848088171e6c205440f8f36103a208c79b082118ae303862a8c5f181c31747af8f2a1eba3d5c7950f551ea63ca87a8a37f01448df51b58f1a46d28d6c0432359468636091a0a24b1e648924fc1808a3f023ddc7970f751f363e68018814b029435251c9893a182c22a8734a38f1cd409191c2a38b150c2a28034a3871a7c34e80ab21bd47060ed81d50136030282ac6d70c71228e3c786db0a061ee482a88a2a37f03cc28491baa37b141c229c453093546ee05280dca3730b6421b8330a36f1acc12a82eca36b1e443c78c84a36717fc3008c88a09b41347f08613207945c601684db22e1)) (q (ReplayFast.packedGroup 6 0x4f8e303860b08fa4ebc7e053e191a21f7a9efc4b908f54f761d28d10a79f01049e753d98322023c16093d8a7b70e6c19653d9857a0c229ebc2bd04f14f566a58d4306da33ba9e9cde71bda160c69353d186861c0a9e7c1130136437a9e6c71b0f514f2e465913107f94f262428de8a78f06b40d48034a4c71d5493147e38fc616a29e2c68f0d2a0cc29e1c88f11754f063638626a77f06142c88162a77b06142c893bb896a16ea9dcc44d08f94ede2d48469110622ea9dac5950b2e1cd29d9c2b7053543060bf90c0a763091413a53af8e9e465a9d6c36305ba102a9d4c62f057e189a9bcc6cd06193fd639d93789c7738ec7ed82e71fe91bee37f86fb0d49089e0298051044d13560dc84d527514eae26985d0a75306e416f841289ab1ccc26a53a78a62172a9d2c1431ead4e8e2319388a74300bc13c539f8c121ddc94fc539253d49ae8c785db24d5246e300891aa73b06040b0539b869e1dbc41753998306059226ac5d309be13529cbc4970eee166297ac7e122f50b5616882d525e9417e3a9905ea72b03a419d80af0fd621329c9c7770c894e4636f90e8a71f1e0c2ac538d91e623e29c5d193118d4e2630a938789d2226c46e5385857e09f29c1c34f105d4e063cb877526ff0d5439a537d85960fea23bc4770d8a18bc1c78578a6f709cc3638306a6f3195c30a537786b604d41ca53758a76492a931c6c724c54dce0b0844502c54dc630584a30c0e379c23e84a51bbd4c8e9918478a6df07cc976536d86da095a9b5c16326d3047408d8734a6cf133c377933c8fff121c44987fea6cb0b5c14a93638dd20cb29b0c02f041e0604149815ea6bf06142c88160a6bb04ac9adc3db26b321a440453578c6a0a0a9aac6c70c514d4e00380b0891b18d4141848d112621129a8c83b05014d3e30d84f508f54c2698487dca69b0e2409f534b898619cc31786750d7619ca9a4c7550c5d4ca6449881690634ca44185347828a004c14053458dda0c6c3e05343a67204b29a0c4d3226d4cfe37684470f814cf63669288a6771fac05a5339910e202a99bc4a90fc14cd63ba87bea6671de437482990c8d0f4e34986a3060d0f2e1e9872707954a6e162929aa66305dc081858302914cbe2b185690e694c9e0b58103040204b499380c693d327242f489e8a65b009c047532b91ca23e2994c83b05054b6e07692daa64f20143fc5325889a11e42d7921ca647144c24c53218c4211f298fc11f0e694c76081812ca637092413c53198c3e09e298bc6210ced1fc6036806900de095c41c88090fe24c56095800d015d4c460368069001e004c9885313877e0ed439a5311815e4abc096530f820a04b2986c9072617203c984c803025920762df881ca60f0034058530580da01bc12d92fd02654c0e12d9301850a4bfe41d8830a5fb20e440452fb874a090414252ed81264bb297cc7eb0fed4bde09592b9028d4bd61ad8034a5e7024c06452f180d201bc977c2e906754bb606392ed0fed2076085819d028e204440e52ed8fd602c2975c09901da0372974c7310e460f42973c2bb04f14b963ab813d072a0e64971c2bd04ed44660229118802b414403888131126052400a8486a5c3188424052df8f361e5496ed18716222b6420b8b76a5b702640604b198e8e1d2439d8b18a5b32b5c20d8b74a5af0d4c4bc52d582160512969c097018d4b466f18d870c6a37c2967c55302594b3641c87dea5970ee40b246638fbe234433152c9a38a1672963c7270e661672962c123006941d62589074a587090412b52c185f209da95fc4830b1941be3cd835d20dd4ab61ae92aca57b06040b252bb82564ae6401880ea56f07cc73d52b58c024862959c2d924854ac61559050a4df1d0c937526d8a5a49b28f7c74323dd49ee358927aa55f1fbc40352ad886e0b642094919887a2462955c29907a94aa63b888f4a54f04640b052a5869e0eb2951c14307594a862198b72a53f1d5c39a529d8dce1ddc24b8644a537130c33b529984aa1d2430b5297869e242a94ac68b08054a4e43789128e1b1c343dc52918ea21eaa947c75f12154a36167830aa5170b3c1985289859e1a92943cb47250b1dd422187bea507039c05b5281832e100293fc25506e149f629785c4a4f7118c30c527984e60e62932c41f06ae48b2921c41f2169217e09e9242903f0d4c2179264840f207c103471590be1c5293bc7770e6949d634385c2a4bf1d1435b925ea4e7026401a52718db64212937c6b50f4d49b60a185a70b1549ae35a90c4a4d3050c242858ca4cf05fc0af526591961f64898893712261a14842526384e618a2930c769118a1f6448589370cfe421292fc41d0f4d497635386a4a25f0b2c20d912ea4b7445411552598fc21fe292bc353224549560a1910ca4a71a8c185525182861dbc886524f86a60ff2926c18502c9207e40f88ca92331bb416c8918a4971d5c09e8574a49315d42b992478ea611ea922c5390ae9490e3ab8394a48306341f7523f8b06410a91ec3570729482e210920aa47706040af45898a5a162291cc2730d8e18ba91bc2cb06a2100291ac6cb246710a43d552318a5a1562917c4d30ba548b616c8410a457099c183522989a61732866d1370d264332913c45108f148963b886e50f75488e0c98412a4431d2c485521fa326185282ac4c9032e415288bc1af222d48762268498a23f) (ReplayFast.packedGroup 6 0x4c5aa78c2c5236150fe25e943ea9130ae4a4452c3853e4b0a7fac6a91fe9506e348941aa69b06249a6491b8db2246a979c0e125e54b0615d92c0a597060c96552718bea49c2488c7651221241e0b58906920b1d9448253b989624ee291cc75524714876258921ca37b12cc8de50bb896242ea853c043214d53be37780db066953b6165843107f553ae0f381eb1d2d52d61ad94b4a9d3134489f81a7082146060bb9180a51b0d0c94654e788521eba11bc239046e023aa72c5e90b8d538e89e8400a9c31de4325514d85824532a6fc47b005a0302a6ec2bb05f20d2aa6dc2bb04e952c62608701296153662c98162a9af1d4c316456f897e16ea2b3c5670ade1cd2a6ac583021605229e1d3c30b51005601580c0800b013c2c18015000a00044098148a9a7090412c54978c86126a970c4bd25c14cb63108278a59f1484293932d08f122060828177259d11960be9496801700f444087e100161192988c69b0d4614423f8d3110fe153461b68132a99f155ca1254cd89ce4bb290ad2150cd9532e0f09420a9931faca2f54c7846a209c427833aa98b1a3c34d8306905320e4414544f80da01a4a2754c3808a03e427b808f004e11eaa60c2d70d49527e07c949ea1070b0c84154bf8152029c35254bd8ea65282a5dc23b03b518f631e850b093552e638090a8a96f0c8c3524831848220c4a1454b586b200d2a59c2e70fe152c61618676a95f13d4311847aa95b1fd406446e18dc2133c35f86a4a2cb1ad426485db09d121660c0916487630d4c1d8885907f548c637684470f85428e90590a318df06ac0d390de988717749184c3b898e13a254bc60b0c121cbc3918599151f12cc24d4a8398762a3c54185e3152d30ee6218c3b0bd631ba621c5f10bce310a384c7970dda1eec39186a48197038c3fc80ca86671af489c432b86661a6c195468d8e161c2434654ab8f5a1d4458751f986ba47e2a54c60b0c0e11f2a53c0ef23c5529624286511245505e0819416a63b05ac98e54a383060ee40af45ab917616aaa50c6bb0c5131463098c50a93f13dc060448d81ba13f4246531f8932191c24e412182424c7aa4ec0932939417e33686c520bd527607080b0a937008c00e818b097e023aa4cc4b5011d16b63c185aca92f1e242d654958966143424c5493912601c2a48c7830b55523e07980dca2f70e2c8bd430f904208b2182c3050d2a0c3aa46d3290915522e3bc8672a7df1554225933127de11a2a19c18f286518fe31f86e30ce90c7e245831f08d15226321829aa90f20843fa80caa90b09d49e08278a9070644a40c4c30b7551fe011801d09724592a3ec12b28f742e41155479889a12c423c5477812a02c2a2ec17303d651728c2c16d03be46140a35475858a023aa39c53b0ba551c64348814a82f05ac9859416a8df0824953546d812651ae07080c6a8d34da40b0546783220fbaa32c191213d518e1e083c70e69518625a8498a8bf208c11a545d820650921ddc21528690ece1dd83b30e69516e21d92eaa8b30afc849494f8a76173a4a6c94f129a023aa2bc6eb0f81515616283f08717013c99b401b80360084047437987160de439a53158fd64c529acd3590265514e27380b0a8a3113c23d466f859e19baa27c06f05ce4c4412c8835106e1fb440380af001a04b2a26c37904f1512e1628672871b04fc1bd838d0e6951260f593f0a88f113483a84990c8f1b9c3235445857e011407c84f7287e4b8401390e6a61f05cc9875443813a027c3525441807208d4411882510061f84004812ca87f188423d5321897a4c829d8c2b3276150f60f980c4a877021404680c1005a11e2a1cc1f325a54c2601c9308a86f112c31a8488a86b06149535433807e03d4047431f90fe222a189c313063e1a928bfc583028d443e03280670f0e0f7c887917ea86304141b6812a81670b9c0594c258546309298bc4bd262d45ae116916b0b5150be30f839aa85b09040269200a56300ec0b8804b095e4ac28c0c12d230216a2a15c11922e550a614f824104b5509e16282bd0c514c360b5810303ee4c32002c88f20a200142435425845a42e4096508381fe420aa11c03d09564142a10c097018948ce365871b2465507e2c18d2a91af235c470541d8142437aa0dc69f2835367e029805525d135962198a4c99ff33fc6b28d9f06de33eaa0dc30d165e0c2a62ac65518a950660b5941782060512612c39f07b5307e32a8bea9827182460f8c1308c630943278c20983f195c3288c1f08c63172a0ac6070c122c8459286551645502609190dea33350248cc8d76a8270dbc9615411808600fc186540f81ce503604a80ae965f181c30692e696572cbc595540b86de2c5a67fd40b19fe0da4678540b86d60db46b4540985560a946b15407807a00ec6b651598482456298ac8032629501601c803d1a01500e1c493d69af335e46cd82a11b1935e615782a51af150064098146a41b1c0490653ff9a06160c67653fd91e621cc2004c5f8b7e3492609c6070c123184608cc590c9e317a607cc13182219446075189828e46242d453fb8c9e2fda597c64f165d4fe63038609058a19cc04583f0a7af181c30693d6a7ef41ec42953f58a1a126a9f9c6131aa54fc60b68146a7df220c40953ed83220fc29f5c7230e5e16729f4c557162d4f9e34585c8a7cb181c30682bf04f1475e358846323ad))) (q (q (ReplayFast.packedGroup 6 0x573e0d192ac9f6f3a7c7a281e71f6d43f616790fcab9b12e424055cb832e3f2a95dc10302d64aeaae4c42323f14e0e3b19382ab8f0d5409c83e507294a263728644a4671b2c9199288a2c31f3c0b59160ab8b1dcc91855c388f218baae0c6c30c5d54e62979538aa9b0114021862eaa5b54b4aa655bf8ee6166280cc52f203136961a78da4ab7b1524917550d84d25432addc2cf251654749758245061156e60d79264ab6f04941b955b588824d8aab2c66526654a3e300928ea0db41b4314534984e64d24ab29278a357006440344398e460d7421c9515036a46ac0d890deab6717742ec8c1aab631a7439a559586a61d0caca50e186b24382accc12521820dd48399598ab5f04940e946e78dce1912ad6d4b50e6956ae3a1878d2b5314b4a854711aa0a53da344c6890e220feaacac52d2b29569e3098466880f0b64209840f06c60d94203869909be1374a8e80550069569601f804103a5568e2ec927caa431764a90520786ae481aad0c71d0ba5567e2318c3aab3b06e4a8a559b8876103aaccc24f0611565e0f98ea8ab2b1dbc4bc48419082209aac9c05500ae192aac8c2811082204a414c82904b54b5e3b192d6ab1f1764ac7556b832655aaac7c5eb2285555e2979556ab1b108488b558b8da219543af8638ab130b5c1265587883e445aac2c1af216d560e8b6822cab031b1431352bba5760512a3ec10502e651f2abfc23b2ad5542e300950aaafb210c3ea557b86be5432abcc4d90ba155de22092aaaaeb1acc30a55738ab222ac47e5571834a173aab7c5410e6955b636c87daaad70574110556986c200d27fac4631fe9559e14c83ccaa234ccca88904eaacb116c092855eaac74eaca8281b289db1aa4297873d0992118ca988ff50326237444d88ab09da157c056812503b155860d293aaaabf538c7e5555d8442088c860955ba5b6074aaacc8710b921a1c485553991963f2aa85c76b1215480e0c9950aa2570694895426786b2099a465c793118a232c48591310d12100a7e5c5d72a713b7e242920312353b6e7e58edb1dbd555e26585c89ebb175c2648f5caa9f3f3c74282011e3d099e1688266aa6b181c36392392a6a553aaaac2d7052a0932aa9c1bb0226076aaa6d3492a9a18a2aa8c4512a99553e91c92632a9b12f423c54eb806206ea93cc75524f13ec614a8fb0a12f1afc84b52978ec64a5a869c18328a93ec63bb91949ebb434ca9c4f159f423d740fb8f0c9e231ae44794e7d9cfa080478a4e799cf23c441008fb0a9470464a515007889e13827e5cedf0aa6155c8034edd9d023c6c1008fca9d373a6c7a081ef1cb53a6e0f581e71d35396672c94ea9db73b6c2a88edca9d73eac78782011ced3966a758f3903de3962aa5cf5f1f5607dc7874e479d5e3b041008e46aa93387c6fe82011c19551e29785eb0996172aaa2c5eb11dd550e0f5954183de395aa9fc08501060fbaa9ecff11d1e528c0f38f2c9e4f3fc40f58f26993f0b642074c95993e322c3288c94aa77195c64c55398a5e54e28e7d1931132473aa9cc4c90b9154c62eb9530aa6f20bc46a5535889e1a92a99c2c107dd54c63a386a90cae14bc23184c90c2a4e2c2e4552f83b603dc8e0552d84d600d28fcc43723f154ae2278478aa5310ec85a5527831604faa92c057092a00d2a8cd0a7065a0cd415d9518aa47193c64e5501830a05829b1c29926c54aae3bc92aa9b5354042e64da59b5236944174edfa0223b7c2aa9008aa4314bc2e4551f81fe0d2a22bc4570a95320e6418c4b0bc631da203c733080e174aa8ec32d224e0cd29d4d3a90cea189aa8dc7910a5e2422a8cc0f10695545e31793a904e954561ae84390825544e16c843b0825544616284b70ced48ae168922aa16b0b6485a550f8222058230bc6e306861b0438183070c9a093c30b550d85ae0a4c12646178d5e1d0430b50e18e660d6c87085d2aa17050410f5509aa0a4f1c2e785d10a92541e26f8034aa0b151c26e85ccaa07134c05f86cd09f5099e133824c93db18244f690deaa031cbc35250898a464222a7fc6c105a60c1a9fec79327f953f61628676a9f71b8c16783430d820cb41cd8306a9f30b3c36086a4a9ef413c99984b709314de62a09228a5cf1b349bc92e7061547de26485db23ed53d63d787ad0d1e1c5c3e145d58f5e1a4c2ea514f8a4a453a9bec351082e4df2a67c74910e621c48c988550c2e1e141b84c558cae3152a20c173288100162538004a59f011496754cd82e6533a065c1ed0195511625f9444871b06241c6542582e65092991c4b326454d760ba935ca40717ac90152618f1e49828e4c0572391414e2649052a87b0384a664c438e86310a8c2c10b23094fbe25393eea6df025ca1e534b81c24dba23bc75508ed4c96162934aa4db12e499251098ede49b243bc5ed10ed40663a39108a0274064809491d85662472a76c35329d953560b894d488cb12bc23254d182ea5342a61c4b9298521660298858a86305d4a1840b381d202caa1bc4ad286d18fe15c863ea88f12c4a23517f82e245faa09c29f282553ce0b9812ca5db03849765357854a4d5a9b6c2a926d9207e2f6881e8487181412147e58c0a1f92a6ec0f729b953660c294d8a92f12dca4b532d857e4cb29a7c4c1269d18f625b863ca9731304a5c54af897252ba948c42725214c6615f9318a89b0af4a265317857e) (ReplayFast.packedGroup 6 0x594449988af047629c42fa839d0f660fcc22483530f261cf48848bdb216e40d46e981bd0a9e242ab23c7c90f8a493c5ff810d08621ecc3b183f3073a586428c844914e22efc36d96510bea24d4b308ad92c8e599e2908baeacc31d8c21887c5249e1f245ff8519177e5944499885b021a5864538839d0f660fcc22483532cc22f6c891827f1209598686a9659a37e451ab23cdd31e2158a625d8578a407480c2e551f3a3e61ee2aeed64d0bd25772b11d1ef21152b960a18ae4ac330694afc894f2c8d53b622d8578a49f1f240868431210e1ebc3d687510d4e1af43658b0d17da586456a42cd859a2c42636c5f318d9241616786e306860cb20d9c483120904363e287c92c522ffcb30810d0a3206ca868c5390b5e492a4d3d131127221d43ec85310bca1ee434185ca8a67030c19741b38f8a58a420a84310ec606cc29987c5226224e44d1cbbf2c9a2f9a29bc59d0eee42ea0d9c7c52c5210540d98533a9da0b362128ad883671f14b1484310ec644c449c853b0eae26944d48bbf24e2592c5388bdb0b5e42dc0d985fb0ae242ec104859a821b1f143e4962917fe1f14b149623082a1d8c58883d90e7e59644d389a308620d4c086853717cd04364d389a308620d4cb2889331262215442d886f2ba20dcc1b883ad0756493c868810d263a09040c982cd100242dc3e6853317b55996371832eacc714e42d7859b0b3a1c5c3bb90bb0aed46ae2d785fa8a6f5934499893110aa216c43795d106e60dc41d683ab249e14dc29a931d0482066c8d55661ac52588c3e28bceacbf195448d5657a2921ea435e8becac531f24b11965708520d9cb1184312c520ccc8a48acb2cbb586c5e35657acae596e2138b0cacaf0ccc2138b02ab6f2154adb5623ac46105439e87c50ec6595c5f3843106a614bcae889312c9a2efc3e4851917fd595eb11873d0f8a1f245ff87632cad487e47c8783243d595e20a84312cae24c4b2896598a322efab2bc35310de5744927852d032642dc5ed56518db649c43dc8a710bde57e45ed5623884e588c21496298f922c3420a835315aa53b4b29914917d9588e21384290d7a105428c9622892f125c2d156238f521c748a4873d0ec60d4cb28965929da595c39e87632c462c1cb148bdeacb32b3cb118ac8acab17bc5e95651a29210c41a996512bf242dc0c983fd226224e4b2a8ac924e22922b2ad13112720d4cb2a96579772594c5805655a4e22934b148a68aca3452421883532ca2493c0c991deaca31d8c89889392ca22ee45808ac92ca7095435994ceaca31b6c93887b90bde173c0d28a64ac9f1804141564d8db617a43dc51df8b9e174438e91deac971b6c2f787b8827301f409c952eac930b3c1975647834a0bec2fd818b03a9591617d81910bf5590e34986990e050bee2b785fa85e70bcc17d86a4aae70afc8a74eeb8bfe118cab9454f8a9e3baab20c1a101aa088ab1fc19f02b2088293bc7770b3906ce2a087990eee49dc0d98598ac7b05fc0b152a587b24a927fac73d0bfe3fd2344c6bb0eaa1a2293bc60924ed58ee3749392ac5b58b43d455598dba1ddc3328644a71f1cf49c752558ec6169c2f39254a7cf0d4c3c881972c3a55649f3512da25a0feab1cc6db24e23c4449a5637883644bc896d12d0f4d47be36e91eeac3f179cb0f563580561a22b19c13f011209e2b18c699065d56f60b390f32b7958be42a8370a1c30b048554ff5aa6e3fd20d9c35921c212540d952778a8249dab16c71d0b9958ae38b87bcac5310c4b0d562388620d4c2f49622a21317cc884527585720caa118c925123e242c4609274845f08bc0328230ac4f4da40b35625834a55e28f7c6bb23dd4dee167937aa7cf4f9c201440f85b2108c0d1840e9e231e4c16584c71e21588e29786db0f7224c4ae884150f5d432e39e90caac4317b4b0fc42f06a61e4c29781972c3a172c343c68b0d0e41fc489561d885e0d4c0cb88ca905b1acc416519fa33e46da373c7790dcd236e12a929911b60dd29fbc3510596095420093f706e9229639e852d0b4e20bc45255ed884657b2b0dc6b32c31170e48588c50b8543962ae90e50b8558661a8841726fa0954a67538f88c64e3c82556178f1e180436b938cac2b1af43d7561381860cd2b08c4012c1f41ec46a560d8ea2109c3d651ef8cca1c0a47fc41b11fe47ba8b4d1690295582e34d830aac131aec31356078d820c22a83d5052a0e17320d6c1ad09be174ab02c2932a3924463288910ac071b04185556d8c0255b2b00c651253157fe83d9280abfb03bc06e55fb81ca5082ab4c35f2ad157e60d290b6abe357d487481a52be1185e167861689bb1a8c26e84df282200d2af8c6992be157de0dc90b6abeb576484e90e8abe71af43d448ffa25a23faa96c5cf0ba21c948ba4689aa9a54b21f5c86f0d120faa229c5a3096a114aaf6c7ad0e3a1c7caf655f18a82174aaf7d0d50d3243a2af6c1af082257ae35185d2abd3010c0208398aa1f05fca8753498d8e4d2283bc44120ed485e2f29216abcf226427455e58372544aaf1c5e9228557868719274aba31e4c43795d0abbf1de48ca50b1888242c2aeed07922414cf699e842aa2071b8c88154f98dc653e22a1c59d0b36150c24d55db8c02132cab655d98ee61efaaebc7970dda4262aeac6c92521574e38d87aa85bf06bc16f4f7b832e3deaae8c6891211)) (q (ReplayFast.packedGroup 6 0x4b5c68c842d085e2fa4539823b034a151ca9c955c922b043448a4d198cf2178c60cc5191781248e344810d1eb22ec42ee89b10f9630044d6873d07e60e744918be90a8257e483190d52a1206b42248a730d261a64b1b8adb068656ea491c689021a3d645d886b50bba1f2c600873d0ec60d4c3c9852f2d1e29ec5398bf3047604344d683530f26245496b87a7085a2494b1f9641251e2fec33295591f62549248ac4150832106c589937b15b51a26ae189230dbe306448a873d0ec60d4c3c9939117ce1eec91287250b9a1364344878517b62fe45df891b0a5a18049954689ac6a1534ae189232722245460c8be7267e0e7436f87bb0e4a173c87981a9035a43d421692252a0a3d6439e87632cde050c38a86012366346451a868907d159be60c95c312464e445ed5635ab863064b414923983224545f3839d07e6570caf88bdb0b4e14b4912933f2ce21c942e684d914e22ffc5fc8bbf0caa1b4424285f11245570e0868c19180d151e11d95712a1217ec38e854704d212fcae155398eaa55c4a8485490a8e58d238ac3530f2614b40a187149833245482b960d183245241f9839d267e54e4b3891e18e2e1c948f0553994ce10bcb3d8b06a43f0f645894c19821a5834589914920ae2fa4b468a8d834a477a53dc73d243d245648a8a8d2a3614bc39e8763272229ec2eb93e714e24cfc5464a7b9eb21cf43b18c192c3e4cfc53d551babe6539e38b9106951b04345468c069feb10949bd4a8d8a5e3d6439e876306a61e4c8a48a8d0bae3fd490fc5ff1dd6118c358921e9feb04345f94a8d821a2ec248acf590e7a04343b1835307e60e7448a81dd085e065cb0f9539176257d45d14915922a3fd48ee933f2cde2a327fac52f1eb21d8c1a9879322924cfc5368a5f1fea29a248ac10d180e0434b068b132292546c48a94e72d12169443654e78ec604341ec873d2d01415e36594e69eb314847ac46798a5e176411887a70cf219ec48588c520ad3d66b3a87cb2cee3d6439e876307e60e74b3f968f2ce62f8ab47c52f0bb24f9ab3fd6750f9659dc536567b97be228c5675675acf659dc7ac83f3073a59d4b398be6acf759dc7ac83f3073a57d4b3a966f2cf559d6b3b8f5907e60e74b3a52898ee24a22b3bd33f1eb359dc0868c072cfe3d64833914908525a36b44842f2d1704345f988a315b55a260868a72ad0f0434600567facfe0434ab08be8ad0b1bdc6c7551b8e7a04343b183532a3617fc5f9567f821a14842898c070a5e1cf4086876306a61e4c8339149085230045e08bf32cfe2b6ab40d6210f1559fe2ff86a90daa132c165938cacfb12ec2dd4f59acfa59fc7ac83f3073a59cc583839d07e659fcb3e95f51eb21cf43b18a4d2c3e2c12b3fd33f2cfb3d64b3f566ba20e56f639292289eb33d64ade83f3073a59ac2ec87cb2cfa59cc2908be2acfb59dcb35d5d507e60e74b3595f52cfa59ccb378be6ace7134cb3985ccacdf1cf43b1966eab7b4cfcab08f59021a59b28afc18b0bf53d668af87cb1eb21484586515fab7a457c7ac83f3073a2c44b3ad1970e2e59c2aded33f22bf59fc7acd6752d023d642d3852d267e457aa81ca6d27ce2f8a8afc7cb0e7a1d8c1a98793244a14845fa8a6d0c0258dc9f388fd15aa2f8c455915f2a05530620d95949eb35a04b3a85212d0e57542be933f2d0a10bc0a1922507e60e745ff89a513522fe45f386552a1256f47ac860d1e8a19b484e94c08e2b1c541d656878a5a1cf43b193e72d0b5754b41d33f14e15a06b3596778f960434b3b566b89c60434b355675acea2c148ee967f821a2c4ab3ad5d52cea59eab3ed5d52cf72f6c3e5852117ad58de35b9636aceb57548ee810d2cea59e63e596778a423002b3ac10d180d59ce39296718f7642743df54c18f2e134c36294c0acdf587c538566d97d217642eb966b980e57545d856478116591ab34c6c32a99598606d81b6aca31a4c3d55647810614a2b1cc871080158be46887d4a7cf10bc9f3562397e63bac5d8562197e6195c60055738d8253e416791a1068645e4381957307a54bde08192f6892f1ddc24b53d197660ccc5dd537b86864dea9e0c34323dd4a56226847aa21321bc8719108a49f1d4c9e05073834a55c4ab0823b2b4a075c2a4854720e6174410f869309be014496d922b0069480e36086e327a142663cc86090dd242628c4c1712311439e3a985790aea11d4873510d8aea15e42db847aa2134a542e54dd3848a4cb24d1c47b0af1244e34c84fa91471cec1a983d904aa4df420b962f10e1153e3c982cb0d5a23ca086c10d08621ecc3b1835307e60e743e487c5249e2ffc2a78be7114608ec48948a3a49e1f142a78be70f922ffc08684310f661d8c1a983f3073a228c489c44914e2207c6e98bcf0a322f9c0cb85ed177e268c26589310b9621bc298891317b60b2416590d115b20d0ca7d89050d82588c1834dd38ec61cf4b1048a38f921f149278bff0a32493c3e28dd3179e153c5f384310ec62efc4d18933126222bc87184cb0bd217ec8d585a517b6228c298910d0186480a6e9d24f0f8a153c3e48bff0ec614645f38431177e1b6c2f491f32ccd153e3e487c5249e2ffc21887b307e60e74b23823b047e11245388519177e17d42a78bcf0a7648a46e99109175e58e456c51098b9a46ec8a3454f8ec610c43e2924f0f922ffcb238519177e) (q (ReplayFast.packedGroup 6 0xc2c9e094fb28b60e6c84a42e3acf22ec42ed85bd14f6131c35a84fd0e721e344d889ad02722de420f8da523260b64a9490b5240e29cc0c981a7035617ac86f91f70b8e231445387cb180237bc8358bd1271e2fcc7fa8fc115b62fec30086d91eba0b8c829506b94e643442c58bdd25964e927e0c7550d76199488190070c4d369653d813916f2231c6d28def8a6214bc5ee90d117a1369620f84cb05b254a49038a73032617ac2e54d498d7e544c398913f220533e63b1839d07d2487c6d28b12975306bcabc4a7b97821f2c28c8c0091db064c903458b883e04f43ab923c87571f2c60042d58a62178c8904001a31200043f14139821a0d4c2a3879307e61d8c1ce8bd102720fa490f8b130e7e45d460387cb285a300416a8bf30ea60eac56d842b0d6e0b2c6ce8ffd11da2f74839842f14e608ec28c96192a062f045f4858b0bb619348ea8bb091db1d4c29c85af14f615d45d885db17d242dc0de91aa8757043409c8b130e7e45d460387cb18020b545f9854717a21aec4d889ad0dc60d0c381866b229e16e411e85fa85ab151c0868bd102722c4c39f9175180e1f2c600942d243e0e741f483530f260fcc2ff860f05aa2b6c215968b05960954b298ffd085e0dc44768a7310a608ecb0c8ba927050b5636086af0c1e2c4c16786e3068614643818bc1098214845d883ab17d2176c45687a717ba2494adb82d4915b178c93543ab8a764a2a16ac5390b5e15cc2ba94511f821c643524139821a151c5e8922b180e0b5456d841b05961adc8688bdd0f96300439c813d0eae26c44d683530f261d8c09c87850f0e0eac5f986bb115a44bc53985192a062f042c5860117f647bc3328347068a189c6f7856321cd162e4858909109223842c5891b17f522b64398871109623942c58bfb12364a3c5e0853120fa2fa22c5c6bb23de199483643ab88360b2c35b83530f2617fc1d5912f07f623b453983a10326540c4178909123e22b43d3858b0b7e253c5f443ab8bfe21cc4389193121655d429594ec827304342a38bd12456301c3e58c0105aa2b6c20d86b721a22f7439c813d0eae0d9c4d889ad0ec60e7409c907f17e61aec1d5842f14e608ec67c953f0706509c31790e70ac617ea67cc10d0a8e2f44539823b027a0d9c8358cf91a9205cc11790b9026541ae086854717a248ac60390d117ba540c11d82d515b6106c16587cb18021ce409e83530f261d8c417890b247221c405688ed0326074a1d5cbf305960d4c1fd907310e621c4300884b10b62fec1d591ef106241aa83fc10d0a8e2f449158c0705aa2b6c20d82cb0d6e43445ee87cb18021ce409e83530f261d8c1ce85ff20e610bc539823b2a0620bc485891f10e21e9c476819303a602b491c953f2a7214ec83f55398c1e04f43ab924b0af216dc27b94deaa0714ac298957117d148e69158c070d6e1ce409e8757108e247c17887a7049e0e5c399957120ff2fa42ed8521176141ce1a9879307f621c442d890b075a14ac298814317d255c45394139821a151c5e8922b180e0b5456d841b0f9630043ab839d20e617fc3008d9d17e62fec35d91ef0cca509ca9991d5248204e2839c10d0a8e2f449158c0705aa2b6c20d82cb21a22f7439c83530f261d8c839842f14e608ecb0c906917d2064c298907f11d941ce1a9879307f621c442d890b075a14c40a0814317d241cc53942d58a8e04345e8922b180e1f2c60089b1135a1b0416a522b884e43e216ac425059e0d0c1858307245602e4136914f21de16e49254273884a04f491c827324f211c416a54c182064c22a26c4c911e54a2e1a182cf0d821b8cab8907d08922414945839b25d60c22a16c419162520c614f8830a6f71accb00536f8f22576a881c79b22054b5e25695a6a12f1e6484b529981ca4dba93dc7672c9548ce3a3927a8f2b1e5491944398d3e10e2825c747209548263599298a3eb130c90451ed8492513248bc423035e104438f9651122d447e38f911e891b0a9424651b3807650b28d1c23b235545d62a3810d22ea1af489c8bd0a2eb151c086835317a2346487c9149082a109c5f9921f16265a1c32b8fb115b509ce3638425027a48e4139830d24f211c405c94b49f631acc94c825523453d6635f87029a3310a436587b0975317045f44a7b8a7216bc8f64923922a1ea4b16871722e924563478693114b47d43dd47158d1e43a2344c5dd2b29151e3448f590e7a15341a9839d0a8e245436f93910e2a4cfc3dd9505244a43d438b8725085a173c2e690f3098a13644528343124629ec0a18ba90bba58dc7ab85f115912ea63c98ac717522e7c16586b70c0256ac36c87e694f7297c52485dd2981248e5d18a65159a1774b1b48a58d461a4c3818525237e11e4197908b057218bc3394715922a151c34489230ec61cf49c88d191eb20d4c3c9922521ea441c21687170e4e29ec5d28be114ce17743009595114a1c5420a8419024a0f5c1ca8b0694f714b47ac873d0ec60d4c3c985d92d1e565452f84150832106c53d8a4d14924dec5344d1997a65a3c5324923a67e151a48ac5470d121f2c7ac873d0ec60fcc1ce8bab133a26642ee91dd17ae14b448a933f2a1259c4536802f0e4a050c0b385cd1eae13642f88bba922b4cfca8145478d121f2c7ac873d0a9a04343b183530f262ec44d68c01136217744918bdd0a5a169cb1186bb122a) (ReplayFast.packedGroup 6 0x2d2a1d5c04d0755185694281b288c3118432d86149137194448d47578a62065c2e543878eae487c0d986170e2e441c3e58bca83671d5c0d98bd10366185c54387cb18022dfc54385dd070e226c0d98c1896ff06cc30b8a872cf22ec24afc41b15b523b625b849a8eab1b04946438796fe2e1c54381b30c2e31743ab8737070e1d544768bd108c614bc2ed87830ab241b445447558ca22fea1c3cc5d0c2e19440d98bfb171e0e1c0d98be8870f4a2c5438b8711da177462e84630eaa1d5c38b86dd0c9a19149dc9593232a06cc30b871d0f0a1e0c2e6900920721a4c3518387056e064480e914f2822257a5c7c1b30eae2f425c3c52116ff185c0d987552c4116263b08588950f06cc3a88c06950b082ca53489b98ba1ac482588dd1136567a476c8ed150e2a1489d8b650c2e151c2218b38950f1d5c5d04a85a55223b65d881b38c2e1f140d948df8f6a40ca0d9c8ed11be17d40d987510e3a173426c8bbe91bf06cc38e9571254506ce47681b30bda2a120d9c61703661d4424bc7c514e106ce30b87c50c2e237c0d9810d0ea21f245438b4b0c2e47dc47685e90a5e31743a887370e3a48e40ae8bff177e148424b8baf17f2175c32891d6950f23b446f85e50ea22f6a0d9c1b3150b47bc46fc75117cd06ce8f7913f0c2e47dc47685e50bd214bc62e87510e6e1c7438b8b87171e144c5bf85d7150a2dc432890cb23ae23542d288df03661662542c7370e3a4a749cb864d0b4a475a487c90f150e1794542490f8bda17cc62748ed8c2e1f1447642ed85e203a417648ed91da1d4430b87c90a422ffa476c8ed0c2e31743a887570e3a47c48f78baf179e2d2c84b8be72032485c2d2890f17b548e62d2890ea3e3185c3e2921f0c2e31743a891ef23e22ebc8b28be6a3e347bc30b810d0ea22ddc476871f2bc9425e7e088ed8c2e1d448f787c917fe47bc91c875116ee23b48f791f723e2185c62e87510e3a2ebc84b916591de406446387832326412a476c61723de1d743a88bbf0db623b449a916491db47bc30b875123ee317438e919311da2ebc82587832032425e9328be691db1b8c16c91ef0c2e1d445df86db254647dc3ae871b212e2f9c47687d9126e45968b287b891db23b4aa352a3a3de1d44538528b8e3a49928f8c71b0e3247c2932c1af2bd6481a91ec179046a444c1ed52398c2e1f143a89239086629c291cc75118ba185c8fb9239021a1d7438e8a71169648f493288d52096599a932c8c1125a1ee434186db177e41845f381970a5e172a91ec64d0ca24ccc5fc52398f922ffa90fc7510eae2f3a631c7c918c547de3ab8751179e47be3e28616a2cb10b49594617a2ca185c60250b58bd645d230bc6170a4242d230bc7570c2e2f32873c5f50e19185e8f788c7124e42d48738c5d0d5e1cdc4d0899f175a17743d384150c2e106c5ba958717ca578c28c8bbc8c2f439c5d685dd18ba1abc85a8ad70c2e237444d91f6a3df47bc62e889921ce1abc85a91f78a3247da8f7d1ef21cd47de5d6959f177947c616c86e0a3df17745d65175a34a17648625165a9ce42d28b1c76f2c3d456638e87170b451c363c786db098e23cc43989350e1a0fea89fc41f2a512a863278aa0a16b439c85a912f8f8e2ff2873c75118053b7e3b58edea16b301438b90958dda1eea83fc0ff0a5141ce2f3918ea0db22648b2506b8bba412c8c687a69feb54447ae4fc18e3a55c262ec75517de31743aa8757178d3d7638f87172acd322e38e871723e21eea62ecc5d0eaa1c5c5f9928511ea322a6f7c9050d820d0c1478703098219ca67cc6bf2205322e5b78547168531763e28c5c98c31f246454c5d8eaa1d445f84b37886a2cda62bcbe50cae2f7a62acc5718c2194462e4c1198aa3042481c90321ae562a53dc6550c9e323a4d7c255135519869f08660935723bc9c59232922f12d424e47b1929e44dc0e286930f61236636091628fab03ec1a5478ba55e4c72318c13b0ae514d6260947489db1364b304445888a4cd2203c53b2ae10ebe1a7874b12110eb62d78539121d0eae14f915886e7204441f934685c7024c06242df8976011402880f12299094e2108da484a3116c2b9423183ee3cda0cac0f70695043e0878c0702722de4211908717e626b44d8819517d243dc87c87af17622f4435e85d709da30020cac2df122d043e09c8b79021e2fa44d889ad2b0e065409c8b79021e2fa40d7967917621ce41288415216e2f74129891f0462540c67c4231835e08c2129c6b50e7208c43d34251936226b488b419582722de40878be9035e499490f8a7302722de40878be9035e29ec27e89ad0ec656e4589834f04a2249442d819484a3043c5f4813916f256e458981af2cf22ec44d889ad2b1a2b6c92f82318bba253c5e84195a16e101c5ee842d2545043e1718b13069e487cb3c8bb10bb61ad453d8739135e26ac09c8b790756105421087a715b6249442a837306e204941298251021e29cc0d1843b0476556c111410f8e721ad42ed87a7123e230449288d910b6249c45084c70f1a1d8c2f5954523ee08c408781950a6a00643ea8807108604b498e8177075a0ebc3c581f9050618c49ab85049b4b0b640d1959a875704e45bc82d905c62c4c90f839d07d259e45d885db14f613f47fe841d15b60eac3608343061653fc6d286e321160cb4a2d832e9b4b0d0ca7f86c105b2))))) (q (q (q (ReplayFast.packedGroup 6 0x78c0ef8dd7077234aa186cd6908720c34648838527ae35dc3038bf31626095456d89b10082545a6b4c439061a0e140e78968861b324434f87311b9235a418681c3082235ce603942d16f10c36648843927ae35dc6e4869f0d220c326b4cc911b9210e434f86910712301c6bb8d69061b332c18682eb15b535a64d880410d3e1cc4306860b279e10445bc841b15b604d405c803498df0bf40e392ad08552ad6357906a92d310e464894e70d3e1a449eb93f92a4610ac60391871b9123b66588d4705ce350a21cd55d12d22ad46cf87310e3626b421c8397084a04f40e78adb17a24494b368d7288732c4c4d6860717e655744768969156a367c6b4830908562b6c21c8c6f04aa29cc6a18d1303be34c2184c72f0d3e1cc4348860d0c160c240e780b9038e4b126b4cb13180e1e343038bf30e8226b43048bfb2aba25a455a84151b3e1a7c348860d0c1635a418480bf084202e45d88b79224a00d41a88be902b641b45ee92a3124935a64d6955d12d22ad46cf956708552ad639886070e360e4c5f9919d180d25a6aae8d9f0d3e1cc430386910e3655644b4839317e6301c4d68b1319fe044486f8ab51ad2095456d80b906192ad658989ad0d2e1a743988691285a10745bc90a315b525a6a7383432aba367c398871b12d210ac5a28397038a04d40e794e1238525a620a8d9f1922539c397869f0c0e1c6c21b92ad248607146378521008a291c4b48a2d138615e43a286af20d627c2476d4e711da367caac8181068a2a0e4d6914e91db557464894e7073a1c8c34e872f0e62181c30588ed156a569cacd84c107a208442fc85190a42173454b8a8308f644fc6c58ded1be636ac6ef9407053a01342a8878721792ad6348869f060e2ad46cd48edaaba367ca73839d0e461a5c39787310d221c6c38184c12b4e566c1e88211227e17e428c81cd039601fc14e91250aea2a5c47691b2ab4f1c8c39883cd2b371a5c30386910c121c0c26082b90ce535ce6cb8d7305ce331a55ac71b0e620e4c6d68d771b920da41728ab4aabb539c303860d2aba0aec1a18276aabb539caae82bf2931562e07c808ea33b1a7c34883071626467456d558789ee11ea8abc6070c1a010c15d915704ed55d6304860b0b221272330c6350cc1358e6b186131b0555be2b594e4aacf31bc956555d8d2e1a443815475946e1944521519d883a4672648c6092aba181c3049475192155765fd8651180955663918731079e0c5497453f3a7e6350aaa2c1c9037a470aa91c3430611324ea918c92a6e31a44ae951b395064dc46848dab1aea36646c58cc902ea03a48d9553980760aa497a51958d3a1a448ca51258c1a182c892510f81d648f285ec17d0956443c85e53cd8d224f32a8bc6970d3a1cc434890a2aa2b0d4420c8370a9ff53fc589551199ea15546c855038d221c6c0e687aaa9ff09546bb54fb810e021433848ed8c12182c47654e78d221c6c3d49426a24b4f1c89254e5897652a2a70c7230e620c6c18b83cca9af181c30682f729570aec13b54a7ac423012a52c00d29e5507608c941ca0df181c8375499898244faa3acbfb0ca22fcaa2cc6950d361c0aa13cc0718021f2c602541181ce4f860b9822aa25f1f148974c6398c6319a8dcc6e3237141be29c875320dd454625f9150a78312cc04753b983465452878c53921e14e5e38b871d15154e2eaf985288dcb1b943b89592a68f4a2cb30512b96e642be5bb87cb16e930d60219458954b12d49df859100621262097c12f0026096a545c05300ae168a53fca7f2b0a44aa53fcaa5215e44ac0d793472af22a2c2f985ef14fd2a2e54585f518694d1e0d79347255a2d1a9a3c10f17f92a9689590af03ba4d1c21d8aa4a68f44ac0dc95f72af22f5c2f78bbaa3d747ac063512ba15e2e6c8958b850bea17bc52d95f9171944ae8578b9b20c655e45c685f3034a296a857d0af088e44ac52d92cb170a17c4af78b8ca5971bac8fb9060a25710f4857c9212256296c85795d9171942be2f8945717092a965cd8aa5147a28ec26a4985930a261c0474507896642bc29485070d494ace1d28284a4cf044493352a980ae5262812c2172855407613f96129dcf4074773855520494a8e298950a934f1d9c4d3440f8876103a946c3cd042e0f4292bc5f102863d3a884c42f24ad1a1605695ae8807179429889a72212100c49886850f714a2e259849ca4cb1d9c2f987b88c771dac31d523983661e6434e84df2b5948863cc95b10ba5487e20a84172955485e3b287b8a3ef1c943dd51f1852e538282ed37d20ba49ea8f7c52f2441465605d84fa8d1b1a34b26513f8c12181c3395113a22608d284bc92723264822836c6b10e8240e62ed87a6905b17fc3c982cb10591166238875304ea545ca6b86930d7619d425b845887db0b141f64363857e09da16ec36305ba104a819c1b307320e5415e9240a03711c42bc463b8db218ea80cc4cb29c9402604d80349dcb1e64ab74c19886617d43dc4b458366010c020839691eb043c5a6475194b2151c5294617968a151c5b846159dca155c80d43878db252920d9c6150c2e1d443e58c1903661c5c47a83870c2e151c0d98717220e2dca62ed22514d530660d987170c2e1d443e59107168d2e3e32b865117e92dfe5bf8b46970f2dac2a38b3e96ff151c5b94751870e06cc30b87510e2e23d4543cb770a8e) (ReplayFast.packedGroup 6 0x360c15e8d6d039a36d41729412a62b00fc082854510060b0498a812b02ee05ac6ed8d1f097e216298ac60d0c0e4b046b6836f2b5931be69c81050a8a200c6a9817302560d9c9eb8d6d06de36d498a8d9107d24f3463753158072354c0b980eb1a72377c0f2925aa5c7181c30682e105ce4b8c6b6525983ba49640f08d1f294634e2426c36f0255194e02882c10a8a1fac303860d00864f5c13b92c106ce0b846609315281a05ac69c941d1a3d15164078545233a0ef41db839d1a3e50146e54545909a3304407854525de347c6c1883d1116194c25f84b30982376c6ec8de10b06005e9ab8635002e122a329c03f1b06151468f816b0ca600e4026880f25de1f7408181250e461cbc39887290c121c6c9e08ddb27d647246ec933122fe0e9c6e592591b2203ac0728d5319c2014404c81bf28114f066c185451a3e05ac3298039009a203c97787dd2782040c0b5890702920e9c6e592591b2203ac2fc8d52a5df347c304860b0946055c6f084a91bb2126c24e850d0afa377c6708201120d21366c185451a3e05ac3298103280e3644407884d2782051a426c0e9109a377c0fb81eb1a72354c0e092ef1b69501e2a28d1f0fee501c67080e105c607fc92c8dcaa80f466c6c185451a3e203c1d39405a832080c6ef45458a8a53546c845458d2e1a7c19b832f01e650140c1955d1b961a7c34b8337065e086c0b2815f005256ac6c182a1009a00e430386090a8a354c0b987dd0946501a2a2c183280a55746e5869f0d2e0cdc197821b02be00a406e81650e461512ad5c72301be03ac06e8d530a8b14342fc8544aabb535434b869f085a0cb2a6ac2c103060fbca02c7230d2e50141dc955d1b95194e033829f05420a946b68d911bc2535c3295407ab86512c6f05405873a203c68f816b020605249e0cddf25d315f4304860b0b02161c6ed89171bb14966ad782011bbd480616086090c1a0a6c18a83bd062e0e746e58d1f19c207fca0c4b5b809a012c6c183bd1a3d194e0928823046a354c0c6911b0e62181c304871b073219b41a1830c86d332446f0400385460134303860d280a01043298b5b2b5648049748d5301f6061c1b4925907ba347c4308867101a20ec1408003048241446b682bb258233040708ce100a252ac8a8808f1a72376c25994d51bb14ba6a028b5b240256ac32982a3009a181c30683df10c2219c41d8281000609048288d6d01ce4b046605259a80a05fc0298b5b240256ac02082a301f60da41ee908310c2378441d8281050e090431a8d6d1bb20aec9e0520182f205bc6a98d1f0222014c39186971bbe1eec06b87b51b960c6c6474b5d809a35b4a03824124012d6e329940500820a8c026869d0d3e181c306839d074a0e7c68f8dcb00a6044493390df2b62077410d82170156354c6708d39258205e4ae99421280e4962329c3d704fe181c30495ab2b76347c97483a52b6e37845ad865316b956de2518384a80b0f5cadc95b7074a347ca0295bb8946570c1c28de0a80b0f5cadc95b7073e372cadd8d532ba634046b6836d02ea5014151804d20a2219caecd5ab07c1574e07195aeab87128c8d984a92aea3762addc3d72b7256dc6808d6d06da05d415195b1020256ac095880910d20f82adcc7310e36535c1ca8b2eab6f34040ba82a31ada09041b68281107621841ed436986ce2cbc6b6836d06d156aead5838509861e1c6ed559b837a0444acd55b1873a0e941cf8d1f1b960604108815e86d30da468081cb1b6956be18d8ce0ab5b07346da55ab8f0a378219ec6070c1219b41c286f1067a3642ad3d40327ae34041b38173025555162169544a8d7024c304860b28d613f427f8a8f1bb1566e02991c2aacf068486f555d9bbe55163e195238f6a035a66cc0e301d63362647c0412a8931868978c61191d545e15c9498aa2319443278bfca9ff1bdc5fe52c5a58a077c0f08ccea9cf345c0888cf4a9c336b41cf8d8ca2ab182430682b5053506d60da805522a94a8e9518d4aa2ab1a5c34f843b22aa06d639881b4a58b34440f98cd2a2f31a7c34b91790e5e1cc4304860d0c16422c1c7832f065a112406a821b04324b12a55c0410c1a182c050811300694e5604a9394a25b0b2c89653f98c12183415c829aa7e7024c9ca53ddab0650829e4cd151a5618d469052a3a7ba3512906d20d1aa9490e1739058a41b351431a8d60a36712b42578ddaa33b182430693b2a17b126c6ec4c699bb2184c6b74b8b998233142aa8caa836b06d4a894b5597162d5409c8c68a1470b04a8f40d781ae366a836cb5f17fa2e6c835c54718c9367e9f98d60836b06c40da90de9b3723d46024ab58e8e2ad26b4d5111b293246303860909824832541d20912d3583c9be443989860e16161913e861b181c30694aa8613351c1728d4e81af4f3421c80d702af0b14a4c40d7980e035c21c8c910c0e2fcc56d815727ae53fa0abc9b10872055ca7340d78d2e1a743988691136226b4851843929ce26c406b815787c60f9454140d796f23244a168dc901ae35040e3896881af32445bc942d1b92035c6b081cd12d1035e648830d1a1604140c98dc908724f5c3038bf30e821abc4d689b105c20e740b9838514e6035c6958309282e0514637906b101e332c3f5928281af26b43048bfb1362324434e869f0c1a182c0ae815717ba00d405c80ab01ae12849e48bc0870b)) (q (ReplayFast.packedGroup 6 0x106c3d34c258e5e181c305871b08fe11ec25d857496bb04dc6474b5ba25e035a5a2d12f22952ace303860b0972561a557cdf31bca161c6924aaba7a62aac2bf85811a412aae6f185871a452a4e0c0946e8213014c08c81068007000c6808aab1a7204240de8d528213377c5558d39152633840018d0101c607bc0e281c31b6a3304084809328d62ab697c80ae95572a4c6708aad0c12182c6ef8aab1aa612fc55784fd09fe42f2557c0e303f64b4c3fa8aae95271cbc34e805100063404a5585d31a722ab46ee87230d2e1a4438d85f91aa61eec3d48ddf01ae16fc0f287b51b962acc68f821b152a1f145494ab3955a17e46a9805100063404a558d391bbe079408592e928922ac64068aaf904208ba556c5fb1557000c680869d0e5e06f40e585d31a724dc46da8ddd1bbe16fc3d28be692a7039c8c246638e461cbc02980570b3d17f6028927288c3044486f436982da08b219ec0512955095e304860b2515042617082eb05d235b41868d90820f1834305803f2011000e1b48da302ea049401c87310e3604240838d39020a000c1b38397025656e440088071b221fd4427825719c20124072905109464a6468f833d2b86378212bc1071a7204141b48da302ea000c1b3812b101221a409287310e360e5cadc8395168a042434f860926ba0e748458d83184a0e946e58d1f0436095c6a992bd240e47748bc4257820e34e408283691b46000c1b381250e621c6c1cb81750256200c41195b923063642001c1071a7204141b48da302ea095c09588031046000c6a984611b2203ac11581e51bbd11861b481071a7204146d1817504ae04ac404886902125762001c3691b4611840018d83062a198c6e5446188c235b40838d39020a0da46d1817504ae04ac40387ef1b2217f4660895185ce09e22fecd9108c235b40838d39020a0da46d1817504ae04ac4048869100e20dc08489510bfa0b94ad645fd86d2368c0ba86070c122ac455992c30bfa360c6f0909b073a4fe24a8c4610d3e1a440e683068bfb0da46d181750ca20f82230c1071a7204141b48da302ea095c095880910d204249f28de106171e141f04279812a03a40574257820e34e41b48da3021205d409280390e461cbc39887290c0e1824306860b0e360db41b58d6d1b6a010cadc827927ca46b413d839b060236440468de105c2360c66080e9009a50343f687e10716570c6ec93f5238d041e1b48da3020e354c12b836b038236d212bc369024a1a7439787310d221834305871b04ae33041858d6d072e11846da941b05d6254c4a893c71bba15e427d8aaf155a175c555430b820e354c12b8369024a1a7c30386910c1a56e42fe827b03820c2a2fec3690e62049438d839508c3041c6374257820e06fc6a9410786d2368c0ba8125020e03ac07380e31b22330467095b9007e071c028941d19fe377c68f92e903d64bda084c6070c120a7415882ad1bc2364438084c10ce1041e1b48da302ea08d41b48da302ea049401c8ca70bfa181c3048823104a209c4018865109e004c6b695b91b220ab4083836702560f8400487850fc2378425190a4820f0da46d181252b72364415686070c1a09ec170833a8027209443288231066200c0ba803905520db4a68812b07c20f6c00480130212041c3b1873d0fc2095c12d882f0d662354230465389fa121a2a2c2af07150da63298d9116b6354c075817322b615143f5865316b60da44018d531b224f3434b869116ba33040e38ddd1b6a055c3d28de10e061bdc5ff4b5d81d64b8c057800d2b4e35b4153833a96b7194c6c883690a8a1fac09287230e5e1c6c07e81c1037e36d46608ddd0af20ba407480af0122024c670820b1bbe037428685f91bb216646ed857f0aa62f0a331c7230d2e55146ef465386d2151440186070c1a194c660803f01364b040e38d6d1b6a0dbc0df8d5302e604ac080810321be014c68f465386d215143f590a30ca6338404980af05c20c346b682eb1b6a31bc85185450fd6194c6708093015e0b841868d6d19223784155866316b6200c01c86970d3e05cc09581031a3e570c3f090510ff2204c171920124b20cd2329d0a30cc632446f083690a8a200c0288653014235b4155911b1aa605cc09581010206437c68f807d042a570c0af8317073a2d746c1511b8e621c6c0c6908f2235428e33180ff06d2151440187230e5e019407380e10256354c67081010206063410580a11a3e03740b085f90a1a1662331c36906ce4f5c6b6836f1b6a198c0738c6f8382354a331c5450fd61c8c34b8663015e024c6708ddf0f76035c3da919a8cc70d9c9eb8d6d192237841558b5b00720b8412a90a30de231bc0b481911bb646cc3c1866298df0d9c88d436986d231bc6a985451a720414401933102550da62a287eb1a720da4660931525de3642998c1770bf2376a98ac0e925c65032977cc6f1aa60d9c0c6911a98df34e41b48cc1020a151440187eb02e6503c9e0812b05c236d41b383e9255a4f3421543699a7204145ad854510064c546a9817302560d9c9eb8d6d25de31bc15382ab06d23642977c6090c16128c03481571bc2570c2548d1f25de3764409849b0ff613f4286943919c12d6e0268b5b233a360a98ad3151b224cc4ad693c1820a1514401812b06ce0dbc9eb8d6ca663063407c803f0a8a20cc0bb816b1bb6347c25f909f10b2) (q (ReplayFast.packedGroup 6 0x148c02342df8952001c00180cd2ade33d41578ab3195600dc061804f01d635b2023c4a9000e000c066956f19ea0abc5598cab0186013c0758c2509c608a40228191008e33340289151057a33c4173905903a605b4a0e8cec808f000c06684bb0322011484f80070d2e1a7c299400780060334ab784bb008a03fc1c280071a160c34681804705620a9467d946519e5011e061800700060334ab7804719f605e46c88cab01ce00dc25d838522f6342a023c0c31b22000c066956f000e32ac0738037097630941c28d0b01fe138c02282df229a3334029804700ae52746768d030fda05b499b40078006033425d956f184a36441c280c30e621c6c00380e701c6332c65482df2b720e5c65c8cb306da1484402400780060334a72854d000e372cab78c2509c61fcc43c85e10a421c8c34b87bb16b50c3600180cd2ade3124612400780060334ab78c251b2218246a08b2f000e2e0c66140079a822cbc18680c302e6000c06684bb2ade30941c284e329ca15340228db5293a02c40488007001a4c246ec945d11da014caba90df023234ea476c60911da329c6674dd9800633a43048ca71bcd350600180cd097655bc6128d91070a138ca72854d018601146658db5293a35046758051283a37dca2e8d2a965f013c06181730072000c066956f184a364407f84e329ca153425d804509520c3467f87dd2612200c006813301620d9c6568b2f00a632cc8a694d119710c3600180cd1b2203fc25d804505620aac152830d1972519465a430d8006033425d956f184a0e1427180c3293a4a0c170830d23320c5c66a4dcb8006033425d956f184a36441c284e329ca15340618d07198e37d46e5817301ce379402784a91bb25274058928319ce0034170831726120c348cc4dd980060334ab78d910186331c0738d0702e653226e5c003019a3644663956f184a138c25d86092176329caba84fd19ce37cc692820125d936d6073930f255e51da6d1c10503c250926c8cab30005360e25490509af304cc401945e9adb05e497a4d538c0e18346bc92c12331351616291189a73181c30486570caa2892230c05308c1236e3a488da8bbf077c2ef4d0181d6039c65b4ce18b061f8a660c04f009a3612647cc8f1bc92cae0f093dc965337c4a0f8de891db34ac2548d20909b026405081d8900b1824a0a8b2b2a22195c59445df82164622232cd511a860c5c6a28241020233bc39787311a22048c1d381c726a2353c400884c8187030c001872f0c0e182c38d8cc119a6014425c8ab301e652a423d8cb10a9a138c2ef8d6111da33841708d011aae15d419e94031a5e352c04a880508c934066708d61008a1a5c34f86912ade4f646a595b90f0a351c38194fe99c3358434b86070d22183413b830d057a351c3818d4b0dee3382476c5df1ac2181c30584b908f603cc5598051008a1cc438d8d431a0255bc69c88ed05be352c9ea83970f0a2cac0e9851515be478a69cd56f19de181c305847b09c652a42a68cb1008a34e440387ef106e02dc05a80e9001e351c9b682df1a9534e66778051263a3444a0e81d29a03177c6b086070c1612e423d84e3295215345598cb101e60144022872f0c121c6c6ab85750f060cf469785130a42025485d8bfd249604ec37b8b2b011e351c15a82c1241a352c643846504aa201699d88b68bbf2acc65886070c1612e423d84e3295215346ac872f0e360e146a380e91a0220142ba833d1a5e50343f988790bbe16fc6ad4d23858a42aa402cab309720e146808cb11a8e03a4303860b08f6138ca54854d2ade055c6778d4b02ea02dc3f6880502660d9c9f293d49a03181c30682e106c623b2670c78517f933062fc80cc994f143485d40cd8006181c3058ce101992cae3048b2b2829033600187230d2e1cbc303860b097211ec9f185130a4248a454b87bb01ae181c3048c61225e452c6f68df70f06544464c40c38006033465380c3097252a2061c72f0e36030c6914b5d998613fc66440c380062acc06180452b36000cab7860909fa42ec39787230b3e030c555898b16b9329e30484fd2176355427f8d5a819b000c30386090c1603346538d55217612c4289847a994f000c303860b09722acca54847b09c6329c661854d01861cbc38d8cc11a42014c5ae8d22998352743f6880526964c7469d81bd1a05329e303860b097211ec624c6091707144c85d4adf833e559a408cc4915be106c5c140cd8006330468080cd0c0e182c25c8ca708f5033625c94a91566332c0668cb7102234e40de8caa9a731cbc38d81251a4717e42ba4cff82d65302408c0e5097252a42a68ab3008a32bc6918cad03e650e43fc8805102233fa691ccaf012e0abc07284a901fa0124061805310b206048e18101022232ac98481751972427c15e8cb51966090406493571a3f210c3fe40cd956612e4a54854d0186011468f8caf012e348c0668065018e1fe4402881119fe32b402991c31202044465c81751955033625c94a90a9a2acc0618045195e348c04b80cd0ff220144088cff195a014c8e18101022204b46554d2383f6332268fc4b929521cbc38d85f9037a15d267fd31d021632ac8bf8cfe9a03181c3058ce1897a338423d4cffaade3312670c6070c1214843364cc18c0e182c25c8ab308f632c4653c4e30126038405894ad0fd132461de919c991f37ac2c18d2498df) (ReplayFast.packedGroup 6 0x32ac66481eb0b0e5234483410781ce033402383851996038c6548317196a053c661863502120144a0e81068213000c3038609008604245114107819a039c02380e319520c5c65a83851996053c66186350d3e1cc43048caf020e32f42088b7107ea0c6c65f41098c2632ca083c0cd01ce011c0718ca9062e32d41c28ccb029e330c31a80030c0e1824a6b8cb30c262faa066c60d008e181c96080e300060e140668ceb19aa184c0838ce3061a11ac672854500aa455418a839d19be17840848c9119a2336c29981e30f12311c54e848502ba31d22f0ccdf19ca338c11480030e461cbc3038ccf0b3e160c9f781e9199a2a249e7821c8a8b038c066846b19ca041c6718003008e0e14675860d0c0e4b0466a86130c12335c31a8c87070a1e0c675453399ca33ac303860919b61e24643446b81c603340838ce30006011c1c28ceb0c1a181c9608cd50c2600fc06f8609097e11ac667815919ae18d4512914d2ab2336c1d28b5888d712fc186800301c603340838ce30896011c1c28ceb0c1a181c9608cd50c2600fc03480df0e4618240298185229a023c66d82b519ae18d46228363110a4b5c2718529220e224467480d70bde122a1b1c24100d2019c421883911a20a14a1483d90cbd0c3606681070d2e1a74288415980aa45548a695588187019403480c2820f037c0718047019a000c1c28ceb0c1a181c9608cd50c26095c259841319d2015c001845b0e5e181c38d8ce720c6041c084957519a233942b885bf0aa2314a083cce9007e08a4391872f0c0e333c2ce81eb229a556466d915519ae0e9452a821f033e041a066c0cd029f143420940cd8d22011c0a781c70e361eac001845b00a24f3c39785790d3a1734084803f0132437c0808317070a183430392c100ca1c8c30485a302b213f418680cd06c633b46848cf119e6340c30986350b0e31c2066cd251be607ac066436380ca01a400186070aae04b440088071112220c1b18c5318b6176c23543638006116c63494371ac50c366958d771bee342c6e48de903d6161c1b792f682b3011c028803f0132437c0cf9126829f014401f809921be011c18b83850c1a181c96080590e461cc4186814f224e0c6c4868363082614cc0ac92311aea548c6b545338202000c34e872f0c12343c6898d151a424f24120844b26ae2dc42e985331079104e304860b151d056600183630c2602640a78047224e014401f90df062e1c8c39787310c0e182438d846102b24884918825701ae104c6848cf30bc2340a209c099224e1c8c91880d70e621c6c39792210006184c0ee8051007e437c08083170c0e1824209836f0a8a37146bf8db90bc3457431a8c7a8a8b000c3098051007e026486f8101062e019403480df05fa03042718545110a221c421880b025a155c6c48de504824d5a2a2c00308d6119c2ab844b1bc9104e03280670c0e04ac4008807103220dca14825b1a66362c007915d03390d8e0238099029e0c6c89383850e46375c91895231bed053e1868051007e026486f8101008e0e14306860725821c8c34b84fd0a1a0d8c0a7831b0f86548c6eb414f8c1a011c30392c1070a0264028803f21be040418684fd0a1a0d8c20981e5029d104e18b80031a6634c469d9437048222444219356829f1834023860725820e1404c8051007e437c080830d09fa14341b187310e361c8c3979221062e019c001845b0d2e1a7c304854506361f0c20980db01ae053c6b1861318d250dc6b5863511222dc44218431050d053e2868051007e026486f87230e5e181c54885e5151216640a7851322a20cfc96d45458006181c3048d132792184c62f8c7a8a67000c01e86070c12090430987cf033631ea1b1c7310e361c8c3979221008e0c5c02c8003007a1a7c30386091b1635d469f8d271bce37dc12083630896184c31a9437153231ec445821b0f9e104c0cd8b94870b13041c2436383c60c6c6ea430d861a077c0f58d3e8187030c0a3430d808e0264028803f21be1cbc398814102460c6c5588101008e0c5c028806501be4fc40a2857d04ae0c341d383a51b9a36848bf82c1031245446e7430d820236046c283a122fe35ec6c382c129350b7eac88144819b05040328069000613f42868aaf1bca051c22580c39026223c243404781d6340466c8047018607ac6cc40c3808e014401f809921be04046cc822f104220349f8857d0b0e095c6c9404780a200fc04c90df29ce345c0848d351b320794023930f1006208c117404780a200fc04c90df29ce000c2ab8d96800f1a5c34886f70f0a1c0c5fe40038186011c0b98039000e000c066956f184a138ca72854d15663404299830d05be208c4128363196e151466142df8186000c55980071a020b7a299c0c300062acc0038d01008e05cc2f0853328be030c00180cd2ade001c680804702e6309427194e50a9a200c1b1813319720d9c1b693e5196514ce0618003019a55bc55980071a02011c0b98c2509c653942a685328bc3030c00180cd2ade2acc0038d01008e05cc61284e329ca15340ab85339996517c1b1c7eb1006529405842df808e05cc11a404780060334a728609008e16bc83a404780060334ab78d030186001c00180cd2ade33d40758c2509c6181c3068ab31956011c685815719f605e411a88230fd602dc17082e706c633c2023c003019a55bc61282df19f6)))) (q (q (ReplayFast.packedGroup 6 0xfc5068a37145a041c50f823b034a074a083c7470d62118c2eb84c90bc6278428c810714751a7e220801f26660a64a7b80db29620caa1c2c33d011e0e1449e4533a66619948974385867a023c1c285330bea26022fec77b03660d547724385870a136486a869f070a0cf404785fd0fe614ca34fc33d011e144c94289c30be61a7c4da47f38be6136437785d11752064c4ba84330fe625644028a090bc227e4231856512ca25a482d48058bba23fa3f9d1a10f2a28043e1c7c714111a7e83183848ca7118c82d45fd867a023c94286530d3e27c44f085f10bfa283234fc5f30bea272c2fe89c88ca74a1419e808f070a136483e89f10be643544f2460d94761f2c52145fd808201142d785728bc31d34b344565884e15160d983552bd114ce94289ac870b0cf40479285131a24f42f689ac867b4a14029805100ae413c1c2833d13c606dc26c84cf0d260fd451089c7086e11044bd894d0bce065c507859b0ef6168c9cb85190b5e489c9d48a3d148a27cca988a2e867b4a141c2805100a60cf44a6844108d708ec112446580aa014c399872507a90fd602a80510d461a6419a4385870a0fd42328441044e11ac4e685e5034a2742235c5ef1315119623289430bde2502232c5f30bea27321fac05700aa014c3bd85a30e6615041ea844107ea17b42fa89d087eb25042f48944870b015c02a80510dde06dc26c9311066a11041c28519128e1f244a443858bda146450b87c914310cf602b80530bd617c45108a0f0ef6431a184c4b1252906c60d883652a250c0e97e9430843b07e4a10420b83a6075418180c082b316dc0e995a52b15053e86085650ada1cd209ac7752101041e327938881871ac49d14007808e000c22d872f0e62181c306871b0186001c68881c9037e07346928ced0af2048c68e8557061a333c07281071a2e34ac9608d13211a184ca054107800e03941c28d16819b2c443e28b0e800f011c06180cd0392183430380072582070c69781cf1a9e1a4438d87ab1ab2000c22d83851b3e041c66992c5012e04d43d28d2f258a181c3048a9f1912087418a920c826b011c03282570afa20746ad41078c1a181c960800308b607241c28d9f0e62070c34f81cf0822353c348871b0f56182418b830d029e483409a8b711642106464440078186033402381c9039e351c0728cd3061a04d4083940327ca352c0038d60820f353c348871b0f56356434f83071a860c243d28ad8819b030c01f804700ca01a4001845b0e5e1c6c06681bf038e33bc6ac85790206155c09688011112041c6a380e519a601440a78adf1aaa356c975844b0b0e194a083c0471a9e33bc061800308b61cc4303860d0e364b046a183990679033606680c3008e000c22d872f0e62181c3068123061a041c6698d2f01ca4b146a384bf25820e146cf80df018600fc0ac804719de000c22d872f0c0e1c6c6ac85790aae27aca0b914d2545041e2fc80cd8e62030c066820b07ea11940e6872f0e36183430392c1211a000c22d8577070a041c6f88d051ae236f46f5861306de4fa2083c60d0186181c960872f0006116c38d857727d6095c1c281071a0e33c49ff8d0b0aa23142083c00308b6181c2aa81071bd236e46b78c692815041e081810688cb011c03280031aae33bc697855502064b14096880127d6095c406917f1aa90fd6306860725821cbc001845b0e3615dc0238731037e071c6ab8cef1a86353c1cc8555067b0dbc58b83851b3d082e30680c30c0e4b04023806500ce1cbc398830d024606fc18d8464819b011c0668d471aae33bc072810319a6053c6aa81078b06082a066c0c30e5e1cc40df8123061a041c19e8ce50b06033219ec57d01ca365412b85831b2503360668ce2820f01a408380e5199a040c1058ce4861b00fc306860b0bf9082e03480030aaa4602083c00308b6365467a8d6902064602061c0c301d20384023800308b61a743488609020e082c2fc82571a22334c6a38d551ab2356c1c283170b0e139c90684fb182d082e391872f0bf2334c0a785a2820f1c8c397859d018603a4070800308b61cbc38d8257061a0cf40838aab0416349219ec0030c1233946ca8385062e2aac6f592d109ce305a186c00308b6042634e869109f5041e07480e1008e019403480030c0e18240838cd31a8e35541c283170896160c906848b182e31c44448463116a16a2083c00308b61c8c34b869d0e5e1c6c55587bb0b9a15c406b81091be61ed46e88ce70426000c48781070aaa0cf468341078006041c48785511a79082e2b8810989ce154460640c3808e32c40618cc30bf20332083c5810006181c08581f723122a242318a74819b4fac12b40c3995a1c8c3978483019a33242d185871956040c001844b0906011c658845b020e07740618b5d195217e41058b8b261a32ba083ccab0006116c39186970d3a1cbc38d87bb0b9a15e466380d70aae243a066ccad061a033465480e5196e33241c28ccb1952120c39186970d3a1cbc303860909fe168c2888c311866194461b40cd808e32c424187230e5e1cc438d833d195e33242d192210006116c397871b198e17e42df8cc50ae21544627404780d2000c07380e3008e03346548385062e332c65a814f1986112c31a8107195a0424657810b03be0fd4245932927e10fd60a78cc3061b161c66441098006053c661844b067a) (ReplayFast.packedGroup 6 0x201628680dc8fe715ac0c5967c8e0b021c04286748df31d8436a84850caa18de31b88e30a011b160bc82328d3f00e401b8e048c570b3c9b145fd898e1b5428045e18382060408c820902be2a4c05080ef23f2037483181ba8ac305c40a340d985b60364055455b8ac21c142ad45c5803a42222b2c01d00a6462a24dc7430bb24314a90433d86ba0f52040c74924fd01fe359849a80fb3f441758e2a80f71d0c2f49174808b0d3c2a240438bb21d0c35a90c511dd010623185dd24be463482d403f809633fa00ec01d007e1f144cf403f807e25f44cf801d0a421f244cc403f934a17844c8899f0b8a46844aa807b00fe01f401f83ef0082010c022842707210116231807f00fa0fbc4b08043008a09547ea83d912d901ee2fe833c807f17f419e856500fe01f403d8081003e00fa306c7870f0a412201fc5e100fa01fc1f8803f0082010c0228fe11dea40f480a846306da259a01fc043008a00fc2ab8fdf20160db44b0403f808200fc0228eef09ce38222fec01d133e1f144d28333133e17164cc87c9003915ee2f2926a893b0b64956835d21f60a643bc94ef0af5007600e849d135915162ff916e8a8714c490c92508a670ba47e9449d8dda12743dd452ba50a59c2276c1fb03e63c72267ce8303ee395224ec041008a11ae38b87250af10e167b092b71e250c9e9e585c4803b26b4193801d067b01f403d807f0102261200ec99f250a01f404091dd0b764cfc00e8547250a25b200ec07d003a058c020804512d625d449d85a702863acc7a485571ea10c9e88589ac86431adc89641078126038455682e2803f4a1419e808f008a01041c28441020e0c8406d832713e2007c0ae90770a7208940e085450af20fc438f90d8803f007c2678337250a036c22085130a3213b44e18a3b145a2074355890d093a28dc98886d129de1be4521827f12050c9e19e808f070a0c84193846b131217944c644ed8882010c02287530d3e18bc14c869529dd133e06d86ef08820cc419586a305324d1a24dc5ff0fb6211c8db446b81b6110400f84ed093a4ccc14c94ef06560b3c380834a864f0e142358321820e0e1419e808f00820c84193815d0936598c4f4449b867a023c00f838508820c9c0ae862b219e126c30493330bfa5152193c321020e0cf404792850fe620140208045064e272429d85790e9e2062193c041008a17bc4f2853b0af21d3c43c4321820e0e1419e808f250a27c419087f3080e287a190c33d011e4a1408389f1075a0e12083c385067a023c00d81070a66150c00f844102ba18ac19090ed06aa0fc2190c4cf003e11040ae862b0b4a1dec0218045250a0a6424d85a322b2433c29593250c5a0fc419089c3145a51d450f85d70e8e475a190c15d08820c8411d82208643151420a8043008a057400f82990936456426784410c564c9431690cf09c21dec2d1872f0e5614ac2d28193047608942b28321064e497430686c50bba17644dc46c58e861e9c492891f114e23042ac86c51372118c50846c59f9617a44d9462b8ef60f3c1e587330532126c2d1460d93ba17a450d4543870a041c235c15d0882036c23545338a26041c1c2815d08820cf4047801f0086011429986c52a9a18ac38f9159292e43b2299c33d011e0e14083852102ba007c94293790cee4ccc24d9159232e14cc30685e911da275a299ca1f142a1f1c50d44cf8ef605742ce85430e6655da083c385067a023c94281070a66133c46f8521138617bc28c89b291bf0cf40478385020e14cc267801f250a237c4e185e50bde26e44d984ed103a127246fc33d011e0e140838533099e007c942851329ee12643f9867111be23fc48685ef13aa193c4eb490d9476193c51b48ff8082011447f89e1146e121477890370aae411247fc03f008a17bc4e789d709a613ec36488ed8f8e277246fd1530bde274a267d285136a1484267881d8cee4cca3e1d209082e467a267c01f0f86133c9a347c38a422804506803f008a1fcc4fa84d309f61b243e14533867a023c94285e111be0cf404785e1020e0e1400f85330bca17bc40e933329ee1994289912f137d207640e8043008a19d434f862b0d8a26ca40ec6bb2a9a1c7434f89cf245226ca299c01f0086011494289c30d8a5534315871d0a6619d428a87f32452287a299c51329ed041e1c2833d011e007c94281070bc214cc40e84d9268e4ccc33288ed0c1b183452348eda25e28e43e48a3e91bf283443cca090f8a281a40ec4e30a521aec7e0954c903327743e289d88a674a1429987f3143e20164fa85ef139d1fce3f985e50bc627823f9c819141914ce2f092850fe628342998a088fe7178494287f3148e1a7c99986650c191fce2f085e5143614ce299869f803e010c02293470a321a4c33a862a820f0e14220833d011e007c02292850d3e127408388050fe65984262881d0bca2844509851908c619c450a864f11bd20764fa89f913fa175c23186b10e8e4e24327851914011fce4029285067a023c1c2869f020e1fcc4fa88198bd2272a402d285067a023c1c2869f020e1e3c00f849d09da1fcc4e589f913fa131c35888052342256440c956d11aa432c503481985920b2cace8974900b138c29447f3a50a0cf404783850d3e041c22085ef13a6118c4ea801f093a153402287f30afe16ec4ec86730ca240ea3f9c463008a1ed481741078082)) (q (ReplayFast.packedGroup 6 0x33360b2815f19931dcc1ad929e998f077410782091d1657ec7b64cc5873a330e3e488f48bc30cdc656858b06ce15342f08cb5197f06cc6d68daf200a3cec0c08211197232f6224816502be1dcc9b44cb9842206cc47683c71865178619b8cad027a0d9c2a6842d196a36b46d78f3b197232f46618cbf0656575468c84270bc24b6c0ec4cc38eea0d541e64cbf8f962d2a65ec1b316920cac3ba88ed041e30ca65cc6f1197232f491587c9284d32f66028433047629ba65cc58b196f2de43e48b74996b05d49ad813299673b0c01f8f1e9963241c95c931c9207053c0d98902995f06cc1c08734995b32b465782af05423fb2657ccad1fce0a947f94cad85460ac41568fe899574ce430f4ca982f254e2653ce5b039e390a3bbc7770b3d324632b8a82990f3c047b081e71cd531ee63d81f903c607d472a4c7b870a07840ef8e5c9207163c48144ed899e13b40ef81e51cc5133e63d84ed099d31ee7338efb04023d9a63ac16d02d63af2055c69901551e2e3c580ae98e305d49844c6f8d1e1a541974c6983961eb2243c4ff090d11b623680348c5b11c43164c638a6247f416a4c5f836618243bc937e98b7063407e853498b30b3c30386c70d49114e22989e8914b17b402187c5225e14845d6469b8d461a6c4524a1f80a2287a243c0e1090d097609588070fde20dc12f825d00ce003c0574247848e09d2629c71f0e6615c2628ca6514e617945334c4f8142029c198412f82ea0db409740179076222400b4c4982f645aa623c62123da1cd429c8aae988b03cc02881910a691346122831900aa12f431090a705e61344a284c3b820651222bbc499243a14f42bb4c33a6d24e72618d34120fa14a2276c1e109d93096296876f24d130660a08f6503be079c7374c178c424e12609c0550572023a606c24904f52ea628d8517011d2c9e349868f00a2015c28847478e8e1d2c59345339c760bae29982e505d638c2299c5331c492e56158817922260f825c5c61315a12e0e78381e71ce1156e23188dd1156156a59acafd069e2cd2191c323237e1a925aec35904ed2d6e4e488c496b30ab497a4b2f8e6a15c422d80029657193c9044b258dd20b6421b8299255a1274a8e80a106692c8615f82c5072d2c66ac98a328a8b0d442a24adfac5215d2559cb19164a1d2c62c4ab195622f142ed8ba0956317642ee8ba4955f12f4228847c822f51cc2e98117027d2aae16082bd06092a7e23c847b0ea615d2548c4f708f11a0e01b80e920a119fe0fc81068b871a0c33f85c2833b042c0f9819c87ff0b2c2a7887307fd2a2602a8245140d29d61aa839286e700e40b980eb0fa50b7e15083730ff20314006800f05bd2956085858111c5291e070958305c5291615d8392875f0ebc4984a438dae485a51fc5d90996126caab867d29c528f689c868f0f750a4614886672bbd28ee320908a9473264468f8280946f1e44a264a3581f214a2517c4b90a510f9e15e83e69433541450c4a2d8d3244da512c48524ad045608a9526905708cc478882a94470dd48d382f0944307d40b783a1028a51c484d489f96ca106457f44618ed6121436c85e3099614c444f8500803b00742304a1f803a45420dac01d0369286e00e91249433007491c4237803a08da50bc01d2551285600e8d4884e7007413944d5803a1352509c01d2ad1284600e9506941f0074ab14a0d803a5632505c01d2a49282600e952e93db00744f64a07803a5422500c01d229d216600e885893fb0074a7449f9803a52d24fac01d229927ce00e911693e3007484149e9803a4b224f2c01d2389278e00e911e93c300748e04901803a240226bc01d09ad134600e84d093bf007487749dd803a427a4ecc01d2141275e00e9092806b007401a408f803a023a4eac17119c1274e50e8a0b13be266451a49d1815213824e7c72f29da000a4e6c72f0e4a1cac38e96269397007425f9132828b05bc0a2426f811a13dca1d826f090119e63c6867893931e448f7430b85620c2a059c2a70165271e0738368938744bc63144038ece100a1d5c03b075526fe358959e937305e411a49b58e8642d24d9c7432d1d236e35988da8f870b2c3e149ad8e8a54524d2c6b718dd267e36d8c1893331b6476f496b882e25aa402c1b3211d04ae0b5812a89b703cc40240d989b6036224ec4370939264607194ca85c70384171498d8366571a4c4c1b326ed26160d99380872706cc1c9439983660e621cac1b307291d660d98758930306cc98c47198e321c6c38e87170ada0e324bec1dd2a7925ee3a38eea891b12a424649758eca585a4b6c7491f6125ae3a493f689bb1a4c26e49698e7e4e0a4b3c73f252d25963cc8da8800b05c400249618a4a4b3a4accc13000525562269322929b1aac61d4949803a130c16191668257040c09549479286251632191c8928706cca174487840205ac0818587090e50024a0ca7114b2106c524493b9276074a49ec1e11cc124ee039802108520302487c7170e3a167a361c6c3252124360f681e91cc5240e1e08734872f06cc1cb48ed86aa23b229ac01d0a6923fe2c3918481670b9c059800f04b123b63bd929e91c7077c0a348df81c6368a447c0e31655121e3fd888f018e0044243487982ea0db41ed461f889612942344379857a1cd41bc93190c3e19dca2586dd23e1207615e838927424d3240cc1ef0459) (q (ReplayFast.packedGroup 6 0x434411b819d1d8632d498e83a11002201c7dd87f5109e1fbc13c8f69064a4a647424279882a064c0e38e2101d23eec6af832506763a1417192f3293a050c36a84c707fe2daa0cec54d06ce04f40078013046e05bc156814501d6460c91e882110460e843fa880302663bb40ce8eb9064a2644728419d9dda071c70583251ca2079c5234013828a003c09e836721a20674399835b06fa492c13c83550b7205d40b18d291a5a3c7c79180eb0026460a13cc2ad1d6e3b0c075923d073a06140b1419d833a162c09e8279072d067686882ad06ce15341d38175196a04cc1ce880110061fd441191831e3e3e641cf8fbb059a3da41d8821b033a17821d8d0d1076117860ee821b28423a121d3d0d1055a04f41b38ecb1d6e3b0c0758179247a0e741cf8eed059a3ae41d383b1939a493492543a781d6077410d93dd1ca10b3610b90f284f343441568425027a06cc1b3854d214e475413c8175196a04cc1ce88011006422c3fa882323063c7c1668f6903a64b6c74280e5043a025c0628fbb03ba27341d342cd838e388487981dd042a0b8c7424279855a3adc76180eb02f248f411a839d10421fd413c81d31d724b6c140c88f1ca109e687981c703ba085470582e31ca10516007813d06ce15340a28fad1dc2083607581731af10516007813d06ce15341068145046f05bc1568237196a4c741d288031f32208c8c14237855a3b2c76183a5221d0516007906906ce0ab4007820d046e05d42a68133101221a41f08803104632d442f83550e661c9c2c5924b04f250ac10b922b0f7e051213cd1831e3d04c602b8130846f217c1aa8989027a3adc11b90d102cd08de19b8217042a32fc776420d801e217c1aa8727027a0e4402a90bf211604c432241bf81d606760728e84826304f40ed813103a9051609c88f50f8e2dda098c733027a06cc04d8579089a27e2007c13d06ce15340078055028a3b840ce81cd038238e47bc901701d2041404a8131100e1fbca06945305ce40347ec80fd097208f4047419d827a3b8402a854d10be0e4480087270e660d5485f82b3211606fc24886451e7638e417480e90f160244049809513f23a647bc84931509051609e83670a9a08340ce839d06aa217c0e0816f055a32d41ed8eb910c2042c406814503ee3be20cec54d041a04f42c5800f0762109c0e681c106ce09e40ce931d101221a40b782ad07c208dc3e582cc846f0d9c156820d0a9a04f42c5800f0762109c0e681c104f2067419c803f094608dc14043a7a122112211bc0550e661c9429e8539072e42fc122908b13be191406c8498833b05bc1568e0b1d723bdc04a80e9006e012c02a939505ce3b1c15983251ca207cc17187f90fee1f843f5881b094602c40ce82370bb629c213cc6f10bc24c744048869100e1fbc0b782ad196a0e8471e827905ce3f741d3908a876308340078055027a217c4c483910e4e1ccc1ac90bf0566422c32284910762153409e80550e660acc24883250c4e4c74403884f217e1c9c8458645055a076415987330e621cb402a813d0366492c2bc818f142e113406f89f9067652fc1708623214d189e1568ee91c16394417493f287630cdc09e83b103b10e9e65a83e122760e9a248c13d03662b7c24845e19dda3ae40858a20876304f40d98c4f0af2113401a420d855a003c09e83670a9a08341ce8355072e217c12282b3084a09dc65a83b084f338f413c8f82876306cc09e89cf00aa343475b88ed079230cc11b8475042712fc2b9420d855a003c13f858b041a178421384150a9a06cc09e821302ea0d9c099880910d210b43788cb507c21d8c89587cb07620b2c16645e18a9a06cc09e858b042605d41b38133100e213c01c82ad00aa217c1c881bf0e660acc7a183251cca0124072905109464bc470a8491a866492a109cd0b1a1a3adc0c0821119790836156800f041a15340ba836702662024434858b027a1bc465a83e10426109c1d3913b21160e5c39387be874f04e48954213827a0e44845913b1985083602a8337027a06cc6868eb71dda06046638e51037e10940e681c11c163ae433f82e71d8e0acc845837d214e4f149cf862708ea08dc0b241bf830201544c4839102be058c159908b047258ec248808e801f178465c85e1037e3fb42a6813d1dc24c7440087f506ce0cdc656800f200a083440387ef1b5e36b42c586f1213a11249158213072e217c21281cd038238e47bc901701d20254a3b929928a6138c74c900d0646188c36742138e4e1eea106c20d04263de494c8e98801f0e9c00792bb200207d40e08f78837f15342f081bf263a2024434810302de0cdc656836726ba0f841d287870bf23fba0dfccc5027a3b2c0df85e0998b178465cc14106aa0f4439282818bf2492a0dfc3a524562d2c3e58b48801f4c74400883b074e4aec14081f5001e3de40df8e3905d203a43c545e18b1604f42f08eb7198a04f42f08eb71a1a342c1aa8cb9079a17e48ff4cc5830204f46868d0b066e331c65f8eed042205940af8cc9089132fe216832a8bc317841ce858b066e331479d8cbf085a0cac663c181041e43440b24cc58bc20e7419b8cad06ce15340ba8133100220243fa886907c233146638ccd0f0e17e47aa4ccd8b16060466682112bea0592666c1810f2e375c66681dd041e082475195fb1f05331e3cb839d29c20e7c7928181198e) (ReplayFast.packedGroup 6 0x8fc00d43398c361b3a140c17526b20f82052c2db014a0cba12fc13d249615cc3999317073109761ad87330176278a106c4f7287d06feaea8d19210e030401582768263015c258808e81932a4c104811911da057a05bc2bd0731007e02a878a801f007c2fc8131003e492c29c813d23fe15cc07e800f031a12e44ee94470a7e213c0e081cd06ee0e0c20f83670476032437b84b913ba14fc29c884f06ce1534378825d100e20dc05b80e90672389c9618e28816f15341b3853f097214e4427825d100e1fbc01c81b313ba511c29e8337016e0144047829d07c659c422481bf041a144c287847b0c521a54196420d8a5223fc2718091016106fe70a8e411c7e08344c840b784ba201c41b88010fea02dc27181bf08f60a9c307825f28520b9c714425d826604ac0bb8f54816f200440387f50fde06fc05b82a7144102de17380b6841b39042538e3e837f3a2479192991ed5032637b8eb71de6382c7638ecb1de205c407482e7094e0eaa02cd2852499007e00f800f02620e0c212813d06ce1534868851b0a26145c02c819113ba03240df825d041a0a04286850f18621924074833915a62b5c32a8e208503206c07280e91bf908362a6820c84bb13f42f089d50a1a1bdc14041bf8a2e146c0c889dd0a2613f42128367038e030496d8091013a087c0df820d099e097419c8a4884bb1bdc78f8e85264e3f3a0dfc33710c2142c19740c9837e213c0e980290181016600f85170a2641f428d90d1001e04c41c1841f027a06cc1b3854d23fe492c2b9853d0a7e11ec30786290d1e1a4c12e80c903a60f541d88039041a10dc0338058886f10dc0998807106e1fc4157851f007e12bc70e944f1f21147e7068f0b05ce097a1d8c3b10d3e3aec7578ebf1c0a3b0c15582e704be012c257817101d24b321eac53f0a7a028428681bb0c8a4d1a1d8c3d501d613f414082af0762012c28f8e4d1bf2393c25780370b021f8a28fc3d501d6079ca43822c87630f5475a8eb31c06390c40c84af006e012488a428181d63adc7058ec71ca20ec417381e7155a51b2064c00f21a2007c28d8517249614fc12e8131070604f42b985130a7a11ec30784fd084a10541b3854d038e030496d80910192083421b81331002201c3fa883705020abc28f80e50672097c739451f89fa133c0638e7f1caa4ac473942819ed23c7c74281f301ca4b4a064c5e109fa03ac1ea82810a3e0324413822d03be19fc72240c98ff6032472692b11c91147e653888f1d590a061408eb884bb060c427401f801e04c41c18425027a06cc1b3854d0de2434400f851f04ba12fc56f852901be03e44ea820d10371bdc3f8cf951e3e388415382e70fe200fa12ec51f003e43440078131070604f41b3854d0de2492c2b9853d09724874517847b01be03e43078989041a10dc099880710363e5478f8e2105ce097240dc43700720abc13c8fc310363c5a28fc01f21a2003c098837707060cdc378851f097e14a4a9f80f3077a0ee4195457782e651ec099451f8306014c09e81b3249615cc29e853f097228bc23d816302c203e431483bd03a61a540d0824d13bd007e868800f02620e0c2128427027a06cc1b3854d0a46147c00f81d3037e15dc0c889dd15be27541068c3106722b643e58ad698631bdc7c68cb31f2a38847cc824129652b7e90e849908ab11542bc49d58dee3adc7058ef11d8e3be42c382e7159915de00790d10a46147c09e801f03a606fc0d98131070610941b3854d0aee26244ea80eb01d20ce470e8e0d1c36160c56649d58dee08347ca8f1f1f8a3f2415389d49443390471f8e1513ab129c01f49898dee26224c8c04b13a926267618eb71de6382c7788ec701d60f540258037094e160c15387e2837f060c1be401f8a3e148c868800f02620ddc1c1813d0366071c05d84f70ae615e40c887250a7a14fc4ee8499109e218447f86f7037e007a47fc0512b12277a00fc00f0322277420f8367043e23fc4c4909508920f8c00f49899f163f3c276947c91ff0cdc19548618bc203ac37b8ef91d723adc47f8ef0909f15941f181628bc31bdc761405980d201642f0481b895e00fa3fbc1ef03ce3d6a3c5c9f9006a09141cc467f83de079c75a462783ce384a2f0c4370266201c828868301ca37f221bc17702d63c621eac16d02f63aca1d8ce510126382a1d3c2670172277a098c13d001e04c419d81d901fa063486894bb0bf22a4c9ba91ff249615cc399853f09720e644ee82bd07de006c1ea843703750e864cb865513410cee07e818d0bf204f492585730e6614f425c84f7073211ec15e9263059b006ca4f4131801e0b340c8813d03b603e425f90d106761bdc09e81d506fa48ac1b3854d041a3f347e78f1f1f661e944d48bdb011e161c15e8fc502620e6219dc00f027a076c07c82cd097e064486886f1186248ac37b833a86fb15941f1823686771bc477b8ef91dd21e9460189a917ce2f6c3e4808f0bc6509c15e8bbf21021c9c1cc42cd827a076c0ea809b249615cc399853d097213dca4f927908f509e60278d82833b04f40ce81da846f04640b1419d827a06cc42f839103aa1ccc04d924b0af2527c2dc826d24c6530a0a2d5d51a32421ca6f401386b604f40d98579139e13d4a5f89e2801f1bdc00780131f5a03ac2a6813d1dc205cc1b38d788027004c1568145001e162c09e83670a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x434421380a5001e04f40d983671d7a3e8c7868fa1059a31d4081812b244a04844008725101a15e483a8f9f0952161c0a382031f3a0c9400b8f9682431e5c9188120807f01dc0d9813d139e0aec28b872d0e660d6c4f189f90af218b422786cf0625004e09e828103a603b40448085011a17ec052800f06ce1534009803f21a20df40ac403f8232022409e851706aa0c2a009c13d0502074c076829d0bf6029400783670a9a004c1bb90d102b20adc15e803f1d623b5c7648ec51db2392c75e804b18ea206401d8823104a20cc3f08659285100fe0ca8fa31e1a3e5c7c7803f04821964982401381da0a0409e81d303b6109c0428077011a02940d986f1056a145c39687270e660d6c1ac857921a2511c0db85290672004a0dbc4d7036d0dde1d88e7501c2385a009c733002506560b98577026609dc401882303290a060768089010a01dc046813d03660ddc04c850f0502527c2bc853f0a72277c4278263072d0a0609e80ed06ee143c96d80990502071c03b81b30742098c1cb82b72b110e864ef8579024611b21bbc0ed0502109c044813d03661bc41d090d1059a48941bb85790e4a14fc9b987be874303b414081c7083e109c09e81b30de24344166821f244a0ddc2bc87330e4a59c41f183d105660e5a1bbc085011a527c27b8a2f0dd624ba185d0d102c50a060428077027a02dc12e89e084bf0284028841f02320eec10a859304bd09de0f381eb1d1d065672b88191e5903b609e80ed03b6107c21381d30bf6029400790d10b72287c0ca41218142014420f81b3027a273c090825f837614ec50c85cc832b16e42db81b3139e0d9c2a686f12a3e05641eb837707de06541668797244a26142228775266a472429f853b0ac650d40dd801b01be10dc73a8e171f423e7c7de84871e1906560d989cf1daa381c75e8e4b19ee3b5c16681ef244a26143ba91c90ac612c4a1e8ece82b305640ca8fa3215a3e6c3c28280832b05cc1f0813303ba2024401943510d2208c72c89b90616038c74841599db2381c75e8ecd01ce1e145ca40ed8de206542fd80a5036604f4007854d21a216dc2dc80ed04ee0fbc915825f038e0eac166813515be4a2409e85b90742056212fc0a50bf609dc2dc83ef06aa16dc12f80f9011d10de21b857684ef17ec052851f038e16e42db813d036602ec07c81590af2006c06080250e66475413b839681db0144076808e8a3f04f40ea809b0a3d143e028850e8a3f04f40d9839110be1ccc1ac857904ee475423887e313c1146e52c843114e5145e15d82c1072d02de09e80b710bd142e25785ac89633b5c72584ff1da10f860b9813321720f8205dc4b9017511de73a8f0d04023e8221bd54312f90f8611683b181ce038c6ff43ab9f463b6474888df1ee10e0e537865714d1097e09e802500e64b948ea89e08473274c4a540d996e22d9c48d8b6a81a708f411f808e814b1bc40528d19084a097c06c929b23ea09cc37280aa819f59c416640ab8de2509c3e489a0814b04f40d986f101a6130c05287330e4a158c59086770cea1b0c37484b1015618bc1cb95550d2a06444ef83ef011e033c14c83350886147a055c725096204f43998b2109861874135850b13be063c1c140a58de2034c26181b3027a273c05282c529fa064436183ef130a147a052c6f1027a06cc2bc931701a6130c2c5839107620e5c21380210e4e0d54052818f129207340e080ab08ed0296378813d036615e498b83970722109c1d880d3098608e415c82c3014a0ce637682cd8de2147a052c7270e5a109c09e81b30af2273c0528437067108e698b813d072e1cb41d880d3098606cc4e786770cea186c37485170471036609e81b310be0e4439983e081a706cc09e89cf249615cc39587330a7a14e425e9317164219dc33a83970756186caaa86e913be18fca2194bf01b253dc92040bb81f20b32007c0d30ce21bc400780bb0322130c29c91f50a7a1c9416283ef0962023c28d94f68ce3034c392800f01760b1409e86f10ae623dc2fd818d096208fc88c463f8e66555428540d3a49604f40d985790de2003c05d929b08e247d43748191058a0cdc1d583ef1a8a317c14c86a1065e034c86894f68757015c03a904f07dd02ee05d8733001e04f459087250756130c37886750c7e063c11f84b1011d18fe09e80bb0e660e5c00786f116420eac261867704d6187433a850b8e5e1c9439586e90962277ca218239a97e074a055c2db0472035460980ab065d02ee05d86f1027a003c0d98579262e0e5c1aa87270b1648ac11d8477ace2147a21bc35b027a1e2c33881d30042004a05dc69f0a16003c1d584c3066e1bc421b83550e4e162c915813d036615e41d880bb089242743dd40bb827a06cc2bc8731084a02ec19c847703a6145c04c927488ef0284627863f065502ee09e8477017619b40e986e9189d10de007813d0de210dc1cb467188ee19c44f143b1a62e0ec41cb47e380e627e23c5c47704ba19c603b84b10ce11a7e91585e18de24cfc28fd427225e0f563e48c0287630ec433683d511ed0ec637483b08a2f1c9c39686770cea11c437484b1288627e2287c25d25b5142e007813d0de210dc1c844b18dd2564a21bc13d03660f8698b857887571bc41d5800e87ab01dc23889f887631c9c25e959313f2113423892130c950eae09e924b0ae61ccc98b83968707) (ReplayFast.packedGroup 6 0x67213bc2770dee006e232954e802b00542fc933f244a121c84094570dd61c5c392875b0eea52e4830831b03b6074c20283ff122e144434987a906161c9438b86f108d60014886801b0c51121e00a82698de206a625f907e82b316dc83f40158bf24cfc91281a92102515c392875b0eea10b48308269002a076c0e984150326101418584292c1a4524287818d0c5e05641a784870a12186c2a383d912da2dba30dcbef15062dd2284cbcd2cba2da2243cad115962b5ca988ace8617124414dc29b0f9612c214dcbcd1692300c5f289b316e900563cb94570dd642043918323244a1bc423580150c3619b200ad08108d614243ba87230e4a1c5ca2b8797000a076c0e984050d420ffc00a842b221a52bc185419d833a121a134c1a921021c9483094570bf24cfc9128269086e076c0e9840507fe065448b829b06b74c4417e4269897e06a4375922521021bc423590750a224c44a2882690cea0ae417e42698dd61444349931121021dd438b92250c52422c17e41a98de212fc2fc933f244a14a40428073010e1c14079800503b6074c35081a922160654215829b059e0bf20d4c53b191606a41ad81af035a09a421546a1a2921d3c51e84230e4a0ffc886469f89ce155c5d046798f96268223bc0f30a5109de13b84768cef132424d427784ee550479640ed81da3c52338c4a5195119661c082bf263518fe58787cb16210ce65e787cb179909a6185826906710a6e942829a8c5f063429f462d898619d490a844f039a01dc15c824d06711876261844f0cea0afc82f46178e8619e22e9c1d503a602fc21545ad8d1e244a2c5d101085515de97581d28a7f2bfc5d38b6515062b1a28fcab1179e2ebc2eb8be6828b3d8c0a281e103be397a213c427183224f47b245179e3607fc740450f95f62c0c57b8547161d11963fb84651cc90b7e0b782de8a17085ca1a44d7a376174a1c8c39516ba0e42258ca87179d12462368a6e890f3c7c7e781f71ed111ee30b8bc888e70444b1e446d8f9629c216fc3a505bd11960f58eaa886f023421b4087810e020c2dd444f898619d421bc0890b75109e60c8f0487ff54140df43e1830a08da076c0ed03d6077c7b743b18d8e4ea21d5c53b2a0a4d044d143a7a1160f4a1d0c69324a50e2e347960a8673277c19c4385896a127a1bec2cb27f90cee19d8ad686ef10cc8c8435b8a7648a4a82910c86772adc09c8abc86731d4c80d803486171d4c9aa42fd8dda0cba155c19707fd0a0620e8ab684f32bc420c8ac284bf46bc5df425d83a60bf40ea424186da32d2109ca7b2a7632220cac02b032907362619110824347a42618120831b063460f8bee8017139c00541bf805a53aa0cec19d03be07947ad419d9e1207ac7c540f5833a2a7432a8a98807f00fc15482b11fc5003e00780f4833b195c5504195805e06ea0c6c65727f505665a48b43156e324459941459cda079c781413183de394a090c6750cda0afcae040f5870a31ec73381ff1df503b677e81e51e59033e0ef81e903d63e02064cf3903ca3bfa05ec0eb298d02de0b69169045502ae0c89454802307ac4e3400b801602ac01e87e10fda139ca298011241d02ae3f69352803753742b581db0036074a052c1ab006900fe7eb82ab202d0096419825a803f015415a808e80370aec17b827508564ec416b86ed080a0cd200bc53127cd004e05082190375003e63d8c8703da07a47294005814a003c9318425036604f44e7801301fa006c01281d9155606342fc924b0ae61cac399853d09724904064839927be023c23284ef00a2001418e82f2802702940079263084a346409e86f103b602fc05e8013097e14a42dc819d002e2ea41f781350155005e2128d19027a09b405b80ed298a1c9c00b4013817202fc212813d249615cc29e853f003e11ec03c83a6801f004c0078051027a00fc925857323fe1ccc25c922b0476034c05b841f0a560b3201fc5f90025006e0e6803e802b4274a5b400f802a004c09e86f100361f5400288590972084a002c0fd014a003c09e83670a9a17e4925857323fe1ccc25c8121047a08ec0698131245601540679241073a03d47698eb11db2392c7688ec909620384152800481eb03d4403880b0fde22fc37882cd210214a4271949d1d1a3a440bb850a819f48ac2c580ce82430294007813d06ce15347038e331c5e03d40bb880b117e142a07ad31d026605dc795401b802603d400d80b681eb004c0d9813d139e109c20f90d1047617e492591ff0e561ccc61980f5072e0acc067c3d1019d03d61f180ce81db0aec1608390807f0cec012c85f003717e4399924a802b004c07a81cd027a00fc00a95d5037e03041cc80210e66124200ac03f002603d40e680a5027a08f400d924b0ae61ccc00a401b802608ec11e80f5039a02942db808f00361c9c1ab83552ce202aa00ac01b08ea11cc00a92e48037023c00d802501824754972403f802603d40e680a5027a06cc0468077016e1c9c399825d0af2537c0a282710c521a3c00bc7bb0599004e052800f027a06cc1b3854d0de217ec076808d053a0a040ed81d3084e004c050825f007e434400b812102b23ac476b8ed91c0e3b4463a81eb006e039c1c58825138d056601c817302662004403880d02b2039c0ca945d1e5e09e479441959ff209e47fb41599c1e38c47168587187504862868ade802f)) (q (ReplayFast.packedGroup 6 0x2ef2325d0232042160479e42cd859a2ffa14ac6e9052a192a43cc5810afe3d321fac5310ec2178c242912118c6231c4728783123506d60da843b19f20fd450a414182824afa26ac933126257844e442278cae48220dcc1b9044e1352134c48504d1100e1a884028e631c8c39848618a5a4caa390c35306f90b7e07282de84af1a5c12b851088ab245c83a845483c71c840f18fb890bf1e547b082031df5213e37f8310831b06345f68b8f17f91cc638d87310e5e2cba40dc44d287d09d615e827490332f6c5b5841916091a863508bce9013316416793da8cd319ac334808e8ff712e491347f7897254aa3f8c9dd263d1c860f187208fdf15cc25c9248839f3e247ab81f5039d1f8e25e8c128fab0d541ca47b189b600b4a4a41e383c6033c78381f11e011e560fb81fd1e25078e0f181df1e8d0986130824c8f172934538841914b11cb633f8e4e8c4f387c3138e008e573a847a381e71f710f2e18b83ca8c2b185477344f989f22cd230ed16d25a5145e30e85171f6d02f615080bc8c2b18542a885531dc5026617980988e433d9c0fa8f1c879f1c8439683ce8e2b3a1c79081e71f251c3639285708ddf1bbc62c46eb968e10c4375470b95ca2ae2382c1b326fd1bae21a8a5a8dbb1d0c3a08745162d1b3e13f91088d8f0a54197428b85ae0a2a361c5ff0f260d44a9b905a8a8b1e4c2a246a19596106c5b443f987f2242a33ac79921d5199e26588c32c9907fe74181ff1e391916086906a8c5f18bc5fe46379b362db45a0810d17c918be5bf8bca8c5b3d5cacb8f888c531b7433386448c3b18740f481e71d3d18767a281ed1cc10a2e145832e8c37000c25684a51bd1173e59d83d91601162e3bd90b08adb1cfc39e8b1a8a572f2c5f6846317550a5e14b80348a4714bc8724509868a0d1c047450788662dda27cc35306a22be2278c6db0d720b2c9be870d22621c2c8e644eda326416a267c7150f510c76a4e92f905c50c46188831d0d4906de76e81b71eae079c7544487a0e20b8a23bc44b094a122a235c7f505c5113e444848a8263113c2678b8303d604c20a3c821104620343f59307028d0ffe08583fe88cb038c40c44599d3639e2227c19309d910a60bd8a5487ff05b447143d3855221e21d8c29f25f50e4625c8a9086170a7ca69400182e2000217fd19727150be629e845885eb1b8c6f7429b8dc655ca134c6d90c6d082e35189fc839f3d147bf81f7206907364068906836f07ac0f78e60833b4ebc21492da82b3320c0ac85e90bca30da0accc3f0bde31aa07ad2db03ad03b60bc816d1e71026615d839104f9005600a818b0ade00540e785f9267e0264a2b86eb210203d407681c3033a03e42b58717244a1bc42db8513039a0ec43368158833b00540e7809928ae17e499f849101eb04f421692250de2415c8a490f90cda0714211815901ea065652c8a49149a2a0c53440ed802a026409b933f20fa03b4a2b92252216004c0df81bb032a245c01081b681db005409e8099210217e42b58717244a1bc40eb80ed098619b41d8910b085503b62fc801503ae04f499f856b0132515c0e7922501da0c6c2c5924f0a5503b62fc8015267e073c076849082b306340ce41238f962eb204cc0150132062c17d809902461bc499f8015037a10dc3ea910b250a415cb3887250eb6173c1854099802a1bc491281230132073c2fc8159267e4ebc8ea9345244a14aa0e7d50f088a11ca091c015031615bc91280150de215b4105933f2a1e4bac13481cf0f5a048c30e846484d3082c0e480148417005499f950f0ad6489437881230c3a4ebc2fc8523027a082c08485ad275e1e5c0eb8465237e442c99e420ba3c61192091c015267e543c91285a50de217e4091820b0f62016413b848684171bc491280150bf2048c99f950f00b21192091c4c30e0a14a202cc4bf08ed005600a933f00b1026626190a8802b048c30d8015013203dc2fc933f244a1e5c134908128ae1bac38b8723097e52e40e682ff05f20c8c9aa8508839b4b6c49780c08247026400a84f109f2476c1888708813318a4289862921021c9483087750e461d6c38b86eb28ae00542fc80f90c364cfc3cb8123013246fc19192db22161e5410586c707fe443414d41238de218a484086eb097e00542fc80f90c36489449780c10246071c13b844f039a16e41e9846b0a21048e00a85f901f218a43759225097e24bc060879721021c8c39287270c361bc40ea812304160bd4283862d04ed18a625f80150bf203e430d933f244a1bc497585290c3a09da30dc61b0a26005499f861b21021c5c31481c70f5a1242314d0810e461baca2b80150bf203e499f87970c52026410583228c5312fc375801501f24cfc912892f0182415c248461b802a4cfc2d2861b0c52071c83384908c5348949d584868c37005407c86f1097e14a2243ca6114ce29ac2308a6488d741d423593ba802b1e5c00a8487030a186c92695010eea046c3dd86290b7612ec2d646298d2e4cbc2d6461b890e11141f085f903a5121e24385f9267e1bc491280150c3a186c21b80870696442c94291db06221b34b38831b0e121c5c27791972b0214aa30dc487268a005437892250c3a47549d785f9267e14ae2488509831a006a243c5f9267e1bc491280150c3a144c29181d323c609dc248919721ee1c5c295446584ee1242076c0ed0dee) (ReplayFast.packedGroup 6 0x18ee00186a48c6b000c39a461b957a2cea305cbcf2bc62efa225c44b0915135626a90848c13080c78745c389961be224bc4971b3516ae46985aa8a2314442e1400faa1e003a2c4c8b30b11181e6018b4b02722dda21cc43914c517365398497892e29ba2e1cc790bce32122c5c8d726f515b65508aab205104365a7810d16f5150e3968e468a2317b463644f396a619145c44315886a2d2a067c1e3062a217c0678f0088a729742188a56889f07c442f443994de169c53244138e921b0a18ac1e50f290c360ae858a813f027c27942ff8dd21b1a17cc7390ad9095e27787f684272a2c22941598ede150a0abc6810b8504be25b8946824312fc17f40d780660be2023c74d024100762f88c24800f0aa40974003803a17e4003801d0bf2011c06b8a1b003a1ca4348871b0e62000c0ab8ad303961eac28f415781ae1c6c0ac8ae480071ca439880470006084c6f8855102ae332c27380d71741055e3948731003a540c0ab42138e521cc402380d71436181c304871b0cda0566af9851e82af035c0238a1b0a3d011e0ab8a1b0e461a5c6f580471bea084c28c8df30f760562109c0471bea181c304818c81af007439186970d221c6c2fc87a90a421eec51480d682b32a5c57c41578bf20072023c6090c0e19b400e87230d3a1cbc28c8c5b220e17346f98a97008e0562084c44f0fa5011e6f587871b4d007600e80470c0e18244c940478d2e015c34e80510a221cbc3918a8b1586014c6958ceb1bd245dc6fb40079586015c02980030e52181c38d86630e62084c003852102ae26dc59480470bba118caf98a2a808f008c010860713da27bc32889ea800f084c39487311586015c02a80530006116c3918697008e280c0848d53000e2b9469c855125a22c62003c61b000e000c01e8df11a5626446f442138cc62b0c02b805500a618246fa8d891bca323c31a415780ae014c56187290e62198c4db8b2900aa18244de89bb1462169c96840478e521cc44ac401da79a1c8c34b869d0e5e1a4430485fb0b9a1eec06b843902ae00746b08d5b16361ed429085190e06354420989f5062a48346a58785193230842ed8c7c803b055c21c86970bf61c8c3dd80d70d3a1cbc2e684bf0d22007428c8703082627d44ff82130b5e16e48ab8779008d084e0ab85fb087200742908660803b182430582570a262a3c12b85130d2e1c8c3dd80d70c1200742d78213225e252a109c6970e461eec06b869d0e5e17345a28df6803b1a5c39187bb01ae000c22d872f1386155c109818b0ade168c8ca801c8427181c30482131a15095e34b87230f76035c34e872f097e000c303860b0e3619c42d7910d0c76139c4288a3504ae04dc18648518c0e18241098cca8ce3000c3038af082af10e434b85fb0e461eec06b869d0e5e173430386090cda148428c81571ab619842d7885082af545c30486070cda17ec28c84131982526415f86970a42055c21c87230f76035c34e872f0b9a19842d78851008f011c0018de71aea19c46d54851a2961f140ac46618d3a1cbc2e6851e88731a5c2fd87230f76035c001803d0d2235646f98a27008e1ed437885191ba2104c6f2804f094a10e46fa870313ea0c546d38d8915be05e43c286608873000c2098de5094a013c3788d59008e00f421c81572932365c6d3829d02f22142518c6070c12303a514c6090c0e19b439487310006289c4e18551042637c2513c6090c0e19b41098df492b3014c02b8ac30cc626dc5948607140634e44ac8a289407198c561805700a6181c3048a03144e28c4a888b2893eb03fc25f89f49637181c30482131ac12be63c18158842744bc109463ba25e18ea578d12f18c2270c231863a95cb181c3048c110c0e182462a432188360c824c8c55113212b4e569800295bf2b7c15882a51af52b7e6d682a31b1927fe4ff831719812b4e2a885571a0927ee0e28392936f000c30389b713ce118c4fd496392e6258c20c89a893ff013c0248ce2932f0afc1c949939326268432889968c6b18d44ff4ac380f201dc89f4abd977a151c5b346bf8d761afc9ef4ab993be15d2558ca4d14de0f645294aadac5657ca555caa10f0e4002550c7850f063fea54ed5a10f512a663e48b0e94ab29546cd49d593aa2bfa548c4f728f129ee6018b1107b22d2a166d427225e0b3252dc4ff25a513ce279900694ab1d743b48b488b3f14e42cf4a3da05a3f6c80f853317150fb60c483ec93d3166c02b89e8945f1c5c38e859c8003012c0004a2185ce096250ccb67177a04e459d4a1596022c4c2f48b0693fb0adc86149e396ea0f6459949d5975a0f6459c45cf8b9e2ef24e9c53b0ae9273e81385831e81272612a86b305e1271e16587932ad926e65ad914293130e144c4494b8c9a252a4d9c57f0b0e3cfa4d1c7c91759245e5818bcd07b22cf23bcc7790bd217945da4779acaa2eda323cbe9122e2f8a249cb0716820f645f241b9887606e2022c76f00890a5e3bc86e70c8e124c14b4989a28212824becbe30f962f924a5d1d5042518ee61387c91855141636c848511422394282901d0c7525265e18b8717b124f65a08bc50a8e2f92497c7c91799245e3e48be492271f245de46c785ae1b1a362c8210d89084e1098c9491ff2e842a38b3891ef1d9c3b58bfa8283413c0a092aa91db1f145f248e38f8a2dd246fc7c51759230e5e088bf8f8a))) (q (q (ReplayFast.packedGroup 6 0xd0489391e5237621340eb8117830e045a513c2d10eaa1b8c9758a268a93105411d9571034a253c0ea85492a4e17ea007c00f03a9289e36083432c920914183463f8cea0b4450343a78c7e227c58387991622033458986df220e078c87a87750ee20e9a50ac9430c6918fe31f8b0c852b1dc414a489f95f62c440f1878b113e2c343e38a151626477458249ffa50a143a44fcafb1622289c588889f1602078c3d2878b0bd62bec9c889ff160928a693381d8913f2bec58881e30a261e2c44f85db14522c148e88a2694532c442f3801715ee04d4513c0cd285928562f387c716261e944ffc017250a2bda193c52f0992486a00bc1970a620d4c21780170f420c9a4ebc57d2a1e487432546318b7218c229bcfbf1d4a079c7a543c78b3628bc29c853724210f061e383c12a1d271e0758b58831b1ea436591492cae2c345b98ad5031a2a0a47dca6d085e2dca0abc74b0a5e1da41a781568cc7198c2c9924c901310b491146778d6a19da3ffc11924750e0631083810e5e159c55745cb8222058ca6c85ca8e1b1c5c3864723995604b21e0c3c10e451fbe0c5950f24ce044486090b30b1e1c1238cc7ff25a50ffe99483fe86ff0dfc31a461d874a05b496a43a182f612bc92d438b860a0e2c1d088088b97163c1c645ad8ef22fa42f18bdc88df038c30e8464888b130460942198a721fba0cfc0a10a1a42ec26d921d0432067c9b28a0a887f499c088950f077e0ed438c858f0c69082e16289d6814b108405293ad087a148482b82cc814b108405f82d3014a4b9a0d3c365034e482a052c4210416436c16988fb21fe0aec05f85c5047a16b40eb846f0149078e0f1843f1619078e0f1863e887f078c4e385cb088a43d421f850e938f033458945cb8b962c4c2038b070476489443691ab16161694582801508c22c3428c8b008b972c3c0f187c51621078e2e58333161a45249d781e3161d172e99f8a8d16261e3c581879d160e14bc4ff86bd2be614643d7914920ae2c3c39b8b01142a271c5848aa90eba1b6c2658afb0bfe1acc41682cb0fb223cc9c685cb126a0fdc3dc49ff96262a6458641e393fe2c040f18a1b833a1d3c84085fb18d247fa4ffcaff161227fc581874f033a286c58281e3033a131c3ce89231a3243e45838aa9082a14c42f186f91616271c436913b15f629342169054943714e49088309153256fc58949ff898e195c39d80c31532175c5898923160d271e211841f162126fe2ee926e937b2e8c2f38a7c8dbb1ad436e87a68a37146c21a842f16f126962a985a89337151c5fe40178ede005a331c66322e5255e8e88861802a17ea373c1b70f4a116226ac1030aae04b20abc15709a9170686489be86fb1b6430084cb0f261adc165837d138e4e3448f85c113490a5e3738057052d1dae21196148d8f46fc363411b82ce046c4de46a78c021dac430891a8d2b19444b6468f9a3e0b8a22fc9731352106c4ab419d8e9e1ea43499137033908fe36a87da833b1d3c3d68423275e48d419985af0a9a117c00a8cb70b5e1534199874f246a4ebc3d6842308be00543d486a72456474c3c9819d180a2b5c5878bad17b22f945f786d305960d4426487670a6217fc4ff419d8b5e1534199874f246a4ebc3d6842308be0054915819d03c71f24589419d8b5e1534199874f246a4ebc3d6842308be00548e9819d0f922fca0cec5af0a9a0ccc3a79235275e1eb4211845f002a06743e48ada833b15342d783330e9e48d49d787ad0846117c32b8351002a1ea434a868f082a474c2db85b9044e324416582550f86236c46a842d066e049483d9519278a0cb4200819d0326074c11d823f03c6304c7f2445f8f521a9c3d6841517fa596c5d58b732cae2b545f18bd713360d4439f87930bfe0b2c12a85310ec2104c2a2882f08be21244388853236e0bb4200837106ea0ab40cc8c7094070ecc1f449ff8e924e324d3c197134d27be27a84ef0c7527b60b88103120e154c98549eb96da106c56741e383c631424e7c9cf12bf257c5bc49cf8f8a238c20d8ad693871f145e6484f8f3a1732227cc651736252c59841e383c62fa42f98bd283c717b42f38bdc819f078c22780ce8fef213c3fb447b88f62fda4ded26727320e521d3c415230e1b041a1869706460e9cb2449bb960e1074567445388a610cc59b8a5c936f596434b49b3927a2db2278c41709e1264e06d8193085a088a4c8c5e70bd630e24c2c4151231256683991fb24a902960d380a49297065c3a1835108321e9c24d891f0d1657fa4a3c41d15e513ce2798bfc92070d3c93048d78f9229ba469c92f1795192e32589b3139d22ce2488a6c90bf050c5a542698ed609a2428c2d90d01213e2f985f517690ca619483228fef2f742f88bc08f5703cc8f14707832e1c1a3cac5ed0f0f17a454047359f0e1e1c7bb40038006213a398c00328c51cbe0018cae8ceb000c33a470580061c1204cc00301310c4600183108e5b000ca34472980064daa391c00312050c8e001832289a3000c268471b8006311a08ac00302290bce00182f286f3000c1bc46fb80064c4a0a7c003029d1b860018ee48537000c14d46c78006440a361c003297d1a9600195d68d3b000c9b34697800653e22b3c0030acd1a4600186e08627000c18943b380060eca1c6c00307191a0600186fa8ce3000c9da466380064da2330c0031309) (ReplayFast.packedGroup 6 0xd643b58bca86b324bc5e88323884624620abc5ed02ad063639e873f0e762c5a06cd33f01b22ddc4918b7506464a148ed842d2ce21c5c9128b7120ae15f48a4960d0f5a57cc33683e9082a0d640c680150caa404c2f3819486b32afc5c88afd092613e434a4117ac1a2c3a06ccb750f3a045c06c92cb16cd036619184c7267e03642f88a5881b313f43b0857d250a1bb499f87bb0e2e1dc48ed8b7114b244ac599842d090a1b640a1835910ba239c95280d911362bec326878316de582435d94a1243a1c0c13890410b8a3d3a1acd1350a01045e5ba8b7706b24cfc1919285022e2da452c895916650d661919285022e26ca191d1dd16d5045e08b8b7709c60c8c99f928502ce2db452c8b330bb6179c9d24167aa1e49340b38165139a15d42b980310116491a191d5c50a7216bc3b983090b3a4a1493341178646248c1ac81168647101c3ce8121122a476c05285b70b7244ac37687970a0e023c191828a86b314ec3309375027a06cc09083ab226e0b5c1ac826b0d2609341cb88c928cd0eae09e81b326ea16dc1d54261851a0982377ca6f08662dd22e3d27d0b8e13245d046e5aaa6075a367c28f2c9109b61f1826d14e91a9616783430882036c8a24679967a2da409c8bcc8cd306bc956464b82ba55da30ac54928b117f620f91f88b8b061422f447188e200d2052d52d191617ec0de89d28007000c0524585800627d22a4c00318b514d60018ab88a53000c334450980064382283c0030a11034e00180d289c3000c6a244dd8006171222fc003139510f6001853487e3000c6914273800609ca1f7c00314250d6e00184dc8697000c508432b8006283a0ddc003141904860018a06811f000c5004079800627e203bc00313e501d600189f080e7000c88c40578006279202ac0031201014e00189de80a3000c8554035800600d2013c003011d008e0f58e7a8043138434040038042000c3d9898b0242008c35e8078804706ec02b80530f52141c4874021804201440298023043e04c449f4023847624fc00180230bde17e40dd802100ea014402980770c5a009c4c383ef12c201542a88f531d4e07cc7c3405580a2014c7c28ea503e63d2a013c1bb130e01d4b06807707e200842fc8003004617bc4d0805100a6169c39a8f5303e63a9a011c9830a2614640dd802100ea008c013835b027e015449d81d480ab14641ad8b2700061ecc03a807300aa0144029807704761ea482b911d0e2e1c7c1f8834b07a2112419540278a32009a1f7c9a90f8e26720ddc1bb0666000c4d087c91339008601081ba80f301cc03c8b270d9214a21adc07300f2575435292908043008403980790bf607043d7961520ce1a9211cca7b122e176424941bb8b0a000a090c54913510086039819d0a0e1ea45938120800726c40108003004f26a433c899c80434cfc9c886df0a42146400186e500ea015c02a802700a2014c03b807904720084883869b122a06bc4b291f70e4e1dd41f7893f098a0cbc3808343037617e40e081bd23fe2a7c1ca92dd0c9618544f341bb8326014402981b71cb2006c4b98785148228cc4ed897112ba1e8c3d286010db21c82010c2390a4214643cb80230042009c27081bb10a20154028843d065508e688093910a421464001805100a624fc09885f92a5a441c3ba893f00ee01d41f786e50f2e008401384e10d2e26841ad8239143a2644326901286b71ce41ad89f70bfa2e8a1adc739131e25fc4c1845f1159000e001905700e601dc1a586cf00ae0154028835a8d9f01dc03a960d07e2000c039805500a601e429493af232e43dc38b871f07a2141c43696708a0f01d403c85068007248c8a486e50f2e0084013807700f2146429086df0d7a2ab4270863b0ce6000ca2c46a5964e14a233ac41912f10c9e35883268c7f176c38345fd8bb625dc4ad963712dd15262a489b08b0b26a42a4c7c51341141e9cb85ba89b306bc4a74309a3fe49142b985990ea60c2224cc5fb037a08621fec8df17610f563e28bee874f270c5e843119cfa07bc0f58e5e83bf17d42f58c848193552c06481eb03be3dda060c0f901810a565828b3f07b22f620d6c74b2b51045e00787992a0a4b2c91295ef094254b40c98b1116ee2efc5ed825f06a21e4c0d6801517fe441c87a8c030e2e1c943ba842d0a16280c53d83fd022e21c20d6c5fb152607043254117a01e3cd42f88585034a2a8ca85873f14a1003e08b95ef0622003c5d781ad17fe258c08b8a072a0a15243c5881925962efc2f88c03098e1be45fc8295096612620d6d2dd12c6281c16886750a0d045e18889630a924b7420a82cf022e2ffc33a81ac822f0c441ea8d72801f0c4496e84150d4a045c0074311a5ba258c1d3841909b22dcc31f83a7083213641888b728a0f4b7420a8549035913661d38419215d0e2e36a84c70a050c4620a92dd0a92258c0d6ca27140d003e96e8b770a920b3c3c584151352301c2838311001e20642a090d5035a1a6450396050c0d003e1c5914717fe2efc2fa86db059e15f493d8935126624c4450885b10de003c5d785fd0906097c374904f066a1b3c5a5400f977e0e2c58884d3017e4264007825f0326140434591d8862315243c5850725ba1e6426c907d0a26418c3778bcf175e2064ae68bf108c617cc81841178f32134c366831121f9003e007811703b10e2e3cc92eb0716)) (q (ReplayFast.packedGroup 6 0x5348d840af803205a405781071a3605c40fac5f91b75041e0e48cbb24ce07741078cdd240a0f9c6c78d6705ce041a057c1c91976025400c806500d605a41c481191ace20d43f680af05ce54cc6c7414d85825a1208cc6050bfe053200cc06500d61814300839d003236ec0bb817102fa33f468d8d9d037a04441da83bd077e34dc6be8285107a1fac08c414d86ce0e241054119994a07246df8cbb012a02c4a2984e31b66159c3fd838c80330e7402f805b00d6181430186010232346c0b58cfd003235f4142883d037a0b4a00cc1191a3605bc6ce816b19fa0e74032805f00b6181430183b71b6206f40e48dbf1a6e32ec0fa810b012a1f3400c87e91026514c0a68db30afa1fca169cd3702161f3c04a8299839232ea14bc1bd1a6d082e12d8d66823308ec1ce805f00b601ac30286030c02082c66e8297020204640888d3719fa025c0ba87cf1b3a20f41de82851af90a5e1ce806d00d605a465286050c0618049ce935f216615f42c78db70e0a122c4488843050a0a5a105c06d00d605a465286030c0203bc105939d26be42cc2be858f1b6e1c14245889110860a1c14bcd7d077a0f0c6ce814f02ea33f2105c06d00d605a430286030c0200c4014815b0222037467e84fd02ea36741de83bf1afa0a0c4228893091236dc25a820b0fe10a1e302964e8487083c07782b7077a4d844ec8a17257a4ecc4fe9392847f175c2e095e2836b1ba414c904f0c960cd424a80d507dd069e21984f0833342dca82849880830104290810e824f0d0c1679606821f043c09390f70081049e0938b78821f049c5bc80410006043c357819916262f441218193050e2bbc57081b50996069c11f428783261abc20e849b09962f02121d2ad1b3506d626589470935069e95691f90326105424d410f83320b645898bd100823284626810f00062bd49dc92ad03262a9c5929547193a231c8c98b2a821f2d8c0878ca283331e6c020869d1626183c5e88747034e090c24e81990f96301a0cccaf3194606640da42438a5e17fc3c8823f15e6328c5b08255083a17641a791a90d264e6c3268199253a31da11fc52f0bfe1e4432b823f12d223543e5920915e908fe55d8b63036b176434941a78a5e17fc3c88aef19422ff42ec925f0d2619444928c9712ce12745af4127824e2c4a0cdc791099608fa093cc0106a2049c5e8852f0c1e1d1c2ff879115b630146cd84170596089c64888d5085a41ec417928108021d8453981932afe2f72093d057180e2c4c3078bd10e8e1abc2ec84190f4e249442a83510082049c53980bf20ae1b341f982cf0476144c5e08a3f032656642e94127a0ae0fcc5e881270d522c4c60381298bb2252a093cbd119421abc2ec844e8187068c0da404197a20104336852f176213242eb9057024e0b4c21080c302523f2c0c9920b06ba366a094c463118e04a444c91cf129a1b0465040c38082049c0d3842105a6415c5d885d7099214bc061864d0cda183c6cd835d2416064c0d58fcb118e04a48e78c4d0d820a5c6498ca08333544464d4127824e2de2094c4630e92183c46388c50fb2464c45389292466157c1b786dc824f0104061866d0e9216f409386110252247c0cc8c1520ae30bcad984190f4d066609488950186049c309861109922f442eb84e882532f4433680c30082049c09487490bae0c9c33680c306a2049c3088613008204a43a485ff0f2214bc41781990bae1324307877d09d2226449382431945066682b80408253415c3a485ff182a14bc30986110b7a30bcad984190f4e2494453855906a21e44297882f0efa30b2093c66d06a2010406187490bfe1e442de81270cfa06640948c150a5e20bc82b8c2f2b6610643d3892510aa066a094c1270d1619f40944127824e14bc5e841278cda0d443a485ff0f220664093882e8333010433688d5033248cc5e842438bb6106436e4199982a066482b8c2e83330d4420c91a8824f19b41a8804101861d242de907b0332305482b8c2f08321abcad983fb0f4e049c49283a310aa26b20ccc4c90d6204a65e884630bae4e1c91941278b7a30545a89057185e1abcad9894b14fa19349998c230c9e4dbc61486a518150106061866d0e9217fc3c8804117a214bc36c89c513822b745c086b304aa0d4420b82cb0cb6090c8db82ed05e20abc09384cd016204a43f6837512d620fc42b88530332464c83d882f0c324df422e87d10fca0ea41434243882e0d4412a852f0e92212442a854503370dc43bf8c2c824f0b2c20b835104aa1acc29787490fc21f4c3f6883b0e0e049c39082f11092211c46688550a8a41ec1b8840126fa066c1d182870c32090c22e87cc850f18cc1434721899a02c2383c2cb082e0d4412a86b30e9225ac511819b0161196e32d8c2c899b105c04a84cd0b911b665e8866d09921ac423185d70db21be69c386528db3010456280c317a22bcc32686510a8e2bb49998aba80832ec45e880c30cda183c56d8041180e108cb0a94a68d2b179c3ab40c397a2030c5d84693a12e497a061c66d0bae1d2426480c28cdb2c5435884c9163a175c23184e9112e2334297866d11524e3c587466d963a1ac42eb84630992579a2e4c52f05960d444b5840110e621d48c987d920b6155c2e4428d851a0932330d57b052645c419746558f9229b2280c9a3176113e6926926723fd0eae21190f906b3) (q (ReplayFast.packedGroup 6 0x460c11a8d8f01be0b0c039412f897a29d41c082bf0c42522a08ec39d0c0a18040038d7d050a20f443f80091b76180c2ff806d89560096234800b8aa236fa003c0091b76329430186010bfe0ef41e183c91b3a00942a680070ace36cc2558469110a21f446888890156371c00589430c6a14e40978db7091615fc6e1400b801236ec1de8d9d004a15342ff860307860f2465280070ace36cc2558469110a23440558dc710fe208c0bf83c51b6200646b382a90016353422280df045607c46e1400b803207246df8cbb0016037c2224007804a0ef46ce83c9078600246dd839d19fa1f54003886311d601b46d980ab1b8e374c1e98d66815718042ff8789056212bc32f406d80120944012400799fa15346ce8ca50bfe200c41980071ace09141cd87530c6a014c29c8cfd1b7636fc4408d371526026c0ed4025877a36740048dbb073a006430085ff004a371c3c482b1095e197c478886b07bd016e30185ff0aaa11a2012c3bd1b3a0f241e1839d194a18142ff805b023a0f241e18ca50e3a02ac0a780251b1e016c15c83bd1b3a00246dd84a7009e006426088591a9a03ac0368db32aa2114499084e309ee359c9218cba815700946c7805b05720ef46ce80091b760e7400c86030c0215f42ca8db7009e129c2458891111221a484d8367218233f41b98d4d09822162012c0ab00b60ef46ce83c907860e7465286050bfe009408ec6350e0a250c8608d6719fa0db412d883310c60f4a012c3c90786329438e811d029a00940a7cdb7096e25120a6c2b9098221646a680e3062e3372012c0091b76129c027805b077a367400c8ca50c0a17fc0368db309a229d46b390c1007633f43ee836d004901b60048dbb094e013c1ce80190c0618042ff803d284601c44338893110e122c23485a70aaa0f7467e83672181016e1de8d9d0786329403682a9055a04746b38d8f048a0c64055805b123a05fc03a40ab82aa01d202dc2f306b6115a004c18500b602ac0048d7d077a36743ea82b105520ab46e38d671b1e130c6098341276100260558009194a0a8c14f82a5029a36746b38dc70ef6163c2c883b509860de20a6c2a3054a3674a418dc68157002402d8cfd007206141ce80190c0a18040558d7d009a0a1441d85f91a9a05340a78cdd01c61f4c25185ba829f05342fc805b077607520a6c5f9073a181430080ab1afa0a14422889300b6180c2be815d0b22370c6db848f09fa13fc66e92eb0f560742055c0ab015d04662c88db7009e006403584a9292502ae1e28db100b60ef43ea8d9d001233f40c2839d020e02ac6d984bb029a370c0f893e110422094444886507a6359c0358118829b06142dd40ab8156016c67e81338aae36fa083c0eb1b1e0ad422f40ab877a367402d87d507920f0c0048cfd030a0e7465285ff029e32d41b68d67015618d44a18625277a371c6d98db70c3e21f4444806b0add02ae1598245030a1c7408e858f0e5a5204a4284bb08a2489c195854a8013016c67e839d194a1814300854d0bf2353400485690ac61bec3988d9d0faa36c40368cb506da359c0558285020e35f408ccdd31b8d02ae41d88211b8607c411740098bf235342a6805b19fa0e7430286010bfe36cc08c8009077a04cc6be80ab050a20f4401887f29e6187c080935f1b6d00266d98009023217e46a6854d00b633f41ce86050c0217fc6ce806d029a1c5c38f8753029e35f41e68285107a200c43f930f0c3e34dc6db85910a15053e1ce839b0482359a0a6cdb30012016c2bc406d994a0a8c15882a91afa371c6b383c307922852004c185023a163ca8081331b3a01b42c7811d2a0204cc29e87250e661c742fc8d4d0a9a016c67e80390032180c2ff814d08d221fc443880b261e53cc69b8009042a1f740718cdc829b0e7430284ad094a371c6db8455292a190c66e8d7d251a28e469b4133823207742fc8d4d0a9a016c67e839d0c0a180c30085ff077a35f40558285107a20fc401887f0ff24c3ca7984691a6e00340348215018a3372055c2a50156371a08cc54d00b633f41ce80190c0a180c30085ff06ce1f541de8d7d02662004403883b11060a140378468820f0e7465286050c0215a42b186fb1b3a0ac41428d7d07860f2431a406b8c0618042be85911b6e12a4245405b80b601ac057c5f91a99016e02d8d9d030a01b614e82ad08be363a035c111073a006465286050c0618042ff806b218215342b58db300da35f4142883d107621fc41084690c3e01a46db822b03ba4d7a036c3c30792053a035c05b1b3a0e7400c8ca506ce04f41ed87ef10ca0774412822e80b70614652843f076a0efc0ae814f027a15ba00ccca50c0a180403580191a9a05cc0bd817902da33f46dd8d9d1a36016c1ce83b5077a0efc0a78d7d2602046202dc0191a9a05b468d817319fa04440bc8d9d02f636ec0368169194a180c30085ff08e6172c9df857d0a9a15ac6db831f1b65006600c805b00ca346c0b581bd19f9019610487fe80b70064032806d0c0634dc02d8d9d02fa05d40b78dbb19fa346c93384731b860774107857d0b2233746db805f89fe1c6202dcd37015e33f40b58d1b02ee36ec00c8ca500b606cc11d866280b734dc0578cfd02d6346c0bb8dbb020a017c02d806b02d21814301810711d220ec3e6809719ba090c1438d7c820f0064a788dc700da01ac30085ff0cba) (ReplayFast.packedGroup 6 0x19414e8d3700ce07741078cdd01ca025c06287f910f620d441f82871afa0adc15982b91b3a359c6e3814f00d611cc67e406780ca45cc3319267006215a41c881d8809f01346dd8007194a08a4027942b22e6198c93380310ad20e440e8404f83ba00346c780eb009a36ec0c280070032329430285ff009e33f408884730ad653642c785cb218236741b3872f055a08b44148d66809f07740338db7009e00346c780eb009a36ec0c28007003200e41168821111220ec04c854d1b8602ec0b1823701e200c469b8391012a32ea05dc1850c0618042be806b0916123c6e3806f09fe0a1c66e8d7d0572287a04cc01903ba08b44118803104222240c280070c061804a12930f020234dc0b182150afa370c66e84ff091d019e0068d8f01d601346dd8185000e4efc2c88955020204440b2854d19fa0774a12404d897200346c780070032019c6a680eb009a02fc04c926719fa03dc0c18d9d055a04b427b814d1b6e2a442a680bb2882359c257881b1b8d0536075804f094e2d62096c4b900ce013405f8099000e047693381da8213180c30084a7021103de0039267004e437407c81d0817f00e401b8cfd197605fc07c8026813302646e384af001a363c15781dd009a019c6a680eb097204746db844d017e054c01380f319ba01241d040bf8032525466e804924b502660338d4d001a363c0038ca5013202fc6be80731b6e03dc08e82ad054e36746b38183048a260451d871b0e5103de6528601007200ec4ca80f719fa359c320803307024cb208ec04f03ba03ac00380190c06180482887d3104e2224245857d08e64f8467e40f7807600dc6b3820d197501ce226863d269e01ca05fc2a1017d02660ee800d1b1e019c6a680eb000e0064652806f094e36dc226863d269e01cc04c8d7c80e75224321824b237a18ea026c00d1b1e019c6a680eb00321814300808501120a7402681dd01ee371c22280731af903de0ee829d01d6006405f8d7d056e367441580aa817f0774075801901331814300807385062104119404d853a022404280671a9a12e40068d8f000e181430190dd02be05949338d37005204042be8cfd00e600e46ce84e113ba371c6be84af009a02641b98cdd012e1f32033c4b9001a363c00380190c0a180c0c0885900ca03f414e8d3700ce4af491d92670afa00a40808cfd007201cc6ce84e113ba371c6be84af009a026466e80e5012e419204cc60509b612346db407399fa18042ff80991b8e0afc2228d6700e635f204cccfd1a6e02ac4758803110236fa033c00700ca34dc14e8181001a363c30286010422083c6d88cdd01ca08743fc883f111a0a0c6be82b70fc636740558dc6801b001c3028601097203fc04c8d9d001a35340c0885900ea007c14e82bb1b8e35f46b385f91b7602ac47488eb107620cc142814f073e33f46d8821124cd003604c8d9d000e00342398cfd00ce36ec2e283e1053a0aec69b80bf1acd019e114806681770aa40a792fd29a1019e2d285fa801b02646ce84b9001a019c6dd400d81fe06142e28075003e0a7415d8dc71afa00346b34099858202ea033c4b9023233f42be806701ee12bc04c8dc681ef00644d28dbe81330f5c67e8019194a18142ff806f094e36dc2268dc3269e02646b3814f06da20cc98288230a9a119412b831319b90266226863d0c4250fc277809880cf169425c811919fa15f465288bd116a20e446888890156371c03a870100ce01bc253814f1b6e359c226863d287e19bc4f7406799fa08a4301860101ee122c03380e71b6e053c65d844d041a359a08cc57d01fe00640bf850900ea009c00f8d9d1b8e0a7415d8d7d1ace00346dd80fb8f1212bc2d580aa81ef36ec6a6801919fa36fc45c89a481e31814301816302ca04040ee87cd061d02fe181814e80e70db4418400d807618042ff806b02320d8c448400983ba43042a68c48800f00640038d7d001a060c1dc8db1017e36cc004829d054a0a846e38d8f00e603ec07880f71a9a337465d81ed148d02ee25c80ff0ac900260068009057a0e743028601000e35f4142883b1042047467e80bf1b660ee46d884b910b215946a680f901e632ec66e81ed282100261ce86050c02001c6be8285107a20cc05f8db3001a060c0048dbb0bfe359c18582e1025a12bc6e38075058a363c05d82e7197502ce41987eb0bfe2a44a3c8cbb09c602ca096c39d0c0a18040038d7d050a17fc006811d108a23c44218cfd007202fc6d98183009a00246dd80190fbe037c2708dc70f06197a08ec0bf1b6600341df83b5000e35f41ce8ca50c0a18042ff81110ace43049a683671ace0a7c98140bf801a001c6be80091b760e7430286030c0217fc255812d19fa044408e829f1ace4d342a680bf08d104b60048dbb0956001c6be839d0c0a180402d80bf910a210c144400d800e35f40048dbb073a18143008d9d05460a1441e887f029a33f40068db3016b12ac02d400d9b3a001c6be82a3073a18143008285107a20cc0a68cfd029e359c3ea80091b76211447880ab1b8e200c3f58019097a305c310932d05c200cc23e943f0a9a138c05f812d1976003405a414f8c0a17fc1b6825a829b00246dd8d9d073a181430080071afa0a8c142884511e202ac6e3883b104220f43f5817f023a36cc25e814d1a9a06f40e48d371976216416182bf1b1e25446b3414d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x4d34089947f03ad01760058db30972017415382a91b1e367407f850880bb00dc00c805d1b8e12bc07d8d9d00c222eca4840618002002c6d984b9000e346c025801920a21a0c06f85091b1d0176000800b1b66001c68d804b0c0a180c300805d1b3a01846a680fd030e06f43f18d371afa042c04a957d0761018601b8001001636cc0038d1b00960064652803d01ce042405b8db7073a0e940398d7c80bb00ec01b8001001636cc25c80071a36012c00c81890a920fc403a8d4d01be363c01e8109045a36dc0598822807700dc0058db3000e346c00c8ca50c0a18042ff854d007632ec02e8d4d007a039c01c8c49016e08b46db806f095e0e744108823028e11346e38073107620cc271943f1afa359c1d8825b1b3a0d9c1f6405d807632ec14b80370002001c68d804b0c0a180c08580950f9e203c2b081f71b8500ee2a68037000e346c0e18d37007607246a6403ba30a01a42ef4039894e4f0c0124037800e01b468d4001801636cc0038d1b007200ec01b806100c6017467e8d67197607246a6803d00b636ec033854d000201b62c08dc280cf002c6d9803919fa00ec6b380371976016c6dd80f909ee18044ca84b9000e346c548826f0ff64b846db80510eee371c2c18d9d0f12281202dc0f90972062c2b5826f004d013e302860323d5009630186010b06122a005c0251b7617fc301800b00d9009605780071a36009467e81030016180c2ff803d1b7e155ca66806908d100f6003804f1a35009601e80251b8e12b402d8d4d00ce36740038d1b0096006430085ff0b0a363c15780eb00e223c4035c6f70cb9019e02d8d4d0bfe00946e384ad031600f40038d1b0c020ac40358d8f097e03fc22f801f057635f46b387850762197c478884480b717fc301800b004a371c25684670392016a012c18b007a009403a8d8f00ce3674057806b800e346c0258019138d019e30185ff00160094233818b087a03e402dcdbf09ce32ea012c18b0c0a17fc0378069094a36dc03a8d8f0092353401280fd107a30d44198d6704b20b9c14c4049800e346c024804f83d6370a024c4c30092337462280f31b3a013441d86c48093062c03a8d8f0986001c68d804907e2304c6ce82df1af90126302860101f232ec0248d7d0d1e0a0a024c0f91976024c0038d1b0032190c02484fd0a3a031c8fa87f50d8a3672024c643292e0e14019857d29120e74243814a801700f40038d1b110a21f443f88430fea208c0058d4d0092128c0378069095612b42528dbb1b8e36dc0278cfd009a03cc07c8cdd1976079c171404f800e346c02586050c06040c9f087cd03ba079c04884db19b901360038d1b0c0a18040c583f1182636749598d7c8093002c6a6887d101a221c01e80071a3601246dd804f00b633f40c5806701d6041c0268d8f1afa34dc2c2861d1b39019e02d8cfd007a221c0248dbb000e346c025801900e20a740338d8f055a0a9c6ce8d6707124fb2033c0071a36012c00c8887007a01c414e80491b76016c67e805f8316117a02dc8871016001c68d801909aa36fa027c0071a36012c00c81e703d233746d8831b1b1e03ac03882a1064a35f2024c00b1a9a221c40580071a36012467e81030aaa53ca026c0e7038632ea024c87d001635340248d370016353443f88230032070c65d80e70469012640680071a3610a46e1400b90fa00f400585f91b7615540048cfc804b001c68d8601095612b42528dbb1b8e36dc0c780fd088a152461a800d9afa36741d88d668017221c40580071a36002c98e8cfc801721f401e8009800e346c02586050c0607240de8cbb1a6e025408587cc800f006430185ff000e00346d9802519fa0444239857d001236dc9df8dbb09564edc0128cfd0222001c0048db7277e36ec006800b1b6500260048007004a33f4933820f19ba11cc2be81dd1b86019469b800d1b66180c252805f01c20a62012c0070012019469b800d1b6600f43028603020a01341078cdd0092025c3e6887d00490136003800900ca34dc082800d1b66006430092bd0afa013444584771b6e16446dd8555268602d2026c009001a36cc43f8025816a07d2004c007004a34dc6e1804d19fa11cc004857d009e36da026c04d004a34dc6e1821519ba00346d980671b7612ac6a6801900b621fc4118464804b00346d980671b7612ac6a6802519fa155402d9339261d00960068db300ce36ec25580070c0618042ff84730afa00246db844b111621fc0124009800e11cc6a6800901d6363c25981188013001c23985950b2e15f40068db300ce36ec255804d03ba353400c8ca50c0a17fc004836703661cbc3388d6706f6367415488290465019e6e18185000e019c11b8d371a9a11cc67e8163020201340ee800d1b6600640358db7154a13f423780db19b901ae00c85ff02661c8a033c185009a07746a6800d1b66180c30085ff0afa164c2c88dc31b6e1294225888b10f621fc3fc88cf08ce138c0278d3700ce337410d8db100d61ed42fb406b9b6234dc30084fd00b2287c3de86291b7e42dc2df87b518fd019e0718a5a809f00346d984a50c02112c43d804d1a9a085410b8cdd1b6213fc065404d9a9a001c933804d1b7650ac0ea404d800e499c67e800d1b660064255855500b621fc44388b7101616a4987857d21e634da006c00d1b1e001c65284b9009a36ec0278d4d10b2) (ReplayFast.packedGroup 6 0x2d4a9486e305b20cbc008922c816f0adc1598392816b117c057c2c1148902ae1f183e5004d00f601e864b209e0b5c16d83611415017600287b300b90016055800514da0ccc538808514ce02bc0028a6d14e629bc0428a672722299428c8a6107ea3172059c783202d02be2ed852114bd0016537846d14de00143e48a72800b415c52486ad01560014526808514ce286c8a490f914c229a421185ff044e296446a82cb0335021602e892311660174055800da0fa44dc26f80a50b7216dc351808f0a0e0214b2180dd001a0bf202ec05d0156213c1998a70815702bc2e680b314d229bc055865118b902ae0578a71016629a453180ab14be29bc3e58a6d08c6412c2e688dd272222ac5328439188502ce05980b514ce298c9428a5314de151c52c81af220102d605d80b30f2e02bc53880ab14be298c37682cf2a6a02d448f88c1016e29ba05ac9bf016a1e2a05dc0b3015e29c40558a5f14c629bc05b87d9125226fc05a8940816f02ac52f84c9015e29c4531952103264a148808750816b26144df40b3815e1732058c6010dae1d941fc88f2815f45240558a5f14c629a4231905714921ae40578a731246299cb0685d709921be452640af8156297c5318a690bfe415c524960d149a194c46680af11ae29b2057c78f20ae292435c86bd0a3244745308a590db6131c16587e6815702bc24880ab015f148453640aba29229a45318a6f0706235c5398923232e419c5338717036614bc8408a6123ba299421c85e3070e29ac89d9057084610b40ca40a199020104646409997821f145df4097978222fc5df404980922fa204ac6e92251024e73782011e0901ce039902a8123068c0eb40818bba176c5e240758ae614f49ef40739dea0dac80a406980d226f460d407180ca0472037ce470cfe390c0f5854280db0ff45d7406b8a36294a034cba30be6179453b40678f1e1da41d7908480c712e423c4061919a2154904878501010176537865514e5016e13d82c6809f1ad4264863e809b156c919404b8bae0c9a024c8ed17cd007e3a9801e807b11040da403b85a2098201cc18d156500de1828a3c8063015c10940258f22056200fc4750a52582200cc5af078d00362618c1280171de45e0400989fa16b2003c539061100060008dbb006e001c68d800919fa002c00680011b7600dc0048cfd000e346c00c8dc31b7e08040fb855319ba34dc01c80a109b636da008c5190f5500360ee80011b76001c68d8037001233f4005c9ed1b7d00060048cfd0bf235340068cbb01ce00940008db7000e346c00c822d1b8620842c381cc8003003465d80071a36002467e81030002002c6d9804b0c0a180c2268dc3003e51842be801119ba024c1009160802300c40058db3089a003465d8dc3003e51842be80071a3649b4271801103ba07dc3d58d368063003402e8cba8023002467e80071a3600644838147101e00443f58d4d28ee2a1469b401f800e346c0048cfd0206000402584fd0a1a337407080930402013a006c01f001636cc006854d09ee002467e80071a3617e46a68dc30b0e51746db80e324da143466e401f801a15340048cfd000e346c2fc8d4d007a32c2006c00919fa001c68d800d1126205c00f8907004b00f4057401f801636cc5488db7000e007c68d400d801636cc5488db7072200b40068dc70952001c68d86030c02122c00fc5871b8500360058db3293e0b8407c800919fa001c68d94451ace003441b880702560db46ce8191087900360048cfd0c0a17fc185936d1afa27646ce4009801636cc25c86050bfe00940c5856b0076002465d84f701f2016c1c88481004e359c018943b2a4e0b84931825925fe0132004c00b1b6600942b5818b0972001c68d80190bfe01840048d8f0b0a03fc03a845f003e0aec0068d9d1b8e35f46b3883d108612a41d28833102a36dca14895506ce15f409f8101029100260308069001636cc012856b0002001c68d83370092371c2548db728f2138c6e180630fd21fac004882300223532031c00b1b6602c4a4e809519ba067c69b4049807600940c5800b1b6612e430285ff00c61ff40248027009a0afc41e8d6710662882031c06100d200ec0058db3004a12e40038d1b1086013407e8d4d007a018c410836880930094030806900760122031c00b1b6612e401d8025108601340798cdd01fa353401e846a80c300ec0128001001636cc25c80071a36012c00c80610fea20ec0068d8f01d21f7c46880631b8e0134024c0fd01e6353466e803d009251b46db84ff1b85018e01d86010bfe01aa006c0250316002c6d984b9000e346c300858501fe117c00f82bb0019018601d80250002001c68d804b00321f4c02ec0e7015d00ee0058db3004a15ac0c5829d08be363c15682af054e36746e38d670c422072012cdbb004a017465d4025807600dc0058db3000e346c54881c9038636dc6a68d37094e0ffc012405d8076002c6d980ad00ba359c03182bd00c1018e01d80ad00ba359c031800b1b66001c68d8ca50c0a18046ce806700da371c99086210066114422686592c6626046db8635025e129c0128a3b112235f442192b280db00dc00c80fa80cf00ec000800b1b66001c68d804b0c0a180c018810102264c8469b8dc7012a58bc0554063801636cc652829d00c2367415882ad0546371c6c78d7d264200c426840618312)) (q (ReplayFast.packedGroup 6 0x2b3c5db82cb082e14645f18513174a031443983fb13261002033ca8d22922f9431b80670666031a033cbdf20ae2b3c5f2823b0f1e2f140338be1014a57cc063c7c917c5029638f8441266655dc7ae8ff50a4e054421e4067882e1d241a8937b0ca21a9c46a8bd320f6019a048d0b7021203da042c5f30bda2f4a03fc73b0e7e2c8a033c2cb06a24df4200842d2ad501661d38bce8097012c0ef8c410f2a3132025ca950f0e2a9a01cc2cb09961e3c9be83eb226224c434640258866065c201401d89921764297874309361e9c0c98927124a226445384eb0d0a157200ac05910c1001600e804b0646007401c87c9002a009402580852292019c3c8905700fe02440f18afb15ee0014afa876301e62c12048c791267e03648ee8005032e02940638ab701222b32052c79116862f54048c76301e50216942804a80ff1cec39f8b0880cf415c4918acf160e452462b8bdf06462db420b835112da4a14249404b80721f2400e804b20ae2b6a025c02500721f245898015003a1bc48a48bf32c42089c46a889d00962fa454695ed010a2de4063961b032607f40fc957907162f02025c5ff16261aac3c884c9008243e42118b7905961f0c37a87da804b583400e4015803a583400e905700721f243789149002a14045898adb17e6465c9d790f7021e1c745bc8be9245e064c06340158646248c8a49057004a465c2678aff174a2b1c5b28ba7002a031c43681970009009682b91490096195c0338025082a419ca7a842d0a7d019e3a789fe80971d3c5b78bc70a8e4a145a140258e2e42043a787371246415c2ff933f23ba4a143df8005129226cc216802517662b2c5b486d509960aaa012c5e70c36169c025834f0049012e26586d5156e0aac5994039803a00e482b8ad68073007408b801d009601fc5f28039099602445d685eb00ce2dd4211908721f22fbc4d78bcc80cf0074025807f17ca00e42658091175a1e4436a81970596105c1a880672abe2fbc8e98bcc8123465c9d790f72baa419c3a68bcd16ea2c3c20a8bef032e172203fc0390daa0074af68b752c1a45243c982cb243e2c3c5f7835100ce13142638bad0d92419c54e8193038e100427d887308b613b2033c5ff0d5a01fc3f386f7119a4822025c05d0072007482b823b2c1a2a3456b8b0f22922f943568bef0bfe0954025819b11aa211c90486f7236e0bbc20a921f015a02445ba404ba0ae2b5c165840f16e900e6033801d014a041c5f2810500ba08ecb0685130bf645245d685a5033a2fbc01c804b1799041e03380f1a67e0172052c01d00ce2a3402e4067814a03c45f2810520c6019c5ec41059226312a033c57d01e2077400e91df00ce041454994350bf5041600e91e123be04242ea90cd020a041a084c73306be047c1a5410787a20a4c090410583825912033c01d229258348668b49161e30145e68bef0da617cc29685ff00cd03c6052801d12462f92052c0a50bda179c5de8c0523a22f6205bc0d916f9029605281dd003a2ef45ba8513175a132405b8c050da61bbc0788bd9020a572c497819d0e9e43c463491aa820b1f6440f89371692290c081d0fb17ed03c634a907924c902de2898bad0992065c09a91d128ae255c5a48bd9085a08a40a182070d29029605b81dd003a2ef45fb9225180a144c3698501164a301452a80a5169102de00e95c9016e244c8858c4a816f1b4400e910b0a26366c2808b490eda029621a91f30755007637882cd22161bc41669285016e1f2c5ba86f1059a2d24078801517b24cfc248801d177a029408180178bce005a052c6f125960b3200ec76f06a61e342f8801712fa02949128bcd17ee1d0c29692b50039005e3b7878d002e1e7c07940f18de2477416640b78de20b348ee86f1059a00545ed80f1267e420409a89570922300c3ad80b7257a442c5a5912b09621e4c05281030bce03cc3c08f5281e31bc416692250de22f6c16680150bc2124460180f1177e2fe412f80a50be2597c19c858911cd03c60788bf882071bc44be8be680e301c451441019f6a3a740f79030808f2d1c279906d17fa19140868b7114fe1b5c3dc89351262464c3eb90cb137e2e5c0238b9881fb57e402c85412b0a435483081212be242dc34c91bf01f2006407e85b5089218bc2d0808e81ff03bc54284d681f73ccc7d381eb2005016607d854120c2435434c86a32b0a57e4378937921d203f40d4805908920cc207ed50520c6150493b8a8f0b3503ee37895f926f2418c85b964721b903e6032942b0bf503de3bd86e081e70d4c21785310d0e1a54298961c81e3300c5df8be717b6178c2e140eb81d639a47bb81ef1ebd03ae0758e7703ca3a5a075c1e103f63eaa074c1f703f63982073cf771d2e07cc79c40e59d2a40541008f3681c70fa40db8e59092629ec2ed89d4800f499c00340e19eea08c480a4007800e059a06fc1b306fd036e9c291710e05032e16583510bfe1e3c03087e6818f0d4411382cb082e5842062c84b232617fc165841720b648248db89c90de613942a740bf8bfe118c26486b1059614bc3c9865304aa104c46a89ab0f6e1f6a00fc271003e009a05dc02707e2265a05ac3b328cd004605a80110bf502d61ab852501a602bc05a841128b218544cb40b790be2f6a05ac1bd100a0af41ca401186ae00441ca839903220af404740118316023c1ab80b70316) (q (ReplayFast.packedGroup 6 0x24604880fc83070b649dc8b24830306047a888791ead06060c090470b0e40fa0c0c879247d05fe099828115ed05ee0028bd680470804011404b8072077402585eb118503ce2a680f280930c4429b403980720122071c03901c5012e01c804a812f00e404b409980720262036c03900d905de01c823882e700e46b9400f8072003a0b8c039113d05ae01c8a7a82cf00e418a4165807222ca0b1c0390c15058601c851082bf00e4385415b80724b720acc03905f1054601c851e829f00e413c40cd807203320a6c0391021052e01c8a86829300e48da414780722fc20a2c03915b104d601c8bae826700e45a5412f80722e72096c03917f104ae01c8b76823f00e45df411d80722f6a08dc039180d046601c8bfe822f00e4620411180722f9a087c0390855043601c8b2c821700e4574410980722baa083c0391839041601c8c66820300e45e740f780721d62078c039180500ee1af803a816f03c4b3580f7221602da078c39d0e861534080810501e2458c49e4105a21603642908b7c82034e445ec40f7a7222f643a190f5085a0d4c9c8933f2cd6441c392877101ee0c84aca8ad7082a1464513812081ef0e742ee90612a5a54145d18a791842302487984a1144901ae3a1806b0072125c5a49163009101ae5a48353007200145fe857d092e01ac2248b49028603dc290810100da003c34440f7969201ac08287a501ee366a082c9cf2b29040601c8521084a01b408d85dd1e8903de2298767000a2ff43a1852d2ba224c428c845324f6186a079c7c51b3603cc29687610b4e03dc28792250a8e1d0c002878d0c5e11ec883966b21ea180439388ff085a23f42ee897b12f20c844558b43082a4d2455b40f38a8e1d843a1852d000a03cc3cb8b47127a040420d8ab7267e294c0cb85e72b46232c21689b681ef1f146cd80f708321d8429681018e86001449e862f0bb21b7c4bc842d0f8103de20c80050f1a03cc912862f08f659ac0d688ff124a26fa079c7c51b35036e01c82cc818b1dd488340bf80721a82052c03912be301a02cc03900b1028601c860681131b8c283828a80ff16bc0cc4057888243b414980570342035483b406b8a3601ac1bb8b4c80eb061439440418c021b5c51b40398082546c01c404180721bb40208075007243a4002960d22922ff403f905712464a145a3876311f602245b9876300fe1e4c0508be301e6293c4518a9a81432c7c4518c7281132b9c5258ac115c61e440794075a67e00e2023c18b0add01061918039808e583403a874f007245240204039808e01d43a7803906b2452421190f7081e585402e85ed011100e682b80750e9e58340239149008201d43a78047229200e40028b6916de2dcc290851916ca08fc5b34039800a028401c80a5177a14645fe40a580ea1d3cb06804722921d740528bcb0a324f42052c52f014a148428c8bb9173e02fc58040a597da2c345dd84130a2614aa050c03915ae2b243e4851915a900e603a874f008e452401c8ad715a22b2c3e4823f15aa1484563403980720284b06914916110286b068039161e1d7416586db008e132c3c885ff0d6623cc49a899f03c6017201cc2cb0db6011c26585e900ea1d3c3c8914906a2105c01c84330862028405285ff04aa20b406587db0fb244d45e6884711de140c18e82f0814b01d43a78737008e45245a18bc700ba14bc052897517d502868a486b30d5a1ae45d3852117d900e620b86db0bd24df401c91310d6624e43dc875d17dd00e636d803880eb01d4af980a111a62f42050d1492c1a01d43d486cb0f5a57cc8cb80470b7a14bc00280a117fa1d74211852b17da2dcc586841315a902260028bfd175645945f64075a32e45240ce808900ea15d2044c19d0f5a072c2fd404180822fca033c1970bda472c89e85c6808f019c023864680cf1484023851900ce5854b06905708462e945f48b0700ba2edc5b68acf0bea069a023c06722925834062905701ee011c35e83332be6585428c91df2a0a58b40e2869901b61eac04485fb018e50d4b22805d00de39641b687f70e29031e26f86a30e3e03f42da808f052246f48ac815b051a00d2023c0470113477c0e085d4808f019c06280472af2041c0e992eb216e43348a480c720ae5734060964700520584082404780ce031486695ed2292031c82b960d02421754a8280630bf6105408080892c8e09f48308733000a2ff43ae957b2aaa1bac02341018bf6433400281010f56287c83184368203031ca8290cd00c60484af6914920ae042422486eb0201042616b960d2af60a4c330917118de1a64b16410180ba14ac0804107a3be07142ea4105800a0174295814481ef415c063960d2292017457f8aa916121ae42ff95ed15f6359416580f7161a585428c841521ce2c0207bd60d1531031e29095ed20ae144c833937900ba031c0028ad516e62eec5eb92a120b9031e002965a818b58348a490572bda43345e88747018a031cabc90b716262de456d8bf317ba194c3c985ff08c614b446a8413273623dc3888b4c818f17540c980c520ae5834af690cd17a210540638b1316f22b6c1a8865305965842063d14917e503168a48bf32c1a43345e88b132bda415c5d88b7915b61b249bc84d306a20b2c20b8c0517ba2a74296876103261514b1c4067951a2fa4207960d03c62a3411d905722922db41a8806717be) (ReplayFast.packedGroup 6 0x1748ed91bf01fa17e42e881cf000a00e407a81d1036208f4afe806d01a6079c11880a30bb60cb44ee82b9202603c207ec05d0ba2002e07a804a8013002400540f5800a073204fce97200607e47bb4023813e008c72e81ef1e25037e06f872a81e703ec0f886088007000c21080050021000e210879b000a000c11e821481c7001400b4003800a005c002879b00ba03cc001920b02621c7c1ae86630bf5000e2fd84210006001488581bb01e601743cd819d23f2409407140f383c6090a029c77b0a72022c2d8813b02aa15cc029924881db401c318407580ea03b47d540df921a07fa042c533209a2b42034c161010a01a42ed8be8819f033c110805c80eb05e40b7807502ea357478e80df1d8102de0f68328813f008c0f882051ca901de7988f7303e63a4a035c23b034a558407a821e80a711342cf404f8a6a014c09b84710ae101160ad813d017d00d602280350926013c203805c809f011401a8493009e41f42e7816b1b361f145a4843503ba033407e82950bde00143cc81d100da13645ba844909e2067419d404f806a124c0028045001b476c223800c806b00d42de8005008a05ac05b879b009e366c52a85af00ee1f140668ab1169210d403584150f4a05940e685cf2c9a24c487190190326482c629820f013e0892035c005039a013c6cd816b0f8a2d2401a8077156210d452a80050232173cb2689310fae01ac06dc6b5207102de01a91dd02a600d40028d9b14aa06a403b8ab110ee1b6c0e685ce80ef468c0224035800a05ac08c8295006a013c6cd857b00d70744036404f800a013c0e889d4808b0114885817d000a01140f2891702d60fcc287835121d20a5407980b7169101160978ab1122e05ac6cd87c5008a04a40d4806b092603f414a404582d6366c52a87c5169203340978ab1000a245c03b88a5092603f414a85f3008a036c2e7407782d6366c3e28b49019a04bc5588917082a1e940ab8077092504be002891702d604640bd8177092614bc99f8d9b0f8a03345a48a55025e005c471412f869e04ba0bdd33f02f505f64f1850e82f7245c0b580fd2c4a558414a85cf00da17740bd4129922e05ac287812913c501161a7816b02321e3421a9271126624c442d88af21c6563c24980fd052a079c2968143008a542c891858d17de2fdc13f848303fa192200bc17d002d066e0cd8016834f069c00b41998332005a010c021002d092ea5e8016801b003400b41918322005a0c0c181002d06260c480168113022400b40c5818a005a05bc0b7002d031e0638016848b599400b401f803e005a008c011002d090e3638016824f049c00b4241944e005a11cd105002d08de35f8016846b580c00b4233a28a005a118c507002d08b637894fa8457516400b4229a372005a113d203002d08963aa8016843b0bd400b42179eb2005a10ac29b002d084e48280168423559400b420f8d2e005a047c08f002d0836348801684171a0400b4209a722005a103c515002d080e883801683fb199400b41fb8cd6005a0fbc347002d07d637f801683db1bf400b41e78dc6005a0f2c6df002d078e360801683c31aec00b41df8686005a0e8c521002d073628c80168373149c00b41b5868a005a0d8c525002d05fe381801681b7146406d417b82d61ad46cd87c5169205ec48f892d24e249ec5588431037206a20bdc16b02321e9c0b8c41500ee003a08cc739023100d60a98005002e00d40a98295156205c4066910b1b3505c62f3816b0f42054c298816500062754839804f1b361f144818b4882cb05ac20e8ad707b205fa027d10b009d04663a28b0e809f054c08c9391009e0a520a9c16b02e210644f1404fa3b64cfc216816b1562179c02780d8829f2f646cd87c502390466002801781b647740bd815302ca053c08c80db002e4a1a074c5e90ccd023600780e88047080c0114089811a02220d6c33f0d9d05f6ae7803482cb05944be811882cb05f420380db02fa41f40da81b1073a06b4645877109f226240b28bd7177628945fa41b5836a07348ee8c80839b1ecc32381b583620e7407e41b183622d5c9428646836305f45a380db0eea06b651687ba82fb2f2c06d81ad023205f488581b503622e4c53f81210066489448a92cb0d3612845b88b85090a410c2ee8b6509a61c220d8c1b123b506d688591db035a2e340d8c443036105f60d6817d17ad06c64cd8b4682fb04640a7874302a6458c9434153a2162dca094c197025210641a8867d0cf6100489e9520829f036c99f8164825f10c433a40578476110402b41058e960412059c56d0f4a18340599010821b04340978b0e821b053c58740df8782499a068d2d901e1030e08781d680af0d54186815d0ef643b402b82b707ca08942d1859d01a2285a03ac17902fa3f1a01ac1a32a261ccc393871f08760b74061825303621e6c11d80350bf601d4110403584760434111964125b600d406f85af22821662086c153044104265b8810d082e04220d6d1dd01b506a609588e316f1007635a801c834f0d1404741a1aac2556a0cfc6a32c6106764db80da833714642fc91070e1a47fc0e589d6833319ac0474195ab7a1eea0c8c34911b103a60b88b06812718b40748092831f472c21989a6825f107420b812e831b106c1be40218a42008206fc1d303ae037c09f41818302149424f4189883e00420c3c007078d)))) (q (q (ReplayFast.packedGroup 6 0x26c070807f018644c449581078262001404580db020d030e00280c307f610b40ef82cf024d01fe00280c300fe022c32682c903a2077c0dc8013156a016404a8441024f4d8c10e4095800a077c0f38095035a0afc9758126812b00140d88673004e025482780530f610186097809b06a20d9c070808b0c9a0b8435b82cb021e02a4099807f04aa018446d94cf1092049491b89c9032602b40ec4133800a02a4097809b06a2022c3a280f5011a07f405b875f031a04c600680f6825f04bc07b8669018904be0548005011616f40018083083a03d404687450c9a04bc004809124d6041a097c0050186022c0018083083a1adcae7805d136a0164837807f02531a4c2ed81068247003408883ad002a05440b14121828e07f4096411b86ba0cf486983cc820b05640828b0e801f003c08840d5800a0b6c06a82328233006c5b640cb8d66032a08bc10b025900be13f802e822b1b6c36b8c3c822700140c4410d802e0172085c0050421042602b805c820f074400940ff8072175c02c4087818e176c0504077810e01da004c0870011002e043800a81fb021c0a740fb810e06a2025c087009503de0438be8814b021c0524039810e00e202cc08700b1025e04380968133021c04c40f3810e19e2070c08702e5028604380a081bf021c5aa40d9810e2862064c08714a9031e0438636818b021c6cd40c3810e23d205fc087027102f60438148816f021c5fd40b5810e1122054c0871809026e0438b788123021c5ee408d810e2f02045c087023502260438b128107021c56d407f810e2fca03ec08717a101e61db824480eb06dc0e0809280e3050c5ec406f844e03ba036c355028101a62f2800d0221012626384c9022d004e09a806d0246004a018c77b04260a4c14789e900624fb41e7820e803f10540378005003e056c8fc82d903ce0cbc1f480351b364ec403c8048803f056c8fc8da5003e01fc038401f82b64b7c8fc801f05b23694034840b064a0c6c002807525d6083496d407980fa0ba41728e2280eb05c402e803507d201bc03a80791f3638641748adb0bda26ec085407983d63c9c70882e91b3617b456740759f5601d471b8feb1fe20ba405e406982b647e41f48035003e01a46d2805d081203cc7d580fb03d23ce2034cda500ba47e40ea803ba4ce032200fc15b1b4a47e41f4803500de01e49168c9f06ca48ec0b8831b00fe1ccc38f823d00ba4b7c0ec813f0bf20ca42b880e1258e13d401d806905d6007c79c407fa5d64b6c002820680f303d4542406fa216056a035cb0f083a03c2024cad70f8a051201dc623181900be2c58910804710ccb2680e912621c4c9494015800a0742006c005001a03d411d8121005657f411e8089011d003600680912a0a435409093790bf601fc2da80f7000a031c132808e801b048401580f500d6523c017806b00ba04840988023035e0034abd8014801b00bc035807902420924544805d026206bc0db8023001a5414007801508b2071408781c700de543401d82f701be067c89b84dd08fe1a7c024407980d601740178131035e008c0068799036601e400a8083076500562248015002501e62fd9505024200ac03c806b00ba00bc098800d011627ec1cb408b897e09ac131808f08be009c17f822d04ed020e29d82fa801b03d4090802b0106037402e915f00de06dc04595050bf616e4002800d03a211e4024855700b101ae09082d7005e1e6420381a52ae2088410f871d0e661c94192824d011a01ac08a85fa80d7099c1c7806a811b06940e981d506020682017c02f080e17ec0c2856e805f048401795010bf5021e002801280ef366c5a487c50265004e99f910b00ba004c11e808d039606f4043807703a200343cb9285042a026c09e8bc5174202fc7bd80d8813700d41f4815b1ff901de0468013047a026c09e82090bf206f40e5950f01522f64942805d23b61e5c01a83e9042a056c2b680b700ed02a60468013047a026c09e81cb0f2e08540ad819a810f003404381d10a9a0542043c54d0026082404685f92a1e4a141049225010d029e11e81a6811b004c0f285f9011a47fc3dd408d811a026e0e8800d02a1023600985f90412080c91280c523fe4af4043c1cd0302252200fc7a502bd006e20c808c8027017410491db001a07943cb81d1244a03142fd924d003e1fcc0c58087038a070c08986e500260bec05480a70d8606dc06f84590dce01240f6813d041608d40f0810d0212139c00d8651020d021e06285fb003e082492681d100ba1e5c098818b097e46fc2dd820f027a018e96d80c2803f082406285fb249a074402e8797003e04c48df820f2ab5007e10480c50bf64934101872703a201743cb801f00c610dc0439467072a00d472c81cd23c5018e0e881db0b72026c10a80c0803f031400681bf041217ec92682030e4a1c5c02e8797039a27440dc87ab041e043c03185b9221a066400f824a80c705440db400d83ca1e5c00691db0f76065410480c50e2e1c9c39280ff0bf610dc04380b5267e0174a96924d20c2541403191e3008e39640378049036e00d42ab83951742071c07e40ffa67e07943dd87250e4e1c5c0628209257a54b40de81c12066017488591db0f2e00d40078a031e6241847ff820101fe3a4a07ec4e701bf552431381eb03de37ea011c02301bd03be08789e080d301a402e40a381de) (ReplayFast.packedGroup 6 0x85c3ec80131252036a00fc00501161d14003805d001a03dc00b80030882000499981cd06ce02a404d808d016e0d4416a875f031a0244041815d0061007600283ad03a22f3402180128037001c02e800306ce047409583ad06a2041401e400f800e01741b38003082a103400d80fa801704640074007800a0074000822b000a002c0018007077a0ee400e8238800f0014003800d06ce00740e680230392072c112804b003e40aa011c00b000e0774a8783672356430200cc003073a000400c4007800a00740ee80030046001c114802f2559001e0028006804700140e6800d009601ca00ec005014e0072010c005039a0aeca6d8247006600ac010401d8bf600140058185003a16cc118401d801607740c292a72a1e000c1b3825d03aa4ab4087400b800a007400582c103ba0d9c0dc81b103ea008c017824303be043c0144023800a002c00e81b100aa06e428481d106ce109c28b802313c21014077400b800a00740018001001608ac00280790465002e00281dd039a06e401792eb01ba00b4015800500064ab40f3801d00020d9c113817f021e056c13a81e1046e003400580368053014406981d4803b001400e81dd000600041b38029039a06e401792eb01ba079c11392ad005a00ac0bf810f03c208dc006800b04f60212014c00300520072017c005039a1eaa014c31b0795008e00281de803b06dc0068075012606f40058072803318341ef400780020d9c113810e80070d9c01a83e90002000c003800503a2004c0e6823b0bf22a14032805d001a039403b804b01fe404c79c818700e1001e0028003037207341b3803507d2001c02e91e301f23962003c0050bf616940068039039a025c00181d100260d9c01a83e90346001c80a80090bd2468c04580df01c20072003c00503a2021c0094003800a00640038003037207441b380010046468c10f90c101c601ba011c005000e005c0028019000606e40e88367006a0fa40008227021e056c0778f731f4a3a4c239888f02da3cc200cc00503a2000400c822725b500660038023043600340018367006a0fa40e980190bf615ac0144019800a000c0038023043600340e8801306ce00d41f4802f000a073400485fb003200a2017ce37202a139c8054029800a074c0e88013008e03fc2be8e351e6e3ea44a98f74800f00140018023039a0d9c01a83e900ba02d4003945b0076074a003c0eb00b9000e002802303a206c40e68367006a0fa4000823b047a17e4069805d016a079c001823102fe0784014802f24ce001cae68edb00b100be006804b01cd00a611d800106ce57f4192802b00b5008e00281cd06ce00d41f480230476017401795fd014600a491d402f801a012c04f4023800a07341b3803507d2033c011805d24ce15dc0754023800a088c0e8800106ce089c01140258002089a011d2db03ae005c0874001800a03d41b38053004600043e2802503f607f404b8ad700d61adc0178bd9001a2f9403d8061179900be002802500a600043e281fd17ee03d404b864d1236238486b87d7126601fc93d842d12422f944cc810c804b0014000802300a61f14326800d17ca2b5c09483d480030014011805301ea19341b3811f028a0004012811d001a03c401c875d009e051c90488d5125a5934216801700ba059c3bd8183023600bc096404f800a009408e802306ce07ec0fe8061000a07f4096800d00720164297804f085a0744012811d00b2180407a811f00a6003401c85e901e21d7400086db0c9a0d9c009815111de26e4463834f11ca01dc31c877b04fe046a030c00501ae479c2d782190276023a027c00501ea047c0298025023a003401c85e901e21d7436d87b9126607f4096860100021e3caee896700ee41bc00a8150804b0014000805301ea047c36d8023028a19343b385ef004a0444490842d0f7224d48c988e52412246c0904025800a014c07a811f0bde000401181450c9a132c078873f004a051c0fe82690259009629884cb0bde1d9c36d878f0bfe482435988d5118224b43ed882f274e49ec164834d10110006078800501ea014c1b3802302b6009408e811f028a04ac00681110a62132c3b3810f00020d4436d878f0c9a1cfc06588f9028e23940fe891b025900960958351023e1b6c00680f1014200e439f875d007a21dc02e4023800a014c07a81e300060184095811f06a21b6c0068111004a047407880a10e7e1d7401e805d10ee10cc0cb8415004603a4164852f032207440ef8241044a040418380b90b5e02544c0804e807b03c43c78123075a231402c852f251e00f4096402581ea018408f8053001a04442f484cb000604ac326802500ba001400181df059e09a409695b501410186001805301ea1f145de80530f8a018448f88c120f6041c06180fb17b200345f285e92396469402e91a31799041e030891f125a249c47280530c9a246c93d8005085a1f1407d8bf7086201dc0ef862a80c31d1400a80130186036c03040c3883203ea03fc00500a61f143a2864d06ce07f407d8bf706a2006c3b2807f17b200345f285e901b6185c00991e700b101fe3b286010f1e246c47089090a620186006803880a703d41b3808b011a1d1409780e101360d44030808300fe041c00281fd016e0314054808b0f1a1934493892511ca4a3c48d8091001a03dc297805903a2014c0cc407f8152)) (q (ReplayFast.packedGroup 5 0x15f4009800d24d607340044017801e002c00980030d6a000400680a917ca2dd42f2857b0086463c3a08bef00b2231c139810b15ae005c5fb400f8016004c00186b5001a02f4000800f01522f645f28b7521a213245e68743137e01ec33b852f124e24945de80b10205003e07d800d001e00e4001873900261ad4006800121a202043d3891f1182002c00c807d2b96042200cc7c50005005e1658040801f000c3e2809080170004089800b001e2cfc5b580bf17b1003e0028001001a044c0638013010e032406280030f8a14c45a48b75000f10c4aee80068017001400680010226031c062801300061ad486880f300f6001e0e680d880070004078800321a2040400381130295001e000800321a200340a8808b0222001c02e80670bfa03ea003c0570001000e08e8005001a04440098001017a000c02e80e30142001c212826d131a023a003c00501c6028404581450016001c36d81cd023d002e2ff8601022e051a003c0050002038c07d82cb0d720284298808b00d21324078875d146e1f9c45888c7126a073422093a70f72025c03683f7025a242c3c084608007022c00681110002063c08980fa80030004066808880030014003800106ce000c113815a8007001c20a91f90005001e0028025000a001c00181d1002603d4005879b0cd20b64956801701fe06ac007802f0451003e00281a701da082a005c00506ce043c0e880070016003c50481b50026023c09d800d01fd003e002800b06ce043c00081d10026001c001822b037206c4077800f051e023c028813b031615b402c85dd01e1003e00281e700060d9c11c832f088200bc031400b800a03ec1b3810f01ea079c0018001047608f402e81b1011e08c4147800d04560cbc01c804b005e065c7be4007800a0004003805d002e0d9c00581df021e056c00a81b503ee003411d80ef1f5e3704117882510ca06c4010808f00be142401f816900323ff2005c0050002001c02e81e70052004c00b800326660734006801f0046006c0058927001e2db45f08bb7022a18047888227159d003e002801b000e017400b801d0186003a00ec005039a025a007c0050036003c0058927000e017400b8003000217a436d87c522fa03ec00e870f044e3c44566400f8e8a003c2bd401b800a001c02e8017039a0034088811f05aa006a011c005003e0004003805d03ce00a400980170006110499981cd001a231c3ec892900160444024811f025a08ac00d85e90a09002e002800700ba005c00683670e8a1ad4011800b0f4d00a6002821680471d1400780da803f0014003805d0006110406a801703ce00340008367011603dc070801f0e8a) (q (ReplayFast.packedGroup 3 0x2940d881b9039a0d544c680090156009c092813d017601141c9827102a21cf4127800f0b4a148c02685e90299003e00281cd002a004c00184150166026411f81468017000c4f58110800f001400184150002001c4c6800b04da023a005c0050002000c20a8007131a0d5400580af011d002e005809d002a4b6c00380050002000c20a898d03ce0cbc147808e8017005406040078002031408980a111c600140008113001a031c05680c50192028400a8013010e002c07e90d101e614bc00380768017005400986b50a6217948294003800a0744001400981561f52001c001001617f40068039000a000c00b8739001e) (ReplayFast.packedGroup 1 0x40028007000610541124001801a001400184150002004406880a500121f140504009800a00540098003082a0004008800b0992)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33841 : (runProg 6 (evenMask 217) (s33841,get4 s33841 0) p33841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h87 h96 h104 h110 h111 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33841 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,Z7695,(R u1 Z5 1)⟩,⟨Z723,Z4606,Z723,Z723⟩,⟨Z1472,(R (R Z5649 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6728 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z167 68),Z3635,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z938 u23 23),Z5010,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1764,Z5834,Z1764,Z1764⟩,⟨(R u53 Z2727 53),(R Z6942 u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1119,(R (R Z5341 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z1998 u40 40),Z6138,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2904 104),Z7179,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4426 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1322,Z5531,Z1322,Z1322⟩,⟨Z2196,Z6414,Z2196,Z2196⟩,⟨(R u64 Z3064 64),(R Z7367 u111 111),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3469,Z7749,(R u65 Z24 65)⟩,⟨(R Z754 u111 111),Z4648,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u78 Z1534 78),(R Z5699 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2602,Z6791,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3684,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z976 4),(R Z5048 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z5871,Z1817,Z1817⟩,⟨(R u117 Z2750 117),(R Z7006 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1167 87),Z5403,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6206,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u121 Z2935 121),(R Z7212 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1347,(R (R Z5588 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2240 u111 111),Z6498,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u64 Z3171 64),(R Z7431 u111 111),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,(R Z7824 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),(R Z4724 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1596 87),Z5730,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2648,Z6876,Z2648,Z2648⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨(R u68 Z1013 68),Z5111,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5998,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2783 117),(R Z7079 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,⟨(R u87 Z1211 87),(R (R Z5435 u32 32) u96 96),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u121 Z2121 121),Z6286,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R Z7254 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4509,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1379,(R (R Z5607 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2302,(R Z6556 u110 110),Z2302,Z2302⟩,⟨(R (R Z3261 u111 111) u128 128),Z7466,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3581,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z891,(R (R Z4980 u32 32) u96 96),Z891,Z891⟩,⟨Z1726,(R Z5783 u124 124),Z1726,Z1726⟩,⟨Z2691,(R Z6913 u110 110),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z335 4),Z3786,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1076,Z5147,Z1076,Z1076⟩,⟨Z1919,Z6070,Z1919,Z1919⟩,⟨(R u117 Z2835 117),Z7126,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z541,(R (R Z4262 u32 32) u96 96),Z541,Z541⟩,⟨(R u121 Z1277 121),(R Z5507 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2162,Z6342,Z2162,Z2162⟩,⟨(R u57 Z3002 57),Z7298,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z707,Z4550,Z707,Z707⟩,⟨(R Z1420 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6622,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3353,(R (R Z7561 u110 110) u111 111),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z7708 u110 110),(R u1 Z9 1)⟩,⟨Z732,Z4614,Z732,Z732⟩,⟨Z1485,(R Z5660 u124 124),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6745 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3642,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z943 u23 23),Z5023,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨(R u53 Z2732 53),Z6957,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3835,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1125,(R (R Z5346 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u104 Z2007 104),(R Z6158 u111 111),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2919 57),Z7186,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4434 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1328,Z5547,Z1328,Z1328⟩,⟨Z2210,(R Z6434 u110 110),Z2210,Z2210⟩,⟨Z3072,(R (R Z7392 u110 110) u111 111),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3473,Z7761,(R u65 Z28 65)⟩,⟨Z758,(R Z4684 u124 124),Z758,Z758⟩,⟨(R u78 Z1546 78),Z5704,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2608,Z6816,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),Z3712,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z984 4),(R (R Z5075 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R (R Z7031 u110 110) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z456,Z3878,Z456,Z456⟩,⟨(R u87 Z1175 87),Z5408,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u104 Z2079 104),Z6225,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2939 121),Z7231,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4464 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1359,(R (R Z5593 u32 32) u96 96),Z1359,Z1359⟩,⟨(R Z2264 u48 48),(R Z6519 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7440 u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,(R Z7844 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z4908 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1602 u96 96),Z5741,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2662,Z6887,Z2662,Z2662⟩⟩,⟨⟨(R Z304 u23 23),Z3739,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1023,(R (R Z5116 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R Z6018 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z7095,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z517,(R Z4112 u124 124),Z517,Z517⟩,⟨Z1224,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6305,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),Z7267,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4514,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1387,(R (R Z5612 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2320,Z6562,Z2320,Z2320⟩,⟨(R u64 Z3269 64),Z7481,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3586,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z897,(R (R Z4985 u32 32) u96 96),Z897,Z897⟩,⟨Z1736,(R Z5787 u124 124),Z1736,Z1736⟩,⟨Z2704,Z6921,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z346 4),Z3793,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1090,Z5170,Z1090,Z1090⟩,⟨(R Z1945 u40 40),(R Z6090 u111 111),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7135,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z546,Z4310,Z546,Z546⟩,⟨Z1299,(R (R Z5511 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2176,Z6362,Z2176,Z2176⟩,⟨(R u57 Z3012 57),Z7305,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z711,Z4558,Z711,Z711⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5631 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2415,Z6646,Z2415,Z2415⟩,⟨Z3372,Z7576,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,(R Z7723 u110 110),(R u1 Z14 1)⟩,⟨Z737,Z4626,Z737,Z737⟩,⟨Z1498,Z5667,Z1498,Z1498⟩,⟨Z2573,Z6753,Z2573,Z2573⟩⟩,⟨⟨Z175,Z3649,Z175,Z175⟩,⟨Z952,Z5030,Z952,Z952⟩,⟨Z1799,(R Z5861 u124 124),Z1799,Z1799⟩,⟨(R u117 Z2738 117),Z6980,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3841,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1157 87),(R (R Z5350 u32 32) u96 96),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2029 u111 111),Z6174,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2927 57),Z7192,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4446 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1335,Z5560,Z1335,Z1335⟩,⟨Z2224,Z6462,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7406,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7773 u111 111),(R u65 Z32 65)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4696,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1566,Z5719,Z1566,Z1566⟩,⟨Z2620,(R Z6826 u111 111),Z2620,Z2620⟩⟩,⟨⟨(R Z250 u14 14),Z3721,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u4 Z990 4),Z5082,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z5970,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),Z7041,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3882,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1179 87),Z5414,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 Z2095 57),Z6238,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z7238,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z637,(R (R Z4468 u32 32) u96 96),Z637,Z637⟩,⟨Z1367,(R (R Z5597 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2272,Z6533,Z2272,Z2272⟩,⟨(R Z3209 u110 110),(R Z7450 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z869,Z4950,Z869,Z869⟩,⟨(R u65 Z1694 65),Z5755,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6899,Z2668,Z2668⟩⟩,⟨⟨(R u87 Z315 87),Z3756,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u117 Z1056 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),Z6038,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z7111,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,⟨(R u57 Z1242 57),Z5453,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2147,Z6314,Z2147,Z2147⟩,⟨(R u121 Z2979 121),(R Z7283 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4524,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1391,(R (R Z5616 u32 32) u96 96),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6586 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3321,Z7501,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z905,(R (R Z4989 u32 32) u96 96),Z905,Z905⟩,⟨Z1746,Z5802,Z1746,Z1746⟩,⟨Z2715,(R Z6929 u111 111),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z366 68),Z3799,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1101,(R Z5190 u124 124),Z1101,Z1101⟩,⟨(R u104 Z1954 104),Z6114,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2859,Z7156,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z555 4),(R Z4360 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,(R (R Z5516 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2183 u110 110),Z6382,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3036 121),Z7341,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z715,Z4586,Z715,Z715⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5641 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2419,Z6682,Z2419,Z2419⟩,⟨Z3378,(R Z7640 u111 111),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R Z7730 u111 111),(R u1 Z18 1)⟩,⟨Z745,(R Z4640 u124 124),Z745,Z745⟩,⟨Z1507,Z5678,Z1507,Z1507⟩,⟨Z2585,Z6782,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3675,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z961 87),Z5042,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1813,(R Z5866 u124 124),Z1813,Z1813⟩,⟨(R u117 Z2744 117),Z6990,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1162 87),(R Z5379 u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6189,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u121 Z2931 121),Z7197,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,(R (R Z4454 u32 32) u96 96),Z618,Z618⟩,⟨Z1339,Z5582,Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R Z6482 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7421,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R Z7808 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u78 Z786 78),Z4714,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1591,Z5723,Z1591,Z1591⟩,⟨Z2635,Z6837,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z262 78),Z3727,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1006 68),Z5100,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5986,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2763 53),Z7066,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3886,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1198,(R (R Z5431 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z6262,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),(R Z7245 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z641,Z4482,Z641,Z641⟩,⟨Z1373,(R (R Z5602 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u112 Z2281 112),Z6542,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3237,(R Z7458 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3574,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z887,(R (R Z4966 u32 32) u96 96),Z887,Z887⟩,⟨Z1706,(R Z5776 u124 124),Z1706,Z1706⟩,⟨Z2678,Z6906,Z2678,Z2678⟩⟩,⟨⟨(R u87 Z323 87),Z3778,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5125 u32 32) u96 96),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1911 117),Z6054,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),Z7116,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z532,Z4154,Z532,Z532⟩,⟨(R u121 Z1270 121),Z5494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,(R Z6334 u110 110),Z2157,Z2157⟩,⟨(R Z2998 u124 124),(R Z7288 u110 110),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4542 u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1398,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1398,Z1398⟩,⟨Z2354,Z6602,Z2354,Z2354⟩,⟨Z3337,Z7520,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3613,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z914,(R Z4999 u124 124),Z914,Z914⟩,⟨Z1760,Z5816,Z1760,Z1760⟩,⟨(R u53 Z2722 53),Z6936,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3805,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1114,Z5319,Z1114,Z1114⟩,⟨(R u104 Z1966 104),Z6125,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2882 u40 40),(R Z7170 u111 111),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u4 Z563 4),Z4418,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1316,(R (R Z5520 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2187 u110 110),Z6402,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3040 121),Z7351,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z719,Z4598,Z719,Z719⟩,⟨Z1464,(R (R Z5645 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6713,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3385,(R Z7685 u111 111),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R Z7702 u111 111),(R u1 Z6 1)⟩,⟨Z724,Z4608,Z724,Z724⟩,⟨Z1473,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6731,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3637,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z940 u23 23),Z5011,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1765,(R Z5836 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z6943 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1122,(R (R Z5342 u32 32) u96 96),Z1122,Z1122⟩,⟨(R Z2001 u40 40),Z6142,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2907 u128 128),Z7180,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4428 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1325,Z5536,Z1325,Z1325⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u64 Z3069 64),Z7368,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,(R Z7751 u111 111),(R u65 Z25 65)⟩,⟨(R Z755 u111 111),Z4674,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u78 Z1536 78),Z5701,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2605,Z6795,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z213 65),Z3686,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z978 4),Z5049,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5872 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z7007,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,Z3875,Z436,Z436⟩,⟨(R u87 Z1169 87),Z5404,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6214,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u121 Z2936 121),Z7213,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4461 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1348,(R (R Z5589 u32 32) u96 96),Z1348,Z1348⟩,⟨(R Z2241 u111 111),Z6502,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u64 Z3172 64),Z7432,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,(R (R Z7827 u110 110) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z833,(R Z4726 u124 124),Z833,Z833⟩,⟨(R u87 Z1597 87),Z5731,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2649,Z6884,Z2649,Z2649⟩⟩,⟨⟨Z281,Z3735,Z281,Z281⟩,⟨(R u68 Z1015 68),(R Z5112 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z6002,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),Z7080,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,⟨(R u87 Z1212 87),(R (R Z5437 u32 32) u96 96),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),Z7255,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4510,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1381,(R (R Z5608 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2316,(R Z6557 u111 111),Z2316,Z2316⟩,⟨(R Z3263 u111 111),Z7469,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3582,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z892,(R (R Z4981 u32 32) u96 96),Z892,Z892⟩,⟨Z1729,Z5784,Z1729,Z1729⟩,⟨Z2692,(R Z6914 u111 111),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1084,Z5161,Z1084,Z1084⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7129,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z543,(R (R Z4264 u32 32) u96 96),Z543,Z543⟩,⟨(R u121 Z1279 121),Z5508,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z6350,Z2164,Z2164⟩,⟨(R u57 Z3003 57),Z7299,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z708,Z4552,Z708,Z708⟩,⟨Z1422,(R (R Z5628 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2412,Z6634,Z2412,Z2412⟩,⟨Z3355,(R Z7562 u110 110),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3420,(R Z7709 u111 111),(R u1 Z11 1)⟩,⟨Z733,Z4616,Z733,Z733⟩,⟨Z1495,Z5662,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6746,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3644,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z944 87),Z5025,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1789,Z5858,Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z6969,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3837,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1126,(R (R Z5347 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 Z2009 104),Z6162,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u57 Z2920 57),Z7188,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4436 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1329,Z5550,Z1329,Z1329⟩,⟨Z2212,(R Z6438 u111 111),Z2212,Z2212⟩,⟨Z3076,(R Z7395 u111 111),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3475,(R (R Z7763 u110 110) u111 111),(R u65 Z29 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z4688,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1548 u96 96),(R Z5705 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2609,Z6818,Z2609,Z2609⟩⟩,⟨⟨Z225,Z3713,Z225,Z225⟩,⟨(R u4 Z986 4),Z5076,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5958,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R Z7034 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3879,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1176 87),(R Z5409 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7233,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4465 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1363,(R (R Z5594 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2267 u48 48),(R Z6522 u111 111),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3206 u128 128),(R Z7441 u111 111),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,(R Z7846 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z849 65),Z4917,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5751 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6889,Z2665,Z2665⟩⟩,⟨⟨(R Z306 u23 23),Z3741,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u53 Z1032 53),(R (R Z5117 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z6022,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),Z7105,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,⟨(R Z1234 u96 96),(R (R Z5441 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2131,Z6306,Z2131,Z2131⟩,⟨(R u57 Z2956 57),(R Z7269 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4518,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1388,(R (R Z5613 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2321,Z6570,Z2321,Z2321⟩,⟨(R u64 Z3275 64),(R (R Z7483 u110 110) u111 111),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3587,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z899,(R (R Z4986 u32 32) u96 96),Z899,Z899⟩,⟨Z1738,(R Z5793 u124 124),Z1738,Z1738⟩,⟨Z2705,Z6923,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z351 4),Z3794,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1093,Z5185,Z1093,Z1093⟩,⟨(R Z1948 u40 40),Z6094,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2846 117),(R Z7142 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4314,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,(R (R Z5512 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2177,Z6366,Z2177,Z2177⟩,⟨(R u57 Z3013 57),Z7318,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z712,Z4568,Z712,Z712⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5638 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2416,(R Z6674 u110 110),Z2416,Z2416⟩,⟨Z3373,(R Z7585 u111 111),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R Z7724 u111 111),(R u1 Z15 1)⟩,⟨Z739,Z4630,Z739,Z739⟩,⟨Z1499,(R Z5669 u124 124),Z1499,Z1499⟩,⟨Z2576,(R Z6761 u111 111),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z176 1),Z3651,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z954 87),(R Z5033 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1803,Z5862,Z1803,Z1803⟩,⟨(R u117 Z2740 117),Z6982,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1158 87),(R (R Z5351 u32 32) u96 96),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6178,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u57 Z2928 57),Z7193,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,(R (R Z4448 u32 32) u96 96),Z599,Z599⟩,⟨Z1336,Z5562,Z1336,Z1336⟩,⟨Z2225,Z6466,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7408 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z7774,(R u65 Z33 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z4700 u124 124),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1569,Z5720,Z1569,Z1569⟩,⟨Z2622,Z6827,Z2622,Z2622⟩⟩,⟨⟨Z251,Z3722,Z251,Z251⟩,⟨(R u68 Z999 68),Z5083,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5974,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2760 53),Z7048,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3883,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1180 87),(R (R Z5418 u32 32) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2097 57),Z6242,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2944 121),Z7239,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z638,Z4470,Z638,Z638⟩,⟨Z1368,(R (R Z5598 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u112 Z2273 112),Z6537,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,Z7451,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z875,(R (R Z4953 u32 32) u96 96),Z875,Z875⟩,⟨(R u65 Z1698 65),Z5762,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z6901,Z2669,Z2669⟩⟩,⟨⟨(R u87 Z317 87),Z3763,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u117 Z1058 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),Z6042,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),Z7113,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z526,Z4128,Z526,Z526⟩,⟨(R u57 Z1248 57),Z5469,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2149,Z6318,Z2149,Z2149⟩,⟨(R u121 Z2980 121),(R Z7284 u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4530,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1392,(R (R Z5617 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2346 u110 110),(R Z6589 u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3323,(R Z7509 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z908,(R (R Z4990 u32 32) u96 96),Z908,Z908⟩,⟨Z1749,Z5803,Z1749,Z1749⟩,⟨(R Z2716 u124 124),Z6932,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3800,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1103,(R Z5191 u124 124),Z1103,Z1103⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨Z2866,Z7165,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4372 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,(R (R Z5517 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2184 u110 110),(R Z6386 u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z3037 121),Z7343,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z716,Z4588,Z716,Z716⟩,⟨Z1447,(R (R Z5642 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2420,(R (R Z6690 u110 110) u111 111),Z2420,Z2420⟩,⟨Z3380,Z7641,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,Z7743,(R u65 Z20 65)⟩,⟨Z748,Z4642,Z748,Z748⟩,⟨Z1509,Z5686,Z1509,Z1509⟩,⟨Z2598,Z6786,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z206 65),Z3677,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z967,Z5043,Z967,Z967⟩,⟨Z1814,(R Z5867 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R Z6998 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1163 87),Z5380,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6193,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u121 Z2932 121),(R Z7198 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z619,(R (R Z4455 u32 32) u96 96),Z619,Z619⟩,⟨Z1340,Z5583,Z1340,Z1340⟩,⟨(R Z2237 u111 111),Z6486,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7423,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,Z7810,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4718,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u87 Z1593 87),Z5724,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2639,(R Z6845 u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z263 78),Z3729,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u68 Z1008 68),Z5101,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z5989,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),Z7068,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z479 78),Z4066,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5432 u32 32) u96 96),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2115 121),Z6266,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2948 57),Z7246,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,Z4496,Z651,Z651⟩,⟨Z1374,(R (R Z5604 u32 32) u96 96),Z1374,Z1374⟩,⟨(R Z2292 u124 124),Z6549,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7459,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3575,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z888,Z4975,Z888,Z888⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨Z2680,Z6907,Z2680,Z2680⟩⟩,⟨⟨(R u87 Z327 87),Z3780,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5126 u32 32) u96 96),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1913 117),Z6058,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),Z7120,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,⟨(R u121 Z1271 121),(R Z5496 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2158,(R Z6338 u111 111),Z2158,Z2158⟩,⟨Z2999,(R Z7290 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4544 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1415 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2356,Z6610,Z2356,Z2356⟩,⟨Z3341,(R Z7528 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3620,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z915,Z5000,Z915,Z915⟩,⟨Z1761,Z5823,Z1761,Z1761⟩,⟨(R u53 Z2724 53),Z6937,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3806,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1115,(R (R Z5327 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z1975 u110 110),Z6126,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u104 Z2895 104),Z7173,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u4 Z564 4),Z4420,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1317,Z5528,Z1317,Z1317⟩,⟨(R Z2188 u110 110),Z6406,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3041 121),(R Z7358 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z720,Z4600,Z720,Z720⟩,⟨Z1469,(R (R Z5646 u32 32) u96 96),Z1469,Z1469⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z6714,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩,⟨Z3386,Z7692,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,Z7703,(R u1 Z7 1)⟩,⟨Z725,(R Z4609 u124 124),Z725,Z725⟩,⟨Z1476,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6733,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3639,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z941,Z5012,Z941,Z941⟩,⟨Z1782,Z5837,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6944,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,(R (R Z5343 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2003,Z6150,Z2003,Z2003⟩,⟨(R u57 Z2917 57),(R Z7184 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4430 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1326,Z5538,Z1326,Z1326⟩,⟨Z2202,Z6422,Z2202,Z2202⟩,⟨(R u64 Z3070 64),(R Z7374 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,(R Z7759 u110 110),(R u65 Z26 65)⟩,⟨(R Z756 u111 111),Z4676,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u78 Z1543 78),(R Z5702 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2606,(R Z6803 u111 111),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z214 65),Z3707,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z980 4),Z5053,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z5914,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),(R Z7013 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,⟨(R u87 Z1172 87),(R Z5405 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6218 u110 110),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u121 Z2937 121),Z7225,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4462 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1349,(R (R Z5590 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2242,(R Z6517 u110 110),Z2242,Z2242⟩,⟨(R u64 Z3174 64),Z7434,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,(R Z7828 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z840 65),(R Z4728 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,Z5738,Z1598,Z1598⟩,⟨Z2660,Z6885,Z2660,Z2660⟩⟩,⟨⟨(R Z302 u23 23),Z3737,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u68 Z1016 68),Z5114,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u117 Z2785 117),Z7083,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z514,Z4092,Z514,Z514⟩,⟨(R u87 Z1215 87),(R (R Z5438 u32 32) u96 96),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7261 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4511,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1384,(R (R Z5609 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2318,(R Z6558 u111 111),Z2318,Z2318⟩,⟨(R u64 Z3265 64),Z7472,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3583,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z894,(R (R Z4982 u32 32) u96 96),Z894,Z894⟩,⟨Z1734,Z5785,Z1734,Z1734⟩,⟨Z2693,Z6915,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z340 4),Z3789,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1087,Z5163,Z1087,Z1087⟩,⟨Z1931,Z6082,Z1931,Z1931⟩,⟨(R u117 Z2843 117),Z7132,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z544,Z4278,Z544,Z544⟩,⟨(R u121 Z1280 121),(R (R Z5509 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,Z6358,Z2166,Z2166⟩,⟨(R u57 Z3010 57),(R Z7303 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z709,Z4554,Z709,Z709⟩,⟨Z1423,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1423,Z1423⟩,⟨Z2413,(R Z6638 u110 110),Z2413,Z2413⟩,⟨Z3357,(R Z7564 u111 111),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z7710,(R u1 Z12 1)⟩,⟨Z734,Z4618,Z734,Z734⟩,⟨Z1496,Z5663,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6749,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3645,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z945,Z5027,Z945,Z945⟩,⟨Z1790,Z5859,Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z6977,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3839,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1127,(R (R Z5348 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 Z2010 104),Z6164,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u57 Z2922 57),Z7190,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4438 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1330,Z5555,Z1330,Z1330⟩,⟨Z2215,Z6442,Z2215,Z2215⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7398,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3477,(R Z7766 u111 111),(R u65 Z30 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4690,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1553,(R Z5706 u124 124),Z1553,Z1553⟩,⟨Z2610,Z6822,Z2610,Z2610⟩⟩,⟨⟨Z228,Z3718,Z228,Z228⟩,⟨(R u4 Z987 4),Z5078,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5962,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),Z7037,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3880,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1177 87),Z5410,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u57 Z2086 57),Z6227,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),(R Z7235 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4466 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1364,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1364,Z1364⟩,⟨(R Z2268 u48 48),Z6526,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7442,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,(R (R Z7849 u110 110) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,(R (R Z4939 u32 32) u96 96),Z859,Z859⟩,⟨(R u65 Z1689 65),Z5752,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6896,Z2666,Z2666⟩⟩,⟨⟨(R Z307 u23 23),Z3749,(R Z307 u23 23),(R Z307 u23 23)⟩,⟨(R u53 Z1043 53),(R (R Z5118 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1891 53),Z6030,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2789 117),Z7107,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,⟨Z1235,(R (R Z5442 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2136,Z6309,Z2136,Z2136⟩,⟨(R u121 Z2977 121),(R Z7274 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4520,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1389,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u111 111),Z6574,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3317,(R Z7484 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3589,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z901,(R (R Z4987 u32 32) u96 96),Z901,Z901⟩,⟨Z1743,Z5794,Z1743,Z1743⟩,⟨(R Z2713 u124 124),Z6924,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3795,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1098,Z5186,Z1098,Z1098⟩,⟨Z1949,Z6102,Z1949,Z1949⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7143,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4318 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R (R Z5513 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2178,Z6370,Z2178,Z2178⟩,⟨(R u57 Z3014 57),Z7330,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z713,Z4572,Z713,Z713⟩,⟨(R Z1444 u124 124),(R (R Z5639 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2417,(R Z6678 u111 111),Z2417,Z2417⟩,⟨Z3375,Z7586,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3428,(R (R Z7727 u110 110) u111 111),(R u1 Z16 1)⟩,⟨Z742,Z4634,Z742,Z742⟩,⟨Z1500,Z5671,Z1500,Z1500⟩,⟨Z2581,Z6762,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z180 1),Z3671,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z956 87),Z5034,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1805,Z5864,Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z6988 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1160 87),Z5362,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u104 Z2059 104),Z6182,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2929 57),Z7194,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z614,(R (R Z4449 u32 32) u96 96),Z614,Z614⟩,⟨Z1337,Z5572,Z1337,Z1337⟩,⟨Z2230,Z6474,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7409,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z7791 u110 110) u111 111),(R u65 Z34 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4704,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1572,Z5721,Z1572,Z1572⟩,⟨Z2623,(R Z6835 u110 110),Z2623,Z2623⟩⟩,⟨⟨(R Z253 u14 14),Z3725,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u68 Z1002 68),Z5087,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5978,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z7050 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3884,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1181 87),Z5423,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2100 57),Z6246,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),Z7241,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z639,Z4478,Z639,Z639⟩,⟨Z1370,(R (R Z5599 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u112 Z2275 112),Z6538,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u64 Z3221 64),Z7453,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z882,Z4960,Z882,Z882⟩,⟨(R u65 Z1700 65),Z5774,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z6902,Z2671,Z2671⟩⟩,⟨⟨(R u87 Z321 87),Z3775,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u117 Z1059 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),Z6046,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R Z7114 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z529,(R (R Z4138 u32 32) u96 96),Z529,Z529⟩,⟨(R u121 Z1265 121),Z5472,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6322,Z2151,Z2151⟩,⟨(R u121 Z2981 121),Z7285,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4534,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1393,(R (R Z5619 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2347 u111 111),(R Z6590 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3325,Z7514,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3595,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z911,Z4993,Z911,Z911⟩,⟨Z1752,(R Z5804 u124 124),Z1752,Z1752⟩,⟨(R Z2717 u124 124),Z6934,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3801,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1110,Z5192,Z1110,Z1110⟩,⟨(R u104 Z1962 104),Z6122,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u64 Z2868 64),(R (R Z7167 u110 110) u111 111),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4386,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1313,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1313,Z1313⟩,⟨(R Z2185 u110 110),(R Z6390 u111 111),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3038 121),(R Z7349 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z717,Z4590,Z717,Z717⟩,⟨Z1450,(R (R Z5643 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2421,(R Z6694 u110 110),Z2421,Z2421⟩,⟨Z3382,(R Z7649 u111 111),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R Z7744 u110 110),(R u65 Z21 65)⟩,⟨Z752,Z4644,Z752,Z752⟩,⟨Z1518,Z5696,Z1518,Z1518⟩,⟨Z2599,Z6788,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z207 65),Z3680,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z970,(R Z5044 u124 124),Z970,Z970⟩,⟨Z1815,Z5868,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z7001,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1164 87),Z5381,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u104 Z2066 104),Z6194,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u121 Z2933 121),(R Z7199 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4456 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1341,(R Z5584 u124 124),Z1341,Z1341⟩,⟨(R Z2238 u111 111),Z6493,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3158,Z7425,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,(R (R Z7812 u110 110) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4720,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u87 Z1594 87),Z5727,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2645,Z6854,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z268 78),Z3730,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1010 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z5990,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),Z7070,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4070 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5433 u32 32) u96 96),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u121 Z2117 121),(R Z6278 u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2949 57),Z7250,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4504 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1375,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1375,Z1375⟩,⟨Z2295,Z6550,Z2295,Z2295⟩,⟨(R Z3259 u128 128),Z7461,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3578,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z889,(R Z4976 u124 124),Z889,Z889⟩,⟨Z1720,Z5779,Z1720,Z1720⟩,⟨Z2689,Z6908,Z2689,Z2689⟩⟩,⟨⟨Z329,Z3782,Z329,Z329⟩,⟨(R u117 Z1067 117),Z5137,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z6061,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),Z7123,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z538,(R Z4180 u124 124),Z538,Z538⟩,⟨(R u121 Z1274 121),(R Z5500 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2159,(R Z6340 u111 111),Z2159,Z2159⟩,⟨(R u57 Z3000 57),Z7295,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z705,Z4546,Z705,Z705⟩,⟨Z1418,(R (R Z5624 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2365,(R Z6614 u110 110),Z2365,Z2365⟩,⟨Z3351,Z7537,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3632,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z916,Z5001,Z916,Z916⟩,⟨Z1762,(R Z5829 u124 124),Z1762,Z1762⟩,⟨(R u53 Z2725 53),Z6938,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3808,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1116,Z5332,Z1116,Z1116⟩,⟨Z1977,Z6129,Z1977,Z1977⟩,⟨(R u104 Z2897 104),Z7176,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4422 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1319,(R Z5529 u124 124),Z1319,Z1319⟩,⟨Z2189,Z6409,Z2189,Z2189⟩,⟨Z3060,(R Z7359 u111 111),Z3060,Z3060⟩⟩,⟨⟨Z721,Z4602,Z721,Z721⟩,⟨Z1470,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1470,Z1470⟩,⟨Z2507,Z6716,Z2507,Z2507⟩,⟨Z3388,(R Z7693 u110 110),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7707,(R u1 Z8 1)⟩,⟨Z728,(R Z4610 u124 124),Z728,Z728⟩,⟨Z1479,(R (R Z5652 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6736,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3641,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z942 u23 23),Z5013,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1787,(R Z5854 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z6956 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1124,(R (R Z5344 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u104 Z2004 104),(R Z6154 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2918 57),(R Z7185 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4432 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1327,Z5540,Z1327,Z1327⟩,⟨Z2207,Z6430,Z2207,Z2207⟩,⟨(R u64 Z3071 64),(R Z7389 u111 111),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,(R Z7760 u111 111),(R u65 Z27 65)⟩,⟨(R Z757 u111 111),Z4680,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u78 Z1545 78),Z5703,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2607,Z6804,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),Z3710,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z982 4),Z5056,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5923,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z7028 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z450,Z3877,Z450,Z450⟩,⟨(R u87 Z1174 87),Z5407,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6222 u111 111),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u121 Z2938 121),Z7227,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4463 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1358,(R (R Z5592 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2245,(R Z6518 u110 110),Z2245,Z2245⟩,⟨Z3183,Z7435,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R (R Z7843 u110 110) u111 111),Z88⟩,⟨(R u65 Z843 65),Z4730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u87 Z1599 87),(R Z5740 u124 124),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2661,Z6886,Z2661,Z2661⟩⟩,⟨⟨Z303,Z3738,Z303,Z303⟩,⟨Z1018,(R (R Z5115 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u53 Z1874 53),(R Z6014 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z7093,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z515,Z4108,Z515,Z515⟩,⟨(R u87 Z1218 87),(R (R Z5439 u32 32) u96 96),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u121 Z2126 121),Z6302,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R Z7262 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4512,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1386,(R (R Z5611 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2319,Z6561,Z2319,Z2319⟩,⟨(R u64 Z3266 64),(R Z7480 u111 111),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3585,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z895,(R (R Z4983 u32 32) u96 96),Z895,Z895⟩,⟨Z1735,(R Z5786 u124 124),Z1735,Z1735⟩,⟨Z2699,Z6917,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z345 4),Z3791,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1088,Z5168,Z1088,Z1088⟩,⟨Z1942,(R Z6086 u110 110),Z1942,Z1942⟩,⟨(R u117 Z2844 117),(R Z7133 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z545,Z4290,Z545,Z545⟩,⟨Z1288,(R (R Z5510 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2171,Z6361,Z2171,Z2171⟩,⟨(R u57 Z3011 57),(R Z7304 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z710,Z4556,Z710,Z710⟩,⟨(R Z1441 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2414,(R Z6642 u111 111),Z2414,Z2414⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,(R Z7715 u111 111),(R u1 Z13 1)⟩,⟨Z736,Z4620,Z736,Z736⟩,⟨Z1497,Z5666,Z1497,Z1497⟩,⟨Z2560,Z6752,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z174 68),Z3647,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z948 87),Z5028,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1791,(R Z5860 u124 124),Z1791,Z1791⟩,⟨(R u117 Z2737 117),(R Z6979 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3840,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1128,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1128,Z1128⟩,⟨(R u104 Z2013 104),Z6170,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2926 57),Z7191,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4440 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1331,Z5557,Z1331,Z1331⟩,⟨Z2219,Z6453,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7399,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3481,Z7769,(R u65 Z31 65)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z4692,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1565,Z5707,Z1565,Z1565⟩,⟨Z2611,Z6824,Z2611,Z2611⟩⟩,⟨⟨(R Z249 u14 14),Z3719,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z989 4),Z5080,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5966,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),Z7038,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z464,Z3881,Z464,Z464⟩,⟨(R u87 Z1178 87),(R Z5412 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u57 Z2089 57),Z6234,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),Z7236,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4467 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1365,(R (R Z5596 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u112 Z2269 112),Z6528,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7449 u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3548,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,Z4948,Z864,Z864⟩,⟨(R u65 Z1692 65),Z5753,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z6898 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z310 87),Z3753,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5119 u32 32) u96 96),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1900 117),Z6034,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2805,Z7110,Z2805,Z2805⟩⟩,⟨⟨Z523,Z4120,Z523,Z523⟩,⟨(R u57 Z1239 57),Z5450,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2143,Z6310,Z2143,Z2143⟩,⟨(R u121 Z2978 121),(R Z7275 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4522,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1390,(R (R Z5615 u32 32) u96 96),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u111 111),Z6582,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3319,(R Z7486 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z903,(R (R (R Z4988 u32 32) u96 96) u124 124),Z903,Z903⟩,⟨Z1744,Z5795,Z1744,Z1744⟩,⟨(R Z2714 u124 124),(R Z6928 u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3797,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1099,Z5189,Z1099,Z1099⟩,⟨(R u104 Z1951 104),Z6110,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7149 u111 111),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4336,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,(R (R Z5515 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2182,Z6374,Z2182,Z2182⟩,⟨(R u57 Z3015 57),(R Z7340 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z714,(R Z4580 u124 124),Z714,Z714⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5640 u32 32) u96 96) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2418,Z6681,Z2418,Z2418⟩,⟨Z3376,Z7625,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3430,(R Z7728 u110 110),(R u1 Z17 1)⟩,⟨Z743,Z4636,Z743,Z743⟩,⟨Z1505,Z5675,Z1505,Z1505⟩,⟨Z2582,Z6781,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z186 1),Z3674,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z958,Z5035,Z958,Z958⟩,⟨Z1808,Z5865,Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R Z6989 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3860,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1161 87),Z5376,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6186,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u121 Z2930 121),Z7195,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z615,(R (R Z4452 u32 32) u96 96),Z615,Z615⟩,⟨Z1338,Z5573,Z1338,Z1338⟩,⟨Z2235,(R Z6478 u110 110),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7411,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,Z7801,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z785 78),Z4706,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u87 Z1590 87),(R Z5722 u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2634,(R Z6836 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R Z254 u14 14),Z3726,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u68 Z1004 68),(R (R Z5089 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z5982,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z7051,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z473 78),Z3885,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1182,(R Z5428 u124 124),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6253,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2946,(R Z7244 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z640,Z4480,Z640,Z640⟩,⟨Z1372,(R (R Z5600 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u112 Z2279 112),Z6541,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3228,(R Z7457 u110 110),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z885,(R Z4963 u124 124),Z885,Z885⟩,⟨(R u65 Z1703 65),Z5775,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z6905,Z2677,Z2677⟩⟩,⟨⟨Z322,Z3776,Z322,Z322⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1909 117),Z6050,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R Z7115 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z531,(R (R Z4140 u32 32) u96 96),Z531,Z531⟩,⟨(R u121 Z1268 121),Z5484,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,Z6330,Z2154,Z2154⟩,⟨(R u121 Z2982 121),(R (R Z7287 u110 110) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4538,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1394,(R (R Z5621 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2353,Z6594,Z2353,Z2353⟩,⟨Z3331,(R Z7518 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3596,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z913,Z4994,Z913,Z913⟩,⟨Z1755,(R Z5815 u124 124),Z1755,Z1755⟩,⟨(R Z2718 u124 124),Z6935,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3803,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1113,(R (R Z5314 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1963 104),Z6124,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u64 Z2877 64),(R Z7168 u110 110),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4388,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1315,(R (R Z5519 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2186,Z6394,Z2186,Z2186⟩,⟨(R u121 Z3039 121),(R Z7350 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z718,Z4592,Z718,Z718⟩,⟨Z1459,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1459,Z1459⟩,⟨(R Z2426 u48 48),(R Z6702 u111 111),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3384,(R Z7670 u111 111),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7745 u111 111),(R u65 Z23 65)⟩,⟨(R Z753 u111 111),Z4646,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u78 Z1532 78),Z5698,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2601,(R Z6790 u111 111),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z208 65),Z3683,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z973 4),Z5045,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R Z5869 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2748 117),(R Z7005 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1165 87),Z5386,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6202,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u121 Z2934 121),Z7200,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1346,(R (R Z5587 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2239,Z6494,Z2239,Z2239⟩,⟨(R u64 Z3170 64),Z7427,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,(R Z7823 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z4722 u124 124),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1595,(R Z5729 u124 124),Z1595,Z1595⟩,⟨Z2646,Z6867,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z274 78),Z3732,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u68 Z1012 68),Z5107,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5994,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2782 117),Z7077,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z490,(R (R Z4072 u32 32) u96 96),Z490,Z490⟩,⟨(R u87 Z1209 87),(R (R Z5434 u32 32) u96 96),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u121 Z2119 121),(R Z6282 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2950 57),Z7252,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4506,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1377,(R (R Z5606 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2299,(R Z6553 u110 110),Z2299,Z2299⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7465 u111 111),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3579,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z890,(R (R Z4979 u32 32) u96 96),Z890,Z890⟩,⟨Z1724,(R Z5780 u124 124),Z1724,Z1724⟩,⟨Z2690,Z6909,Z2690,Z2690⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨(R u117 Z1069 117),Z5142,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),Z6066,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),(R Z7124 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z540,Z4186,Z540,Z540⟩,⟨(R u121 Z1276 121),Z5505,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2161,Z6341,Z2161,Z2161⟩,⟨(R u57 Z3001 57),Z7296,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z706,Z4548,Z706,Z706⟩,⟨(R Z1419 u32 32),(R (R Z5626 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6618 u111 111),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3352,(R Z7543 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z917,Z5008,Z917,Z917⟩,⟨Z1763,Z5831,Z1763,Z1763⟩,⟨(R u53 Z2726 53),Z6941,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3809,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1118,(R (R Z5340 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1995,Z6130,Z1995,Z1995⟩,⟨(R u104 Z2901 104),Z7177,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4424 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1320,Z5530,Z1320,Z1320⟩,⟨Z2194,Z6410,Z2194,Z2194⟩,⟨Z3061,(R Z7366 u110 110),Z3061,Z3061⟩⟩,⟨⟨Z722,Z4604,Z722,Z722⟩,⟨Z1471,(R (R Z5648 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6719,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R Z7694 u111 111),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33841 ok33841)
