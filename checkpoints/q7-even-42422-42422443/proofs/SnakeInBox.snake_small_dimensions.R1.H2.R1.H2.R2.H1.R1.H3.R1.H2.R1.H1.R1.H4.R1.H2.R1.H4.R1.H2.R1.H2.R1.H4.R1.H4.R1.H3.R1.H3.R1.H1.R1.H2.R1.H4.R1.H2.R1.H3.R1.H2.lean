import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s26564 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 981902378188587054) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1022420478901846028) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 8191048005539336503318) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1138699) (lf 1035922479140667399) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 1117005965339246646) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781587041621250719886) (lf 1022439171539320858) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040714415) (lf 7969840204539308245024) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 15301640199) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 9372062984415078187066) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1044959921273897028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 8560226102284798001212) (lf 16712130791) (lf 16712130791))) (node (node (lf 270357) (lf 9371756731943835041836) (lf 270357) (lf 270357)) (node (lf 1548349) (lf 15034171604) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 7010456380421731205134) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 783718705347707014) (lf 9372026949020989390894) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 1022421578547707918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 8191201127926667378710) (lf 892971) (lf 892971))) (node (node (lf 774698310208405636) (lf 1080959577006932014) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 131956025983030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353681) (lf 1044959918857977888) (lf 132506252353681) (lf 132506252353681)) (node (lf 958563) (lf 8560289137286418513952) (lf 958563) (lf 958563))) (node (node (lf 84023517546404981246148614) (lf 117661972340822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 15034138710) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 5682263784414951669772) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 16712114361)) (node (node (lf 14966595727) (lf 123159530799148) (lf 14966595727) (lf 14966595727)) (node (lf 69823216705591) (lf 123159933796438) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 7969840194643703595022) (lf 1892579) (lf 1892579)) (lf 3277089))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 123159530864692) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 7010591495007622332442) (lf 2056363) (lf 2056363))) (node (node (lf 7600842263877932630150) (lf 113254932594695) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 14631256122) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1044959919260631078) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 6936804530807277813808) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 15034171527) (lf 5973155865) (lf 5973155865)) (node (lf 93696104703966975552176150) (lf 136354743648356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8265118743802991411352) (lf 5903651734897633214476) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1720444884563509310)) (node (node (lf 999903581216882830) (lf 98967723868206) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12819308721) (lf 1035953273251348580) (lf 12819308721) (lf 12819308721)) (node (lf 9003056068993060733092) (lf 7305631310497920057364) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309873))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 116560715268150) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 1022439171270885398) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 7010555469509138186272) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 927843786880041018) (lf 10805715085) (lf 10805715085)) (node (lf 11879702673) (lf 1080980471284629562) (lf 11879702673) (lf 11879702673)) (node (lf 52232775721043) (lf 1022439173552586808) (lf 52232775721043) (lf 52232775721043)) (node (lf 16443547861) (lf 8560289146082511536176) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698373275) (lf 1080990361923141639) (lf 14698373275) (lf 14698373275)) (node (lf 16711622809) (lf 123159933730894) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 7010609501709550452748) (lf 123710025195727) (lf 123710025195727)) (lf 1974497)) (node (node (lf 1351717) (lf 9150422825756193669166) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9372026978707803340900) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 6936804515414115024916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 123159933468718) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1022431474018287628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 7674566193072293806102) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 1116987273641295879) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 125358553464886) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1022408385615937568) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 7305766425083811184672) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3556974613) (lf 16107044871) (lf 3556974613) (lf 3556974613)) (node (lf 33538930286613) (lf 126457662455886) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 1044959921408114758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975))) (node (node (lf 4093812749) (lf 1144008871808253996) (lf 4093812749) (lf 4093812749)) (node (lf 499771) (lf 131956429455472) (lf 499771) (lf 499771)) (node (lf 15101321425) (lf 6936696425724523053070) (lf 15101321425) (lf 15101321425)) (lf 3277077))) (node (node (node (lf 106501) (lf 3211625) (lf 106501) (lf 106501)) (node (lf 1035923583015338118) (lf 123157382348852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1022439170734014478) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 7674737329858134196246) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 1144009971790233646) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 126458870415414) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898670224) (lf 1022421580024102948) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 8560118002699601379364) (lf 974899) (lf 974899))) (node (node (lf 14429642899) (lf 131955623501936) (lf 14429642899) (lf 14429642899)) (node (lf 134702322458773) (lf 1835226) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043093) (lf 6789068428839538032652) (lf 136903762043093) (lf 136903762043093)) (lf 16712016089)) (node (node (lf 14966546583) (lf 123159933452332) (lf 14966546583) (lf 14966546583)) (node (lf 12819325103) (lf 1144034166481862742) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 6789077440436839301140) (lf 57731139018789) (lf 57731139018789)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 123159933517876) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1044959918052671508) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 8560226083593100328986) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 125353251864630) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 131953878499386) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1022421580829409328) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 7231970450385677025328) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 131956428824688) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813337) (lf 139654083887216) (lf 31339772813337) (lf 31339772813337)) (node (lf 9150593986187708924056) (lf 6789122472035066576908) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 17114783967)) (node (node (lf 1319057) (lf 927837185984872494) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 1144040763820064870) (lf 1564833) (lf 1564833)) (node (lf 108203214782563847118798918) (lf 8560009907512451268628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719))) (node (node (node (lf 1646727) (lf 113258623778823) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 1144016568389681206) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 1130491477735243802) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 8191147090228696973344) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 1080966174076698682) (lf 14027202705) (lf 14027202705)) (node (lf 16174686381) (lf 8855401027962940342330) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 1022424880169648188) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 8560136028093227171896) (lf 2023543) (lf 2023543))) (node (node (lf 2214813717) (lf 1144046255204073479) (lf 2214813717) (lf 2214813717)) (node (lf 11584834534455804051498) (lf 1144034165944991822) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101321423) (lf 8191201122429109239820) (lf 15101321423) (lf 15101321423)) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 15033810990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1022395190134030348) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7674674278363839266836) (lf 1908841) (lf 1908841)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1144034163797508142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1022399588314824718) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 7305658333195195957270) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 11678031918) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 139652204838966) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226540187664) (lf 1022420480244023328) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856689) (lf 7305793446681575456800) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 1786068) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 1022439175700070488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13872496543863466164312)) (node (node (lf 10805797015) (lf 9150422824656682041388) (lf 10805797015) (lf 10805797015)) (node (lf 499757) (lf 1117018066141511780) (lf 499757) (lf 499757)) (node (lf 123709622460577) (lf 7969714093854136991758) (lf 123709622460577) (lf 123709622460577)) (lf 3211543))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 1008908583192444980) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1022405086275698708) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 6493974574551758274586) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863934074886) (lf 116560313229364) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524510375) (lf 1144039658134208566) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151171) (lf 1022418281623388198) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 6789194543922755797030) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 1026938371710943318) (lf 2214797335) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 17047437438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 7305577262904345001996) (lf 123709622509721) (lf 123709622509721)) (lf 9187586568371679461560)) (node (node (lf 12819030159) (lf 1035951071141085228) (lf 12819030159) (lf 12819030159)) (node (lf 17114325167) (lf 1144037465016746070) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 5903651739295679725588) (lf 130307766132901) (lf 130307766132901)) (lf 3309863))) (node (node (node (lf 335879) (lf 3391869) (lf 335879) (lf 335879)) (node (lf 15637815465) (lf 1144034164200161332) (lf 15637815465) (lf 15637815465)) (node (lf 14698537163) (lf 1022408384944848918) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 7231862355198526914592) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 136347495350279) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688745) (lf 981897980947316794) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 1022439173015715888) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 8191201142220318539824) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 1035953267547095140) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 1117009269645836366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331803290) (lf 7674566187574735667212) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17114587327)) (node (node (lf 2617548835) (lf 1035923578652377134) (lf 2617548835) (lf 2617548835)) (node (lf 1548465) (lf 1080989269927788644) (lf 1548465) (lf 1548465)) (node (lf 131407277777095) (lf 8191093040436098662420) (lf 131407277777095) (lf 131407277777095)) (lf 3309881))) (node (node (node (lf 1646725) (lf 94566925910060) (lf 1646725) (lf 1646725)) (node (lf 6862972516324592599178) (lf 1785910) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 1022418280818081818) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 7305739403486046912544) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 1736837) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1117012566838542394) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1022439173821022268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 8560289150480558047288) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111373) (lf 6862972516317008347180) (lf 1812111373) (lf 1812111373)) (node (lf 11584834533905444192282) (lf 1144037464479875150) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967070935) (lf 6124985643284297842702) (lf 14967070935) (lf 14967070935)) (lf 3211529)) (node (node (lf 99517145063587) (lf 981897980142010414) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940559313576148996) (lf 1130488178260787212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 7010609506107596963860) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 1144037462332391470) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 1022408384407977998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 6936804516513626652694) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 123156979630087) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1117010363385823286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 1022425977802244128) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 8191246169420499304480) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 1080977167783411719) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 16107864176) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549304248486510664) (lf 5903597691702104670220) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 16712130745)) (node (node (lf 10805764239) (lf 15033794604) (lf 10805764239) (lf 10805764239)) (node (lf 12685058221) (lf 1144040763417411686) (lf 12685058221) (lf 12685058221)) (node (lf 827491) (lf 6936768483318561112078) (lf 827491) (lf 827491)) (lf 3326231))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 7046766629) (lf 15033860148) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1022420479438716948) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 8560027925209495666714) (lf 1958059) (lf 1958059))) (node (node (lf 13892722831) (lf 1116991672560844852) (lf 13892722831) (lf 13892722831)) (node (lf 105015240155279) (lf 1144050653250650166) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916739) (lf 1022425978204897318) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 7010609516003201613862) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 1144031961552699397) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 16644833400) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930389) (lf 8559955859918876213260) (lf 136904298930389) (lf 136904298930389)) (lf 208914994790460)) (node (node (lf 999887088542466190) (lf 9371981911925203976236) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 17114325167) (lf 9372062999808240975958) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 6493974571253223391252) (lf 130307497435301) (lf 130307497435301)) (lf 3457327))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 9371972909123995729972) (lf 3154485291) (lf 3154485291)) (node (lf 981897982089117834) (lf 1022421579084578838) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 8191102054232423186464) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 139647037456438) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 963886880972783674) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9002984002601856041108) (lf 1022424879901212728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564533) (lf 8560172052492199690288) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 1117018060839911524) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 8486466157483194499150) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418639) (lf 7010510422517748121612) (lf 69825364418639) (lf 69825364418639)) (lf 2089201)) (node (node (lf 11476983971) (lf 102266258800686) (lf 11476983971) (lf 11476983971)) (node (lf 1515681) (lf 1144046261780856944) (lf 1515681) (lf 1515681)) (node (lf 128108608413863) (lf 6936768486617095995412) (lf 128108608413863) (lf 128108608413863)) (lf 3473723))) (node (node (node (lf 1384601) (lf 116559776358444) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 17046683702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 1022424877887946778) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 8560118000500578123808) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 1835141) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1144037463137697850) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1022435875420307518) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 8191210156016643063868) (lf 7986798679) (lf 7986798679))) (node (node (lf 221197) (lf 6862999537914772619308) (lf 221197) (lf 221197)) (node (lf 9224227824150620029082) (lf 119861130461270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579599) (lf 8559955861018387841038) (lf 140202699579599) (lf 140202699579599)) (lf 3326217)) (node (node (lf 99517413531813) (lf 9371873826633658515502) (lf 99517413531813) (lf 99517413531813)) (node (lf 954873085387358340) (lf 1022408384273760268) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454227529) (lf 7674728321559367811092) (lf 62129454227529) (lf 62129454227529)) (lf 3342663))))) (node (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 1008923975952810030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 1022421578413490188) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404901) (lf 6789122477532624715798) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1006739467) (lf 1080958477495304236) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 117661971955766) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 1130525562596212762) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 8191201133424225517600) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (node (lf 837768498751226002) (lf 14631419982) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 1022431477910601798) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 8560289152679581302844) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093911053) (lf 837764092583657516) (lf 4093911053) (lf 4093911053)) (node (lf 4094124085) (lf 125358957035620) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 6125039686479826386958) (lf 123710025179345) (lf 123710025179345)) (lf 3293455))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 9372062977818008420398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1022425976594284558) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 8560136009401529499670) (lf 909355) (lf 909355))) (node (node (lf 79174300680324) (lf 1080959575597105159) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 136354072559670) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 1022408385884373028) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 958547) (lf 6789194542823244169252) (lf 958547) (lf 958547))) (node (node (lf 10256777044238822162438) (lf 15034122373) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702591025317) (lf 126458199326806) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248486395928) (lf 5903624713299868942348) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 136905641238745)) (node (node (lf 14966841505) (lf 981902378054369324) (lf 14966841505) (lf 14966841505)) (node (lf 69823216705583) (lf 1026940576170016854) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 8191201123528620867598) (lf 1859779) (lf 1859779)) (lf 3178789))) (node (node (node (lf 1171591) (lf 3375481) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 1117009267901005876) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022435872601735188) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7010609509406131847194) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 14228168758) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 15033909306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1022418282294476848) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 8191183127821809025072) (lf 2056371) (lf 2056371))) (node (node (lf 10268893333) (lf 131956025982983) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730988573316399126) (lf 131956831289446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150593986187843240088) (lf 6936669403027247153164) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 1720444884026638398)) (node (node (lf 1318945) (lf 981883686490636334) (lf 1318945) (lf 1318945)) (node (lf 12819308705) (lf 1117018066544164964) (lf 12819308705) (lf 12819308705)) (node (lf 9003074083391570215076) (lf 7674566191972782178324) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424565))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 123157785034806) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 1130525562327777302) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 7231916398394055458848) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 116560715882554) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 1144030866067931194) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 1044959920468590648) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 7010609525898806263864) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868947) (lf 1144040758115811430) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116994424494424216) (lf 1035947774887903310) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101321435) (lf 7305757406889440149516) (lf 15101321435) (lf 15101321435)) (lf 139654621692128)) (node (node (lf 55528894308389) (lf 9371783754641110941742) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 9372063007504822370404) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 7010591491709087449108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 1035947772740419630) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 1022435872064864268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 7969714098252183502870) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 1144008871808172039) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 126458065109046) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434513) (lf 1022413883174158368) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 7674701306558673305632) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836929063844724740) (lf 16643981317) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 136353267253326) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1022435876628267088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050661371723990) (lf 8560181070686570725444) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 172045) (lf 102266124582956) (lf 172045) (lf 172045)) (node (lf 4094074925) (lf 139653010849918) (lf 4094074925) (lf 4094074925)) (node (lf 123710025113761) (lf 7010483402019495477262) (lf 123710025113761) (lf 123710025113761)) (lf 3293461))) (node (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 1144013269854765108) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1044959917650018318) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 8191246163922941165590) (lf 1941731) (lf 1941731))) (node (node (lf 43433863553039) (lf 1144009971319816199) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770711055) (lf 131956428636214) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609906933904) (lf 1022431475628900388) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 7010609514903689986084) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 136353670013048) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 15436824678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 6936642381429482881036) (lf 119311441764505) (lf 119311441764505)) (lf 16712016057)) (node (node (lf 12819062927) (lf 1080983768879988780) (lf 12819062927) (lf 12819062927)) (node (lf 1564859) (lf 1026943874704900182) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280644) (lf 6936651393026784149524) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211559))) (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 12416524453) (lf 1035947773143072820) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1022401787874983958) (lf 15638143177) (lf 15638143177)) (node (lf 925805) (lf 6493992592248802672672) (lf 925805) (lf 925805))) (node (node (lf 5435957263) (lf 131950321729590) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 136351925076026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 1022425978875985968) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056518695862450) (lf 7305757426680649449520) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 139653010202750) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136309) (lf 139654620758136) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 6936696424625011425292) (lf 122610245066907) (lf 122610245066907)) (lf 17114783935)) (node (node (lf 1843361) (lf 116559909929006) (lf 1843361) (lf 1843361)) (node (lf 12685090977) (lf 1144046261378203760) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118798886) (lf 6789140490831622602772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809))) (node (node (node (lf 1187973) (lf 131950321729543) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 13825065014) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 1022407285701640218) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 8560081971703559094304) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 1080966172666970119) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686377) (lf 9371909862027747311674) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 1022425979681292348) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 8560145035292481929272) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813709) (lf 1144050653720461432) (lf 2214813709) (lf 2214813709)) (node (lf 11584834534455804051482) (lf 1026943874168029262) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 17114603743) (lf 8560136003903971360780) (lf 17114603743) (lf 17114603743)) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 136351119769646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 1022398488668962828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 7969822183543728963604) (lf 62129454243941) (lf 62129454243941)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1026943872020545582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 1022401787338113038) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579048063176) (lf 8191102048734865047574) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 11678048302) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 119861129429046) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271052884049936) (lf 1130506871300915232) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175177905) (lf 7674728328156437577760) (lf 16175177905) (lf 16175177905))) (node (node (lf 954846693886673028) (lf 963883579015348302) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025196665124454420) (lf 1835220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1044959922616074328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496543863466164280)) (node (node (lf 10805797007) (lf 9371783753541599313964) (lf 10805797007) (lf 10805797007)) (node (lf 12685107381) (lf 1144039663905783908) (lf 12685107381) (lf 12685107381)) (node (lf 15101272225) (lf 8191075022739054264334) (lf 15101272225) (lf 15101272225)) (lf 3227927))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 7046766631) (lf 9371783757939645825076) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1022407285298987028) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 6936696432321592819738) (lf 1958115) (lf 1958115))) (node (node (lf 9961593105863866925062) (lf 123157382996020) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524510351) (lf 1117019159478976566) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151123) (lf 1022420480646676518) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 6936768496512700645414) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 1035945570965700694) (lf 3825410071) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 15302656100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 7674512144379207122956) (lf 136903762043081) (lf 136903762043081)) (lf 2089211)) (node (node (lf 14966513807) (lf 1080987067414872108) (lf 14966513807) (lf 14966513807)) (node (lf 2089151) (lf 8486529212276024311894) (lf 2089151) (lf 2089151)) (node (lf 134705812644037) (lf 6493947549655459119124) (lf 134705812644037) (lf 134705812644037)) (lf 3375405))) (node (node (node (lf 598023) (lf 3416479) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 1026943872423198772) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 1022413882503069718) (lf 13893197963) (lf 13893197963)) (node (lf 892973) (lf 7969732118148251156512) (lf 892973) (lf 892973))) (node (node (lf 3288604689) (lf 139646432886789) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688721) (lf 1008919578711539770) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098997070630109380) (lf 1044959919931719728) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131061) (lf 8560136023695180660784) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 1035953267681312868) (lf 14563942553) (lf 14563942553)) (node (lf 94300641405253634983526424) (lf 981902380336070734) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1126020317460381850) (lf 7969714092754625363980) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9408965512754617893054)) (node (node (lf 11208532131) (lf 1080959575597170734) (lf 11208532131) (lf 11208532131)) (node (lf 1548449) (lf 1144039664711090276) (lf 1548449) (lf 1548449)) (node (lf 131407277777063) (lf 6936723450620822208532) (lf 131407277777063) (lf 131407277777063)) (lf 3326265))) (node (node (node (lf 1253521) (lf 837764097616855084) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 1835062) (lf 1417261) (lf 1417261)) (node (lf 122609573945487) (lf 1022420479841370138) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194319) (lf 7674674284960909033504) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 1144034164602814522) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1044959920737026108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 7305766440476973973564) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093861909) (lf 1008901985585709100) (lf 4093861909) (lf 4093861909)) (node (lf 103916399648923) (lf 9150621001731984375886) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612367) (lf 6493920524759159963662) (lf 140202699612367) (lf 140202699612367)) (lf 3227913)) (node (node (lf 99517413499043) (lf 1008919577906233390) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459221259681832964) (lf 1022405085738827788) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129454243913) (lf 8191201126827155750932) (lf 62129454243913) (lf 62129454243913)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 127004935774371) (lf 8486529190285791756334) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486430125394151096454) (lf 1022413881966198798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 8191183113528157863958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 123156980359214) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1144031961552699446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573265) (lf 1022431475360464928) (lf 123709085573265) (lf 123709085573265)) (node (lf 16174948529) (lf 8560181050895361425440) (lf 16174948529) (lf 16174948529))) (node (node (lf 47832447000599) (lf 1117005966212005966) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996995733) (lf 16644735096) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549287205854838808) (lf 6124958620587021942796) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 136905775456441)) (node (node (lf 12819112087) (lf 125355869110316) (lf 12819112087) (lf 12819112087)) (node (lf 103916332548268) (lf 1117024663211278448) (lf 103916332548268) (lf 103916332548268)) (node (lf 843875) (lf 7674638246268285353998) (lf 843875) (lf 843875)) (lf 3178785))) (node (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 3825606697) (lf 136351522422836) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1022421578950361108) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 7010510430214329516058) (lf 1859787) (lf 1859787))) (node (node (lf 11745222795) (lf 1144013269854748677) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 113262180548666) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 1022431475763118118) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 7969840207837843128358) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 1144031962022789206) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 17047486590) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762026697) (lf 5903633720499123699724) (lf 136903762026697) (lf 136903762026697)) (lf 2089087)) (node (node (lf 999903581619568790) (lf 9372026947921477763116) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12819341489) (lf 125359359737956) (lf 12819341489) (lf 12819341489)) (node (lf 9003074085041039229124) (lf 6789122476433113088020) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178801))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 9371981916323250487348) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 1022425977131155478) (lf 1695823) (lf 1695823)) (node (lf 131957302001836) (lf 8560036935707285307424) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 10805715087) (lf 12483338298) (lf 10805715087) (lf 10805715087)) (node (lf 11879702701) (lf 119860996030522) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1022425979412856888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114405) (lf 8191246178216592326704) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111123) (lf 1144039658604183652) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 8855401038958056620110) (lf 12416622745) (lf 12416622745)) (node (lf 192420910907470) (lf 6936768482219049484300) (lf 192420910907470) (lf 192420910907470)) (lf 2089185)) (node (node (lf 12013854883) (lf 7600896323561772761134) (lf 12013854883) (lf 12013854883)) (node (lf 1450145) (lf 1144050659827368056) (lf 1450145) (lf 1450145)) (node (lf 131407143297191) (lf 7010555462912068419604) (lf 131407143297191) (lf 131407143297191)) (lf 3522875))) (node (node (node (lf 1646745) (lf 123156846141484) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 123159127375926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 1022425977399590938) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 7010609512704666730528) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 1835015) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 9150611983537613340730) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1022439173955239998) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 8560145037491505184828) (lf 7986798647) (lf 7986798647))) (node (node (lf 499739) (lf 7896017206044386557996) (lf 499739) (lf 499739)) (node (lf 9224227824150619963546) (lf 123159665344598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967038159) (lf 6124994650483552600078) (lf 14967038159) (lf 14967038159)) (lf 3195149)) (node (node (lf 125905692598437) (lf 119860995932206) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 1022413881831981068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 8560289130689348747284) (lf 66528037642313) (lf 66528037642313)) (lf 3440975))))) (node (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 8855401021365870575662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 1022424876948422668) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 6936696430122569564182) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812062219) (lf 1080958476085460999) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 14631469110) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 1044959918455324698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 8560136014899087638560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 15034073166) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1022435875957178438) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 8191291221909447508030) (lf 17114783975) (lf 17114783975))) (node (node (lf 270349) (lf 11543167020) (lf 270349) (lf 270349)) (node (lf 4094124077) (lf 136354073313400) (lf 4094124077) (lf 4094124077)) (node (lf 15101321433) (lf 6493974567954688507918) (lf 15101321433) (lf 15101321433)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 1035920284480454790) (lf 927840484519755828) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 8191210135125922136086) (lf 811051) (lf 811051))) (node (node (lf 94567463469188) (lf 1116988374025961518) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637904994343) (lf 139652607492150) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229322158224) (lf 1022418281489170468) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958515) (lf 6936768495413189017636) (lf 958515) (lf 958515))) (node (node (lf 118207768879251) (lf 125358553735268) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 136353804124246) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509781) (lf 6051198665889813790732) (lf 123709622509781) (lf 123709622509781)) (lf 136905641238713)) (node (node (lf 10403111055) (lf 1008923975818592300) (lf 10403111055) (lf 10403111055)) (node (lf 69823216672815) (lf 1080983771698561110) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 8191210130727875624974) (lf 1859747) (lf 1859747)) (lf 3195173))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 1008923976355463220) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1022439171136667668) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 7969849208440028119066) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 15033475126) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 125356808634426) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 1022420481317765168) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 8560118009296671146032) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 126458870685798) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (node (lf 9150562459341049888920) (lf 7010456379322219577356) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 14093884494345342271550)) (node (node (lf 158331889188880) (lf 1008905284254859310) (lf 158331889188880) (lf 158331889188880)) (node (lf 1564857) (lf 1080990369036763238) (lf 1564857) (lf 1564857)) (node (lf 1892455) (lf 7969714097152671875092) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 1253511) (lf 3539327) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 1080966172666970166) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 1044959918186889238) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210991) (lf 7674638256163890004000) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 123157785665594) (lf 14026940557) (lf 14026940557)) (node (lf 11879686313) (lf 981902378993893434) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 1022421581634715708) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443416757) (lf 7969840217733447778360) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073868939) (lf 1144040758250029158) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 1080983771161690190) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 7674692288364302270476) (lf 123710025162959) (lf 123710025162959)) (lf 3195139)) (node (node (lf 55528894341157) (lf 14228504622) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 9372026979807314968678) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 7231952420594004721684) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1080983769014206510) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821732469624815622) (lf 1022439170599796748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 8191075027137100775446) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 95666437537838) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 131955623329846) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513254010252492816) (lf 1130500274231050272) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16175194321) (lf 7969849211738563002400) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136283283) (lf 16644087928) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 139651802185806) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 1022439175163199568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 8560226106682844512324) (lf 2039929) (lf 2039929))) (node (node (lf 499733) (lf 981886984891351084) (lf 499733) (lf 499733)) (node (lf 4094074925) (lf 1035953272848695396) (lf 4094074925) (lf 4094074925)) (node (lf 15101321377) (lf 7305631307199385174030) (lf 15101321377) (lf 15101321377)) (lf 3326229))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1022399588717477908) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 8191291199919214952470) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 1144009971924451374) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 139653010145334) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898621072) (lf 1044959919126413348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 679987) (lf 8560136017098110894116) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 139652204896382) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 16107913328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 7010429357724455305228) (lf 123709622509769) (lf 123709622509769)) (lf 16711884985)) (node (node (lf 14966546575) (lf 1117012565899018284) (lf 14966546575) (lf 14966546575)) (node (lf 17114325179) (lf 1035951073959657558) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 7969669061156398088212) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943))) (node (node (node (lf 139271) (lf 3219847) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 1080983769416859700) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 1022405086409916438) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 6789140497428692369440) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 131948911968263) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 1022431476434206768) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 7674692308155511570480) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 139653010145287) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136281) (lf 1026937277098262606) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868874) (lf 7010483400919983849484) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17114718431)) (node (node (lf 15100813457) (lf 119858444812334) (lf 15100813457) (lf 15100813457)) (node (lf 1548473) (lf 1144050659424714872) (lf 1548473) (lf 1548473)) (node (lf 108203214755541699262988326) (lf 7231862348601457147924) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227961))) (node (node (node (lf 1253509) (lf 139646903238663) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 1736758) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945543) (lf 1022408385213284378) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735119) (lf 6936804522011184791584) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 13825515598) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 123159933567034) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 1022431477239513148) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147495) (lf 8191246182614638837816) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093911067) (lf 1144050653250650119) (lf 4093911067) (lf 4093911067)) (node (lf 11584834534455803985946) (lf 1035951073422786638) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610245099727) (lf 5903624714399380570126) (lf 122610245099727) (lf 122610245099727)) (lf 3383707)) (node (node (lf 88255274414894044227608580) (lf 139649654702126) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 1022399588180606988) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 8191183112428646236180) (lf 66527500755045) (lf 66527500755045)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3277151) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1035951071275302958) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 1022405085873045518) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063144) (lf 6936768487716607623190) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 116559910576174) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 123159664312374) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573321) (lf 1022421579755667488) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175145169) (lf 8560172043696106668064) (lf 16175145169) (lf 16175145169))) (node (node (lf 954862087049461892) (lf 123159127842894) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740197) (lf 15302557796) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1044959923018727518) (lf 1777753) (lf 1777753)) (lf 13872496543863466033208)) (node (node (lf 12819112091) (lf 14228488236) (lf 12819112091) (lf 12819112091)) (node (lf 12685107373) (lf 1080990368634110054) (lf 12685107373) (lf 12685107373)) (node (lf 15101206689) (lf 6125057700878335901710) (lf 15101206689) (lf 15101206689)) (lf 3277079))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 14228553780) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1022408384810631188) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 7010483408616565243930) (lf 2056431) (lf 2056431))) (node (node (lf 96216999387275) (lf 1026919680013271092) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155303) (lf 1144040757645852726) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 1022421580158320678) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8560081975002093977638) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 1080981565829988359) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 15436873830) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043033) (lf 7969660049559096819724) (lf 136903762043033) (lf 136903762043033)) (lf 2056411)) (node (node (lf 14966841495) (lf 1144037462198173740) (lf 14966841495) (lf 14966841495)) (node (lf 12819325103) (lf 9371981935014948159574) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 6936669407425293664276) (lf 134705812644005) (lf 134705812644005)) (lf 3391789))) (node (node (node (lf 204817) (lf 3441021) (lf 204817) (lf 204817)) (node (lf 8560118009301034123428) (lf 1080987067951743028) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504387) (lf 1022418280549646358) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 8191093047033168429088) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 139646903238710) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 8855364999165921312826) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 972894631594852500) (lf 1022420481854636088) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958565) (lf 8191210149419573297200) (lf 958565) (lf 958565))) (node (node (lf 14564139161) (lf 1080989263820882020) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750265880) (lf 1008923978100293710) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 8191075021639542636556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114800369)) (node (node (lf 11476967587) (lf 1116988373153005614) (lf 11476967587) (lf 11476967587)) (node (lf 12416589985) (lf 1080990369439416422) (lf 12416589985) (lf 12416589985)) (node (lf 135805324288199) (lf 7010510426915794632724) (lf 135805324288199) (lf 135805324288199)) (lf 3359035))) (node (node (node (lf 1384593) (lf 11543814188) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 16107044918) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439695047) (lf 1130506870898262042) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194287) (lf 7969822190140798730272) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 14362402902) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1026943872825851962) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 1022425979815510078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 7674701321951836094524) (lf 8523800663) (lf 8523800663))) (node (node (lf 221205) (lf 9150368781461153497132) (lf 221205) (lf 221205)) (node (lf 105015911211163) (lf 9371981930616901648462) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 6936642382528994508814) (lf 14967070927) (lf 14967070927)) (lf 3260681)) (node (node (lf 125905692565667) (lf 8486430111093989425198) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 1130491476795719692) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243881) (lf 8560136008302017871892) (lf 62129454243881) (lf 62129454243881)) (lf 3260743)))) (node (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 9371972905825460846638) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1022418280012775438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 7010609507207108591638) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9887652990688889487364) (lf 1026916381478387758) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 15034171446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178595473) (lf 1022435873407041568) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 8191291205416773091360) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256632912558071889926) (lf 1144027563506122757) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 99517816152213) (lf 17047388286) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549304248486510616) (lf 6493893502061884063756) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 136905775325369)) (node (node (lf 14966595735) (lf 139649520484396) (lf 14966595735) (lf 14966595735)) (node (lf 1564735) (lf 1144046260975550576) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 8560117990604973473806) (lf 811075) (lf 811075)) (lf 3211553))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 139650057355316) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1022424877485293588) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 6936768489915630878746) (lf 1859755) (lf 1859755))) (node (node (lf 13892706443) (lf 1144013270325116980) (lf 13892706443) (lf 13892706443)) (node (lf 105015105872015) (lf 14228602938) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698602707) (lf 1022435873809694758) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8191201136722760400934) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 1144031961552699399) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026649) (lf 7674521151578461880332) (lf 136903762026649) (lf 136903762026649)) (lf 1720444884563640414)) (node (node (lf 999903581619568782) (lf 9372062976718496792620) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12819341473) (lf 131956429504624) (lf 12819341473) (lf 12819341473)) (node (lf 9003074085041039229092) (lf 6936696429023057936404) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244337))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 3959808043) (lf 9372062981116543303732) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139655) (lf 1022431474689376278) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 6789194540624220913696) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 12483354682) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849709) (lf 123159530913850) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070629994644) (lf 1022431476971077688) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712114389) (lf 8191291214212866113584) (lf 16712114389) (lf 16712114389))) (node (node (lf 12550627467) (lf 1144039658738401380) (lf 12550627467) (lf 12550627467)) (node (lf 16711622837) (lf 9150548944137946316878) (lf 16711622837) (lf 16711622837)) (node (lf 192422991355982) (lf 7010555458514021908492) (lf 192422991355982) (lf 192422991355982)) (lf 2040049)) (node (node (lf 12013887651) (lf 954865387261345838) (lf 12013887651) (lf 12013887651)) (node (lf 855787295642878112) (lf 9150621013826612281444) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 135805189808295) (lf 7305703368091958116372) (lf 135805189808295) (lf 135805189808295)) (lf 3277119))) (node (node (node (lf 1646761) (lf 1026915281966759980) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 1035941170838618166) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1022431474957811738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 7305757417884556427296) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 1835143) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 9371972912422530613306) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1044959920871243838) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 8191246184813662093372) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214764557) (lf 1008905284120641580) (lf 2214764557) (lf 2214764557)) (node (lf 9224218816401005428890) (lf 1080981572541087830) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587351) (lf 8191029986742780477454) (lf 17114587351) (lf 17114587351)) (lf 3162383)) (node (node (lf 125906229469349) (lf 1080980470479323182) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 1130500272888872972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 5903651740395191353366) (lf 66528037642281) (lf 66528037642281)) (lf 3457359))))) (node (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 9150548926545760272430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1022425976460066828) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 7010483406417541988374) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 1116987274514333740) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 15034122294) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 1022407286104293408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 7231979448788838760480) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 125358150811726) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 1022439174492110918) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 8560289153779092930622) (lf 17114783959) (lf 17114783959))) (node (node (lf 499745) (lf 123156845477932) (lf 499745) (lf 499745)) (node (lf 4094124077) (lf 125359359688804) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 6789122473134578204686) (lf 123710025179297) (lf 123710025179297)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583082487942) (lf 119858847465524) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 1022435872199081998) (lf 5436416071) (lf 5436416071)) (node (lf 13355938164704931299370) (lf 8191237156723686408214) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 94567664820356) (lf 1144009971319816197) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941189316623) (lf 125359358771254) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823360086160) (lf 1022420480512458788) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974931) (lf 8560081973902582349860) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 126458065363046) (lf 14429659287) (lf 14429659287)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441764553) (lf 6493920523659648335884) (lf 119311441764553) (lf 119311441764553)) (lf 136905641107641)) (node (node (lf 12819062935) (lf 8855401020266358947884) (lf 12819062935) (lf 12819062935)) (node (lf 1432213954964668462) (lf 1117012568717590614) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (lf 3227941))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 9150548929844295155764) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1130525562193559572) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 8560145018799807512602) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 15033491510) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 126456320278586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 1130506872374657072) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859763) (lf 7010609521500759752752) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 131956428636165) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 136355548954736) (lf 31339772813353) (lf 31339772813353)) (node (lf 9150593986187843141784) (lf 6493974566855176880140) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 17114783983)) (node (node (lf 1319065) (lf 9371756733043346669614) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 1117019166055792742) (lf 1564849) (lf 1564849)) (node (lf 57731273252903) (lf 8191075026037589147668) (lf 57731273252903) (lf 57731273252903)) (lf 3424567))) (node (node (node (lf 1384583) (lf 8925921287) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 1116994970222805046) (lf 11745452195) (lf 11745452195)) (node (lf 100948774286038799349235726) (lf 1022405086678351898) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735143) (lf 7969786161343779700768) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 1026922978548154426) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 1008923976758116410) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1130507972691607612) (lf 52232775721031) (lf 52232775721031)) (node (lf 1117027413064843444) (lf 8191201146618365050936) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 981886983751221386) (lf 1144046255673950320) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638710399003) (lf 1117012568180719694) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321431) (lf 7969840193544191967244) (lf 15101321431) (lf 15101321431)) (lf 3293443)) (node (node (lf 88253503491431971867082756) (lf 14631157806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 9372063008604333998182) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7305739396888977145876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 1117012566033236014) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007083520195) (lf 1044959917515800588) (lf 127007083520195) (lf 127007083520195)) (node (lf 132506789388457) (lf 8191093041535610290198) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 837765197128482862) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 136353669906486) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 1022418281220735008) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194289) (lf 8560145022098342395936) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136316053) (lf 16644104312) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 14363033686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1044959922079203408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 8560226107782356140102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 499725) (lf 1008908582655574060) (lf 499725) (lf 499725)) (node (lf 499765) (lf 1080989269122482276) (lf 499765) (lf 499765)) (node (lf 15101272273) (lf 7674566188674247294990) (lf 15101272273) (lf 15101272273)) (lf 3162391))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 7600896326860307644468) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1022401787740766228) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 8560289131788860375062) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 12080685108) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943849737030778894) (lf 1035953265466703926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1022413883576811558) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 8560145024297365651492) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1677910037) (lf 123159664713814) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 16644784248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930391) (lf 7231790286609372577804) (lf 136904298930391) (lf 136904298930391)) (lf 136904835801273)) (node (node (lf 14966841499) (lf 1144034163663290412) (lf 14966841499) (lf 14966841499)) (node (lf 1564847) (lf 1080987070233444438) (lf 1564847) (lf 1564847)) (node (lf 130307766132933) (lf 8191029990041315360788) (lf 130307766132933) (lf 130307766132933)) (lf 3260711))) (node (node (node (lf 204807) (lf 3375485) (lf 204807) (lf 204807)) (node (lf 12416589993) (lf 1117012566435889204) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 1022407285433204758) (lf 13893198019) (lf 13893198019)) (node (lf 893029) (lf 7010501426313609642016) (lf 893029) (lf 893029))) (node (node (lf 3288473613) (lf 136348368306230) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 954876383183093818) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 1022435874480783408) (lf 134704738771093) (lf 134704738771093)) (node (lf 991349) (lf 7969840213335401267248) (lf 991349) (lf 991349))) (node (node (lf 14563877013) (lf 139653010219134) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119913) (lf 1080980472626806862) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126021967331868826) (lf 7305631306099873546252) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17114718399)) (node (node (lf 1335331) (lf 123156979695662) (lf 1335331) (lf 1335331)) (node (lf 12685025441) (lf 1035953273654001764) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563297027211302) (lf 7674584206371291693076) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277113))) (node (node (node (lf 1384581) (lf 783720902088310828) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 14362001462) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 1022413882771505178) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 7010591498306157215776) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 13825531982) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 1080983769819512890) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641372183) (lf 1022435875286089788) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 8191291218610912624696) (lf 8121147479) (lf 8121147479))) (node (node (lf 270363) (lf 783720896786710572) (lf 270363) (lf 270363)) (node (lf 11584825526706189451290) (lf 1080987069696573518) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 140202699612375) (lf 6051198666989325418510) (lf 140202699612375) (lf 140202699612375)) (lf 3178761)) (node (node (lf 95119098552483) (lf 954876382377787438) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459205866317692932) (lf 1022401787203895308) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 57731273498697) (lf 8560117993903508357140) (lf 57731273498697) (lf 57731273498697)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1080987067549089838) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 1022407284896333838) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 8191147084731138834454) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 123156979630085) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 1080981565829988406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 1022424878290599968) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175145137) (lf 7674737335355692335136) (lf 16175145137) (lf 16175145137))) (node (node (lf 954862087250813060) (lf 1026933973664432206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740181) (lf 15436775526) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882073) (lf 5460875833932270125068) (lf 66526426882073) (lf 66526426882073)) (lf 16712130777)) (node (node (lf 14966595739) (lf 14631141420) (lf 14966595739) (lf 14966595739)) (node (lf 103916399665325) (lf 1117019165653139558) (lf 103916399665325) (lf 103916399665325)) (node (lf 1013431976446263456) (lf 6789149494732342476814) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293463))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 14631206964) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1022413882368851988) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 8560009910810986151962) (lf 1958091) (lf 1958091))) (node (node (lf 11745239183) (lf 1080962875541815348) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 1144046255204073526) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 1022424878693253158) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 8560118003799113007142) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 1117010364258517078) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 16107962480) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622493385) (lf 8191020978444014092300) (lf 123709622493385) (lf 123709622493385)) (lf 2056379)) (node (node (lf 855771900466610318) (lf 9371972904725949218860) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325179) (lf 9372026971011221946454) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 7010456383720266088468) (lf 128108474179749) (lf 128108474179749)) (lf 3457325))) (node (node (node (lf 335889) (lf 3473789) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 1144037462735044660) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1022420479572934678) (lf 14698504331) (lf 14698504331)) (node (lf 16175177901) (lf 6936723457217891975200) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 139646432886791) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 9150512904345811009594) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098997070630109332) (lf 1022421581366280248) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 958517) (lf 7674728336952530599984) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 1080989262411497479) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 8412679181188222074958) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 8560009903114404757516) (lf 1826911) (lf 1826911)) (lf 2089209)) (node (node (lf 12013838499) (lf 1144009971319881774) (lf 12013838499) (lf 12013838499)) (node (lf 1515697) (lf 1144040764222718054) (lf 1515697) (lf 1515697)) (node (lf 135805324288167) (lf 6789194534027151147028) (lf 135805324288167) (lf 135805324288167)) (lf 3391803))) (node (node (node (lf 1646737) (lf 11543085063) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 16643981366) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1022421579353014298) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 8191183119025716002848) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 1785989) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1080987068354396218) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1022431477373730878) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 7969849227131725791292) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093861901) (lf 9371729710346070769708) (lf 4093861901) (lf 4093861901)) (node (lf 9224227824150620029098) (lf 9372062995410194464846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587355) (lf 7010429358823966933006) (lf 17114587355) (lf 17114587355)) (lf 3293449)) (node (node (lf 125906229436579) (lf 9150512897748741242926) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 1022407284762116108) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 8560145015501272629268) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 9371981913024715604014) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 1022420479036063758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 7969840199041750106134) (lf 909421) (lf 909421))) (node (node (lf 95117487743115) (lf 1035923580733145134) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 126458467762230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353737) (lf 1022439171941974048) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 8560226086891635212320) (lf 974965) (lf 974965))) (node (node (lf 10256777027746147745798) (lf 1144027563506122759) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 14631485526) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495359512) (lf 7010402336126691033100) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 16712114393)) (node (node (lf 12819112079) (lf 119860995915820) (lf 12819112079) (lf 12819112079)) (node (lf 34638576148527) (lf 1144050659022061688) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 7010609502809062080526) (lf 1876195) (lf 1876195)) (lf 3244321))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 981897980544663604) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1022425976996937748) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 7010555466210603302938) (lf 2056395) (lf 2056395))) (node (node (lf 13892968591) (lf 113258623778870) (lf 13892968591) (lf 13892968591)) (node (lf 131403384938639) (lf 117660227125306) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 1022439172344627238) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8560145025396877279270) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 15034171525) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 131956697071716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9150593986187843240136) (lf 8191029985643268849676) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 1720444884563640382)) (node (node (lf 999903581619536014) (lf 6862999539014284247086) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1564861) (lf 139653010899070) (lf 1564861) (lf 1564861)) (node (lf 8707908163813707907236) (lf 7010483405318030360596) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260721))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 12482723894) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784583) (lf 1022435872735952918) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211047) (lf 6936768493214165762080) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 927843783054671879) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 1026937275756085306) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1022435875017654328) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 8560226095687728234544) (lf 16712114357) (lf 16712114357))) (node (node (lf 14698111115) (lf 1080990363332509798) (lf 14698111115) (lf 14698111115)) (node (lf 16711622825) (lf 9371909873022863589454) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 7674638245168773726220) (lf 123710025195735) (lf 123710025195735)) (lf 2040033)) (node (node (lf 8338730055520019054755) (lf 1008908582789791790) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 9371981942711529554020) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 8191147083631627206676) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309887))) (node (node (node (lf 7379454317793767374980) (lf 1026915279751708679) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1080977167783411766) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 1022435873004388378) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718383) (lf 7674692299359418548256) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 15301910628) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9372026955618059157562) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1022431477776384068) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 8191291220809935880252) (lf 17114800375) (lf 17114800375))) (node (node (lf 4093911061) (lf 8855247897879028072492) (lf 4093911061) (lf 4093911061)) (node (lf 9224227823600260169882) (lf 1117010369560117334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587343) (lf 6125012664882062114830) (lf 17114587343) (lf 17114587343)) (lf 3244303)) (node (node (lf 125906229502117) (lf 1144030865262624814) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 1022418279878557708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 7674539171474529533974) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p26564 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffa1fec03707f90dde39b837686f31cdc1bc437b8e6e0dea1bec73706f916fe2cf85be8b87167c2e150018cae40027e4c7351f913eae0238faa9ecf00dc7b34f19806e3c6281ac0930c8937f620e85a307d21b2a69dcd3b1b4e05c46fe50338c7a09bc13686cb097f12fc2608026813318f431d80991f4540c67598ec106763852817c6670b9540b6235902b87ce106a814c043008e0b1213cc65103ca09e2811d023204f012428550258b4a18f4102829aa0471c0c285850d07d2106a810c43d08860faa80fc6dd096e1b2a80ec181030a34da80dcdc31ada11846e04e8b9a9a062c6df4d8b9d12362c2308e8aa03300cc01b84db1259405e1d1839f11a94056438886f073e21ca809c59b0cd61bec809500b8daa09741d1900aa027083c2e5501185d20a82805c66f0d511f56019803720151db63b687d4a01f1b543278738a01b0ba4132829a8f6f20ec3db500b8a7213527c4c17118cd3c8e12e8f228d531ce47c486a88ffb20ec3fe5009a00e352c0b88e32a00f05a40be8d429f833f043ea44f789ee1b2a7fdc033006a3fea802c3030d95400e12e839f06d14006018803505ba098414d4fff8f721f627fec1e5194d208e0198031006e34e42d48d2e8ff7208c42487fa9ff70d741984ff98a52142240ec83b1039201633385c8892312440e2880510621e823b9c8410ee601827fbc4911fbf3f7c0304fe380c23f8c0f34ff58daa193c2cc8331065e07841c085ad0e723fce40d884910a93fc6404878f90961e3a489c46109d6244a7f3cfe70f251e1e42687869fdf26041c189929fdb1f0440b87829fd703bc08f4b6196c22e862ac8ba08943128403f47c790921f1a7f4c6d9107f212441f86ae8efb212c3be480b90163f9e420879e8ef72004426877a9eff0cec7bf4fe581ce01fa7f1c7a50ee11f1679487c49fc3148c3bac0610eea20327efc7731082200a4aec04305951e9e42087a692b7256c4ae807e9fbb037c03f4fdb82aa01fa7ecc2ed05d601fa7ebc2dd09bb19d416344d589aa1ad426e4fd587d20f8426948079092201a7e9c7e30fb53f4616d82c29f1b0b6c16348259076209242dc3a11f191aa642d87d50e7e1aa41b44fcf9e6e213a7e6cfa30c893e462cd8f909f971bcc333873c9f9318ec36285529f8f101c2e44f15888a01fa789c7371e260df478a82ff06023ea27e2c77500c13c4e39b864304da09bc78947cd8f3e21043e6480f901e1f4640b87d09f7714947dd47b38bb218623b6c76d0f6520be330873c8c4f20bc3134fa78e6e1b2417f83011f4e15527e1c7370a9e1b241bf4851896e15323b5c76b10a13f063b6884f0e713efe39b826907520dea7dec0bf09053ed67da88069f7712d428645438d6e1b2426b453f8a7e01ec2a144bb897212ec0134fb98e6e0edc3a945118e6e05847d0450b8a221af42854fb78cde1bdc1d2873e9f6b21244304fb388a6113c0134fb18de6199c39f45cf8b36173a7d7c5a10cf2105c38485e69f5b091c12085bc9f5716842d28222905b189c427885d10593ea622b8fa788aa009a7d2cf9310c13e8e2d185a5004d3e8625e85710aa93e7e37a85590e793e764288853106920ce78b88329f37198439f4f9983b608a27cbc0bf04d20ed41634f658b3e19647b24f959f12216a7c9c84910453e4620385ce9f1f3e1c1564f8d85ee0da27c5c6370c6a1532413c7f1104d3e2642e884e8f7320ec3dc4f878f7220ec4314f85844219ec1124f83808e088433d8f449f0300c47bc81109eff0d5403087cf0eeb20c43ba4f7d87c2106a19ac0350482074c102432b86561adc19a40a180620a240504f7b897a153a7bcc0f901ee1b2a7bbc2f906ed3dd601986dd0dbe045a7b9c43b08de129a7b8c6bf0d9214226e8cded046e08ec6e882851bbd3d6e2ec843f1eb53dbe2d085db0c893db60e9820304021b8c1974f6b83a6080a7b4c32f06561b7c371824d0c313d9e2cf85a307f53a567b38e95085a3a7a748ce91084e10947494e919d2e10b47484e9b9ed23a6c2128e949ed310ac2188e9088eb11d41f384189ecf10d42188e929ecb1cdc13286449eb7011c7ad4f63808e091403f4f6181ea04427afc23b06a13d7607a814d02213d6e112802508393d6621d846d09553d5e34a84ac9eab012421f807e9ea70d8c30282049ea3168439987050d953d3e1478f4a9e9b03d419081109e9700c405047a5909a1e927a3c0471e8d3d161208f449e930f0c1ea83cb1d8d3d1602381d304490ad615a8f449e8f0894009807e9e8b011c12182268fe3212c3f84f43889201fa7a0c1611e7f0eac7994f27896e158639a85611e4d3cf603985409e771a042434f3982b6057c0134f3790ba1f5279ac2f70dee0dc4254cf2b0e7d128e251807709513c4678885549e671cdc132839506f53cc61d1866f04ba1d0c795836c9e5f0be419945bb8b3e16ea796c35d065d3c9639a8f249e4f11442a64f218e6a12f42b684510aa91f5e36b8653071a1ce23a0cf270eda213c79087d70ed6217c3a087430d3e187c39c4f2186d61a947904f2b90be3ca642987d69e4f1f5442d836b0d521d02792c4bd08a215b42a64f2385ea0da2790c36d0c421ce278fc4450c353c7617b836e9e370bfc1124f1987c210e436d86dd07f93c5e42e885a9e2b154c364837c9e27154c788c4c3098a009a30ac3e70841184e309807d0c29) (q (ReplayFast.packedGroup 6 0x121a092c02100360494859513585560842899c30b03cd44c6095912f81fe03f4365512d810e0364051512ba23e1da2894c0ef0215421e30b90870c39449e2e38212a24b1b840fa91238cb216f2890c33d0b8e085288fc78f0239447601480d10ed1446e2ea84ff0839078e0f183f0a2331b8c2e151178fce1e6288ac3df07dd121603980a288ff11fc2424e2b808200f471551138cee1d4a888c61b221f01e42a3510d81d212b2885c0730a8d442608e800b0421441e35886bd09ad44160a98546a20701f403a84aaa20310ac3b950ff8c5e190c14c50fd86b20f7287dc237005a00f40998fc4a1f304ec07784eb024143de2a385410dba1c0436550f58b1e12b2879c471018143c62d783faa1df0bf41b150ed8b6e0ff2875c5b707f543a608086caa1cf075c10250e5863a0442194c24d00423de419490e38b6a0812870c2410441437e2db861ca1bb008c1fc50db899a044a86cc5010255435e07a8112a1ab1cbc1b150d38112028a868c5b309960ff2867c73f219b3cac1b450cb81ca028a864c4510aea1552863c2490409431612582029e2b00dc78a50c3897a1432860c8110e253fce7f985aaa17f03240638e64a17b021405750bb81aa032c6c250b9805600bc0168dcca16f10cc68750b59a0a32f42e38d1297b72f6c2f68bd2a16712fc28650b18d7e1b24286486588722192857c81110c142b60e881e6a1570a1410150a9829e045a853c0d9014d42963378744a14708e47e250338cde285a3bdd03306ed02763bd809ca1431b94365509f8cf21c2420b85dea13b112c30e4f2387063c8a84dc39520c54266376883ea12f0984163509583ca0c3a849c2f920663dda806c6e32019424638486caa11f1b8c2dd508d8db64142845c087004d422633f9068a10f1c042f3507b875241ea842c1ff0b79420e7d29012a103166c37d883ea0ff0be41bc507d84de0dea83dc26920b141e63678b9aa0ef1abc4274f2d8dbe3cb27e6c643053925fe17b836a86eb09141134165871e0e444bf416382ca058c1ba8fcca0eb10e41fd507389ae135437083faa0e312d426b506f8dca0cba836c073095941ae17c832ea0d30ec43a9506783fe19642e1506580e61522831c26506ed418617c86caa0bf099482c505d84da09bc25d505b83e60a62828c70120a141661c98f769f6b0ea481744f39f6a13ca828c6051f5b177c2f286290cf63eb48288220a0af12dc26950559f2a1ce2829c67b0bbd41460e985bca09f0f8420c504d8e723f3c1b5504b8cee1c1421e844b0bbd412633b87050bce177c123861ca08f12d426940b584d602d41635045848e0882821c1db044141061f787e100c140fe13482caa07b0d14196503b84a6185a81cc2530c3540de16382c904ce0892817c26906ed40967bc8110a03f034c808c7710f820b5a806c1ff0659401e37085ba85c30b8416f807e9fd713e42a34fc784a2185a7c0c2e705ca01fa7b6c7710f820b627a9c55f1e9b12f42a64f3584ba0dc2788c2510c3511fe31b847e90cb0f8420e485d84963d4a429c59f204921360a58f8090971cd47884849806a3db2423c6f91f8d21061d08f34907b166c817483b8e6a407a41cc17f200d20c601e8fea900b166c402482b8cae404240fc6572019206e0a68f4c8b9b166c2e645ab8b3216aa2e4c59b0b9107a601681e883d700b40f541e7805a079a1f7c02f07dd0fc601783f0813b00a404e4121807a048208fc03d023d048e01e8122823b00f408e410b8056042a056c03b015902be01d80ae816700ec05940b1807602c2109c03f0425085601f8214842300fc10843f3805e0fca0f6c02d03d9085e01f821688170104205440d80821032204c0410811172e2cd85ca8f6b214c3da481990a62062357c85d0d5d205e42e881e8fd720c43f547af90621eba3dfc8310f7d1e0641887808feb20c43fa47e990821fa23d6c8410f591e4e42087928c4f20ec3134813907620e2408c849108d1f0e42487c28fdf212440d47e18fc21fba3fcc7e110211f9e3f087f88fc7205c41547df902e1f7a3e0c8170f811ec640b87b08f53205c3d44765909a1d923bcc84d0fcd1dde42588128d5f20f435740618ef201823b8c77700c11dbe3b880608ed31dbc030400d8ed200323b3c76700191d963b2800c8fb71f6c3f188650e8916b62cc85aca0570124815502d809240b2810c5a320413fee36f8ffa9faf09847eb4f99808e3e627c1c2411f053e160238f848143038c0504fad8b3e3eb27bec0491ef93e5e3408f969f3f19b47cf4fa18e6a3e827bdc7351ef53dde39b8f7688eb012423a4f6b84823daa7aec0331eb93d6e1238f5a9ec300cc7b04221808e0882111c0470445089602382248453011c114441d80921072210c0490841106e024841a8833012420c441f8092107a30ac0490c291d4e3998752844f011c1134203806a080a78dc0471e35154639a85508a9f1cd42a7437f8e6e0dfa2aac7350aa9153639a854c8aa71cd42a948518e6a2142052c0310149028e01880a283bf16940ef43eb8b460faa08ac0330229044e0198112822300cc08840c1808603022f3c5a10bcd04ae022812a814f00c405341178066045a2dec59f0b7917062cf85c08bcb16842f245e38b42178a2f0c5a10bc1177e2d085de840300d41004205806a0812103c035040d0fee01b83fa87f300dc1fc43ff806e) (ReplayFast.packedGroup 6 0x139c76881b50366425a041c023046e3a9411f8ed3198a331c115802104623acc11285d7225e485c37290ed1d921b7c2da834501e603f442482730bb23b2c6ec80fb1c7a112c9348017002201fc30e809d01b6039c3418d5b1b323b342308082a4c3051c9328ed3060a03cc6ec80fb1c7a08ac00b801124c205a403f81c91cbd49a60b48e5ea4cf03847a5526581e6376407d8e3d047e3b040b4926387b2397a930c05f00b603b421f84451d963b2408587890fd6445292fc0a31ab549761128eb2a4b70f8421c83f88af31c1c2bc9222a4b30f647605257896e154a92ac43d0831002600485851da149468968d98a49b03ec09547ff87be13bc20440098012164c72f818502de356c8698e3c8013164c72f800901b24932004c0c30b26397c6cc925101ca3b3423181811bb21334764842d091a200c3ff87e90efa0fbc00480aea4a703cc09552518b26493e72f924d830a356a925c4b70a9d492622385910a8d491e118822d1d820c84752510180824402922c011002e01fa921c1d70605003e007801500fd0c8e7bc8112862b0c8c18a86caa483109c22f848ca47f111c07384a4a47b0f8c1fd44f9888e11b427c8418a47704447ba8f78a4730c54102523784a6186291ac3e110ca1064919c6790bc148c608184b702cd48be18f8f5ca45b022c0468644901f148c4078356a1db1114876522b855602b28c1c241230548a61ef85c70815436e07a90da891f12d4289409d8062038403f4083885a032c041809d091d43d622390f4a44f10941ef840907de48963bc87f2a44719f43a952218d9e1ce290fc5750a99487623b847b0c89486e275811ea43310fc2ec902aa1bf111486f480b9016146a90bc5b5066948563b887d106a1484e3d88214a14700b409a803d086e428a908c47908313cf603b8f3c83d708b40e881eaa313034c8c442b381220acc060520f887211e48274f4381d23d0a906c2b704460074060520b805e10bc7e25209810a02b241cc8391a4205b469551fba3f6060c0b68beea40f18f42cf85a52402028c03a80e3040a0a62902c4eb18c920662d688191041480e0478fa2a34747b48d152018c7a48027bfc13d1efd30960638c24a4030a7c863829ca3ff1a1464d4b8d8be22e32680c5eb168933fe67f8d01085a343a8fec30d21591a5e34b8612a3f731cc0b58c00a3ef18f4363859f0b4a1acc14e8299234a47da863c59f0b4a431a8fcc0d7019230928fbc32f040947d60a180f30225329e6538c39060e30ca653c3090616329a67fc435086233fa7f1c1d11fc547ce8f9817f02da30ba8f9cc3902d231ca8f8c0cd01aa30228f7c6851ed947b600a8063014547ae19091aaa3d3021c06051e7a3ce334c1178cc0a3cf08f41198caea37b10f48de51e582aa10f42a4503b8d3240ea8f1c6270fb20dba8f0c131026e317c8c88c42a3bf052c08b4b97972217ac5cb51dd96362c5c2f68b149fe3047c7f8851aa3b703d408a51d9901a148a8c8c1432321475e3be80aca3ab117c7fb51ab8b3e16948d551d38bda17c45e851d18036028a8e7c471083547362d48c96a39704c408f51c98fd61e528e3c041007a316a8e2c6bb0d8a16842d1850f0a1a11b420d51c3889618628e0c59f0b4a093410251bf8fc61dc28dec5a10b4613e420e51bb88820fea8dcc33b1899469601991a48fc332b4624830b19c5018603087e107e546de22080e5095946d6650816f0302469c6428c4900ca3d828d9c181030a2faa8d8d1a10e61336665285a919b146be8d78bf302de06045f7917b17d546be0c281790316319c8bd8c30a34f05bc8d351898ee646228d6c15f02b63e8a8d5c24b040946a66838d1109d631828d3cc85030206146248c0f234b03d48d1c0891f4546862cf85a100f601e430b519f8cc21bac39f50858dc642123d9c43f0f6546763ba851aa33718a431882c6a33310a41ef840d0a3e1fd4406519783b60c0a8cac3352306464e32c85baa1b3052486c519181e604423d9c2470f65463e1f083fca31b1774112518b88a2120a282c5050a0e1b2a8c4c79f0389461e1228224a30b03cc0a1812aa307074c1005181840a0cd412685e0a2ff0bfc1368376a08b179c82285dea2fb170c12685baa2f7053c7b045ab8da216aa390c3dd0e321c843655179808a010c0e0517782c23e9e7d3816122ee0dfa7d3c6c91f4d45de321826d04de212a8bac6f70e7d44fe89f8842a2e71c248495171804208128b7c5a10e12428625a90a0a2db415439e48478b36211a8b5c56f0ea5205e40b884ea2d3215c40986869f4f155422b8fa6a2cf105c3848508a2cb17dc388516381120dea8b0c16106f1457e2af8f7aa28b45142d6515d8e7e188c1b4515b888a0fea8acc6050e61455e2f482cd0d11455614c829f05ce028a81ec45507f527ae4318861103a20442d6871303c240f2449c89313d6454e1c489d8a2a31afc19649eb8c961ce436789e90ebe27aa8a1d14310c527062af85089127192c44983810e721b5c1c989c0a29f0be48a748939122224c4f381611e25453e797832d029a044a8a6c5b709b1452e0ff86590531452640c8834a18343044305147896a151a2d5c5f70b55451640c8844a287204c34451418d7a1cc289fcf170e7944f636b83830e71421632c9084a2770e844e550938e6e424a89cc8330d0d410e30590430bcd44de25184ad01be))) (q (ReplayFast.packedGroup 6 0x385402f805b01da137c105c40d0fce1e6408f41e38046054476082371d4a08fc769800921da3b246ec82311d66020c70a805f00b603b418282fd065e3da436f85c50bb23b2c1ef83c31d9e078c26f840d0fe61e1c08541e38a8a054c828400982a2002417e906e8013005c0088021003612ec6ec81511d8208fc76982371d4a08c4759822b040a438c2db84d9044a00240a88ec1046e3a9411f8ed30b6e3b242d380170022008400d84bb04623acc02f8cc5198e17142ec85d70c0a3b2c36583df02020fc471e87e50fe210340b484df220a397a0a8c1511da608e475280210456082c10082050cb208cc759822104c20a740f1801b1f0a1b8439083f7090a491406c83c5212d082e115802102a23b4c1198eb3044a08e475280170022006c0f184bb00be016c0768cc5198e0c1417e810d062a45bc6ec85dd02163b2c3c287890fd6082c7678155001243dc22191151d91082e3c780831c2a016c076921a82a3005c00880210036078c25d822b00463314663820b1bb20544765843f23ca3acc1168ea50a361b9418a85d50e36446c8a686188a371c9410290e32299082e0a6810d1fce3dd41b1415181063854115820b060a1c9476784eb04561c9408380170022008400d81e30976017c02d805702a2083636e84d682a31c94767836302a2202c72f420b820e078c0418e1500b608ac076810b0f0a1e3c1058ec9041a486c767420d888a008c66381550e5e16d4868872521de0ccc8b785b70c31082e076805b03c6042c3c487eb0106385402f822b198e0f7c1e183f11d9e169c0aa872f0b6a112c392861921de45ba0f1c0831c2a016c02b822b01da082c76581e3060a083428d8dd907863b3c0aa872f0b6a112c26f8549248a0734935451b841a078c17e822b0042331466380f9064a491c3658eb30817175c11243c389d6017c02d91290f1a1fe428d420d83c6082c76580831c2a08ac01080231da61ecc11c82330d7a3a947598321044a08847c28dd90b8a1c04384820d0406102c76783c30cae16cc42443c383c6008476982391d4a08ac1198eb304423e141908dd9041a080c130829d078641460c08e5e90930ffc764440b84c2017c02d805702aa151429f844708863b3476483df10920a7420581c51cbe0f0e1e1885da25a425a205c79b0fe2102c2309250909318bc1498d5b109205f472f48498b0e1534588420d8042082c3d9822b1da608cc75982250e121c042e280830d623b2c70a805f00b6015c2d3820d1d9216ec1ef86550b663b3c0aa85450a7e111c76683f10ef21e7440081c5248221222d9c05b09d646642fe8b7c841b3b4c11c8ea503c607fc1908dd90036437403b8f4b1ab605f493141e3841608ac01080230b66078c769823904663a9475982050e420894828836300f60fe20f1c5b304163b2c0418e1500be08ac0108023198a331c3928ecf09d6078c2d3885d044a3acc1168ea521da3b241ef8fe71bb20fc43f287f10f1e103410690f89fcf05347bc871b06c521760418e151d9608ac3928ecf00b6015c076905106c6054472f81c50f3620263c7921a83c7020c70a822b0042008c6628cc7040a3a941168eb3044a17142eb8f791bb2078c932472582aa43520f1c3df00be13ac20687f30f0e1de40f145b384163b2c0418e1500be08ac01086b10f661c941b181551d9e13ac8718ea5045a3acc11285c50dce169c2d98ec907be103491283f08f6708ac76982331d6608947c285de841708ac010820b0f663b4c11c8ea510121b6c36f82049013082c11580210f663b4c1198eb3044a1c0411c8ea5198a331c7bc880924b61c82404c20b05fa3cb23d9d18d04161c340418e1500be016c115801100423314663871b087e1c9439791e51ef23b3c7598dd9045a3a943d9860510ba48e418291290f0a1e343be87f91fce147a3d9cecf0106017c02d80570036005c008802100463314663841b083a116c26f84bf0a1a147c3658479101204046cc877d0f6547962ec8224a31b0d841054fe78106385402b8023198a331c26f84e9242e106476885d508b648443658d9902061ece85e8e3c84171ecc7f38dd90416498a7f3c22b00423314663814d1ef20d8c923918d1d65082e8f28ecf0416137c02f805b00ae202e40581c48417020c70a805b00ae08ac0e2879b0f3a1e3c3c3820b00f60d8c18291288f674794767805b00ae08ac3d9836300f605340a88dd91cbe49b47f3820b81063854076820b1da213a48e5420b8046106422d80831c2a016c02b822b01da00849088d99023a07143cd877d01620a8c10582211d6549b60418e1500b6015c26f8fe710611ece35a86b1198a331c18a86e31d4a08b411c8eb30f663b4a8f2c0831c2a016c02b822b01da005c0088155087a479403f8545039a137c935ce5f23963f9e7f381c483c7017c02d81e3225149967649261888a0ff290bc43f083916d60aa844b0b6a3f96004854690933b442c38e5e8e4308048c982048b6b0554397844b0a89020e07e80ff0456020c760814724c20d8c1ec85b48ba7005c00884411fc916d66628cc7078a1c820a2c0e10145020e0798dd901f638f4041814524d1020e11f8ed3045600841188eb3044a17647658023046e3a946628cc70bae44bc90b86e521da3b241ef83050b8a08841a280f301fa21242e98dd900be016c07680831d9e042c3c287f1081a) (q (ReplayFast.packedGroup 6 0x1d4004801b198a331c2ff88290f4a078c7bc8dd9061607b40b882731e96356a0d1c09d004601f400884df0216040c1208ea5005a10742e28ed300f202bc767834f0e1a00f40048cc5198e068c71e80b31e323b242d48431237e17fa0d1c023013a01f476980af1d9e068c2188ec907f213342d941a3813a008c03e801109be042c08182411d4a00b420e85c50832116c76981231d8201e40578ecf069e1c3401e800901da33146638fc50ee21dcc3ca87e30efe04742ff90bd067216a46cc8ec71d923c640cf8f790a89042e0918ec10022137c04e807d00f202bc767834f0e1a00240768cc5198e068c1208ea5042e078c7bc8dd906160c5408541e38022137c04e807d00f202bc767834f0232078a10bc09d00fa01e41a78cc5198e1c7c05941a380223b2c769812309be027403e8079015e3b3c1a78119198a331c75990310bca171c0d180b30dba2a2a0d1c09d0232004426f807d00f202bc767834f0346078e35a86b70dbe1b7408b8104834738f46628cc702a33de42d941238022137c04e807d00f202bc767872d069d040e20c9233083902ce08190e8815f02bc71e80f51bb20a8404e40af802213a476884eb1d96008c04e807d09be10642368ecd086648446cc845b081600f408c800901da42f43bf87930ee604740168ea504960904818401183c6397c00881231d8100460088ecf026a03b408f80111d9e04d40598dd901ea02bc71e40b38f321fe43c88787013a03b4085830b1d4a093476984370e1e147a057c79701661f440088ecf026a02bc0f18e5f0232027403a807d001205446cc8595033e3b1c19c83550e1e3d5c769415182ae02a41f940b38fa21ec40088ecf026a078c72f809d001206840d18d991d8e0ce41aa870f1da6091c1268eb31d4a074489a4011802236640a88ec10266078c72f80af0b22027403c807d001203b40118cc5198e047c3cb87950f621f4405984f903463b2c763833906a20d54182870d249215242bd84fb22061a54769842b042e3acc1208ea521f60c2c0628dd91ab6133c426421785560f0a059c0ed02a23b04099809d03c6397c08f87950f021e5c3e887b10022366408c807d0012008c768851b1bb21c7471e81951d8e0ce41a8830b1d4a090475991350556001c059821708b611942e2841b1d951c7608c81e31cbe00440ab83f28a3703d41f9c3c9038100460a88ec10266078c72f80af0b22027403c800901da006c00b80110042064c0cf81a1023e3b1c3cb83390fa20d543869249097e153c54e415183c6397c091cf49013a0914759824b1d4a07441298ed3015e01f40048023067a048c3cb87b1042a448489a85c51d96473c6cc412381da048a057c1e31cbe02740768ecd015e01740978133026a37647608ecf048a3acc0a88f49067a048a0a8c09d04a63b4c1258ea500fa008c3c8877902a23b242d483f282a313341fc40af804605446ec80f701f202bc01e809d00ea0024076801b023e1e3c28d4151805600f404e800901da1c740a888311f8a1e4421a87871da609341298ea51d820c2c085471d8f2a20c2150c2a100ea434a38dc1d10421175e017842d1f89175600b8011029e111c03f41e383c603d42e9c16f1c79121621e807e813b078c07a8e3d013a05bc72f40af884610d42138ed31d963314663842d08663b242e98ece813b078c00b814b015e02742428d5a8ba7434488d86ca890b03d40bc8e3c8417474c5ea40af8ba63b3c21e8ecb08963b4c0f180f31c2a008424280af02664962090c71d0e4e3de2057c5d31d9e10f476584431d920f7c017844b1da6108c0908ecd03c603cc70a800901da02bc76884ef0415174e21181211d9a078c0798e15007a03d471e80090042008c09a85d31d9610e4764802f0baa137c2748ed108161da43be81a103463664763920905460884042922b1d65175601780f31c2a04d401e800901da047c3ca81511f89174e0f180f31c2a04d40908ecd01da20240798e15026a108c03b803d0012006c28dd11d24bd04860f1814b01e6385400b80110242039c2e98ecf00fe3b24211844908763b4c76584eb07be146c3f283ee8a3700843f8851a8b6b03ec71e85b382ea37622a2d2691bb1146e242840c8817102c21d8ecd01aa032c72f81a11b3112162e285c724b9054606881508817106423692111d9a032c6cc43c38b8e085a057c197034238f46cc80cb010a1184880877f015d054606581508243111c090434f9fca151218ac78b0fa20d5a0f1cdd920a237640f182a18316356a14bc2970c620a820f1c01b028905469288d5a8243054c07392448107048402fd11708190026010822b00be020c70a81511d8208dc11f8ea51da6002421f844b088a3b2c7678ec9062a37641e18305068e08142d381e2862b0544760823f1da608dc75282311d6608ac0108cc5198e0c52004c1511d8208fc76982371d4a08c4759822b004233146638009062b102c194400982a23b041188eb304560084004822483c70f7c87c91c907e1002601181511d8208dc752823f1da600248768ec91bb208c475980831c2a016c2e285d91d96078c76783c309d60d3c8cc41e38046054476082371d4a08fc769800921da3b241188eb30bb23b2c1ef80210456078c10286050bae17148718dd9198a331c18a854502a6397c28d86cb0206121228dc101090b05a471e43158106) (ReplayFast.packedGroup 6 0x180e2bb83b702c2450a262c6030d39130e383857d1f7109ae26184c504d6191292ec1b70ea206e292cc57f2445440e2a29102a4a306246a052498cee177a834c7070cfe41a2923c57d0ea541a62be9068a47f00dc01a85c2a4731c1c28450998b36426291ad22d014948ce7d4922b8c761b2a355c6ab06dd3ea617d8fa8a453102c36552258912165a861c6851e0d14be29787032185200610f90dc8ef31de440051418d6a450290fc16106f5486e4db85eb1371485e38085dea41b0ed4874445d88ba189a905c0470092179a3d7c6430535084610887af0f29088e03e822295f717a48428afaa413197c2f886ed0b95481e40187e907e148062f886ed0e2547f63d88766a00b008c012900484d709ac1338026a3ef11447de51e988ae1154205802703e60cb28f2c59b0cd2189a8f0c4bd0d95475e3848808a3a7055c1b751cf812611628e4c68108a219128dfc08902cd440e0598166a1f3098488190f90fe60a628d1c5e921090b4e17d82d2a33f19dc38285e0a333110c1fc42d384c60b4a8c7c62f0c860a7a8c6c03500620a5a8bac4430b2d1aae3558626a2c7429c0de43e387c611628abc14d21ad454613282f9072e0df28a6c26906f54526321837ca2870dfc31c86430ea61af42aa5135a2aa022414f5133a2921a22718c0e3014d36ce6d981811c6144a63328688a24f1c042f0512187c60fe286ac3b521a938c66d981751c613a2e7458181030a34b26d9cdb302de36e288ec049082a009a88dc6370aa9444e0728150a22316342a6510b8be22f7a881c29d225a0b0287cc85d053943de0228043037d43c692d85bb087e43b2877c1610ac63f0e7e186430aa143b68be861b0b753c7e2de8f1f0b8543ae32c82830b7a170c2228f109f4f05842b18fa6a1d315a405f81bca1c7170c8be82009f7b1a047de50e184d20ed41bf50c5811202923e4c2f90f9203d479790c5065d1f2617c914f040601e41258113065d0cfe12e82f7041e0cfc15687b90f91437e3589150a0b7098c82d50dd8cf60b0c8ab85e0a1b717a434450d584d23dda868c0b908fd430632786d50b593ea636482fd1f52155285dc54f0aa213147afc457004d1f3e26184550a990b4e0f981de85a342ec8cf82d105a6218c3e787b9007e00ec15747cfa33e218c40e85ab10c2204485d85f70dd64304388814124161f3c7af50c18bee43048cf50bf84ba19ac8f150bd84a6187285dc6610c92467c2fb914284f3096413c50ad84c2195c32250ab887e1062847c6d90bee413a837c6491631419e00e826322a94186052808b22c5206632485eb1032414282ac3a5209e42bc8cf44a1a0aa1cfa24fc49f09413c8e89e8fcf1e4541462f59012971b17dc5c6504f86961bc4389480f8282203a821c5a121ed1dee39b877a82c71cdc0b147d18c961f4281ac62b23ed40c635f90429bfb01246fe44a98dee12a23bec4370ef904863758120a05b18ac903412580da04927f3c44b2221214e31588529fcb19848ba4769886e1da27edc43124513e0e21c92349efb04d490d4f6b845a47f27b4c13f23c13d5e01891a29e9b03749064f498466449a7a1c23722651f2e38287ca8a33052428c4f19889243c228dc43f0a350f0e22083c29da7054c9244ecd849648e2765c14f21b53b2612690de9d8311148754eb38b2248fa752c451243d38f611690ac8b5719242d54e158c564802423c669108d366612490aa9ab7032c85f483d81ae42ea418c6f31079206e0978830900b1bcc40247bb8066206a16bc0c905ae475c3dd4cc78296435a545c439231d213606c91e890931c1488948298dc6419a405c439209d202621d902c8fe7074c7c147f188723df23f5c0351ed51f9634080bf059512a61d084a910b5102e17e840a8fa341548ba461f8c3e188486747cb8afa444a3e2c44b0a911ece1278fda8a3b094430e45198a0604aa192c14d022e0c94191405d8a32017428e479981ca029a3c8c6e10b811e36010812a8f1700f409a87728f13080484782028f0f1b6c2de42b381ba030415990348f0b15ec285478184d60afc81a477d847e05043b947718cae1a723b4c1410e1e148a397c0e302a11c9e31c8643090d1c9682486128e4718a431c82988e3b1efc3d045d18e06144a2dcc0e50b6b48b405145b384a23d0a2a2c097012a1912290c0e904a21a64177451f81ce12b228dc5d108de106a27cc0892195102e17d8026878716e41fd435383a643821a1c2f706861f141b443518e6e41821a7c43b08350c5626a84d30dca3d82164c07722150b06164863905810a8636b916c842f0be41c98f2c83db168c2cf83fc83c712f42b7854c8347052c08990d701f2154a0a8c0891e95048e0e58b1282431b3c8b6410b84ba2102057c553032e153204ec5711e9900467e2880d0a4100260048e1501e616d2004c09d00f201f46628cc70022137c004812f026604d46ec8ec11d9e04841a740098022027403e84df00f202bc767834f0e2e048c760801109be027403e8079015e3b3c1a7870d023200240768cc5198e042c123824d0e4640c47528f791bb20c2c1a9911f0f95042e00884df013a01f403c80af1d9e0d3c0118cc5198e3b4c085810304823a9410b8e3d034616a47648f1902a1068e00884df015e3b3c0918ed302160274011807d020609040d18059042e38f4752841d0b8a3b0403c834f0e1a)))) (q (q (ReplayFast.packedGroup 6 0x9341014fe385fe09b41bf4fd187ea136a7e7c1e519513e463348f90972311541f547fb8cfe3f423edc089004d1ab639a91e08d4f1ab435383a30fb63cd2234d2790ff611a256dc1bb011e06fa542c2d1006a00cc1984a6185a20be49349172864b0b4419683250665079e7e792d6800708d416a87bd0f4e1dcc00181e693f700fc7f149dda2361d4a4cfcfcf201d1b961d9922285a30b4437286e38eb62c4a168c6e505a22c72338c671208909c60ea82708dbf159c35a86b10a62049c28646278cf2105c95981a5090d153e1d284a085a32e4485786e30dca0c1436686270a9e0d941d182d10ec24c3a2a7c54f0dca2a14313866f0a9e2e44371864f0dd61b9436683a509422b6c1d5905f0722267a313c54f215e1b944fd454fa15e2e4437286b713ba2e4436f85570dd61b8c37286b70d6a19bc2a78fb70e7e0e8c530454f8c9e1664431854f0a9a0584226862715794c3e56e92b9150d42be5c8907b215e4ae43728a6ca15f1b9455e4a619f16298236fc6df0ec242ba4eecf8b13ba4ae44e55139a5722a0a857c6e5162529f695c8a7c8dbf1cec36f8763261e2e4437186e50c9e42bc2448b19251219842fb9138a15f1b943718b91215e158c0e58596892304fc06a8490a15f14548578b1893fb19b433789da93831ad435889c085a327f495c89cb151a0974168530f8dca2c424fec6610cde27f2857c6eb251242bc8b24f1d84b63c72311c3870c4527864ea83a113c145861d28aa29f170e4c5ca4b939f6e2a625c8c6e50dbe2c6a544c0e9094d1b8e54486e30dbe1b945c84adf8dee188a544c6e50dc62a2435b8f8b17264ae456f8393172a2e0a7c5c6e30dca0ecc5c186b50d6215dc7c54b9b88a215525cbc041007e49e25cac3ab22c10eb61d690590c721d4a5c7c39306f12e36331866513f12d465c78b9b0bda2e525a7cb8d172d2d365a78b510bee2d32986c67d08f94c2e23e9309887a10722b9c4510ae61532983c7030e6149ee174927aa60b404411d823d0e254b8e22892e2905f1bd441753038dd61cf28e4c6e10b79099e13391c8a6030ecc2bc52ff82a601fc21e844708fd4bf625a85290a194bee00e802102cd0ac612181d905620882884c6ff0ea53f8e1168fe28f5b1e4c3d69108a5f30a2439752f7888600dc02180dd0f654bd6925859725e7052c7b04d499a92062c6dd52a7a54e2152978c4b71d494ac6958829c9fe33fc4000919ca5bf4b7c39c52758d8e49d28e4c735239104960328124898b1954262525b8732496a42dc6f510b549e637992788a5f157c29751f78aea47da766c1d71d994bbe7aa807f008611fa895c03f225527ae36889ea97c317b45f052eda28603740df501da03a371c0c58d5487c7024c1f152eb888e1292924c70524914ba60ec8228a5cf0ecc42451a3904a468a972c0730949419603b9064a5c702fc79d52e197be26e48428a5aa5bf3f3c80152dd873e271a96dc3b30f95400e17b9002a5b3192c5a452d784ba0da2959c70925654b561318220a5a70f841fd51938dc2464a339c67309014b463308686882b15c420a44c58ce21312967c15507b93fc609a8ff08a6f135c26d853707f54b361fd84daa5730e2495c46278cde0974313504f8da6413a2d5c5ab22ca0fb428a84d2a597063c0c38d4ca2cb1b448b252c98886136a963c45309054b161f684daa58702fc1d782db0d02425a848c1cb21214b06130867505ba0b0a95fc50d0e121fc295ec3af05854aee25a85250a16143435887090fe2136295cc6f10d9e188a95bc5f1108d4ad62b1924aa567105c289485b8cda15643a2462385ee0e8430f87390c46216a958d12d05894abe03a807306c50a1e38484110a1109f613e82870c891db63b6827a8c0f181c38486710822177a956c1b903760ebc426410b8cde042a912cdbf030e37c2874c7110d0e14549125091875e43a220ac4bd0e6a1c2484884150a114a560399294a55719bc32984a090b7187c2504623909e188c79b885aa123168484852a994323c8c52b47d18cc21f42953c7c3061d4a964c787d714613e3633f8f8c9f173e2c3a952a3a25a0a5a261c63909854a8603982eea53f0be419980f5229d4a76330866d16dd4a6e0228043036d4a36856873ca4b70b6c9464fad8b76496c7d65299a3ea142a20ac2fb1f52105479c5091897a424287cc2db21f14a5e12d84a8a52b049c0e39142a52717c43788f931022482419b8712a523215c42a882510224a427cacf951f3d4a469008337241120061338800a51f0e34250528d84c2452a945d1db022a0c041bc51a3a346404a944c6eb105d4a1e2a281668d570e1412d864d0d550516044814486270bd418950cf874619bc12e90cea50b02fc3408fbd2507190c163516ba2d618dc0f15281817e06fa93fc639053949f632a85ba9ebf1f3c7af854ca4f7195c14e52798cce173a93bc5f7179d41de17a907722793d361218f4ca17f166c85f52758d66167c3f5832ca4e70294862808d0aa549c60b09148a4df1c1c365526d88a215d42a851498ae23dea18cc3190d9514460b091490a2149ae25e856f0aa948ce2b884bd0e6a14340d392331f4149a601a8033066545ae383916aa4cb105c3848679208909ae7e4826b0aa52f6e5ed8bd6a15b19bc85652638cc2192c250525f81520aba8a1c1bf0376023c06050ad8cda27ca7dcc6752159) (q (ReplayFast.packedGroup 6 0xebc1144ca7892e3354182859f0b4a0cec62b91b91f9e01e40a18205194d46e6182849719aa167c2d085a50b4603cc65391c1040a33cc03e85c719d604a420e4fcf834e066c648811123e530860228047184122b645681630d8e3f3c7da838f071228ca7e7c38f138d0e2e3638fef1f6a25dc1c589c6915b058c24b86c70d660cb445683858b421acc24b86c7065a3d147e7935723720e148998976a373125c3638a850c7a46e44f1872b06f946e635984970d8e0cb49ab85a11e8a44ca8d5cc5118ca171c62d51338c6618f495e4fcf8b421acc24b86c7065a3d140f0863d03f2288481a837d25622f6e1c489e29443167c2d082cd05b60ba450e8a2126ce193c99a8bda915b16847a286330c7a167c2d28067008622b410182db058930ee8dc8c8897b744cc8604a5b8b42058c50f8a5b075e339252dc5a10d8e3ed41c48ac686e30794652416386e216842d282a30452167c0b1820f196a0f1c1df83ab15fa2f6c36a81e110322bfc3b08af882c70dc42d086330c7618f4363862b12ca258c563816314b5308662b833b1965296e2d0859f17be18f436385a520b2426c52d89b9040e3f3a52ec63d0d8e0f1c1e8837682c70efc1be816317910dc66108a5d04ba0bdc2d085a5054608a41079013196a20841e483bf1e523224659816d06e1308617b85a10b3e2f7c1c4899f25ad2f6e24b863d0d8e18ac3598cb305320cb47f74a5d8546168452e875f17b6083c5eb4bdb8b4216941148cb5077e0e246594a5d97c21d845ed44978b3e16849b083c5079a4d6c9b68c2126aa0e7c6728cb5092e0d841ad814d2356297461d830d19514d569ad863307ae18f49b083c50586167c2d09367143e287499ec75d0bda288a610d35b0d8e0f3431e83c506ee167c2d08afd158e2f962f686198bd62c043ae8afe892f4db436383cd0c7a0f141bb863307ae4d8416185a126ca4dac672936526da083c2d0863307ae18f49b083c505861b1c1e6837726d24d6c24b8be117ca0d741c19332892f0f142d0863307ae18f49b082c30d8e0f341bb936526da4dac66482a71842083c9b488d90c3218ac34e8387070626e452d9355053a4cf424b884ca6db4d6c2cf85a115622ad42f685eb15721d7455b536b873e4da29b2d35b0c660f5c31e9361078a0b0c2cf85a126ce287c50e875d0bda4d929b4cac7041e278a9adc6c7079a18f41e283770c660f5c9b082c307b218642d08cc119e6334c6508cfd11b20a944f189d711520d9c19e8c8518ca03ec7d1808926b54d9e2cf85a1143e28842f58a1ca6cb2f9c55c820f14454ac6319863d0c560b6c9585363a32231925f1d36319312f865f1859f0b422d1c5f08be4a16f42dc21b84351a1542de85b8d12a6c732242e38ca0a6c316842d29186a6bf16842d1841d0ada106a9aec72b21c1236646c8965041e22b29adc183181d1cae0ac815d1f4518663958618a5bb4b74519535194560e0c534503b8b3e1684224903a8c331684129859f0c2618649a8844b0ec22e2c36286b309a54d661c8838913254d2e2259336985f4d2c0be816b185d4cde12886a8936f167c2d09337136d2f6e2cf85a117b54d5e2cf85a526554d4e3b5900e9fdf4d4c7f753558c7a18ac1748298a6a70e341c38a32a6a3167c2d08253088a18629a7cbf3191609dc643534d98d631bc13b8beea6973e24618534988961aa29a3c07700ea1aa29a2ccc3194a09dc5ff53439952335c1858c3aa68308ec06982d8a67f32c42e38cdaa67b00d431e862b053a07e4072807ea67716842d18501083933be677870f19a907b626681eca6730e347fe5337937a17b44dc51cda39a321a23cc4790fe14cce2cf85a126654cd6332865f143d4cce52c85eb14b54cc632f866316e94cbe17a8383061d486e2cf85a100ee01d430b4be38b422f8a885c59f0b42486a0f6c44303d92f8e5f185f70bd62f9a5f1c59f0b42442c5f1532d81e60262141c59f0b4a0a0c995c249040547fe65091ff1915480e07d9202855730ac67e82ab19814ca61c78120a64f111c2554a5d94ba29642f68a5aa1270b449349092a64b159c2854fdd888e3f7293ccfcb1f4a49e2991c6590c0a1e1a990c707097a2702981c66d260519de33b870524154c7e21e844708f942ee3e78f3921754c761c7911aa5eb10f486c8501004610627c5c2f91f1511ae428863b0c8618bc292924b097a11aa833c65903ea419a4e0c0450092144a235c46b09ae135437089c0a45b2b240b085571f860eac56449dd896e4322235c5250e6a46447b092f50a1601cc23549c18a4a457c25e923d00f610e47b089c109ad180e0b086030d7e1b244ee4f738146029c32b922c88d710ec7b984a708d6191298dc31722dd12160248484a6334abc1ee4b8f85f22e3a313c4bd08a2189a156c66b05594c5e1c3825b07464c56337869ea6270e243a0531182fa3582987c39f144548ae21d841c9f231be47c8522985a21cd431d84572451478639a922b0aa945ce2d08709082e19e495986cb0bce44bc8cb50cd88a602f4243482d8b32193c416900e9f833f041b746a98b42167c30c469f8d521a7c35290cc8d3f1cfc34f86a8a2bb0e847f2511b8c961ce2871c6f722b942ae2f385e107ce42aa7ffc3f50dc2080487187910c5e195430d843f07d50ab61cf9003041e3ffc15647fb84c21fea122c2d106a60884122832ca15f) (ReplayFast.packedGroup 6 0x168446c82b502c60e7431e86c726d6083c1bf89630e550d5e2d085a5045201742cf82d7040e0ad40b1839d092e18f43638cb119460ce4628804506ae0dfc8c8872b186a0c2c45e4357a5ba17bc0f2899285af017415a8163073a125c36385a10b4a426c2e6822925ba0b5c4f1936919620ce4628842906ae328c18385cb87a232ca16bc49702c60ad42d085a50b9a08a41cf82d70b96296c50c42d78b9a168450f859f02c60ad41ce86c721360b5c2f7cafd073e28722e6c163073a01742e6422d82c60e7402e822d056a125c2cf85a114662b1c57e8be50fc1173611686330c7a18ac16d885d05350e1645d89c6845b18cc31e85a11e8a431c161405d8b4216942e68229092e0ad40b1839d0c7a167c82c805d045a0ce419b8c5106ae32bc2148a1f114e287445585ef0b9a16842d282290c7a058c1ce9059056a08b419b833918a20174022835708520e1465945ef84761b1c359832707a630d47fa8c89027217bc2f5901e885332bc15a81630d761b1436386b3073e0aa460c81a503664784579435783c20ad40b1859f0b424d5c1748a21073e2b1c57e8aff0daa2062116c5cd0b3e168431e8163073a416415a85a50452125c658936b143a287c11685cb05af4cf49b3422d8b4217342d28229092e32c431e8163073a416415a936b00ba167c857839917b6335202ec63d02c60e7482c85a10b4a17341148497056a0174658936b045a288c3af8a18845b16842e685a50452125c02e8cb111b21b1c54286b30662058c15a833d18aa03cc7d18081065a18f41ce905907324dac4bb87990bd210a4116859f0e1a184c34183d119864d1416b90a71839017624b8163056a1e642f48429005a1acc363832d066218f41ce90590b4216942e68229150a0c14319859f06720cdc11b8c51008a47d4079814302563e8c02e86130d060d5c34b834d197a112c0f690d90a4a13f499b86a9196e32e465f90cd195e01d43e984a519751f4e020842501ae475234bc5a10b3e184c15a8163066e050434b83d30ec21a546578c89197610cc4a6918886af4c3c580405d89be1c342948cbd02820d5c3e987f900b91e6635984970d8e0cc431e8163073a41642d085a50b9a08a415a86bb0b9620dc19c83370f3231445f091f501e6050c09585290e6120de24b8163056a16842d282290b961aec2cf86b319624dac19e8a1f143a315499f85ed01e6050c09585010e62288a3ccc6b3092e1b1c19683990b4216942e68229056a058c319862b066e328c1e8869d106e1e645fc4837892e058c15a85cb195e09dc3ae89b68b9b058c1ce84970c6618f436385a10d66173481482c3058e3d14456832d06620e643c990a707a6234c3ae883711ae26da469c83711a6235e9a7816f2699234e88589ba906f3214607816b194117360b1839d092e0b6c1e885cc90431a247ce911a8fc3338c3f0833926c50dc64c9859f15fa125c2d2820706e228ca2e6c6330c7a1b1c3599275065a4d5c16145cb99c60cdc6604429994a32b419b88ad19450ad615a83d114ba29a42e58ab705d226249ab83870851172e15a8a5d07a2168455a85cb13ae19ac2cf8ab10c9e0b3424b86c70d6617ac3448837106a1fbc3b590c1201e078419693508b970ad424b86c70d660b6c4c4935707a2297419693510853167c55884970d8e1acc1968c1e856b30842d08ab511a6235c2cf8ab1092e169436a85cb156e1d7455c85ed0dda338c6698821041208a47a282a3056a0e041e9900f1942215c42a813d01a6209440893050b9a10a438845cb9842168455a859f1562125c35d86b30bd620842e586ed0df22ae454d87310a522a42410cc2119a6058c1ce86330c7a0b0c66082a513ad172e2d08ab50cbe167c55885eb04123d142e582b510420e049a94c21955a296e2cf85a10ebe1d84309416382c6296c3af8aac94b7167c0b185a11572296c309876115590ad62cf8ab1092e18f4363862b0d660ad260fcffd1455296e2d08163156a167c55885ed19fa0efc1e48cf3030e328215ac299065a262499c8a2a82c70ad41e881628c3316842d2824304490d1e1a380470c31257661d8c8e8c3318cc31e83b512ba0d1a1a4c08505ad0d1e363935c82c70d1c52d82b502c6125c319863d0b4216942d183af2266335c1638cc9069208947a280bf00fa32a420d83d3005a33d464a842b027a034c0018273214e16841d791331992300c7a2827719510d1e15a83bf183e055c1a38a5b092e18f4363859f0b42335c1a4837f06962b1c30c8afc983f18f43198a5b2052125c2d083af05860b1c63b8f4526861e4e01985a50b46023c07a8026868f296c15a8347077e0d26319863d058622b467e434786ca0ad4182839b04e6296c0b184970c6618f42d085a50b460efc1e98cd70586332464a8347069208947a280d300fa01e49a18ca905aa4644088802d0f7a316407687932202047c67a84df0839296e0b189ec917728740f28976915b16842d2824704490ad60b18a5b115a339424b8cd518421aec31986c50c7a1b1c2d086b3056a315c60f832d1e8a069c0d881b523c222ec1628a10983f329c1d789c691771b1c2cf85a50d662a14196832f1b324cb215acca7092e3354363859f0b421694359803d067604cc659822504520af415a8f450456091c60f8cc5065a33cc06488bb14b24ccc2f79010994f16842d28ca71966))) (q (q (ReplayFast.packedGroup 6 0xf6442e832f004e0ef405d822904a9229e1e986bb0c761b142d080af0332064c0d0850d10ca20641ec86b30d761cc45d387a7114e05ec67948a782f633ba3d3cc7f190a1c3c63843bd8c7a167c31585a5040e229c14e40a988f202a407081a30c761b142d081ed184e0ef44328c230f4e02bc58f47a789ce13ac614819d18210ef60f683bd0d761b14287819d0a111e2e36286b309ad125e1e9829c88f303840548c150b3e168c8ad872b1942234c6438239005a010c01b85a10b4a326c21a88d903da327423c8c8b23fe235c06b89130f4e1e2c62680f31f46021c9a791871912125c71e491381ae200c249447991b207b464e8c9b1942010c01b86bb0b4216942d186b30716322448980d117e6021c01380f3189a0f5c64787310e1e0cec59c8ab30b2e11e45f1491391a6321c1c58c8911b207b464e83651942326c21a8239005a010c01b85a50b46244c5f98087004e03b40798c4d026a44ac19e833b192a0f14647491382f2319a46ccca1193610d4618912d17e6034446c8913027204ec64792f71939244e4698c87194208e401680371f120e2c64480430b4a168c0479203004e3134076912b067a06ac64a48d9993644b45f980d11862328421a88d3190e08e40168043006e18cc31e862b191647fc34e934f0536221446c9203189a04bc7b648d9985e2fca469c8d30345235e6478ca10d761acc28a870f0e62235a469c8d3191e328439586bb0b3e169435981ed193a1cc438788d71b320a0c5f9818f1921235e319862b23fe1a745a348d3a3d6068a453c5a50b46010c04388a6915b11c43f848a7804e217636286c70332064c08247f99a1e118468447e18b3e168c3f046518ca20e1c8054699980e119460643ff81c2167c2d1915a86e3167c2d086991f8d068e362859f0b461acc1ff87f907f502a6070863b0d8a068c1b885530e56326c05486330c76167c2d183fb0872120464c846116051f4e3ae8ed28d2f167c2d1807b07f50ef62cf85a320e90dc6070859f0b4641d40d180e10c761cac31980a909020dc4362863b0aa62c0a1b8c72b06e231f40bd83d319d90dc62d0845b0fe2118463d817b07a633aa0d1c0a901c218cc31d85a103461f4c34b88a70112432c24187f106e21aec45384290d8a168407086330c7602a404490cb09061fc4289854d115a0ef442e805d11770f243a943bd988a063467892f9077a334405486330c7a33ec16382a913e1217639d85a101c21fc440c86c50c7615342c9885c915b18cc31d80a909061b142a68b5291570e8c02e48a7914e2fac0c783d31871229e0c5818d07a6300242ec05d0d761b142d087f10a262d821b8c371106f34342308d06903346a440c84e709d2316a40ccd0509de317a34bc7d3034602a407086330c76327c39584831936118c2d087f118621cac64f863b0d8a15340c58bf30d2e45d47b34429808a10a234bc6bb0d8a1a5c48a8513085303ec21447d381c2167c2d191bb032e1f4a3fcc44309ad1f4e070859f0b461f4c3f0c44307f51f6e39486128fa7068c05480e10c6618ec362859f0d661f4c24084d715151f4e64d8c9d03461f4c07086bb0d8a167c2d086b30fe2326423087db085203ec2878c4d09d62d5c5ac87e119422f8c2f68b5d26c21cc23f0c6c50b3e168c35984d724c11f6e0d1877d9862062c5f941a38152038435d86330c76167c2d186b303da068c395877d032e327464d87d3234a2fcc1fd818f088a10e46488ca1090232649178461191e1cc43878b0a8fa7326c64e80a90c6618ec02280490f323134240891319311df639580f503da00ec05486330c76167c2d085a31a223434241843301961fc4683846107f63d5c2228c0d1a2a00a40c7848d19e2200c917877d19c11cae2cf85a32375068e070859f0b4646ec0d146978aae1aec31985a10b4a2d845b6805d0ea642240ca89f3045229ec1078c888347155c31d80e1015218cc2d084830fe2068c1b8c46308ca340a0d1c5570c761b142a68b0281c31cac07081a30b26325a0d1c1a30d2e31e20d1c1a302de325a0d1c0e10b261caa070c6b30d8a134c0708c970d2e1acc36284d301c20dc464b40e18c76038461e81a316211e6635d86c5008a012428747938086422a395cb290c761b142a98697015e325a34bc0e1187a061407a8f57180917be85191d88b9b053c22385468b9703cc7d14497860a46421b8c16f18f10d96021879286af16842d1922a81c30d941b88c0501c20d5a1b8c17d192e06241b844298b4a168c01887da8717090c15b8faa870b01e4101437187a633a21b2c181192d0d5e0ba818b18f2434c60241b5836a14221a3c6c70d660a0c19790c685af021c05042b599c632b41838cf2845b031c0698c1a82c717b42f58b4680bb16842d2835706ca058c02e8385044a22b40378347045901761ab82a305ae01741c0838a82c70d941ab82d700ba0ad40b1839d092e18cc31e86c704120cf419b82cb06e231540d2837e86cb0d5c16b805d056a058c1ce84970c6618f41b28fef0852082419b82c307a23352214c05d05ae0d9424b8163056a3fbc1c286190c660d5c31e839d058e0e6c1ce83dd19aa066419c8c56870b0d5c0b1839d0c6618f42e582c286af169402e859f05ae081c15a81630b4208a41c28ca306ae0d941cf88bb25b90e162d2805d0b3e0b5c10382b502c6125c19b8ca5070a) (ReplayFast.packedGroup 6 0x1b1436386b306ca2fbc078811d08b6068428991e101520fb436286b31d66134c5bc405f80b2030c05480cd018e08b405091f117d20ae41c58c0f17f2041460383df0b8e02ec5f6805f17de03c4076840d222e472a076c105180e13bc2758c0d181611cc2c192ea80bf02a40828c0707be0d940d68beb181a13bc02f881a81770334050822d23e20ae460780c717d20e2c5fc8105180e171c0768043240602ea076c0a90b3e168401a80ed12a102ee05080cd045a031c5f4838b17f247c415c8c0f020a301c2e3863d0d8e16845f780bb18020df456383670362300a076c5a917ed02ee076803308f20284066822d018e2fa41c58bf923e20ae46078105180e171c054828317ee16a41dd86bb0c6618f4363859f0b42300c1bf8ac7036602ec3a988ab143503b606680a117de05a45f540a1845a035405081ed05ae010c1c58ced197603b40b685a50b3e366465591a518823dac139872e82db0354050822d03da0b5c676816d18f903b606a80a1045a07b41c58cbb008600c40438fa301da0b5c02a87a303d6317488f81c3067633dc1e08cdc83d700c4214847923e5070e02a833d223d02861168619018e02840f581c3184602a411682b9185616942cf8d99182e16a460c85c707ae309c61586bb0b3e16843598731183a1c3c5ee41eb818e02840e18c23015208b415c8c2b0b4a167c6cc8c170b5200c406185a1088e07ac60886191832171c4a987b3183a0cec55741eb888e02a406380a10386308c1ef822d057230ac2d2859f1b32305c2d4803100b2030c02281490f6601fc60e82431832171c0f587ed07e107ae0e8805900ae1ec43d487e3042a07ac1a585fe823b015402c811c838702a411682b9018e028461585a50b3e366460b85a901860d5c21d834f08da02a41f686c50b3e1acc79281c32676134c5c141c383860dc686981b881430284082c471069d028611680a10152010c8d286c5035a10a4018838b057216942cf8d990d76168428991a7030230b46228c33186a30fc2d485c709de2eca050c22d07160ae42d2859f1b3204141b885d5069e028431d86c5189e46ac2a98408869f16842d1834e8143021c116803108f202848f945d5845a021c0828031057217521b8c1050062021c11682b906e217566328c8508f205a462443718b4a08b42cf8d99020a116c239847106e20e2c05486bb0c6618f436385a118da31ac6258c7b1fb607440d885c70fee1d4c1bf8c77158e1ec402e83a31e910dc62d2822d0b3e366415c810508e611c436386b30d761b148f0838b06e206c42ea43718152167c2d08c4f23560dc22eac0bf010e00c423984710d8e1acc35d86c523c2070c319863d0ea606ec1bf805d08f217540b48c3e8bab08b41c585a50b3e36642ea8169186917562d085c7158e102465483a307422742204c0a90b3e16841b8c5a917810ae62248370820b08b4043804300623e8c076838b00aa016406180a90572030422d847308e2041465f8cb907be13bc08ec409023d041636286c702320414076822d00aa030c34b91cb023a206419d85d5049e33842778cda8d2f01643ca87f502de02a464087ff18f50ae62d2822d0b3e3664043804300623e8c36286c7023204141c5805705460ae4395879702de1ec46368c6b0d2e1c6a395c0ed045a0e2c02180550186472c08e84df06ae1cac19e833b19ea335c7be824f029a3f7467c472b81da32d465c83391efa32c465e824f0ba91a5e2d2859f1b3200c402b80c3067a0cec6548cd703a2093c81d814d042601fc67e843b0b8e33d2108c211023910263ca87f5081108b634b912d045917be0c0816f186e469463740e18b3e168434a87da815303843f080a88a471a6c25543bd8c322fe2144d36123cd02a6070872b0151068e1298f1481530a2405481a3030a302a0d1c0a90bde0354070859f0b460a241fd8439088a108c03d81a3077a06140b78187180e2fbc60080411ec20c9c42e43bd815217bc070859f0b460a241fd8439088a108c03e807b00d2068c01b91a7077a08fc11c818517ee47ac5ff43bd89be1da42cf85a50a4600a41de91eb040a2ffc182870f101d1da692991c68a4704fc06a8fc5101a148c3b491fb079a234a3b4c3650ed206146034769838613ac2738769035206145f647698c7618cc2408597185220dc58245ef851202a40c28c08851302a4070872b051244b40f6428981c20a240d145cb830231021ffc18118850a2614491ed23490a26070872b07fe0a248f585cb232202a47b490b70386038401b91b502de168463f8c6b189600b411c803d233a137c275886518f5172e14480a9063e05bc46c4479808a172a144c5ef07fe038439586330d8e167c31585a50d6611e434e8d99065a0a247184479815205bc2f780a908f21aec1ff86b30e62038439590b7190a31fc63e8c710f4e061c11f8b4718e61a141938c6f18d602840168087182600ec3ba87688bdf02a423c83ff01c21cac85b859f0b4a46442f788d7040e0a3c46cc18718e5235e0b780a88bdf02a40e180e1006e46d4469816f18fe31ac2f78c4a91a705bc3d348a78e3a0b5242ec3bd181e302c5fb813f0472467234bc0d3019a2fea23cc13f027a337a1dec02d00522fda0f6c0d51849036e68992051a1102a6070847907fe02a406d8043006e1b1c2d085a50b461acc34b83d3114e07b422183db00fe)) (q (ReplayFast.packedGroup 6 0x389c076c43925a500e6715803f1c261764717803b1afa0af44248e25056e385c01c8685015738b4048c0df015500e601c88cd12d221ac1d088eb22ee250a042c03b1afa021405b803b1afa021406f8e2d01b234fc06e8e1700ea00fc7098e2b0442089c1a981d90bb61764707829b1c5e1a7413b80831109021601d8d7d007e384c7158c6318c20214048921d03b203b4110408381061a1470b40ed9c5600fc70980ed0bb238bc631803b1afa021404884170bba318490e825708f611c471682431c2e1a7434288a3126a233437e80ef0dca25a2077c03b007e0e9433782af1f0e1d12076ce2b007e384c0428c63007635f40488c6125d24872048c0c1003e007404880931ede088c20d4085807635f401f8e131c5600e46318c6105760adc15e82bf0f02487470b8e250c8a113490c83e71c5e0214076869d091210ec40484190bba087410f884901de21b403f90b302a6053c70681811b5d03be71580ef118221a41d0911d01e2237a077c03b00720104233866d0ffa218c39e93030dee219c468807f0a6a42ca076ce2b07ce113401c886b123203b40778615043e2124466802712d20e8447580f182b20c0487040ef807600fc020841120d225844b4866908d103b643583e7007240ac20c85dd043a087c424807f21664474466896902a60e840dd815911d5021601d8d7d1c561a0c34280ab1c59020e01f8e13007635f46308c631c5602141588082810b1a0c01f8e13007635f415b824301ba021417740ab8876028623884a6810b0a3469f828b1c42060c1ed8e0c81070adc90e8f4d0bb60aca02ed0a905a20c8a02bc4c9099e1b2a02ac30b1be9003684f8ac68017017c0058c4d07b60f4c6298c57019230440c9817b1895002e00680550b2a02a41f686b30d8a2c4c26d800d00ae0154005805d1da6020c0248105237a46941f9408380aa003435d86c50a2615ec759405d80ae0154061875d21e9015e05483ed0d8a1acc2698b1280ab002c02a80c301520fb431d86c50d66136c869855316210156005800d00ba030c8e8814b0d8e167c2d286b300aa044402b8d99079e0cb202ec00d0016020c02a83d500af47e460d80cb19990036005805f00ba017c0508c6701e2002c06191d100be319c005859f0b4a015460a80c9010a322c6cc82b9190e1864006834f08da06e2006c0a900be32641ef8ca1009a015c0178c8917c6074400687650fce1eac7ed80ab0425028600580c321a5020e00d80c30146002a02ec0c31936032c60a8059810e028a02ac0310b4a168c3c9400b8142033c07680ef023e02ec1ab800b1996314c0678ccf09d602a41ef80c51836017c64586bb0c661b1436386b300aa0d9463780f10342067c08e805d19a1015606780c51836017c6458c3702e2064c637400b823e03bc05d83570142031402f80a907da167c2d082b902da002c30c83d5189a305464e8ca119122f8c64c833d09d632545d991cd035647ac617400b82da0284062805f00160e2c1ea8c14801705b408f82b901de02ec1ab805f00aa016402b80a903860f5464e8c8917c632641ef84eb081a020c3fb800b2425070e0b6805f07aa31320b6c11f057203bc05d835700be18640b683db0d761acc3988c8f0b4232746508be30e1e2aca0b6c61907b6257205dc6bb0d8a02ec287411f823e0282077c0a101de047e068805f1936033c1ed8ccc81df03b405080cf018a030c22380ef023e306c082816d09561d7435d86c5220a0684289416d8152047c05080cf018a306c0828ccb18a6116c2398cd109de489a08fc3db01df111c07680a1019e031402f80c3182a322c07784730a4503be082805f05720e2c5f18ca11932010c6268447018602a41f686bb0d8a167c2d08c9f0a2613bc5d98933239a1ecc1248347029e3f72076c0a1019e0314068805f0b4203b408f80ef0b220d5c2c18c4d182a322c64c8c9f05720e2c277816c81df034402f80ee823f03bc35d86c50b22160c60a81050a2503be2c98c9a81db0284068805f0d761b14076850f0a1a15941a7858d193503b605080cf018a017c05483ed0d8a1acc076811f03d6070c626858b103203ba0f5c5a1193a309c667858b05720e2c40c90b51645070e06780c500be16842ca8c151916326415c838b09d605b65f18b22823f03b405080d118ba340c68584eb01520fb436286b301df134c58740ed8142034402f83570396326a05dc43b238902860508c0700be2fcc0768be9019202ea076c05f17e6041408f40a197da028407780ec80bb1d4c8f08ba100b903be277855717d603bc05483df0802017c5f9811d0d322fa40c9817517dd03b602f8bf3181a03b40d08be881db303405080a900be2fcc1f686c50d66032c0648c0917f6162c15c8c0f09b603b42d48bf707aa0d1a076c59f170d02865f6805f17e6016402b80c30152028426f84ef09d63034605858701da2fa406580c918122fec22385cd057218643868c0f17f2171c25284ad08b61a0c7ed88270c0103b602f8bf3018603b408fcc0901ae02ee1ed8bfa8143028460480d717f6017c1ed8bf28143017c5f980a907be2fb402a805901422fa40648bfb0572303c05d8c0d032e2fbc078811f0f2a1fd420685c7077902ee15c8c0f17d2100435d86330c761b142cf85a10aae1194289848716ae2d642f5869b16b5028602f8bf301520f7c2008bed0d76) (ReplayFast.packedGroup 6 0x20a158c035006e013416885c10bd2446432a86a50d9e4b5c5a387d90c0a2094465901312bd0abe158804c84ef09dc02642799c96398c2d48e6a84ef0e648c6404d809a1d6c47c404d80a2252c028827712ce0abc165885510220134496416d859e09e2026c6d700a200cc01b87d5009a13544b5893b0a2a05b437787108597014413b8967055e0afe36b931c8577192c1cf8f2285731bec19f42af80a222f43ad88b2855b014402788a90bd217b48cf889e845b097415641ed845a07b2149c6d921290a2e027825d04b621ba02ac0551dd20c346f7422d8bee17b44af41e5806a00dc91f85c10c8e436a02ac30700a907661c181c280a3014447841c387460aea028c8f9045a23dc37086dd038600cc01b8f2709aa013428a81e5109e014478b81d883cb01bc34180710dba1b8430e82d10d9a00cc018803522364c740c7818d057222d20ecc9371f3e246a028c84f1e2e215440881c30e7601b4035806f00e21bac944916500a1070e0278031006a070c0f28907112222bc43a81d907460a2a0ecc8f103b223fc327804f112200c401a8f230517207c46d41e5838600d401b828b055e446402782b103ca0e041cc8293010621bc80a82bb84ba4c520f2c033006200d4415832b03ca21c2145c1c3006600d4441839911960cac0f2c35d0515070e0f2890711e2076402782b105762274447888d0daa070a15dc1d905750af61c3869e857723fc32888da83cb194c02782bd0dee079445088b7074a19bc36b928e83cb1d740278035006e0aec48688af0fae0bcc1a5838d10aa213c3e188111e2e0c3c8278fb703ca17a444a879111390af646588af11860e3402781d911f2224447f866f04b220b447b844d04ad0aee36786d711710ae64118d24856300cc01a82d107263cba157c65710e90a2e1688033006200d414592b905263cbc439882b11d10a4e1cc839310e50a2e0188035168e221c1cc882a842b04ac0df41c38dee188a050c6610d1101460288930810b0e4494b404f809e0214589404f8ebe013a042c93f0386013e042821505161b3c02780a111864ae4471907b11621f5c1c681e506960bcc953420985a20f3493440a1842a249414982b9109e3c5c42a88110f8e0284042828b0d9e085401a8037055e17042df86b10d6a18a432a86eb1186249c45889290bc20d2c179928904121c542ab83410a2a0464274850d12410abe14982b910aa204414582150bd2230c82788b085270214145821520f60a4a050c04f0ca6021414586cf0dd6085401980350142218442f88110ed61f5c39c8381070e0ac41578713068a0cac45840a181420ae614586cf009e194c1c88738856322d483d88e681430a2c10a80a1055e2492050c8551022215c4098825010a0a2c7d88fcb0cce013c32986cf0dd6085438988051062028419b845f12461a1c3b088ca855f00d401b85e90be216fc32a8928814321544088857104a02141458fb1073a3f2c2ab806b00de01b403885c51e8e1b3c3758713100a20c42008337014222fa027c28b042a021443c804f0527238c95c88c2851708544954283858e3e1416042778ec223e212bc4b70ac6153210ac90d042a23fc370822d806600dc26d84b711ed085647c86d1010a1bac10a85150a4a08b4421884f22ca1c544838345200221d43eb811f115d08b647980851e2e3e7c4768f2711ed088e2b686271e410856019803709a907b62f8895083d701b4019803700e207aa0b6c06d00d600d401b806f00e217a42fb879112b50216042816d122107ae26a914709b5076601a80370dc219542e141d18b323fa20e1c03700661b7425b84da82db1d6c3ab806d006600dc03890690a8e135208ec6b70239013e1ca804e823f00cc01b82d1150a047636484da820b1ac435e84da81df34ac6de816b1b6902ae09e8dea814302fc39387e4810b1b8c49640838c9e194c43e40538836144a028c95b0ab2245a027c2db2319013601980370a4a135201cc0470086190c31b82ca8007021471580030caa03bc01f8e13009a021400186550fd6383c01c8d3f10ee240413b85a91c2e1a447174003807635f471580ab00a2013c02680391a7e000c042803b1afa00fc70982470b62383c43b82771c2e0374177404f807e384c0298e2a809b021401f8e131c56195c32c804d1c5e020c21d804f1c59020e0428657007635f471580831c5a037c05040839c5600fc70980850cae1964029c04d00a338bc027c083121100e60018085007635f401f8e131c5621342388e2d00720a4c32b86591c1e01347178083020a255a026c247087e176430b40398076429c6be4003807635f401f8e13056e00e47a2811d25460474139803b1afa00fc70982b71c2e0a8c026804f00a2000c706804b914e0712001c11d010a0a5469f8273007e384c01c8f451c1e00ec6be82b71c2e0a8c025804d009e014c1cc83cb0006386c1858daf02963d840bc8e00823b00fc70980391e8a383c01d8d7d056e385c08e8277214e34fa08ec11d007200ec6be803f1c260af404286291c562204442811f11161d4c884870711123d6c2f88e2e823f00fc0209278823b00fc70980391e8a383c01d8d7d056e385c042862f18c631847dc90a71a7e09dc43b4039807e384c01d8d7d056e385c042862f1c56318c63085d91c5e00e47dc86550fd6429c7078d3f04ee21fc082c5a901df))))) (q (q (q (ReplayFast.packedGroup 6 0x2d523fec3f50b811fee09581b68fef014414b80d921a51fd61cc90f88fe7059c5c880268fdb09842cf86590c890af612d82bc8fd73cdc78b82f70742438a18cc2d106311f9e32993168fcb420c7db40138086004a008c437047e1c3c00847e38d6e1b2426947e1827604fc0a08dba890318ec31984808fb7182403f448d885a481c24647d582a615021bec353048e0df23e4c07925411dfe340877e8da736dc71a817d1a891a9e35386d28f6b076c11247b3a18a03aa3d8c2f505ee28aa3d6c07b022218823d5c1b7037602fc2c0479385ea1e4a369c6d3132515be868856e8f5305c40b58dbe8f4f037403f47a395b6059a3cbc3a3227512a612e84a88f2b17ac59a479385e6298a3c0c047048e01fa3bfc0bf206d1dee33286630cbe27d20c4c1890306371a34dc49b092a01fa32ac6551a9a39ec0c48dbe8cab1a6c0bf86548eeb35a46f9817d1d051db603b807d05dd1da638192fc8ecb02fc8cd475594f60e845b846d392e20e944c146a78d4e1b4a395c72b15f22ab41cf8a188e571cac4ef83a514c51cae1d183a1139d1c9e74785a91d0d0c2e7378e4f061636fa38dc00f248a059a38ac07d00f21502373cb61177d1b966fb830b1dd51b6653482f314651b4e4c4839f12ed1a9e1d183a112dd0e0e36b838315bd1a6e9888df08d33115422b802686db09741d1836c8b1b11542c646978fe248e2348c6cb09a60fb40544325864a0b4403c824b06460cba271c6ef1f26204484c85c909c61c42334c30102b20de22d6c6d10fde20442d6871303c20d1419646559b7e060c696465186961bc438a4627868613bc2e7462380f641b20e8c2f503a1188696484d687fb11141f283fc8c334b741d083a5137d185e13092d486fb0cb417d8220853f0e0c14f421187260df2003c6590f0d001611787ad0efe02b40028007042118561d190a48c07092419646018eb62f522ffc0b9039206fa2eec1c9038e01fa2ecc2cf225117561fa810d004d1746088802104011736011802507d6100408945c78e2e0172189c6d7062516fe2f585b0894f110407284a68b67110425345b1908e3e947cf459181c60bba1d8c3a5076112b61d584ac872f1d7c4854313805a00ac1c1831284cb1964132839722a207fc89a401380263f722c6c0132451121600984848b17004c85d458780264bfa2b7c01325dd105600984148adb004c8bb452380263ce2274c0131ebd12fe009923284d7004c13544bb802647a2256c0131f4d127e0098fa88923004c24f440b8026102a23cc0130b6511b600991a688d7004c8d6446980264172233c0130ef5116600984be85c3004c17044338026214a04cc013013110760098f808823004c7ec440d80263c4a204c0131f65100600984ba87e7004c42543f180263d8a1e7c0131ea9009e009802680ff004c03f43b1841e0ec21e5c9e1074a0e8c53343bd812e11621ddc6c5258a02a21dac73324dd0ec67c88fa510b50e3616490f4871710cc248405d829e01721bec2f921250dbe2af846a86d300b44fd43678dae4cba1b2c63721550d5e33786a6806b10f401a43518aea4b8a1a7c3b70c050d1e1d887fa867f19845c642ad87620ab219ec2d120d50cce1688350865b0b44196433185a20cca197c2d1065d0c3616886e684f712d413d4003807a000a183c56f26410b5e16889ea85970b443e442b98da64152158c2d1253d0abe168914e855b09847c6429f8ed63ca417a913d0c420da2145c4b50a52083213dc049008a14a413bc7030a1d084e09f813d0e2908260248045097a17420f6c2d10661015e0a7805700b907ae01f91fd0425079625a87031ff1047e03b80750c35020e05f8681076a40fa038c6eb0de62f1a037c6cf170901b636786d7148501ae21684351e15014616d909705821fcc391404f803e008c0b3404d81be43ca01bce731b0e118473840358a024364011841c8067096c3b690028027013400982f104122a12018c6290c720a7a009c0350712014403580130eb62352009c0350062403c4278f37006e21544088033068a01bc027801304421b5480186f1055a1c4a01bc037009e229480188ce80d7013401b82d103d6248a01ac2af11b500ce01982af009a047c4714033809a00d4019832b07320e04018828b00d6013401a803306560e04037804f0026088401b80310daa169c028807100da22a444688a50eb2228430e919f201e4a4444f406da02e0e7c3ad88c480d7267c1b44037809a0b440288ffb0d921d5c80c4031855e236c0268051009e01b403580330062004c01a803700de01c416580831052256c1cc827704422324195882b059a0e7c1a2835d217a25548cf866505722542041c2cb009a0144036806b006a00dc0378071010607b488c895b10fa0e1c46490030fb23f4c4098859244225643aa89550cca0b3c0f241ed90ea020c165825d009a0e1c0f6835d1ff60bc41588665059e079441a8f290f6a0dbc0bc827a83cb0134168805100da01ac037807103ca1d5c4ad42b1809a0e1c1658307073e400c7e988590e720ac408f892483db0e1c165804f002601bc11082d7106a07b4183839f20063f4c42c87390d9e0ac44ac43079192195446541ed809a0b44028806d00d601bc03886830cca0b3c34481e50bd2256c4ac919f03d90b5e794876b20061ce436788ce8597013c4484083809a00d401b86472232) (q (ReplayFast.packedGroup 6 0xf6c3ad82c9012610c6869829087c70f8c0c381811be90f8e742818d1b910ede3178fcc866b18a493f4295880222ca148c295052206340c78d22852b061c0c081851a550a466a5818b1b790a061db81be826317dc2f88b3c81271ccc46485850e920b2404984cf029e151c03e83990222006c7bc80a307a210ca049c8c90b0a0b243a687330776024c14a85b4825f04c40974171a4ba15dc1f1416b829244c2049c8c90b0a131c825854700f21d243a6868307a60f341e8817105220e641dd82730e6649740b586e10cb2217492485e7066a0a047648645012619da19ac6590c2e0a6a0b5d25d0b0a412c2a3812d0d060b2499380cd0ea21cec3929049233e483c9088335003e03041518db302d63a2c4618e951a76175c74f416b80521a1411e82d50f7a05ac01e87731d2a10c40c08df882d705ac70444c7919216143418fe70ea21d243a683d3079a0f440b8829107761ccc92e8577098e1b848c986590b7a0fd414091cf0c89131e1ca841f0d063f9c164932707321ccc39d88a105460d1c19a84cb10f236cc2fd8443098d132e20f86831fce0b2499384cb10f217ec6d9441f887a107a2fdc0cd084a3a2c46185fb1a76228c2ebc5d71cf1228616480c1003a1a0c7f388790452230c4504291872a0eec3418291209615dc20cc733009e106482486e10cb2440a148c3bb0e6615dc02788bf05020a441de8644917f1a0c7f388b10d063f9c43c86e5918622fa0b8c8c90b0a1a0c1e883cd07a60e6416493270ea2052441b81a90e42229c2a392490886464c6d981b3055a21e40b888cf147227a415486e4919f06046bc4171910e355c0b88e36919b053c81248c98eb60b241cc83d3077e232486988cb037605242a38443020a021c0de48c9877e0f4c1cc88c9029e3d84465d191037523263ad83bf07a20f4c1cc88c911961af43a986290c720a6c39081ba91971d6c1cc83d307a20efc46488cb0c42151c0a481ba91931d6c1ca83bf07a20f4c1cc82c91196232431088cd0a8e1afc0a490892285232616486bd246242243a980950c522322466c75b0d060e641e983d1077e0e5446583bb10920b24399862109b61b2c2a3874700f2052446686591e3e3d141a39142919b233431787af207a45c494348cd8a9a013c1fd48cb85921ac484487530c5218e4464c29b0e42450a030c0a9030a0182462c0892461230e0c081851a71003e075800e918349340df48bf9aae062c6e448bd8316351a45cc8870316355a368c6490da245148b248b78cc24cc245ac6e11fa122ce3708fd1004d22c637091228dcb1b94757485b8602009a3d7c62f0f5d131e263885b07f522be7cc82548557167c43c82ab13d122ae013840107d510ae218842b1e1116a609b85a8915321e44f48eeb1d8a0aa46ce42b590f20ad451c48a78e5221ca2d4c13d0b511e3609b813d1bd11c860a488730a8e01f4221878d0e421b8410248a582924932447ce9d1b1e119474b402b8dae446a014c02b005e00a469746778dc243b40fa84db0cee10022fcc72121ce223a067c58f0719033606680ce884b17e40358f0f084a3c323eec23b046a372a2ebc03d04760ce42eb87dd074d04be0978da7026636ea451c8a31d223a5c7498e731c120f7c11d81332081228e020803d1c511c96225861d0e4a01e421348a190f227a47478e6b054a396a44fc22b044e08ca444c88b111101860308bf6819b034c06640cf819a035c0678d508bf700ac01680291a49109e21e8fea80d7109c03545f98bf217ec2f98bdc87771acc1dd489d8afe213242dc5a32009021e06c808710b5175e09985d721f63942441c03d1105221601e8884907b034c41e4895909219fc81b4887910e370a436c86d107915e62bc870710922252098c137026122563f88512912308d411d8e4c90db035c436488b847a08d411d888d1d512206445888091132234444488f8b4a1b2a446c22b232a08ca445c42d086a3b62444c237047e3a9a443cdb90d0a37222d4cdd70d0a37ba030c02d0b5210c40304885808200fc7084883807e00ec6bd47958f2a2cca393c7271c9d090e023824300fd209e413850e81571f84055487990f22ce2097c139026e04bc70147a780861e9a440cedf08623b5a43fc1f906b20caa068c48b1609033606880cd01aa357a068cd4701a23992063c4091e7503160638d85018a351a43ec1f103d904c609e81311b5120f66ad883d1b3521e62f8927690ef092412781ec90eb377c6b984651bb9031e06680c71a3921ce22585469043192c367882090e3403c36a8ff290df19ec905413b826e04ea436c0c91b1d10e6024843900fd21ae3da8f4506610ed61da86330ea521a63848f4482d734f40b58dfe90a7011c42948678192033c68c485d901610641f484da90b742240604147828e4932429c40b004e074c198484b86ba1d8a09dc13b025e382a09fc131027e36b2423c2a5055235c2421c7310a7a14a409548398cb21b6c2dd4837887a14040a48546898b1fc426280ec90630b4418e86ca905b00fc01d8d82846720b4119823d045e3ada119c82d1d6208cc762482d846208fc11d8eb4905703d49434829890a112c829482783521422411c2430441207e83e802690373b0c77786851de1060e07781831071203e55583a5142d20361d5917e901305cc0bb8d2281df40240774005854e00123ffc4e708be) (ReplayFast.packedGroup 6 0x2ca20b8d24f030e063c6a3416b896e15ca082c02502050166099833a80ab0e343ad875700b2015416480a6819f033c07bc1870555033e263817b031e350204ccf450f6a07b202cc75b00b101860c381851ac9016607b8105029e13343ab82d105920ab445384852492018404c83d90642170402c4099820a01840a787570a8e01a416482ad090a229c26684c901ee0b4402a84970132033c19682fb0b162ca2067c6830cb6053c16482ad090a492426687330a2a07843c485a50bae1ba41a3409982d62ca2030c105029e1d5c16488a701ee1334168851507020c9c1e985c107660f44030925304721d4c3748b39166645949a9884480c303dc1688105029e229c26683270b820c7c3ab82c907a60c6c2a38069055a1214924810d09921a0c06787330e921b2c2d2809923fe08948e3823300c104163ad8104823b05c40c281811a4d041608e810482d70b440b585c0820b1d5c07b8105052105ae80381f70c5e15541f58522823b125c1d9884901ee0f441e68757020a0b2416883bb023a1afc35e874703da18847a285470292450c16186430ab904761d982d10e661d4c0b58238820b44141ec83d30886047419740f78eb604140a78f610afe1d5c08284c9099e053c08880f71ea2133402a87330b0a1d2415688a7119a17443c891af0eae0f641e982b4820b1d6c08284cb0521041624b8757079204122bfd24b165104168828443020a1d4c31b855d90a22ca2265c49700aa0e6c1a78b28892f15dc5944431a2fe19a440f44198b1a495a1dec40b065d0e363ab875b0a7d0dc68bf802686d301a4032854086770cec0024363877e1d4a02ac75b00a90d360a790d6847319fc3a7867d2285015602a87570a7d060e444888b1d4608e476240ef830603bc40492511b610d1e43c8b390da22cca156c07d221d0aae0c2816f1a85067e02b831b119901563ad8054825b09443d340558d061d5c02a867d025a0aac89682c9071a4b1c051412d855601540cf867d0e6604b426784c9029e494c2b987570a8e4c7c317863b055a0edc8c783c70bae1afc0dd906310550ab602a867d055604b40a787570a8e4c7c31d9253099e067c39983991ec223343a581ba825b01540cf82910d061d5c1c682ab00aa067c22d873b055a1ac435e8705020a18847f388650a8e4c34096923d21d6033480e8317038a1e6c3bb855c862f221c45c81710d0a0aee0c58d50855b0aac02a83bf24450aae2bf8054852b46f4240428d8ee61ef416a82a50552360a13ec1851a65067e33e83db0b2615fc3ab9105059201a403e931f0b0e18bc321912d092d01563ab805482e322f46dc40d1852e17ec2eb4099835206cc04c4093896e1f3c9664061801611b45998cd9027a018202ac7330126067c2c287510e92015432c817101a209f40aa815307b909f645385470886464a0b8c6e10b3e13342eb85c281a3067c02a8683012616141ed874d0e9215dc0b8908501a105c632c859f0e660b6c15983db0dc2112c4398fe700ca052492e841901661514406829481a315dc32c86e10b3e1d342c28733232616f41fa827d0e420ef40b84055833e1614341809305924c9c3a687490ea209cc399872500aa133c26484cd029e109c2a3924900fa108c14682bb060a417c18b83dd033a065c0d09097044e221443c8347055603442eb82ac868f39240bd8f0081a300b411980d113d222a45618b39068e0d341cf83691d7d0d1e90a83890266388a18bc321062e015c315863d05310aee08885f900360dc2146c19f0b0a1a0c04982db07b601540a78725084e492416487510aee0a3415d810d068e497444e8058868f053c09542bb8222464400d80c124b90a360a786830e4a109c9248f6101ea417c0b3808900b321e42194055833e16140498751051a01548259105259e151a02ac28d0d06067c2c2872501261d343a8851500b20f6488281970342110c7999097023a0cbc43c805503c20aec86087ef10aa0afc59c8a290de21b4215dcaa714262bd415d8a5280ab0ab402a8a38855b38e40bd8eac80b30a340cf858501260b243a883dd02aa151c14880590ea201f43a4873321a649741ee83bb06c60b44898428d833e024c1ed82db051a2274148428d833e1614341809307b61c94156828d2096412441b925c851b21e41f1427f84fe0a3432242ad859210c20cfc7330d06067c26784cd055a167c32c919322fa170c225861b0e0a175a156c093033e133c264814f24a61ccc265875b0592151c825861707b20f2415683472496016428a82970bf61c8a156c14f24a6151c03e904b00d21ccc28a82ad0382089c7b080f5206a0b4c82f84e902ce022414b872383c2175c374887916661b4459746178c2e0d1c33bc3b303750d1e04780c107660d1c7a287f68c2f0ecc0df45fb8c5618f414e45d7829e3de487280568997067c0a7925307b60f1c16d92ec898f352c0bc8e32886710cc0c281871ad510ce6ab818f1d090dc60518296833f1d6c1648093033e054c0a484cb06e20a420cfc75b0866024c2a38443020a131c89683350ea6067c14844c78eb6151c2218105023a10cc1648093098e434c2eb83d907920cbc0e087530e421c8a2ebc2c921a60ecc0de44c7866a22ec148443388660f6c3ad8093098e151c0a481b9099744b414844c787b6024c2218105098e021c14844c788660f6c1e381bc8867))) (q (q (ReplayFast.packedGroup 6 0xc541949155167222840798285053e416c106429fa30a2cec94e8315167244b405181b700e60e7491d86e90e8a217c561829f14710ca6174832888a3114492b8b128a970ebc3d540b1816213ae4368b288163055c2ab80b1177e2bb454e83a1262502c6058857515862cec26bca73074221921c5c3150eba2ce218acac316764ae453941a98f920f72058cb13165221b405881a905b6057c0ad88891666193c5618b3b13d208d61c481c2840b39ec0c28d6083530a5c0d783dd0f760a42085caf51426042c55340b19652431443680b1225a2c4c168808920ae432c0d48575035e202c11a83dd10960c54028872b0d06081477a8ef71b3e3bcc230838a862b01443958187040902c605890c484eb0e3c52b40b1962644b42a5855702b615d40d481af016108167468e071d12362c13a40b1811213e4869888900ee01d403982e71ec20c541ee88a109ae41cc1f6880b0ec60d1459c86cd004a3f5c32b8713040a1a742f480b1106642b42dc40b1830e063480d80b11b4e370413ac4eb16a908d607180a28163399c7408e8d1b22394c154823504ea02c2459c681058d22c635e84d291530e8c79a42b3896e49ca106c4b7041a043430b40f3a4da1cd425b9257041a18bc31b80f3076e0f1c16d82b3036d228e22884a2914312dc106489d89f20a421b2c70106c9224686b8290911b110421d83ea91170e444bc4713866a4abc86945b98dd644fc38943298cae1cd431b845521fe0edc7b985b900e61dc4760905709aa1ac416883290221222683380270dc20fd482b4887a05a022470a487f8dea1bdc54a487da3b643141484873830a39ea438cd67030a3a02436c1610819219e36e905690cb266432982bd0cda2c1238cc07b25c903ce8c880f30e31216e3d6906707f51c6620a87190b19211e1ac8846909b4ae45ce484785f621f238ed34101a61c723a8c751054a0aa468d47518ea2347a422c845054a0aa46bf48459b020a9c71d483d908e37541538d76906f194c41548338cfe2f4a415c25b1f81207e11e823b1de120360fc807e90130bdc55547fd8086012423f47ef942e400c55547bd8dae29023d8c75d0a52023c5c4474fa14e06da3a3c63f2205014e2f080528db3192c0e1446388c6117c6c6408f87a2023a18cc3192485172e85384ca86eb1a142e5420786ea081a15dc16f057515ce0ac8572815704dc055467f8c9e21c2326c7b10db1176632685d8852b0a543de442b886a10aa25cc4b9116919f61cc887e8c231b843fe413f826e04fa003c611000d0d3e2bb834e8b8304d47f844cf89723ffa25fc57b22e512ee16884be882b0b4425d43b585a2105207dc1bf21ee03ec01343639cba04e46dc408f899e023c34183630a521fba1b1c3d306c61d8c3a7867f0cfa21341da44cf8b821fbc26785290d060d8c3b186350c661d1c0cf47ef811e1fba3fbc6350c7e121a1b1c7630e0e15f41b147efa2922e023bdc707248d17061e9808f099513f639487c4876b06dc27e81bc86e70aa405842c58d9e446a058c0c901623fb416a408f8d060b140d681930356069404783b50a4e14a42e087330e0e496484488490ea645ac043848f09d20304319841b023e013c1b98057062d17061da85290b771a0c3b144e981be4c9a1dac2c5011e06ac0d683b50e0e496484480c10eae41921dac6830ec61a0c31082c5034a06b402185330e521c5c5c0873502b612f4792809d0f9e11ac27486cb0a26106c31b81db0bc10b161e98683058a053c7b0834d05a20c6c25a8529077e13ec3b1857d07690b1659482c5077e14a4341916b0ec50b1659485710f9e4664162906521a60efc2b88f250d06128c0df81270f8a0c5a162cb291e4a15c404e863b0c6e190c226862f0f9e49c425e815f02b61cd40ab83810e3e1ca438b82090d9616ec01382f103b61784162877b0c9617045998ac30b32478a3dec63b0c66120a0c1c88d030513ee27d8503037d1e9e68c818b1ad9000600091ca8ea30a9c6ac474d936a0b3c50c426ba50609aa3a5c049004e10041f084da8b5316a43c642379122392c11b8e5c87970f2c3a58b01073e2ae23a5c3cb144517e60c085f88e930a3c7a78075040517466868cd10d0a3452098c1310ba11cee7cd883301411c961df88ca8e47168c2d0863b0c664c2a38ec71d03891c8678290c31da91c167508e690d0a3a72378c6f101aa034c76e46f19cd2035c74e46d183f622c22aece171c5a1a14717416b8da215740b5817b1b611b462ae816b1b791a667688f030d0a3bfa18fc06102e21a142194229830e05bc63a420786a608a417d832c80c3018418f4105a3060414103465b81ea45ec17c816683bb490c18181dd0531191639782908c431c7c3b146178d32495a305c46d194117e60c28d308997132c15d8d41031636c215dc17902ea348a13ec27d0576370a18bc11d0dca1a1418b827d830209f22f7c40b07363f8c42d400783f6001a2ebc669171e04422e8cd011681170e07a81668aab12dc2aa44978b5e184a062c49701891706561825d13d115ce0ae82ff004d15760c6816b02ea38ca266c5ef1915132e0c0816f030a348224bc0d310cd0e3641e886c868f0d74196433ba3da1074718431f9aa2063c73f42b5899e067a155c06900ca151a11cc41d073508ce31b8552844b182c03f416b8302061c0b78db480ab01541c6875b02d6) (ReplayFast.packedGroup 6 0x3561068ef91c3a3bcc2778b7a805b1c3429d841d048601fc14f822b04920f4477a8e7b1d7238747558efb1dc610d406a803f005a3dfa11ec0d9000608f40dd81bd029204ac8c280dd0036030416d85ca847f14f429d82e0847b03641e88003114a06fc06e92ed05b6054487b823d029e0a4211ec2db07a20544170853b11210366394872d01b1067e8968e8a828f06f40a381be81b3000c11e807301b202e42ff924d0379036611e8f3d00e6000c38b875d0c4203640dd81bd04d613a413a40d9847a01cc00180d901be230206cc23d00e6000c38b875d07ba188487b870d047e1cd42b6846b033e44c40df80d9016e1cac745423f8dce2ef412a881b047e207c77042758dce2ef438285d1226246146418169188d08f611e8b2884ab1b9c5de87211036095419c88a50ab90956378881b0e0a04f41aa87cd038908f6589853d000643dc29d807f0e2e1d741ee86210e6a15b425b823d0d9609ac0ad831904aa076c2c5417d907a05f43a8426ba1ee12dc11e8735226206ea001c3d90005023686980a3011a155211ec6c708d64782119cbaf17b22aac50b8b6f07622f52105c8a70b5507e6829819f10b9065e77f86991dfa09ac6d140038792000a0b6cda31dce388476880591d79000e0b687d3000505b6119800281932ef450489a914922eec0b687b710ae1f5a02cc0c900b1054e5768bbd14122eec32483890267070c59d411b977a282416789a881971b7489840b59f0a02d2001c0030eb2000c065811b02b205740a983db07a6229c3ae85ab22fe4414155853f087a110c455411b82a60f6c1e988a708c1032e0658105862a2ce2065c75d0007054c06588a70005032e02a8b36800707240cb80030ffa032c0829105055a14fc21e84430b0e064c05e8fe30aa60f4c334410587a6000c0cb87fd019619a48bf87230392054c1ed87170e3e04140c9815d08fe161c01383e90e2a0ccc7b0874a820b1ff4334917f08123ef40e4815308623cfc5c7837b06f218c431c931f08fa1f5403f8105082622ba065c76307a6065c00187fd03921c5c38f80cb0326161c38a92f1020711fc21e8723009e040c98485db090618bc3a340cb8e3e1c5c1ed819700061ff439181c902a6048c29d807f045607e406581c1226218d431f84828197116c0cc80bf0e563bec7638ef51dc6387421a868501ae00f409989471fed000e0cb83d30832000c0b0866922fe0574373811b220a0aac29f843d088622ac31786430c6e401c1bb8f770d7e196c2ef80ca82371064001816102ba0f4c0c9819703221b9c1ed87170e262ef439b85d10236196c02b411b8e420cf4159805104e9032e1058dfb1e063bc41848a38800710640c8819307a6065c1ed86e900061c4c14f827300a21cac6d28f051e0e3b543908e25019608f421a8947175e2aac08d8f6c8e273be477386991c420ce455546e996762c842ac8b0488330f4c0e4819702a610647df866906f604ac13780c1038110663b18419024519ce2138ae708eb156456944278eaa2b7c2ac8a9488330f6c0cb917907a607240a9853b00fe07e420c924b0dcd106677c869917b22bdc1d08aaa83f3083414f81f90cfa0a5c8c2912d03810a565ec8baf0ab22dba0cbc1971da61d740cb8233888e147a0d0c4b70e6a106491d41978342054c1ed88a70466109c0cb84750529154e20488aa88eb01543ac8bbc852b16043b185ab0ce5065e11981970aee0a52230c32906f50a5629f8153114e0f6c3b185ab24ad08ce59483d3032e08cc5ca837b0d92190c0574233846614ec09142338aea1d7438f87170eae054c45383db03920f4c0cb81a10faa12dc1198475015d08ce11987d5096e1cd40a98461041a0a7c37480d1052a1b342a946e9865619f41a9807f0bca1ba2230c72b1d8e3bec77a8d9f1de61a14135c46116dd08ce3ea84b70465082e59c8879041508ce160804723361cd4119826a852b3f2414a85808dd3251449788c7129e24541d8889a8d9b1cd431786370b691a7609f813b1b8917ee2fd8831052d1a4635986c70d8a1a4232bc07b00e612aa307c6b30d761cc22e1c60f0c1a01fa2dcc441224116ae31786370d3913ae26a844120e504168c181051f06401a1d4c4450f010e163258b36865318c431c869c8083010401d8d8c80c3018435986c10d8e1b1435d8691170201841948fc90d8e1acc36286c10d761a442cf85a524e60a4443e915721ae0e1419643299f921b1c35986c50d821aec348888706521d8c796835d2362435a194c8870c7a18ac89a81f90c661d7493d82e909f2434c34e80770d510186275806081631cdc1d482db1f6a0f7414b83b7066a1fb4766406180c202c4594924b162501860308b2883e702242e14061962607cc14f80b1096e214497892730716228c43882630ec6219c40580610ffe39f40c28d6284c73a0c0c28d6883e7056c0af80b10b161f3c131832905f60b4c0f98853065a455c428862f22a90ca60588b130b16056c3e783290ec612dc36e885b10cd0ca6194885085af21844088863103a17dc16b86c90b55114694e873c85670e3c1c8897c853f0e441c4898e84eb0a7c15983a504e90ace1c789c4853f0e3c514420d87120e3c51840b181622ca2079cb39177e2bb495c8a9c816302c40798b13081a0acc07b8ac30712131a079cb130162114420687350aae495c317864308ae)) (q (ReplayFast.packedGroup 6 0x1541c0829f041a0b44398837d02170b4c1c488e50b162bb202acb13000603dc02a81570e021b7439881330e0216844ee8555107618dc1b2921920610156395805515f22f645e98aad0c961b5417b8fc104ba286202ac87f0206042c327805482672ef45048aed0db22efa07bc7010db6456202ac6d50941000e00180550eb22cda001c0031651003e0db84730375000e0b48133001e0b24155800302da05fc17480a701ee103414f84c682ff003c29f816d000605a409982c913ba4bac0bf816a82db0f44007813302d20b24001816d014e14fc16489dd25d6132c0bfc14f0416495a0b4c16902c22ca20b6c39502d3003c0824153a0062ab2099c763001f1d5c007412b87562e3a007c00f1675046e7e48b2881f347cc64840dd8dea1bcc5d6400f8eba003c58940d99012433a065c6bf2261008e1c281c31585003e06c800f0aae000c06583ab1e7e2e3c15980230b02037407c8baf152a280c52283a50dae1f4207cc0f90207198481940f981f2217c3b58bbd0056292207cc82f101e1d0a011c3ab25362e3c7f185570aea008c078861680474a7407c81030e864a341d280228207217c3b580ff966e03f60158a388197032c07f83af15da0e2407e40ff801e032c2c0853b0a7a0364001929b01fe037457680fd977a1b6450440dda5361b7429e854b0d0208fc05f82c70e2e190431e91308197003c2ab8575253a0374065839d075e03e43a18ac301fa217c794817b25ad032e06e80d90a7614f4001929b01fe2b0c59080d900064a6c00785750aae040c07c8717019606dc89682bb0a7a3f240d040cb8366032a081c6f50746185442f8f2901fa4b5a07fc29f083a040206ec00f0aea155c56180dd075e03e407e887f01fd03f617b8a7281bb003c2ab80fd01b2000c94d800f020606dc896871701ba0e8453940dd8a7a31dc0d080dc82071bd42ba85570a2a04640d980cb01f20d5c2798614819714f411f8717019618f431982c681971cd406540f981f2285a06cc0d9162503e607c8a0281b31d7406c8b2882030e04106835d07b903660b0800f02ae155c06c8ae7176203f61c4874107422a5206cc15f02b6058400785750a7614f40d681af02ae155c00180fd12922f6457b846b0dea0e2408082e1142e036430a410195ee252439a871710760bc407f8a170582076c01387170e5a11441ee885f056a1dac25c900f17a103f60b0800f0aea14ec29e85570a2a03f4166810111ca2be456982e1083a4a7437a882f0c9603e414f898f10c621848b682591026201c35186a10d161174278410181fa003c2ba815702020b6c11f887b129e096c94e8841118d0406007857501f20e24325813281fb12dc0af815b02c21cd400781af0aae000c38b80fd11ca2be4235882f1076217c3b582bf14620d7420583dd06321ca41c08611201e2bd207fc6151e5622a207ec003001e06bc38b84b702be056c0b085750e6a1b7429d81ad0aae0e2407e82c1008e11ac41d81db01fe0c0c1ae83dd0e5207e207fc027083e1fcc1f683f516661e5433f40fd8712055c07c8f31167503e650c89f31f2a224a007c757001d037636987a91a9a05a469640d581aa1dd206ccf2b06d9003e3ae800e805b162c428864303bd003e01683c7001d03560c48d5502fe34da007c729001d03467cd8fe500471bd454a400f8006003c01180d501a205ac0a7811301f2024a06ac023001e00b41d583af073a27745768a09177a0e2412e86650c961a7c59d40d1877e00b2049cea51701008e007802d07560ebc00183bf00463b2c0a780f502264bc40b3808902e2054c41c811a804700b41d5800f00460efc38f800316260a448db88c509b5008e016871f0e2e06ac1d5847f0206462c33c87cf2611003e251800f0a7a2c4a007c72d005a0eac1d780030046003c0dc92ad00861c5c38f83bf01260a7c06c80ef0e6a034424f91e10d8a015a068d24b2151024e14b833506a6178418f8232801f00b41d58003077e003c14f90c504c60c7c14a400f805a0efc38f871703560eac001800f21ae45ec07a853b0126059c00a8089052e03ac406409389921cd442880d123da1632007c02d077e0eac00180d50cfa3cb484286c902020bec00783691e7a150424284430fe60224148400f800600b438f81ab075614ec04981670112003a06ac02d077e1c5c01183ab041a0364589888701a9036637386991779035610681ab02b620ec8cb86e902d9008e01683ab008a069c095918503624bd4011801b01fe03f41df83bd0e2e1c7c10691e10dce065a016c72900590326573847515f102f646081bc805b1d7406c802d088e4432016c72d005900d66739130805b000c87b802d0ada00d429e8b80806b00b439b823d01b2000c05e81bb037a3cfc09580bf0eda03fc07e837f208618e4321803508f902f600190f7005a15b411e80d9114a05640ae92810bfe02f438a8541090a0bbc2218395213645fc364857308120faa05ec7230a76107403f824907a245fc38b80270802184419982b3019100b611e872301b2000c01681490a7a053c0df92810e561f241e880bd06560a1432a40bd841a0354673865508ee11ec13f402d847a036400190f7005a06ec0de812b230a037405e80ff01fa43240cf853b1701067e20e807f1e9621dc11c80ee805b08f406c800321ee22940df92810bfe1cac01690d7033d) (ReplayFast.packedGroup 6 0x18bc7e0825b133a1fd44f64107839603745658ac9157a2b04330864b05a21bf40e5856321ee162c55d85591f3e04841c0839105ae2b14833898a81bb4ae417b838907422d1c7f2885f1e520dac0ab817502de05e46df8e7b1a9a46141cc874e805b051c3af81cb005a193406e8a3315fe2c041c786d70696446c42a8af30f8620442b18311061e1944847904f020e0784571851515fa17a430884b709d6165a06ec75f028e00b43268b4b1692072c2e28b0d163a198c59883890d9e446c4278f3720061bf442a80dd10221f1c3e188571026192c2b18257256a43dc2c590e9089a055c0e785e90bee17f47e086ab0c4a097c357816914b244944c0416989661b3c37e834b062619440f584e5068100b60a9802d1f3e040642f876b15920afc516402d82a604040818a2f15aa238456b8563159e1b5c179834b057e192c33087d110ae21542c583a510261f0c4ed830f1002087c0f086bf0059054e37e92b905ee0e243f583a10c3e213c89e8a3a828f1d7c53c8a5f14ea0e24325866114d615640908a768267115425b87ad0a6e40f48bd9056821719b42ac916c82070e3c1c48a2e820328fc5b4838315a103fe95b8817244100d616e8fd725823ee48968f450f5d000e0018759000600d41a78b2881fb41642348332806b2c4c01a8b2881bb1674258883e806b2b0c1c480030aee0e143ab8b390d9e1ce442b882525ce00d41dc8103166e2c1459092b7166900d61c486cf0e72213c79b87ef07121b3c39c884f1e6e215c41280dd25e200d206ec0dd20062a5495b8aa881bb280c95b8a1481b319e4893402387ea1362001c02301b2008c594800307563d040b08b1324ae190c22b845506fe0c042a1811100ca17bc90f403988ae115401c802681b33e2c59440d182c23f0a064c3ab20bd02de36b854e81431aec348403593e6400c53d40238716000c01a802315f20e240508bd7075e2f64325839d14323c8c0648a5717a62ab450c9003045a1f648d1874c81430ebc5ec864b15f20e241ce8a191e46295c0648bd3016e2ce436780a12235032680780a1909e3cdc0a9402395860e2401a83af004500d601a87628127192c3678661223645b442b8855104a20442f8880509ce1c4201acb3b15862cdc049803501ba155c330873d10be1dac1c480ff01422ca42ba8b21166a2c1453985b1074217a48428864812700d4561800301262aac1c48adf0dae1b5452a80b717a1024e0018093016e21fc2ab866101421cf205bc84b01ed02861c4885f0ed6403c599409390fe155c330873d10be1dac10680fe80ab1b5c83b40359676024c43f835d041a00d402a80a1253a02dc0648af71462192c15040b781a204ca050c35f017e1dfc1ea8146812700d4049820d01420e2457c40a1853e0e2457b8ae7158e0284961925b15a616fc57a40a18702081c0854093967600d402a809315ee2aac5ea8adf0cce1b5c36a929714aa2f4492d89b2812700d402a80d9012617a4561803500aa028436a866102da03f40b480b70742457442f8f2912fe055c2bf40b7952a16c453d4093806a000c02a80d92282040456e866102da024c05b416d82da2a1c92d929713410406561866100aa04040b4d2c302062a7494b89a8820702fc4ee835123ee056c311843b0a3e0852080c661016e1b540808a9517564a5c92d89a482031984080925b09ad04065538b6b07424a5c2ac899b07323be207ecaa9179e4a5c92d89b081b3036456e87bd15be2a1a06cc66100060364961839b01fa2b9c54a9297134903f606c92c30cc2192c43f80fd14c628c456392a50dae1e4c42b88550fa245b4840882509c213b477283370b9d03f606c92c301fa213c79b87eb1452261c54e82f504b6474c4ee40d98cc2192c43f80d11462032415040d1816e1b5c0b440b78cc2192c43f84a1084e45b202ac72b00aa008c5d88af917b228645568bd70dfa0bdc12e866525ae083c11687d90e9a20941cc86271df1008e43f802315ee036450b4023820621fc395873f10be1dac011889280ab1cac02a864b016e4aa457c40b78c9621fc08180d10942217c36b8f29146227148018a28806b00d4080835d041a02dc5ec8af702672aac52a86d715bd02de1ae820d06c20d14001813317622be4556864d14ae1bf436b802b10aa1f0c1b3831103c2041c5c580b717a6181484687870f22202c1eb8764816f1b743e1867b052607444da84af05b64b0c130909709b20b0c05b880b0752485a099c35d041a0d7409986d7146205a651487eb109e03f2099c66110fe192c250916d0ce602fc1ec8146820300d433d870110de000c099829f041a0b6c130909705a2040416180b70e62071c10e87da8267000c07b813317b22bdc5558bd10daa2b7a099c0350266000c07b816d02d22e2a0b6c6d5170d05a6330887f0c961c04437911b014212848b688570bd219cc409905322822004209816915da2b7c54e41698a462e6a099c00301ee00d438086dd0e6217a40998bb100061c0436e87310bd203dc01a813315f220cc5568bd305ee0fb437e85990daa403c42a883f095e134a099c0a10daa2cca050c66110fe192c250911b22da19cc42b881301421a1c1668489250901561068af7142e2aac8018fd310b203fa01acb1300aa0d7410683610e561c042d080030dba04cc1ec83cd006a06ea099cf5d11422ca202ac7010006)))) (q (q (ReplayFast.packedGroup 6 0x18447ea9053026104061c889ae81ab05641d5917f02ba43dc01381610dea19840ba80d50e7a4a2c8c88f611eba02c443181bf00f20f74134902f10260adc16686bf0d12437408084cf0be217ac5e141758ab20e3c51f4103804605843af8761021605845988161020505b633d82c682d300ac1c08003004605843af8761163e0486090810b968e26ac5e58b650dde1b3c329810a82432cc4081c64b0dea19845818559024245b436b8a4e816346447b080732285008e3af83ab0396417c1ca8f3f0266008c86980b08047072c1d5875f20be0e54099909b1e7e3d043b080230b0a1b2435f86b702ba45fc33480a305224a2c7b087e30f5a01e4032880b044215cc1fa861d0bca040c58f413385ce4c62011c0231e822c7a011c3ab1e7e072c1ca905f0ebe1d84011928b01fe0a42011c1cb0756426c79f90f70ae61afc1ca917f1e82417c07f80230062040e0818bcb02662d92081c33f016d04065b18bc71792292c2ac932880630e54822840f07ce3d948c0829705ca147411085e080471b2435b833500620b9497690e7230a229401140ffa25a434c03980bc816f2cc451b89e714e2192c37a838f016d01be37586f7153101b60bc8e4280ab0f44148402b80061d6c02a802b000601b40378b9d1e4e2f2a037c06d000600ac0378ae300063c9c579406f963a3c9c03792c32122055c3af8aa505ee0e243258bcd135e1b3c415406f80de3c9c0b6875f179901be7938aa480db00ac001806d00de2b847938aee80df01bc07f875f20f103fe1c48adf151903761d1817480df3c9c03786cf02d101be1c48adf154101b6001802b01fe2af4001806d02021d7c037406d800601b43af81a080db0e240e586610c9615a437a875f00da498c88d8189032e0e7442b909123ee4a044098489249a1a2c03c82cd0efd01b6367806d02062a3c1d780dc832f168437a838903961984325856924c6446c1ce885721ee204c0c4909106a247dc0ad815f08261224013868b04ce0b343b2418987122b7c32581c31395040e3cb810681ff03fc3af8f27163e0e2479386f502021b3c55183a1033d04061c48adf14e103fe7938ac081af1bd45058093141d01563b080028057000c3b0802a806b4b0410f8034805b27e44fb92b9139100ae001875b000600b40158055176e2bac49c893d16be2ed445b838901a61d7c5dc40d38c961b3c2f886ed2236208442b8855104a204c40892090b921a1c9008711045e100c24581412339015601580030ebe062455f402b800600b40698b49159a0e243af80d700562f2432580ff179900ae3af81010712035c015805510ae209495b8b9e80ab0e2488d86cf173d00ae3af81010712035c95a815704ae1134081815b0ac612dc32581cb075e00e487b81cf0e1616343268a3d0dae00ac02a904d10aa4a4c5a541038c96040c42b911b0d4a1b3c85f8a22820720948f292b704ba288a02ac6f90b36192c36b82f50056015485f8fc1209a215c42a84b309620e9c12f88250f861f7c95b831312da1d9a080c3890c9622dc5f386ef0d9e1ce442b8855109e204479b8b990396204c4b28563256a095c0ab858b21d2113435585e90bee26e48928bde81af192c45b8b75123e24745bb86f90d9e17c4410873910ae215441288131022138c90485c90d0e480438882f505ee08c420280d70a2e4852069c02d02fe034c59688b702022b1c0818ad08203192c1c4810102a715640908b2e82031bd45b3809316c5034e0bf802d0006034c5648ac70202040e2d885f11595040656386f515ae238404981030e162b3c12b84b70b19034e00185630dea0e240698b470d9e065c33685591f3e0484430865310221f3c2108b43080e3bf41e883d3079a3b6c74c8eed04261c72069c3890006158c37a88b70c9604042ac8f9f024245b44318861072e1a8c41288070f9e10845a284070b622e5c27884f51dfa17d42f983d1026a0f4c76d8fe101a63a62080c3890dea072c08083af0356024c54080dd02a506ae53e8b7282ff1d7c00141758742274a099cbc515420ec450641018712192c0e189c90742041a016c003005a04045d48ba515ca04cc5d392b9152504ce1c4866115262b7c94b81330daa268c0bf8ba282032c9c0ba8ae9152e4ae45a3810116f905d655f81750311068689c8b7e83132c9495c8a6e82eb040456c856315060e8437b8188805b00b400141018e0205d4080419f8c96198425086cf165d065e95c8a7e83130e243808f9b020e217c4378f290b1625fc10f815706ca15420bfc1ff264505d612b84b70c6e482c2c6413387122b7c36b8a36820314e436e92b504ae056c45081331eba03da016c101159a04040168a7907120ebc3af817f02ea2e745cf89ff0c961b3c96f417f82da2f320bac2f7073a4ad40ab92d9071241343678b4a82db1b3c1c4816d22362f2a0b6c389109e3cdc0a3d0031421040601683af073a051c1d7839d02da27f408083af073a05b4564839d075e05b455e864b0dea0e741d7816d13fa1cfc42f876b05a21d7c56586cf22360e041c882d71582158c95a87cf11ba262c56290670a45040637a839d02021cfa0b6c6f52572041c0b4c75f168d051e52f86f514ea041e1c4864b1f36070c42f876b112500b63af8147005a041c566810716962d2458e82f70d9e0e2488d884f1e6e400c59883890d9e192c95a825702ae) (q (ReplayFast.packedGroup 6 0x20543d281e91caa04ec2ad40ab873648d4148404b801e01bc2b880450b1645240d381a506de476c7a9863b0c6e190c3af80b703961cd42cb85b909f20a4402a8e8b00520f341cd811d018a0b1c03880ab04e61ebc1a9823b03ae07d40f7804b061a027c2828423210e3a6a04fc82d051900fe3ce879f0f4a1dcc01f803b022a36547a18d70801f027c007806f23be464404381cb018215ec078c7690ec5030600783d90392027c0a58111002e01bc8ef84b5232203043818f750a52134c287873102461fc204fc06f01820a2c04f8b8081ab1c0c28580bb01aa012409187308183021c04f876281771ac435a850c813f072c00740218de62aca007c08700de059401080bb0182003c067809f215214a43b1409f81ca4644078850b013e06e2078c0e5232215ec7ac8657022213040ba850e801f464407883bf036e003c27440f1a32203c406f809f0f0a195c2558111022e1104260850f0d62134a078d191077e06da060c0bb0042021c037816b030e059401080bb099646dc26a8b808177008403785670176033c0b59191225a06e205dc06f0ace0084392806f0ace008426583bf225a06f2010c165032e3d8431181971ec201e403d806f23b612d40b2917b232202ec07a8f5d0042137c2b3875f09f2040436f850b0d721c242698fd501e222b430d846f037e10cc8dd83af07560f1c1139287018a227c4418659017e030459784370e1e170470c419782ca008444e41758e061d8a010c16500de00843af81752322476c7b087690af6195a0bac02100de1d7c0ba4021810e1d8c1df816500de159c2c790f7032e464408091db01ea2b6c0df850b0d621c247ea802708e200820cbc1650b1e065c03790711621065e03781650d6a163c3588827162213540c4c6e101d905960b28b28830f1ec43b1417585162e020b4c4ff09ed00f61e390f70839000601e879b0f3e1e3c000877282cb01bc2b381618b2e054e2928b10829b061c0c08daa8277118c44741359c1a39a473b8e5900b2364a096c13b0d3a04d46d3404b82fa012a055c0ab0fc204b20a3c1ef00fd037653280dd156d04067dd8100817f0e3c05f4021804a008420d807b022103c67dd87092576106c03d8f60813f11c4078400787c203b48f6800720ce10e404f8026825b39d409c813d1b8903060608ece824b14d4299807e8247182411241219672295c51492b91461035e8698133218903067728e1f1b42016475d40059b12381472b80051cbd021e3ac8086811f39b40c08de0810f01bc980806f076645ac3ad8b8100de0ecc8b5806f018215f41d99069252a1d6c96d8121010e3d8406b808f1779021e1d9806f0e0e15f433b81bd2322021c265412180de15f41d99069252a1d5c38381211ec20a440448087037e04a40b390610266434a090c06f0afa19dc8c8816a822b00fc01d8d968203045c08a90a9024903060379301018103fe8bf92fa81e310ec25540c187921d6c060819100de1c1c2be87530c6e49ac59440c187a601bc2be9069252a1d6c3ab87070ea618e4060866906ee044435b86c90a1a15e4289843d09b61522060c1c900de048c383857d0ea618dc3e59069096a123c286843d0836007c06081c103c6013a06bc4b50d2e135206ac50b2046143421f914081a32af495c8a6c818f354c0c58dc4817f0e2444540b9825a120a05bc3ab01a1024e57981471549020e6f181811cdd01c66a48181030a34a2037c00300631d6c011c0030056008c01883ab0ad2072c87b83930cd24164137826d004e1d7c321863d0c7218c417c909b025641ec39b824500de1c2c19980fd064a0f941f482b108fa1e2424c84950c3501be87b84130bce178c243847d0d7a02e429083eb21fa0f741ad8f148063008c01880030ec21d7c0158083017e0eac877806f149e270c5138a4d149617c43f2406f871e01bc50680d7140101be36b838f00e2031c05b806f0be2024c15c8a9280df0eac0378aa121360e541d2820f1f323ae205bcb47016e2a8a063cbc5153e02de1d2926281070eac7cb808307a20b7c05b40bf800600ac1d590ef17522f2c5e68bc914a22844367865f0be20e3c15f882110aa0b3c27189af05e2426a05bcf1b205d00c600180230ad200ac05b81cb07561d843af80bf006243bc0b2806f968e1b3c0638bb7140a2a5c4d3806f074a4aaa063c6cf179628344d58aa1074a19bc32980d4816f192c3418003004615a401581cb07561d7c87780bf006202dc09080c70d9e1ce44278f171752040450040c79772281c52382bf109e3c5c5c940bf875615a40e590f701e202fc041920d043e057407d8413018d02de001802b075643bc4f38665016d00c61d590f70cf23cfc84d80ff0d7e0bfc01885728047000c3ad802282430e3c1c8897a82170fa492a4103875643ba080cfb71525035637a84a08047000c01580230ebe1d8406a907b1f162c7c0808391132d0406085833f1662192c0a98b0281ab000c01580230ec20eac0e580d50202040c7df80ef0bae05340d4410383960eac011929b095a2c7c1c081cb07564a6c256875f0ec20482080c0a5014e429c00d80730ff50356001802b02c205a458f83ab22fe008c862816102ba05643af87610396040c0b2864b02021bd4330817501aa1cf42c288630522204c9458f611eba01e403283dd0402009c16687c90d1240bc2f486b70d7e) (ReplayFast.packedGroup 6 0x18f4315829b00be02a401788fb133206149a28c09027a10b47ef8492810f002c2d0859f0c26021c59440d780162ce42cf85a1166617b459a40d580164d22066c6c101422c4c03cc079019a163c06a40cd80f20334005859f0b42243c48285ed120503560248045001602fc36080a10f3223d406a80da819b010c0248481001602fc61587f911dd01e603c858f00f216842d180d7261203340a940d794b601e400586330c76167c2d080d71942326c64c858508fa327c22f8b09160e17b458540d794b603743b0805f0c761b142a680a907da33fc005859f0b42035c68781311659035e00580a90b3e168406b81311a1234541ef92410ef20fba06ec58500f1035e00580a90b3e16842498b3f1686200c0b187e9222a342206ac00b0b3e16848ee40879f9218cc362927321a6038c04340798ec201e2043c0870ee1033631d86c50b42168c7a98561084101e600585a10b3e184c36080a100f2182a055c00b0092011435d86c513820aac40c892e810f002c9a340798016167c2d08b4f0016167c2d08b5080b318ec3628b1322222c42005c00b0ebe006e31d86c5015e2ca2005c00b0ebe006c0bf8529069a046a00dc75f0002002c363801b0f623cb200dc0870002002c363859f0b4a006c044872d065e1d240f6401b80160004363859f0b4a035439681ed051e1d248538203003601e4055403d849a0cb2005c0590c1e002c01e80f50d820284089875d23410166005803d06ba3d7201ec75f0d8202847e48b8080171b1c005803d00020f4c197403d87b2002e3c5875f0c761b14005854d1701002e005808709f20162005c08700b20224214878b0ebe1aec36280a300ee002c287935f1701002e0438059218a02a404480a323da038c266807704e610a401e800b01ae10bc01786bb0d8e1b042d086b31bfa471c06e87310c160a240668f6c81bb1d7490d40598ebe016206bc3ff1939035607c91f318ce05cc61840cd86ea47fa065c01700ca044a060c22918d205ec64940bf80d2019c35440b18cea40da04ec09d165102ae1df87fa813f0b44065409d8ae2000a047c399000101667e48058810f46cc3be405b80b61e9a041c5f91b82062c6a7406f8c820a7202cc3bb1701012e218815d004d00de15482a500b100b64d682cf141d001601689da800300d4002800100de0f1c1ed83d105c60ba487b80370c8a46448ed80f522f602c456d850b01763c947ea804186e2059a01bc001000a0ba41ed83c7006a06f48538036806b01bc2b3800f8ae22ca2002c06f0096027432192710ae2452400080870ec20014007803507920f4c0c983b709ba02fc3958d61031637c201ac00500de0004025857122921d84007809d0c7618dc31792710e6a021c14880ab077e43dc745858b006a1caa007cf252322476c7b0917b0e32142c05d84c520ad0016000875d0ec201bc025809d0c7649c48a484bd0d06021c93986cd225a05141398073255e3d8400283bf051e3f5c3958083001e060409e871d1bb50016037804b2292027431d86cd00e63d84000857123da162c3ae92af0186051489684bd24e61d84938808721fe04cc0e981a7025e0834047804103022ce4090834b000901ae1e683d90521016e0c281811a2d01660be8d8280a735740c28e60809700043b08b2880431bac37b8020808336ac6e98d7500b2376201ec13f0259003e090872b06150006043806f001e15c4000809d229200f41ed83d10082464407891da808318ec322829105ce1b3201ec00f00de45240008087007a4bcc0c881c703920f643b1809d0c6e15c43e78f25097a1c0c104828b01aa144c2c584fd0a660494815821b00a500f6007806f2292056c04e863b0c6e190c317800124e21cd404387630e0600f48bd87b10e3e02ac14c92430d5900f63818571097a14348c888a1162500de1e383db07a206ec8c880ee800301bc007836f0ae212f439a81cb016e1d7c7a991490f9e18bc31b863b02b6476c0558273006e00fc29685310b1e466401e8001052209f401487af023a03341e683bf00e204bc87b823b2486162c0fa81d303de0c3430e81690dca01ac44291ee8003072c037800f0ae21cd405b8f530c5e18dc31d836f2292476c05584bd006e00fc298852d007a1f3c8cc858f02b6190c792875f09be44b48f686cd037e0e342c58075077e0f1414c906703ba04bc0e9830d0c3a05a41f18183085601040a680010389010609a813b169900fe2cb850d23ae142a01bc00f0e6a01bc0e58571016e3d4c31786370c760dbc8a491db0156056c3e7875f010e011409381a5034e162c0e7804b0a5a163c86c91990a32107401b87af01d6051a01bc06f1ea618dc32182c70e6a072c2b880b70c5e18ec1b7914923b602ac139815b1e4a1b3406b8075255e0a3c02085a7061a187435681830bbe465c01f8037027a16a409b80831bda2d1c06e884d245900fe2d390b9071a016c0e287a1007e1efc440842505b1016e1c68e910e4e027c13c4041871a09cc037914923b63c942b88041006e04f43c681371bca379c6f6845f07be123201bc05b06c600dc80d8d6d06e636fa01bc1390212020c01b861914490106037914923b642e41c682730ae2137c02081c50f361e743d081810eee1e9408881e90182373c2168dcc82231f746e888750ab503060f48fc5007635ba020c38d1d22010411b8fc50ede))) (q (q (ReplayFast.packedGroup 6 0x45c00980e70e5a151c27d8064813b093c301408d8a4a0d32023c6b902361bfc030404380020f6c17682e905c60f441e387610d1e1d64349809d1626065c0468061096a011c1eb82eb05a2043c82380431c6210e41fb80cf0a1203fc99590de811b018439a924b011a3c9442887cf01ba02fc32180cb06ee1cac14f8204832f1d843ac8b13004614ac293804283270754138802702ea03d45c7414582a60512024c04907b9063608d831b051502d620b80b50f09062e92b81af10a104fe370813e819b0334001400b8d86002a017c077005d05fe05a916680ab165402a413f87ee05fc93e413d87120e444c140bb8a4a02ea048c6830121046617e832c822347d48c884d1063603548c2410b84a2019a069d2250302063473d409b81364b2c43940cd8e0e137c2be906900021d5c96d83b326021d641d68b390ea619740668897113228544f98a1713be0e2406940cda0d24b6c00087330e0e15f43ab8b39162603347cc83ad0eb20ecc088810b22d62bb2085cb1300021ccc38380cd05e204fc1cf810b153904461d9860115562bdc37d820f04ba0e241cf811907a63ae2085c707097a05740f1404b8cd2012a05fc4b50176464405f41018756000482f82cb0255036e17c800081b3464408040d181a21b8c58e40d181b2279406d8b1b000241ec06840db8ebe2c4a06cc0010326065c58d818b0c9604442f482a301b208d455e40d985a21c041ae87310e6e0be409e80db06a603642f280fb0215065e0c581110bd217dc3678b15000242144ca8a6d074a0e443e8411194da044455e83a3054604bc0c54111832e064c0c5868307260be453686f71f6e218c43088130bb226541328b1520de16b458d813d03c2062c32587010dee0e947db873b10c60b3c40e89952182044458a4197831628d45368fb710be1dac15f4193962e065c0c98a35071e064c51a86d7162e062c32586f30cc212841d28a6c83272c5c0c585eb162a064c55e866104ca265412c82cf14da083c1d28f8f1f6d064e0c5864b162e19841d181d9003628d44ca819f0bd217ac0c9419f962e065e3f28a6c8327421458a418b96321d845894189a0f600020a0c565016b105c05a4015802a05020c3c0150421049600a81248157005405540a5802a0292025c0150095010600a8040824700540914183802a177207cc01501f105fe00a85c282fb00544364061802a01820bac015077905ce00a88aa82d3005434d4165802a17520b1c0150345057600a858c82a700542c5414d802a29820a4c0150769051e00a84ba8267005420a4117802a1242065c015081501fe00a847880d300542344067802a3c52032c01508cd018e00a8458809300541704045802a1072021c0150821009e00a8026802f01fc00ac015004600540018043022e011401581cb0501005600a81cb008600542b38045037243dc09980cb00920004032806300ce01a41d5871b097a144c35f83c5077e0cba00ac01504f605244a04015828e005c00a8043008a0534183815302ce49720a9c14d028e010c022857d050105360a68762828f051c2b8857d029a1d8c13d8b80828f05340a3830704121d8a0a3c06500c600040a6806700d2051c0ca871b07263ddc26187631096054a0add1692441054e381827b1382032c364832e829b1d8447e414980ca012402280690ae208242a4850a828f0f248bc41338a4a04ca05fd10720e213540c48508816b051c84f844b1f5e091c384867924160534959814900fe43440a692b30292427c0ad87c50e1219e4905844b1f5e091c03f849d0026427489b87f70dc2113c22980b5017e054a0adc729213d054e0a0802705fe12fa0a6c4b504462e020a3d09f08963ebc12387090cf2482c298869b0add05163d181ba82830b4420580b482330e7c335900306861f6408c87b924be06fa078c34f0eb62ca205dc50b017612d495f904680e701cc078413f8c961b3c1c481e70e7104f61c982f9068d04ee35888b082730c6c05a4137816646fa008c141002104d63b68a8882670114813412f8dee041a096c70301c1049625e858d1f41048636786eb24c5046e38186dd096a02d208bc0a711f904560bd8d44814f15ac05341118db6181432c8fac8213461419740fd8cc619944f740a1a4ca287a006c5e90be2003204fc0a1168d002e005809e81f7002c0b440f9801603f2078c00b0b6903be005928681d7002c2e340578016015a02ec00b00b9038600586ac81bb002c2a240db80160cca059c00b0165035e005832281ab002c28240cd8016428205fc00b225d02d600586ca81570d641ad869a81530e241c88990814f159c01140a5803e009422a83f281470e4c19e404ba2fe012a020c3ab02560e4c0ae804081432a344268ae080f3029c718807500f1021e123809880f740e478883dc80f344b405280a70582007405a4019803e0062017c07b005d017e07d81bc80b31b74421401980321732023c64502d500be03e88288037194c15e400b805e006c005402f8016164c36080a100b2002e00585a100f200bc0238049017e017c5f1894480bf00bc03c80ab0aae018c00a80a3010d00be02f802e810f061404e8c0c80bf01e406b402f8c16033407080cd00f200bc65080cd01aa0934005934b00f218f43158087269e0a6c4cc402f88da0354126822b0b3e002c2d0844b246e184c341934b010e) (ReplayFast.packedGroup 6 0x2bec3f2409387962ae45338021020d0126064800080670ebc024402d8cbe17c400e401ba25a033a004c3ab075e0ecc00d93590046002c01985bb00a6002401686cf2236213c79b809280130f1c1df8e5f001205c48df85d280670eac00d802300164d641d783c70ebe2ab450c874d136a2be41df864b1cbe0614019401b87560ebc1ce866101b21d7c14f8003003626144c784a912e5006e32586610036276453182cf0dee1cec58985e9014903661d583af073a16ec06c80150722048206cc9850dee014c083898c813f1494823813b09aa0b4406c401781d2005a00cc019013d0136026809e816b1a0c05a40a58d060292079c6830269039e341849680a31a0c02840dd8d06129a009c013013d010e021809e81a30ca404f40cb8d062a22063c6830f9102fe341876c817b1a0c78f40bb8d06047a05cc75d013d02de3ac809e80d71d8404f401980020e4c17c90590086004c1948019171e45fc080860d030641841ee915700d501361c982f920b2010c0098329003245fc05183dd065a052c0e4804d040502d683090f105220d3494c40b181e2008a020cf8b0081004e1c98012815f003c2fd40a98af605fa052c5290dba212c983409f966e1d6c0118b2d000a2cda04dc529208d0266036872b012d01b6965813d26b201b41c386a6810b1a0c2c8408380fe02e202eca8b01ee1fc202ac3d70656046419690df01061b0c02e82fb23ea0f1c1ed814500aa2e02041c2af056204641e08b8e807b00f47bb407b870e20da029c005004500ae01680010056032403d89d513b2288c1e5812e805701ec000802d019216ec5a5802b000a192c11a8af0805b2ce43ad80150c9625d44de802d0152070c4c8402d820600b200ac08300f600541678a2313aa198404289d9016e283a00ac07b0d06014c04c8763002a283a029c00100f61a0c1c983cb077e1d8c1e983d11cc2014c011816f0302001471f81f31bb50266139807b07221a0c3b1801501320eac5a587e715e102663b181cb01320f2c73d809702de390a04cc763002a072c000812b012e45845a540979d8e026c3978d60810701ec34180a70ec501ee3ad8b3880f30e4c000406d874a2762034c15d015d01962c9800280b3042c1d482c0808f1afc38b804680ab15dc02a405786ba000202ac57100c10146224807a807f02d40a08faf213e049c2cb824702d100e601c8c6902f22fd201cc16f030a2fc201bc0c70302061469a402f85220efc7454015800a05f401540058ec212f401780050a0600040ae8f52800b00bc3ad855f016e002c25e87350ebe3d4c2cb8f2522be1f3c0a9862f0c6e025c27c8001034a069c00a81490a0e0012017c00b0abe12f4017803f1ea500be017855f016e1d6c2978525013d00be2af802f1e4a02ec068402fa2be069c7a986370ef606940c880970c5e157c0a992710f9e3c940948683097a0004168815d019604b438485190a0e165c27c8005805e47d402d901d01061194745884700aa01ac04c9037023a00dc002402f85a2415c8dd85b303ee047c8e440278e06049200ec64b02b5003e1688138801700040e5800f03962ca47bd84bd07b20f4c005815f003a060c013832f02ea1afc22a90210a19009e00e818305a2002c0e381c9198e149c285843920ad00761ec83d3004e0074196402785f6054a00ec1f102a5002e0e580cd03220004095819903360f6c00582c1003a072c395400b87a6002c0cd819d004e21241038000804f002c00e819103960004095872a8017066c0c8819d0396071c0e48027002e0fc410c8241001604a4834802f00020cac8fa8059229a03ca017c0391f41002e0e3800b0001009e0cd819907b606740e581c703920f64000807d112a002c09480270ec6002c168807d00b214cc8fa9307024621aa013c07d0c0e02c200ec3d900020f4c0e3800b0332066c1ed802f07a606440e5801d0002049416080271c7e21145044027800204940bd82c11b3e3b1c75c82a7141100760cc819b07b600bc16083d30322000409581cb0e0e1c0c013801d05a6499c0288065045e015c3b191530d06390c1a48d9e804f0f4c00086bf065e47d4381870702520644095819d0396009c07940659d8e38fc0bb8d5c80af014442282a70ea205dc6cf4027814a155422b802680a338ec75c81771ab100be00083d300ca00bc43490de805f019400083d3033a01448fa832f06561b24017405180ca04a41e9819b000206640c8819d0396071c0e484b500b200bc19682fb00d21404000805700a2081c42486710ec50146028807880d3071c0e4819d00ca0f4c00084b5005e0cb40348781025201640c8819b03962ce40368ef702f63912036c06d0e1e39040bd8ee280db391c0bd8efa80d312d403e8527050e1ed2017c24106a63d140c1802f050d019600083d3038e002a02cc70303ca016412383ce8017002c084405780ae04546b04057831e01b2026c1fd027e005a009c759009a1d7417c907b0d1a1a543b0801301ce0f241ec905f1eee41fc19e832d0c8609bc663819300d203e41a9888d0e16178c20984a480271d843ac804d00260182026c76105f21444594403d8c8609bc13681728033094c01e401385f20b4439b90d507563ddc83f804b0c8609bc009814f00ae3b2c00c804d01f61c5c22385471da6160c05e40138756111c17c82d1065e0cc40aa824b002e)) (q (ReplayFast.packedGroup 6 0x1c024800705f20b4400480050006010c07880b90726004c0ac804107564164006801901a2008c0058fd5000e002400180b907260014078815900820eac17c800d0032004c021905901a200d41ee802300160d6c285803d034a1ecc0b1400b829a0be4168873701f6470c1fa803c801300140ca8009000e00041ec80a28013001c002800301ea052c08992f320be0f640264007800e000c05b806b0209001e00180b8800b00140108b13006a492a002c0930007000c0088005000e0e04004800b225a00e400080a7004200c418d8b1122de14940c68597165e12240168b2a8017001c1df8009000a000c05381bc8013072c00140078006072c00180a7000600140678011000200c41688007001206e40de91f50286149482384b50b2e110406e875f078e432c0b480a9003e022c1fd81fb0da2039c14c400980360016001875b0046005c0018011011a159c00481910b2e12248fa84b523220b4482381a7034a050c002875b0ebe002c39b862d0c821ae436181f3009e4bec28491bb001e003421c816901d2452c1ee82c702e20c84036833f005616f42f4801c801f190431680030ebe0b44008875b07020c9c1e885bd058e003c32585e9005600a4013400f991a06145fe400d813a43f2005c003002202342b380090322165c8c882d123ea411c22084b5034e001407a800f001603b48dd8f71104e009402780790192018c82c400b800600442b38009232247d40c881a7011a165c16890470882003c27c875f002e122418281a5000a03d40ab875b0b4e0fd4020816701de025432383c31e3219640178433001a0f5c05582c7116e005403685f1001500be001875f00224644182875b07020f4408882c7219a0cfc00a802d00172b1c1628857109e204c79b868b005e261400592e0805f0b3c78e89d0801b000c008808d0ace00240c8859709f21d7c8c882d123ea411c22081a70286055c3ad832d07ba00cc21982f1059a03cc00a806d012e003435386cf00f5003e25a803f0e124c6c065800f07b9005e0018011011a159c00481910b2e464416891f5208e11040d381a50286001431486350c7219743af9059009e46ec01780170b7a00dc28d8f7122dd005e19381fd002e0f7201bc0030ebe12243ad85bd0bd202ec02c8051002a0e0400e402f85a20c841ac931b017900a641a876b058900260018011011a000400181cb0ace00142cb850b216202440df83bf078a002480680ed013e2c42008c003039600440b580530995004600180a7006200440d2802900422c42014c52500fd00460018021014e00040088029008e00bc0448151009e4bec02f808f009500be0148003014e0004022816a80530a4403c80030042132c97d804f02ae016c1488031014e00043af83d1005e0efc1e6811d018a0aa402f80710102025411d80ad0f061f0416a802911660b04141816d010e01f4120841b062e07b42c78f708053000c010875b07962764367807b05ee2732008c0030eb601dc03a80c300aa12242ca858f0b12126c06f80e901ca132c14880370042016c1c0803b000200c416884df20e2015c02792fb07f200a43af802f077e0f3402f8071012a004414183cb01fa007202bc00300aa165407280790521015600181cd0006029c01081610061014e0018001014e0112025c3c502e9011e00180790756012c0694003800603342dd4045811e001e00491628007000c003828b1625001e0018001000e0c6c168870301c22ca2013c68725a2199432f80a1067d002e78b87eb1f6e2762003c00b00020d74168804700061c0c0138007008a015418e80e1170101161a6800107ba051c5c04007800e000c00082d10135001e01380030e06002c029800106ba1d5c16880471d961cc42228057021e001c01982cd078e094402280850131015e1ae870305a23b2c39891f500d216dc1a386c92162209c2bd805c804f009c000835d00061c0c168804700160184398806507ba002400380690182033c8a585af01ae18e4039400786ba0f740048703021e12d40868057000e06d413b406580020d74001870305a2011c00580610e6209440328069021e019c07180ce80d347d454583fd04ed019622285b700aa043c19d80ce804f000400182d1008e002c0138061208e2e02030c529018203aa02bc3dd001202bc316806e80a7015c00080530161015e00580f10e061c5c030400b8016000a023c0650002011c79686bf0d9201a2023cb1300ca12dc0b5829124e6434c07180650dba05ac39a80a500ae011c05980010266062a032c0650002085c79686c30d7e020a032cb8100020a2c79680650a85020e00082d102d604dc148407fa20e3eea025c07900d6072c03f80a7073a03c439b917f009619a4000802305a20be45c790590ebe417c029863100c6020c05a82ca8107000416880230a4a3f5499240638c86007c03180010ebe0b440e5851901aa049c2cb83eb00a2444c219829102260594098407f873a03c403f8001029a008a03fc3cd00f2072c1ce83dd01b2036c0358049031202fc063839d22fe029c078837700fe1c24011407f8c8618e482285e100fe020c2cb92f525d903661ce818907ba45fc41140a580ae0f72049c06b1651014e1d5818680431d6c0294015812600545118b0117ce00ac1c4822c802b00041e580211fca218c4128107002a27644c88ac720a2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26564 : (runProg 6 (evenMask 217) (s26564,get4 s26564 0) p26564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h14 h46 h62 h64 h78 h79 h91 h96 h102 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s26564 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,(R Z5277 u45 45),Z911,Z911⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2691,Z7185,Z2691,Z2691⟩⟩,⟨⟨Z175,Z4171,Z175,Z175⟩,⟨Z1107,(R Z5461 u91 91),Z1107,Z1107⟩,⟨Z2026,Z6282,Z2026,Z2026⟩,⟨(R u117 Z2848 117),Z7448,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4491 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5585,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6622,Z2224,Z2224⟩,⟨(R u121 Z3027 121),Z7757,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z5087,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1500,(R (R (R Z5761 u42 42) u45 45) u48 48),Z1500,Z1500⟩,⟨Z2448,Z6923,Z2448,Z2448⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u91 91),Z5309,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,Z6066,Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z7254,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4238,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,(R (R Z5484 u45 45) u91 91),Z1128,Z1128⟩,⟨Z2076,Z6342,Z2076,Z2076⟩,⟨(R u57 Z2916 57),Z7486,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z517,(R Z4554 u42 42),Z517,Z517⟩,⟨Z1328,(R (R (R Z5673 u38 38) u48 48) u102 102),Z1328,Z1328⟩,⟨(R Z2267 u48 48),Z6732,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u79 Z740 79),(R (R Z5150 u42 42) u48 48),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1566,(R (R Z5789 u45 45) u48 48),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6996,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5375 u42 42) u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z7344,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z330,(R Z4327 u91 91),Z330,Z330⟩,⟨Z1176,(R (R (R Z5524 u38 38) u45 45) u102 102),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z6442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z7633,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4624 u45 45) u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1365,(R (R Z5695 u38 38) u102 102),Z1365,Z1365⟩,⟨Z2290,Z6764,Z2290,Z2290⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u79 Z757 79),(R (R Z5196 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 Z1637 96),(R Z5823 u45 45),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2610,Z7075,Z2610,Z2610⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z5421 u42 42) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1984,Z6222,Z1984,Z1984⟩,⟨(R u53 Z2808 53),Z7425,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4380,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),(R Z5547 u42 42),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2190,Z6522,Z2190,Z2190⟩,⟨(R u121 Z2980 121),Z7685,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4695,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1439 96),(R (R Z5725 u45 45) u48 48),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2429,Z6839,Z2429,Z2429⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z864,Z5232,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5859,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z7118,Z2661,Z2661⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5285 u45 45) u48 48),Z917,Z917⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨Z2700,Z7196,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z206 65),Z4179,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1116,(R (R Z5467 u42 42) u91 91),Z1116,Z1116⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z7454,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4499 u38 38) u102 102),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1300,(R (R Z5658 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2236,Z6646,Z2236,Z2236⟩,⟨(R u121 Z3039 121),Z7797,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z5101 u91 91),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R (R Z5770 u42 42) u48 48),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u128 Z2488 128),Z6936,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z5320 u48 48) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),Z6090,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z7272,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z4250,Z281,Z281⟩,⟨Z1137,(R (R Z5489 u48 48) u91 91),Z1137,Z1137⟩,⟨(R Z2080 u102 102),Z6366,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2922 57),Z7520,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4574 u42 42),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1334,(R (R (R (R Z5680 u38 38) u45 45) u48 48) u102 102),Z1334,Z1334⟩,⟨Z2271,Z6737,Z2271,Z2271⟩,(R u128 Z3095 128)⟩,⟨⟨(R u79 Z744 79),(R (R Z5165 u45 45) u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1581 96),(R Z5795 u45 45),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,Z7042,Z2576,Z2576⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5390 u45 45) u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6162,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z7386,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4346 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1180,(R (R Z5528 u38 38) u102 102),Z1180,Z1180⟩,⟨Z2166,Z6458,Z2166,Z2166⟩,⟨(R u121 Z2944 121),Z7644,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4660 u48 48),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1397,(R (R Z5704 u38 38) u102 102),Z1397,Z1397⟩,⟨Z2294,Z6782,Z2294,Z2294⟩,(R u128 Z3243 128)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5211 u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5831 u45 45),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2634,Z7080,Z2634,Z2634⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3931,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R Z5430 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,Z6236,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z7431,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4406,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),Z5555,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,Z6538,Z2196,Z2196⟩,⟨Z2999,Z7695,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z653 14),Z4719,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1469 u61 61),(R Z5731 u45 45),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u79 Z2436 79),Z6845,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3327⟩,⟨⟨Z887,(R (R (R Z5251 u38 38) u48 48) u102 102),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7122,Z2666,Z2666⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5291 u45 45),Z938,Z938⟩,⟨Z1799,Z6034,Z1799,Z1799⟩,⟨Z2707,Z7220,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4206 u38 38) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1120,(R (R Z5472 u42 42) u91 91),Z1120,Z1120⟩,⟨(R Z2055 u48 48),Z6310,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2898,Z7461,Z2898,Z2898⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4510 u38 38) u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1311,(R (R (R (R Z5664 u38 38) u42 42) u45 45) u102 102),Z1311,Z1311⟩,⟨Z2240,Z6678,Z2240,Z2240⟩,(R Z3073 u64 64)⟩,⟨⟨(R u79 Z732 79),Z5112,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5776 u42 42),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2498,Z6941,Z2498,Z2498⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z5333 u48 48),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6110,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z7295,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4274 u42 42),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1156,(R Z5498 u91 91),Z1156,Z1156⟩,⟨(R u57 Z2097 57),Z6406,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2930 121),Z7567,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4598,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1338,(R (R (R Z5686 u38 38) u45 45) u102 102),Z1338,Z1338⟩,⟨Z2275,Z6741,Z2275,Z2275⟩,Z3102⟩,⟨⟨(R u79 Z748 79),(R Z5173 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 Z1588 96),(R Z5801 u48 48),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2599,Z7053,Z2599,Z2599⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3874,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R Z5396 u45 45),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1911 117),Z6182,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2760 53),Z7403,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4359 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1189,(R Z5534 u45 45),Z1189,Z1189⟩,⟨Z2182,Z6482,Z2182,Z2182⟩,⟨(R u57 Z2948 57),Z7649,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4674,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),(R Z5714 u42 42),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2345 u110 110),Z6787,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u1 Z814 1),(R Z5217 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5839 u48 48),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2645,Z7092,Z2645,Z2645⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4130 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1070,(R (R (R (R Z5446 u38 38) u45 45) u91 91) u102 102),Z1070,Z1070⟩,⟨Z2010,Z6250,Z2010,Z2010⟩,⟨(R u117 Z2833 117),Z7437,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4474 u38 38) u42 42) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5563 u45 45),Z1235,Z1235⟩,⟨Z2210,Z6558,Z2210,Z2210⟩,⟨(R u57 Z3003 57),Z7730,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z657 14),Z5059,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1473 u61 61),(R Z5737 u48 48),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u79 Z2440 79),Z6888,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3352⟩,⟨⟨Z892,(R Z5260 u45 45),Z892,Z892⟩,⟨(R Z1736 u42 42),Z5968,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,Z7128,Z2671,Z2671⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z944,(R Z5297 u48 48),Z944,Z944⟩,⟨Z1813,Z6050,Z1813,Z1813⟩,⟨Z2716,Z7238,Z2716,Z2716⟩⟩,⟨⟨Z225,(R Z4227 u48 48),Z225,Z225⟩,⟨Z1124,(R Z5478 u91 91),Z1124,Z1124⟩,⟨Z2064,Z6322,Z2064,Z2064⟩,⟨Z2904,Z7471,Z2904,Z2904⟩⟩,⟨⟨Z493,Z4539,Z493,Z493⟩,⟨Z1319,(R (R (R Z5668 u38 38) u42 42) u102 102),Z1319,Z1319⟩,⟨(R (R Z2263 u42 42) u48 48),Z6716,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u79 Z736 79),(R (R (R Z5131 u38 38) u48 48) u102 102),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1537 96),(R Z5782 u42 42),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6972,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u4 Z986 4),(R (R (R Z5356 u38 38) u48 48) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6130,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z7318,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4302,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1163,(R Z5507 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2117 121),Z6422,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2935 121),Z7588,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4617,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R (R (R Z5690 u38 38) u48 48) u102 102),Z1347,Z1347⟩,⟨Z2280,Z6746,Z2280,Z2280⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u79 Z753 79),Z5186,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u79 Z1599 79),Z5815,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2605,Z7070,Z2605,Z2605⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z5407,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1919 u102 102),Z6198,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2786 117),Z7420,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4368 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),(R Z5542 u42 42),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2186,Z6502,Z2186,Z2186⟩,⟨(R u57 Z2955 57),Z7665,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4682,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1431 96),Z5720,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2418,Z6809,Z2418,Z2418⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z5223 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5849 u48 48),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2649,Z7108,Z2649,Z2649⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4150 u42 42),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R (R Z5453 u38 38) u91 91) u102 102),Z1098,Z1098⟩,⟨Z2021,Z6262,Z2021,Z2021⟩,⟨(R u117 Z2844 117),Z7442,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4486 u38 38) u48 48) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5571 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6582,Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z7738,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5074,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1496,(R (R Z5753 u42 42) u45 45),Z1496,Z1496⟩,⟨Z2444,Z6899,Z2444,Z2444⟩,Z3359⟩,⟨⟨Z901,Z5267,Z901,Z901⟩,⟨(R Z1760 u102 102),Z5978,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2678,Z7146,Z2678,Z2678⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,(R Z5278 u48 48),Z913,Z913⟩,⟨Z1771,Z5994,Z1771,Z1771⟩,⟨Z2693,Z7191,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z176 1),Z4174,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,(R (R Z5464 u42 42) u91 91),Z1113,Z1113⟩,⟨Z2027,Z6284,Z2027,Z2027⟩,⟨Z2859,Z7450,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4492 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5655 u38 38) u45 45) u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z6630,Z2225,Z2225⟩,⟨(R u121 Z3028 121),Z7766,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z5088 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u62 Z1507 62),(R (R Z5762 u42 42) u45 45),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2485,Z6933,Z2485,Z2485⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z5311,Z966,Z966⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z7255,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4239,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1129,(R (R Z5485 u45 45) u91 91),Z1129,Z1129⟩,⟨(R Z2077 u102 102),Z6350,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2917 57),Z7501,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4562 u42 42) u48 48),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1329,(R (R Z5675 u38 38) u102 102),Z1329,Z1329⟩,⟨(R (R Z2268 u42 42) u48 48),Z6733,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3092⟩,⟨⟨(R u79 Z741 79),(R Z5157 u45 45),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1568,(R Z5790 u45 45),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6998,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5379 u42 42),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z7353,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R (R Z4330 u42 42) u91 91),Z334,Z334⟩,⟨Z1177,(R (R (R Z5525 u38 38) u48 48) u102 102),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6450,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),Z7640,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4635 u45 45),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1367,(R (R Z5698 u38 38) u102 102),Z1367,Z1367⟩,⟨Z2291,Z6769,Z2291,Z2291⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z758,(R Z5200 u45 45),Z758,Z758⟩,⟨(R u96 Z1638 96),(R Z5825 u45 45),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2611,Z7076,Z2611,Z2611⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5424 u48 48) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,Z6224,Z1986,Z1986⟩,⟨(R u53 Z2809 53),Z7426,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4382 u42 42),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1217 96),(R Z5550 u42 42),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2191,Z6526,Z2191,Z2191⟩,⟨(R u121 Z2981 121),Z7688,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z644,Z4706,Z644,Z644⟩,⟨(R Z1444 u91 91),(R Z5727 u45 45),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u79 Z2431 79),Z6841,(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨Z879,Z5234,Z879,Z879⟩,⟨(R u65 Z1692 65),Z5861,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,Z7119,Z2662,Z2662⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R Z5287 u45 45),Z922,Z922⟩,⟨Z1788,Z6010,Z1788,Z1788⟩,⟨Z2701,Z7197,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z207 65),Z4187,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1117,(R (R Z5468 u42 42) u91 91),Z1117,Z1117⟩,⟨Z2040,Z6302,Z2040,Z2040⟩,⟨(R Z2883 u64 64),Z7455,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4501 u38 38) u102 102),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,(R (R Z5660 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2237,Z6654,Z2237,Z2237⟩,⟨(R Z3050 u91 91),Z7801,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5103 u38 38) u102 102),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u14 Z1517 14),(R (R Z5773 u42 42) u48 48),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2489,Z6937,Z2489,Z2489⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z5326 u91 91),Z970,Z970⟩,⟨(R u4 Z1828 4),Z6094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7275,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z291,Z4251,Z291,Z291⟩,⟨Z1146,(R (R Z5490 u48 48) u91 91),Z1146,Z1146⟩,⟨Z2081,Z6378,Z2081,Z2081⟩,⟨(R u57 Z2927 57),Z7522,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4578 u42 42),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1335,(R (R (R Z5682 u38 38) u45 45) u102 102),Z1335,Z1335⟩,⟨Z2272,Z6738,Z2272,Z2272⟩,(R u128 Z3096 128)⟩,⟨⟨(R u79 Z745 79),(R Z5168 u45 45),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5796 u48 48),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2581,Z7043,Z2581,Z2581⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3866,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1010 68),(R Z5392 u45 45),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6170,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7399,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4354 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1181,(R (R Z5529 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2176,Z6466,Z2176,Z2176⟩,⟨(R u121 Z2945 121),Z7645,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4670 u48 48),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1398,(R (R Z5706 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2334,Z6783,Z2334,Z2334⟩,(R u128 Z3244 128)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5212 u42 42) u91 91),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1644 96),(R Z5834 u45 45),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2635,Z7084,Z2635,Z2635⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3959,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5443 u38 38) u91 91) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,Z6238,Z2004,Z2004⟩,⟨(R u53 Z2819 53),Z7432,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,Z4407,Z384,Z384⟩,⟨(R u96 Z1226 96),Z5558,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7703,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4726,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1470 u61 61),(R Z5732 u48 48),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u79 Z2437 79),Z6846,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3331⟩,⟨⟨Z888,(R (R Z5255 u38 38) u102 102),Z888,Z888⟩,⟨Z1706,Z5958,Z1706,Z1706⟩,⟨Z2667,Z7123,Z2667,Z2667⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5292 u48 48),Z940,Z940⟩,⟨Z1803,Z6038,Z1803,Z1803⟩,⟨Z2713,Z7224,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4208 u38 38) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R (R Z5473 u45 45) u91 91),Z1121,Z1121⟩,⟨(R (R Z2056 u38 38) u48 48),Z6312,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u128 Z2900 128),Z7462,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4520,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1313,(R (R (R (R Z5665 u38 38) u42 42) u48 48) u102 102),Z1313,Z1313⟩,⟨Z2241,Z6682,Z2241,Z2241⟩,(R Z3074 u64 64)⟩,⟨⟨(R u79 Z733 79),Z5114,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1527 96),(R Z5778 u42 42),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 Z2499 128),Z6943,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z5339,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z7297,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4286 u48 48),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1158,(R Z5500 u91 91),Z1158,Z1158⟩,⟨(R u57 Z2099 57),Z6410,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2932 121),Z7568,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4602,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1339,(R (R (R Z5687 u38 38) u48 48) u102 102),Z1339,Z1339⟩,⟨Z2276,Z6742,Z2276,Z2276⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z749 79),(R Z5174 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5802,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2600,Z7056,Z2600,Z2600⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3875,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z5397 u48 48),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),Z6186,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7406,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4365 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1192,(R Z5535 u48 48),Z1192,Z1192⟩,⟨(R Z2183 u110 110),Z6486,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2950 57),Z7650,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4676,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1418,(R Z5717 u45 45),Z1418,Z1418⟩,⟨(R Z2346 u110 110),Z6788,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3263⟩,⟨⟨(R u65 Z840 65),(R Z5218 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5842 u48 48),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2646,Z7097,Z2646,Z2646⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4134,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R (R (R (R Z5447 u38 38) u48 48) u91 91) u102 102),Z1076,Z1076⟩,⟨Z2012,Z6254,Z2012,Z2012⟩,⟨(R u117 Z2835 117),Z7438,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4478 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5565 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6562,Z2212,Z2212⟩,⟨(R u57 Z3010 57),Z7734,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z5066 u48 48),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1479,Z5744,Z1479,Z1479⟩,⟨Z2441,Z6889,Z2441,Z2441⟩,Z3353⟩,⟨⟨Z895,(R Z5261 u48 48),Z895,Z895⟩,⟨(R (R Z1738 u38 38) u42 42),Z5970,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2672,Z7134,Z2672,Z2672⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z947,Z5298,Z947,Z947⟩,⟨Z1814,Z6054,Z1814,Z1814⟩,⟨Z2717,Z7245,Z2717,Z2717⟩⟩,⟨⟨Z228,(R Z4228 u48 48),Z228,Z228⟩,⟨Z1125,(R Z5480 u91 91),Z1125,Z1125⟩,⟨Z2065,Z6326,Z2065,Z2065⟩,⟨(R u128 Z2905 128),Z7472,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z503,Z4542,Z503,Z503⟩,⟨Z1320,(R (R (R Z5669 u38 38) u42 42) u102 102),Z1320,Z1320⟩,⟨(R (R Z2264 u42 42) u48 48),Z6718,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3087⟩,⟨⟨(R u79 Z737 79),(R (R Z5132 u38 38) u102 102),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5783 u42 42),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6976,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5360 u38 38) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6134,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z7323,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4309,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1167,(R (R Z5521 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u121 Z2119 121),Z6426,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2936 121),Z7592,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4618,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R (R (R Z5692 u38 38) u48 48) u102 102),Z1349,Z1349⟩,⟨Z2282,Z6749,Z2282,Z2282⟩,Z3211⟩,⟨⟨(R u79 Z754 79),Z5189,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u96 Z1634 96),(R (R Z5817 u45 45) u48 48),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2607,Z7071,Z2607,Z2607⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z5411,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z6206,Z1977,Z1977⟩,⟨(R (R Z2805 u102 102) u126 126),Z7421,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4374 u38 38) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1210 96),(R (R Z5543 u42 42) u45 45),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2187 u110 110),Z6506,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2974 121),Z7670,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4690,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1432 96),Z5721,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z6819,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u65 Z851 65),Z5224,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5851 u48 48),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2658,Z7109,Z2658,Z2658⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4164 u48 48),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,(R (R Z5457 u48 48) u91 91),Z1100,Z1100⟩,⟨Z2022,Z6266,Z2022,Z2022⟩,⟨(R u117 Z2845 117),Z7444,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4487 u38 38) u48 48) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5574,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6590,Z2221,Z2221⟩,⟨(R u57 Z3014 57),Z7739,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z5079,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1497,(R (R Z5754 u42 42) u48 48),Z1497,Z1497⟩,⟨(R u79 Z2445 79),Z6904,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3373⟩,⟨⟨Z903,(R (R Z5269 u42 42) u45 45),Z903,Z903⟩,⟨(R Z1761 u102 102),Z5982,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2683,Z7170,Z2683,Z2683⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,Z5281,Z914,Z914⟩,⟨Z1773,Z5998,Z1773,Z1773⟩,⟨Z2694,Z7192,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z186 1),Z4175,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,(R (R (R Z5465 u42 42) u45 45) u91 91),Z1114,Z1114⟩,⟨Z2028,Z6286,Z2028,Z2028⟩,⟨Z2878,Z7451,Z2878,Z2878⟩⟩,⟨⟨Z436,(R (R Z4496 u38 38) u102 102),Z436,Z436⟩,⟨Z1288,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1288,Z1288⟩,⟨Z2230,Z6634,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z7784,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R (R Z5090 u38 38) u91 91) u102 102),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u14 Z1508 14),(R (R Z5765 u42 42) u45 45),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u128 Z2486 128),Z6934,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u91 91),(R Z5316 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z7262,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4242,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1134,(R (R Z5487 u45 45) u91 91),Z1134,Z1134⟩,⟨(R Z2078 u102 102),Z6358,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2918 57),Z7502,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z523,(R Z4566 u42 42),Z523,Z523⟩,⟨Z1330,(R (R Z5677 u38 38) u102 102),Z1330,Z1330⟩,⟨Z2269,Z6734,Z2269,Z2269⟩,Z3093⟩,⟨⟨(R u79 Z742 79),(R Z5158 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1571,(R Z5792 u45 45),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7006,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5383 u48 48),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6158,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z7365,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4342 u48 48) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1178,(R (R Z5526 u38 38) u102 102),Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z6454,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),Z7641,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4656 u48 48),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5699 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2292,Z6770,Z2292,Z2292⟩,(R Z3237 u61 61)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z5201 u48 48),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5828 u45 45),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2613,Z7077,Z2613,Z2613⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z5427 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,Z6226,Z1995,Z1995⟩,⟨(R u53 Z2810 53),Z7428,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4396 u48 48),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),(R Z5551 u45 45),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2193,Z6534,Z2193,Z2193⟩,⟨(R u121 Z2982 121),Z7692,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z645,Z4708,Z645,Z645⟩,⟨Z1447,(R Z5728 u45 45),Z1447,Z1447⟩,⟨Z2432,Z6842,Z2432,Z2432⟩,Z3319⟩,⟨⟨Z882,(R (R (R Z5248 u38 38) u42 42) u102 102),Z882,Z882⟩,⟨(R u65 Z1694 65),Z5865,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,Z7120,Z2663,Z2663⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z5288 u45 45),Z926,Z926⟩,⟨Z1789,Z6018,Z1789,Z1789⟩,⟨Z2704,Z7199,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z208 65),(R Z4194 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1118,(R (R Z5469 u42 42) u91 91),Z1118,Z1118⟩,⟨(R (R Z2052 u38 38) u48 48),Z6304,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u128 Z2893 128),Z7456,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z476,(R (R Z4502 u38 38) u102 102),Z476,Z476⟩,⟨Z1305,(R (R Z5662 u38 38) u102 102),Z1305,Z1305⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,⟨Z3052,Z7806,Z3052,Z3052⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5107 u45 45),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u62 Z1518 62),(R Z5774 u42 42),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u128 Z2490 128),Z6939,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5328 u38 38) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z6102,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z7280,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4252,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1151,(R (R Z5493 u48 48) u91 91),Z1151,Z1151⟩,⟨(R Z2082 u102 102),Z6394,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2928 57),Z7529,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4586 u42 42),Z546,Z546⟩,⟨Z1336,(R (R (R Z5683 u38 38) u45 45) u102 102),Z1336,Z1336⟩,⟨Z2273,Z6739,Z2273,Z2273⟩,(R u128 Z3097 128)⟩,⟨⟨(R u79 Z746 79),(R Z5169 u45 45),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1583 96),(R Z5797 u48 48),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2582,Z7048,Z2582,Z2582⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z5393 u45 45),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z7400,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4355 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,(R (R Z5531 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2177,Z6470,Z2177,Z2177⟩,⟨Z2946,Z7646,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z586 68),(R Z4671 u48 48),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1404,(R Z5711 u42 42),Z1404,Z1404⟩,⟨(R Z2342 u110 110),Z6784,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u96 Z804 96),(R (R Z5214 u45 45) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5836 u45 45),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2637,Z7087,Z2637,Z2637⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3971,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5444 u38 38) u42 42) u91 91) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2008,Z6242,Z2008,Z2008⟩,⟨(R u53 Z2820 53),Z7434,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R (R Z4470 u38 38) u102 102),Z387,Z387⟩,⟨(R u96 Z1228 96),(R (R Z5559 u45 45) u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2200,Z6546,Z2200,Z2200⟩,⟨(R u57 Z3001 57),Z7715,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4727,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1471 u61 61),(R Z5733 u48 48),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2438,Z6886,Z2438,Z2438⟩,Z3341⟩,⟨⟨Z890,(R (R Z5257 u38 38) u102 102),Z890,Z890⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨Z2668,Z7125,Z2668,Z2668⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3754,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5293 u48 48),Z941,Z941⟩,⟨Z1805,Z6042,Z1805,Z1805⟩,⟨Z2714,Z7228,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z218 65),(R Z4214 u42 42),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,(R (R Z5474 u48 48) u91 91),Z1122,Z1122⟩,⟨Z2061,Z6314,Z2061,Z2061⟩,⟨(R u128 Z2902 128),Z7466,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4528 u48 48),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1316,(R (R (R Z5666 u38 38) u42 42) u102 102),Z1316,Z1316⟩,⟨Z2242,Z6702,Z2242,Z2242⟩,(R Z3075 u64 64)⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5128 u38 38) u42 42) u102 102),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u96 Z1528 96),(R Z5779 u42 42),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2500 128),Z6946,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5353 u38 38) u42 42) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6118,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z7298,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z310,Z4290,Z310,Z310⟩,⟨Z1160,(R Z5502 u91 91),Z1160,Z1160⟩,⟨(R u121 Z2112 121),Z6414,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2933 121),Z7576,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4607,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1340,(R (R (R Z5688 u38 38) u48 48) u102 102),Z1340,Z1340⟩,⟨Z2278,Z6743,Z2278,Z2278⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z750 79),(R Z5177 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u79 Z1593 79),Z5810,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2601,Z7058,Z2601,Z2601⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1018,(R Z5399 u48 48),Z1018,Z1018⟩,⟨(R u117 Z1914 117),Z6190,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),Z7408,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4366 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z5538,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2184 u110 110),Z6494,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7657,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z592 68),Z4678,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1419 u32 32),(R Z5718 u48 48),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,Z6790,Z2347,Z2347⟩,(R u128 Z3295 128)⟩,⟨⟨(R u65 Z843 65),(R Z5219 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1649 96),(R Z5843 u48 48),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,Z7098,Z2647,Z2647⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4142 u38 38) u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,(R (R (R Z5450 u38 38) u91 91) u102 102),Z1087,Z1087⟩,⟨Z2014,Z6256,Z2014,Z2014⟩,⟨(R u117 Z2836 117),Z7439,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4480 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5566 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z6574,Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z7735,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5070,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1487,Z5746,Z1487,Z1487⟩,⟨(R u79 Z2442 79),Z6891,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3355⟩,⟨⟨Z897,Z5263,Z897,Z897⟩,⟨Z1746,Z5972,Z1746,Z1746⟩,⟨Z2673,Z7135,Z2673,Z2673⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,Z5302,Z950,Z950⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,⟨Z2718,Z7248,Z2718,Z2718⟩⟩,⟨⟨(R Z251 u38 38),Z4230,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1126,(R (R (R Z5481 u45 45) u48 48) u91 91),Z1126,Z1126⟩,⟨Z2066,Z6330,Z2066,Z2066⟩,⟨Z2908,Z7476,Z2908,Z2908⟩⟩,⟨⟨(R Z514 u15 15),Z4549,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1322,(R (R (R Z5671 u38 38) u42 42) u102 102),Z1322,Z1322⟩,⟨(R (R Z2265 u42 42) u48 48),Z6719,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3088⟩,⟨⟨(R u79 Z738 79),(R (R Z5137 u38 38) u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1553,(R Z5785 u42 42),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6990,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5362 u38 38) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6138,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z7333,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4310,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1172,(R (R (R Z5522 u38 38) u42 42) u102 102),Z1172,Z1172⟩,⟨(R u121 Z2121 121),Z6430,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z7594,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4619,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,(R (R Z5693 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2284,Z6758,Z2284,Z2284⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u79 Z755 79),Z5191,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u96 Z1635 96),(R (R Z5819 u45 45) u48 48),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2608,Z7072,Z2608,Z2608⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z5416,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1978,Z6210,Z1978,Z1978⟩,⟨Z2806,Z7423,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4376 u38 38) u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1212,(R (R Z5544 u42 42) u48 48),Z1212,Z1212⟩,⟨(R Z2188 u110 110),Z6510,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2975 121),Z7675,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4692,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1433 96),Z5722,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z6820,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u65 Z854 65),(R Z5225 u42 42),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1653 96),Z5854,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2659,Z7111,Z2659,Z2659⟩,Z3610⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4166,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,(R Z5459 u91 91),Z1103,Z1103⟩,⟨Z2024,Z6270,Z2024,Z2024⟩,⟨(R u117 Z2846 117),Z7446,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4488 u38 38) u48 48) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5576,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6594,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z7751,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z5081 u48 48),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1498,(R Z5757 u42 42),Z1498,Z1498⟩,⟨(R u79 Z2446 79),Z6914,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3382⟩,⟨⟨Z905,(R Z5273 u42 42),Z905,Z905⟩,⟨Z1762,Z5984,Z1762,Z1762⟩,⟨Z2684,Z7173,Z2684,Z2684⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,Z5282,Z915,Z915⟩,⟨Z1782,Z6002,Z1782,Z1782⟩,⟨Z2698,Z7193,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z202 65),Z4178,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1115,(R (R (R Z5466 u42 42) u48 48) u91 91),Z1115,Z1115⟩,⟨Z2029,Z6294,Z2029,Z2029⟩,⟨(R Z2880 u64 64),Z7453,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4498 u38 38) u102 102),Z440,Z440⟩,⟨Z1299,(R (R Z5657 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2235,Z6642,Z2235,Z2235⟩,⟨(R u121 Z3037 121),Z7794,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z5095 u48 48) u91 91),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u62 Z1509 62),(R (R Z5768 u42 42) u48 48),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2487,Z6935,Z2487,Z2487⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u91 91),(R (R Z5319 u45 45) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),Z6082,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7269,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4249,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1135,(R (R Z5488 u48 48) u91 91),Z1135,Z1135⟩,⟨(R Z2079 u102 102),Z6362,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2921 57),Z7510,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4570 u42 42),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1331,(R (R Z5679 u38 38) u102 102),Z1331,Z1331⟩,⟨Z2270,Z6736,Z2270,Z2270⟩,Z3094⟩,⟨⟨(R u79 Z743 79),Z5161,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5793 u45 45),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),Z5387,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6160,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z7368,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4344 u48 48) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1179,(R (R Z5527 u38 38) u102 102),Z1179,Z1179⟩,⟨Z2164,Z6456,Z2164,Z2164⟩,⟨(R u121 Z2943 121),Z7643,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4657 u48 48),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1396,(R (R Z5702 u38 38) u102 102),Z1396,Z1396⟩,⟨Z2293,Z6781,Z2293,Z2293⟩,(R u128 Z3242 128)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5207,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5829 u45 45),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2623,Z7079,Z2623,Z2623⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3915 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R Z5428 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1999,Z6234,Z1999,Z1999⟩,⟨(R u53 Z2817 53),Z7429,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4398,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),(R Z5552 u48 48),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6536,Z2194,Z2194⟩,⟨(R Z2998 u126 126),Z7694,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4718,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1450,(R Z5729 u45 45),Z1450,Z1450⟩,⟨(R u79 Z2434 79),Z6843,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3325⟩,⟨⟨Z885,(R (R (R Z5250 u38 38) u45 45) u102 102),Z885,Z885⟩,⟨(R u65 Z1698 65),Z5867,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7121,Z2665,Z2665⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5289 u45 45),Z935,Z935⟩,⟨Z1794,Z6022,Z1794,Z1794⟩,⟨Z2705,Z7212,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z212 65),Z4198,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1119,(R (R Z5470 u42 42) u91 91),Z1119,Z1119⟩,⟨(R Z2053 u38 38),Z6306,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u128 Z2894 128),Z7459,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z482,(R (R Z4504 u38 38) u102 102),Z482,Z482⟩,⟨Z1310,(R (R (R Z5663 u38 38) u42 42) u102 102),Z1310,Z1310⟩,⟨Z2239,Z6666,Z2239,Z2239⟩,⟨Z3072,Z7821,Z3072,Z3072⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z5108 u48 48),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z5775 u42 42),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R u128 Z2497 128),Z6940,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z5329,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6106,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z7290,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4266 u38 38) u102 102),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1155,(R Z5494 u91 91),Z1155,Z1155⟩,⟨Z2083,Z6402,Z2083,Z2083⟩,⟨(R (R u57 Z2929 57) u61 61),Z7537,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4596 u48 48),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1337,(R (R (R Z5684 u38 38) u45 45) u102 102),Z1337,Z1337⟩,⟨Z2274,Z6740,Z2274,Z2274⟩,Z3098⟩,⟨⟨(R u79 Z747 79),(R Z5171 u45 45),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5798 u48 48),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2598,Z7050,Z2598,Z2598⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3873,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z5394 u45 45),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),Z6178,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7402,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4358 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1186,(R Z5532 u42 42),Z1186,Z1186⟩,⟨Z2178,Z6474,Z2178,Z2178⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7647,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4672 u48 48),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1409,(R Z5713 u42 42),Z1409,Z1409⟩,⟨(R Z2344 u110 110),Z6786,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u128 Z3246 128)⟩,⟨⟨Z811,(R (R Z5215 u48 48) u91 91),Z811,Z811⟩,⟨(R u96 Z1646 96),(R Z5838 u48 48),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2639,Z7089,Z2639,Z2639⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4122,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2009,Z6246,Z2009,Z2009⟩,⟨(R u53 Z2821 53),Z7435,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4472 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1231,(R Z5562 u45 45),Z1231,Z1231⟩,⟨Z2207,Z6550,Z2207,Z2207⟩,⟨(R u57 Z3002 57),Z7720,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z5058 u91 91),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R Z1472 u61 61),(R Z5734 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2439,Z6887,Z2439,Z2439⟩,Z3351⟩,⟨⟨Z891,(R Z5258 u42 42),Z891,Z891⟩,⟨(R (R Z1734 u38 38) u42 42),Z5966,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2669,Z7126,Z2669,Z2669⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5294 u48 48),Z942,Z942⟩,⟨Z1808,Z6046,Z1808,Z1808⟩,⟨Z2715,Z7235,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z219 65),(R Z4225 u48 48),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,(R Z5477 u91 91),Z1123,Z1123⟩,⟨Z2062,Z6318,Z2062,Z2062⟩,⟨(R u128 Z2903 128),Z7468,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z492 u78 78),Z4530,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1317,(R (R (R Z5667 u38 38) u42 42) u102 102),Z1317,Z1317⟩,⟨Z2252,Z6713,Z2252,Z2252⟩,(R u128 Z3084 128)⟩,⟨⟨(R u79 Z735 79),(R (R (R Z5130 u38 38) u45 45) u102 102),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1531,(R Z5780 u42 42),Z1531,Z1531⟩,⟨(R Z2502 u110 110),Z6960,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5355 u38 38) u45 45) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6122,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z7305,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4298,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1161,(R Z5505 u91 91),Z1161,Z1161⟩,⟨(R u121 Z2115 121),Z6418,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2934 121),Z7586,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4610,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,(R (R (R Z5689 u38 38) u48 48) u102 102),Z1346,Z1346⟩,⟨Z2279,Z6745,Z2279,Z2279⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z752 79),Z5182,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1595 79),Z5813,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2602,Z7059,Z2602,Z2602⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R Z5402 u48 48),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z6194,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2783 117),Z7413,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4367 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),Z5539,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2185 u110 110),Z6498,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7661,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨(R Z1420 u32 32),Z5719,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,Z6791,Z2401,Z2401⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u65 Z845 65),(R Z5221 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5846 u48 48),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2648,Z7107,Z2648,Z2648⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4143 u38 38) u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R (R (R Z5451 u38 38) u91 91) u102 102),Z1088,Z1088⟩,⟨Z2016,Z6258,Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z7441,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4482 u38 38) u45 45) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5568 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z6578,Z2217,Z2217⟩,⟨(R u57 Z3012 57),Z7736,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z660 14),Z5072,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1495,Z5751,Z1495,Z1495⟩,⟨(R u79 Z2443 79),Z6892,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3357⟩,⟨⟨Z899,Z5265,Z899,Z899⟩,⟨Z1752,Z5974,Z1752,Z1752⟩,⟨Z2677,Z7143,Z2677,Z2677⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,Z5306,Z956,Z956⟩,⟨Z1816,Z6062,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z7252,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z257,Z4234,Z257,Z257⟩,⟨Z1127,(R (R Z5483 u45 45) u91 91),Z1127,Z1127⟩,⟨Z2073,Z6338,Z2073,Z2073⟩,⟨(R u57 Z2914 57),Z7477,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4551,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1326,(R (R (R Z5672 u38 38) u45 45) u102 102),Z1326,Z1326⟩,⟨(R Z2266 u42 42),Z6722,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u79 Z739 79),(R (R Z5149 u42 42) u45 45),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1564,(R Z5787 u42 42),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6992,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z5365 u45 45),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6142,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z7334,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4326 u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1174,(R (R Z5523 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z6438,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z7603,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4622 u45 45) u48 48),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R (R Z5694 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2289,Z6761,Z2289,Z2289⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u79 Z756 79),Z5194,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5822 u45 45) u48 48),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2609,Z7073,Z2609,Z2609⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5419 u38 38) u91 91) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1982,Z6214,Z1982,Z1982⟩,⟨(R u53 Z2807 53),Z7424,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4379,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),(R Z5545 u42 42),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,⟨(R u121 Z2976 121),Z7676,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4694,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1438 96),Z5724,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2428,Z6823,Z2428,Z2428⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z859,(R Z5228 u48 48),Z859,Z859⟩,⟨(R u1 Z1663 1),Z5856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7115,Z2660,Z2660⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4167,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,(R Z5460 u91 91),Z1105,Z1105⟩,⟨Z2025,Z6274,Z2025,Z2025⟩,⟨(R u117 Z2847 117),Z7447,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4490 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5583,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6606,Z2223,Z2223⟩,⟨(R u121 Z3026 121),Z7756,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z664 14),Z5084,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1499,(R Z5758 u42 42),Z1499,Z1499⟩,⟨(R u79 Z2447 79),Z6919,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3385⟩,⟨⟨Z908,(R Z5276 u42 42),Z908,Z908⟩,⟨(R Z1763 u102 102),Z5986,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2690,Z7182,Z2690,Z2690⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26564 ok26564)
